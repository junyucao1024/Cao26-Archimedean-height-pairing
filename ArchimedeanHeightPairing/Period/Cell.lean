module

public import ArchimedeanHeightPairing.Period.Minimum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-!
# Integrating one sheet of the torus cover

Use the open rectangle 0 < Re z < 1, 0 < Im z < Im τ. Its translates
by the period lattice are disjoint, even for a sheared lattice.
Tonelli gives its volume with respect to the holomorphic two-form.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

variable (S : Symplectic E X)

open scoped ENNReal

namespace Patch

variable {V : Set ℂ}

@[expose] def cell (τ : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 τ.im)

theorem cell_volume (τ : ℂ) : volume (cell τ) = ENNReal.ofReal τ.im := by
  rw [cell, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) _ = _
  simp [Measure.prod_prod,Real.volume_Ioo]

theorem cell_unique {τ : ℂ} (h : 0 < τ.im) (hz : z ∈ cell τ) (hw : w ∈ cell τ)
    (he : Period τ (z-w)) : z = w := by
  obtain ⟨m,n,e⟩ := he
  change (0 < z.re ∧ z.re < 1) ∧ (0 < z.im ∧ z.im < τ.im) at hz
  change (0 < w.re ∧ w.re < 1) ∧ (0 < w.im ∧ w.im < τ.im) at hw
  have hi := congrArg Complex.im e
  simp at hi
  have hn : n = 0 := by
    by_contra ne
    have hs : τ.im ≤ |z.im-w.im| := by
      rw [hi,abs_mul,abs_of_pos h]
      exact le_mul_of_one_le_left h.le (int_bound ne)
    exact not_lt.mpr hs (abs_lt.mpr ⟨by linarith,by linarith⟩)
  subst n
  have hr := congrArg Complex.re e
  simp at hr
  have hm : m = 0 := by
    by_contra ne
    have hs := int_bound ne
    rw [← hr] at hs
    exact not_lt.mpr hs (abs_lt.mpr ⟨by linarith,by linarith⟩)
  exact sub_eq_zero.mp (by simpa [hm] using e)

@[expose] def sheet (C : Patch F) (V : Set ℂ) : Set Plane :=
  {u | u.1 ∈ V ∧ u.2 ∈ cell (C.τ u.1)}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem sheet_measurable (hm : MeasurableSet V) (hv : V ⊆ C.U) :
    MeasurableSet (C.sheet V) := by
  have ht : IsOpen (C.sheet C.U) := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    have hh : ContinuousAt (fun v : Plane => (C.τ v.1).im) u :=
      Complex.continuous_im.continuousAt.comp
        ((C.analytic _ hu.1).continuousAt.comp continuousAt_fst)
    have hh' : ContinuousAt (fun v : Plane => v.2.im) u :=
      Complex.continuous_im.continuousAt.comp continuousAt_snd
    filter_upwards [continuousAt_fst.eventually (C.isOpen.eventually_mem hu.1),
      (Complex.continuous_re.continuousAt.comp (continuousAt_snd (p := u))).eventually
        (isOpen_Ioo.eventually_mem (show u.2.re ∈ Ioo 0 1 from hu.2.1)),
      hh'.eventually (lt_mem_nhds (show 0 < u.2.im from hu.2.2.1)),
      hh'.eventually_lt hh hu.2.2.2] with v he h₁ h₂ h₃
    exact ⟨he,h₁,h₂,h₃⟩
  have he : C.sheet V = Prod.fst ⁻¹' V ∩ C.sheet C.U :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,hv h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact he ▸ (hm.preimage measurable_fst).inter ht.measurableSet

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem sheet_inj (hv : V ⊆ C.U) : InjOn C.p (C.sheet V) := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩ ⟨t,w⟩ ⟨ht,hw⟩ h
  have he : s = t := OnePoint.coe_injective ((C.base s (hv hs) z).symm.trans
    ((congrArg F.π h).trans (C.base t (hv ht) w)))
  subst t
  exact Prod.ext rfl (cell_unique (C.upper _ (hv hs)) hz hw ((C.periods _ (hv hs) _ _).mp h))

theorem volume_formula (hm : MeasurableSet V) (hv : V ⊆ C.U) :
    (∫⁻ s in V, ENNReal.ofReal (S.covolume C s)) =
      ∫⁻ u in C.sheet V, ENNReal.ofReal (‖S.jac C.p u‖^2) := by
  let f (u : Plane) := ENNReal.ofReal (‖S.jac C.p u‖^2)
  have hg := sheet_measurable hm hv
  have hc : ContinuousOn f (C.sheet V) := fun _ hu =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((S.analytic (C.hol _ (hv hu.1) _)).continuousAt.norm.pow 2)).continuousWithinAt
  have ha : AEMeasurable ((C.sheet V).indicator f) (volume.prod volume) :=
    (aemeasurable_indicator_iff hg).mpr (hc.aemeasurable hg)
  rw [← lintegral_indicator hm, ← lintegral_indicator hg]
  refine Eq.trans ?_ (lintegral_prod _ ha).symm
  refine lintegral_congr (fun s => ?_)
  by_cases hs : s ∈ V
  · have hh : (fun z => (C.sheet V).indicator f (s,z)) =
        (cell (C.τ s)).indicator (fun _ => ENNReal.ofReal (‖S.first C s‖^2)) := by
      funext z
      by_cases hz : z ∈ cell (C.τ s)
      · rw [indicator_of_mem (show (s,z) ∈ C.sheet V from ⟨hs,hz⟩),indicator_of_mem hz]
        simp only [f,S.constant (hv hs)]
      · simp [sheet,indicator,hz]
    have hcell : MeasurableSet (cell (C.τ s)) :=
      (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
    rw [indicator_of_mem hs,hh,lintegral_indicator hcell,
      setLIntegral_const,cell_volume,Symplectic.covolume,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp [sheet,indicator,hs]

end Patch
end Elliptic
end ArchimedeanHeightPairing
