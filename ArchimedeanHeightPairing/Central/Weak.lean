module

public import ArchimedeanHeightPairing.Central.Measure
import Mathlib.Tactic

/-!
# Identification of the weak volume limit

Specialization of smooth two-forms is applied to a scalar multiple
of the actual Kähler form. Strict transforms have multiplicity one.
No term from a contracted component contributes to this limit.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

@[expose] def weightedArea (R : Resolution B Y D 0) (u : X → ℝ) : DiscForm Y :=
  fun q z => u (R.f (q z)) * R.area q z

omit [T2Space X] [T2Space Y] in
theorem smooth_area (R : Resolution B Y D 0) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u) (y : Y) :
    DiscForm.SmoothAt B (weightedArea R u) y :=
  (R.area_smooth y).scale ((h _).comp y (hol_smooth (R.hol y)))

omit [T2Space X] [T2Space Y] in
theorem traces_weighted (R : Resolution B Y D 0) (hs : s ≠ 0) (u : X → ℝ) :
    R.Traces s (weightedArea R u) (u ∘ Subtype.val) := by
  intro p z hp V hv hx
  rw [weightedArea,← R.traces_area hs p z hp V hv hx,
    Function.comp_apply,Function.comp_apply,R.up_val hs,Pi.one_apply,mul_one,mul_comm]

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem degree_weight (A : Branches B R.π) (i : A.Index) (u : X → ℝ) :
    A.deg (weightedArea R u) i = ∫ z, weight A i u z ∂(A.metric i).volume := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Curve.coefficient,DiscForm.pull,weightedArea,Branches.density,
    Function.comp_apply,(Curve.chart z).left_inv (Curve.source z),mul_div_assoc,
    weight,Branches.curve]

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem total_area (A : Branches B R.π) (hr : Reduced D) (hc : Continuous u) :
    A.total (A.deg (weightedArea R u)) = ∫ x, u x ∂measure A := by
  have hi : Integrable u (measure A) := by
    let := finite A
    rw [← Measure.restrict_eq_self_of_ae_mem (s := level D.π 0)
      ((regular A hr).mono fun _ h => h.1)]
    exact ContinuousOn.integrableOn_compact (D.compact (by simp)) hc.continuousOn
  rw [sum_integral A hi,Branches.total]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [degree_weight]
  by_cases hj : A.Strict j
  · rw [hj.multiplicity,hr ⟨A.support j,hj.component⟩,Nat.cast_one,one_mul]
  simp [weight,contracted A j hj]

variable [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem volume_limit (A : Branches B R.π) (hr : Reduced D) : Volume D (measure A) := by
  refine ⟨finite A,regular A hr,fun χ hχ => ?_⟩
  have ht := (A.signed (smooth_area R hχ)).tendsto
  rw [total_area A hr hχ.continuous] at ht
  apply ht.congr'
  filter_upwards [admissible_near R.inside] with s hs
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  rw [Resolution.total,(traces_weighted R hs.1 χ).den_eq G]
  change mean D χ (s+0) = _
  rw [add_zero]

end ArchimedeanHeightPairing.Central
