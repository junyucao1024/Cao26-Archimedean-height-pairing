module

public import ArchimedeanHeightPairing.Betti.Energy
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-!
# Positive mass for an infinite orbit

If the mass vanished, almost everywhere subsequential decay for a
nonnegative chart test would contradict pointwise positivity of the
leading term on every open region with nonzero Betti differential.
This avoids any faithfulness assumption on the cohomological action.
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

namespace Patch

variable [CompactSpace X]

theorem Translation.zero_of_exact (ht : C.Translation P t) (hΩ : Ω.Kahler)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f} (he : P.push Ω - Ω = Form.dd hf) (hs : s ∈ C.U) :
    shear C.τ t s = 0 := by
  by_contra hn
  have ho : ∀ᶠ v : Plane in 𝓝 (s,0), v.1 ∈ C.U ∧ shear C.τ t v.1 ≠ 0 :=
    (show Tendsto (Prod.fst : Plane → ℂ) (𝓝 (s,0)) (𝓝 s) from continuousAt_fst).eventually ((C.isOpen.eventually_mem hs).and
      ((ht.cont_shear hs).eventually_ne hn))
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  obtain ⟨χ,hχ,hc,hp⟩ := (isOpen_ball (x := (s,(0:ℂ))) (ε := r)).exists_contDiff_support_eq
    (n := ⊤)
  have hh : tsupport χ ⊆ closedBall (s,0) r := by
    rw [tsupport,hχ]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  let Q : Current.Test E X := {
    p := C.p, χ := χ, smooth := hc
    compact := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hh
    hol := fun _ hv => C.hol _ (hu (hh hv)).1 _
    neighbourhood := fun _ hv => local_open (hu (hh hv)).1 _
    v := (1,0) }
  obtain ⟨k,hk,he'⟩ := Q.zero_ae he hΩ (fun v => (hp (mem_range_self v)).1)
  obtain ⟨⟨w,z⟩,h,h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (s,(0:ℂ)) hr).ne' (ae_restrict_of_ae he')
  have hn' : χ (w,z) ≠ 0 := show (w,z) ∈ Function.support χ from hχ.symm ▸ h
  obtain ⟨hw,hw'⟩ := hu (ball_subset_closedBall h)
  apply ht.energy hw hΩ.2 hw' z hk
  have he'' := h'.const_mul (χ (w,z))⁻¹
  change Tendsto (fun i => (χ (w,z))⁻¹ * (χ (w,z) * _)) _ _ at he''
  simpa only [inv_mul_cancel_left₀ hn', mul_zero] using he''

theorem stationary_of_exact [T2Space X] [PreconnectedSpace X]
    (hu : Uniformized F) (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Kahler)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f} (he : P.push Ω - Ω = Form.dd hf) :
    locus F ⊆ stationary P := by
  intro s hs
  obtain ⟨C,hc⟩ := hu s hs
  obtain ⟨D,_,_,hd,_,hh,t,ht⟩ := C.small_patch hp hc
  have h := local_const D.isOpen hh hd D.analytic ht.1 D.upper
    (fun _ hw => ht.zero_of_exact hΩ he hw)
  refine ⟨D,x D.τ t s,y D.τ t s,hd,fun w hw z => ?_⟩
  rw [fibre,ht.2 w hw,h w hw]
  rfl

end Patch

open Hodge

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem mass_pos (S : Symplectic E X) (hu : Uniformized F) (M : Marking F)
    (hP : P ∈ M.action.subgroup) (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Kahler) :
    0 < M.mass P Ω := by
  have h : M.mass P Ω ≠ 0 := by
    intro hz
    obtain ⟨f,hf,he⟩ := M.exact_of_zero hP hΩ hz
    exact nonstationary S hp (Patch.stationary_of_exact hu hp hΩ he)
  refine lt_of_le_of_ne ?_ h.symm
  unfold Marking.mass
  have he := M.action.energy hP (M.hodge hΩ.1)
  exact div_nonneg (nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg _) (M.degree_positive hΩ))
    (by norm_num)

end Elliptic
end ArchimedeanHeightPairing
