module

public import ArchimedeanHeightPairing.K3.Vanishing
public import CalabiYau.Geometry.Complex.DDBar.RealOneOne
public import Mathlib.Analysis.RCLike.Extend
import Mathlib.Tactic

/-!
# The real Cauchy–Riemann defect and its complex linear extension
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex

variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {f g : B → ℂ} {z : B}
    {q : D → B} {w : D}


/-- The real and imaginary parts enter the Cauchy–Riemann equations
symmetrically. This real one-form vanishes exactly at complex derivatives. -/
@[expose] def defect (f : B → ℂ) (z : B) : B →L[ℝ] ℝ :=
  (reCLM.comp (fderiv ℝ f z)).comp (I • ContinuousLinearMap.id ℝ B) +
    imCLM.comp (fderiv ℝ f z)

theorem defect_apply (f : B → ℂ) (z v : B) :
    defect f z v = (fderiv ℝ f z (I • v)).re + (fderiv ℝ f z v).im := rfl

@[expose] def linear (L : B →L[ℝ] ℝ) : B →L[ℂ] ℂ := StrongDual.extendRCLike L

theorem linear_apply (L : B →L[ℝ] ℝ) (v : B) :
    linear L v = ↑(L v) - I * ↑(L (I • v)) :=
  StrongDual.extendRCLike_apply L v

theorem linear_re (L : B →L[ℝ] ℝ) (v : B) : (linear L v).re = L v :=
  StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L v

theorem complex_of_CR (hf : DifferentiableAt ℝ f z) (h : ∀ v, defect f z v = 0) :
    DifferentiableAt ℂ f z := by
  let L := linear (reCLM.comp (fderiv ℝ f z))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := L) hf.hasFDerivAt ?_).differentiableAt
  apply ContinuousLinearMap.ext
  intro v
  change L v = fderiv ℝ f z v
  have hv := h v
  rw [defect_apply] at hv
  apply Complex.ext
  · exact linear_re _ _
  simp [L,linear_apply]
  linarith

theorem defect_hol (hf : DifferentiableAt ℂ f z) : defect f z = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [defect_apply,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

theorem defect_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    defect (f-g) z = defect f z - defect g z := by
  apply ContinuousLinearMap.ext
  intro v
  simp [defect_apply,fderiv_sub hf hg]
  ring

theorem defect_eq (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℂ (f-g) z) : defect f z = defect g z :=
  sub_eq_zero.mp ((defect_sub hf hg).symm.trans (defect_hol hh))

theorem defect_congr (h : f =ᶠ[𝓝 z] g) : defect f z = defect g z := by
  rw [defect,defect,h.fderiv_eq]

theorem defect_chain (hq : DifferentiableAt ℂ q w) (hf : DifferentiableAt ℝ f (q w))
    (v : D) : defect (f ∘ q) w v = defect f (q w) (fderiv ℂ q w v) := by
  rw [defect_apply,defect_apply,(hf.hasFDerivAt.comp w
    (hq.hasFDerivAt.restrictScalars ℝ)).fderiv]
  simp

theorem linear_chain (hq : DifferentiableAt ℂ q w) (hf : DifferentiableAt ℝ f (q w))
    (v : D) : linear (defect (f ∘ q) w) v = linear (defect f (q w)) (fderiv ℂ q w v) := by
  rw [linear_apply,linear_apply,defect_chain hq hf,defect_chain hq hf,map_smul]

end ArchimedeanHeightPairing.K3
