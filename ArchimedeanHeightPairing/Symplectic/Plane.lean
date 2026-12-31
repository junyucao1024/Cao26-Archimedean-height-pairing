module

public import ArchimedeanHeightPairing.Elliptic.Translation
public import TauCeti.LinearAlgebra.Determinant.Prod
public import TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic

/-!
# Hamiltonian vectors in complex dimension two

For b = π in Darboux coordinates, the vertical Hamiltonian vector
Z is characterized by dx ∧ dy (·,Z) = db. The Jacobian of a
parametrization with b = s is the factor relating ∂/∂z to Z.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {x : X} {u v : Plane} {p : Plane → X}

namespace Two

@[expose] def horiz : Plane := (1,0)
@[expose] def vert : Plane := (0,1)
@[expose] def rot (L : Plane →L[ℂ] ℂ) : Plane := (-(L vert), L horiz)

theorem det (D : Plane →L[ℂ] Plane) :
    D.det = (D horiz).1 * (D vert).2 - (D horiz).2 * (D vert).1 :=
  LinearMap.det_finTwoProd D.toLinearMap

theorem decompose (v : Plane) : v = v.1 • horiz + v.2 • vert := by
  simp [horiz,vert,Prod.smul_mk,Prod.mk_add_mk]

theorem eval (L : Plane →L[ℂ] ℂ) (v : Plane) :
    L v = v.1 * L horiz + v.2 * L vert := by
  conv_lhs => rw [decompose v,map_add,map_smul,map_smul]
  rfl

theorem rot_zero {L : Plane →L[ℂ] ℂ} : rot L = 0 ↔ L = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [rot] at h₁ h₂
    apply ContinuousLinearMap.ext
    intro v
    simp [eval L v,h₁,h₂]
  · rintro rfl; simp [rot]

theorem contraction (D : Plane →L[ℂ] Plane) (L : Plane →L[ℂ] ℂ)
    (h : ∀ v, L (D v) = v.1) : D vert = D.det • rot L := by
  have h₁ : (D horiz).1 * L horiz + (D horiz).2 * L vert = 1 :=
    (eval L _).symm.trans (h horiz)
  have h₂ : (D vert).1 * L horiz + (D vert).2 * L vert = 0 :=
    (eval L _).symm.trans (h vert)
  rw [det]
  ext1 <;> simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -(D vert).1 * h₁ + (D horiz).1 * h₂
  · linear_combination -(D vert).2 * h₁ + (D horiz).2 * h₂

@[expose] def jac (g : Plane → Plane) (w : Plane) := (fderiv ℂ g w).det

variable {g h : Plane → Plane}

theorem hol (hg : ContDiffAt ℂ ω g v) : AnalyticAt ℂ (jac g) v := by
  have hd := hg.fderiv_right (m := ω) (by simp)
  have hv (u : Plane) : ContDiffAt ℂ ω (fun w => fderiv ℂ g w u) v :=
    hd.clm_apply contDiffAt_const
  unfold jac
  simp_rw [det]
  exact (((hv horiz).fst.mul (hv vert).snd).sub
    ((hv horiz).snd.mul (hv vert).fst)).analyticAt

theorem chain (hg : DifferentiableAt ℂ g v) (hh : DifferentiableAt ℂ h (g v)) :
    jac (h ∘ g) v = jac h (g v) * jac g v := by
  rw [jac, fderiv_comp v hh hg]
  exact LinearMap.det_comp _ _

theorem congr (he : g =ᶠ[𝓝 v] h) : jac g v = jac h v := by
  rw [jac, jac, he.fderiv_eq]

theorem nonsingular (hg : DifferentiableAt ℂ g v) (hh : DifferentiableAt ℂ h (g v))
    (he : h ∘ g =ᶠ[𝓝 v] id) : jac g v ≠ 0 := by
  have h₁ : jac id v = 1 := by rw [jac, fderiv_id, det]; simp [horiz,vert]
  intro hz
  have h₂ := congr he
  rw [chain hg hh, h₁, hz, mul_zero] at h₂
  exact zero_ne_one h₂

theorem real (hg : DifferentiableAt ℂ g v) :
    |(fderiv ℝ g v).det| = ‖jac g v‖^2 := by
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv, jac, ← Complex.normSq_eq_norm_sq]
  exact (abs_of_nonneg (LinearMap.det_restrictScalars_nonneg (fderiv ℂ g v).toLinearMap)).trans
    (LinearMap.det_restrictScalars_eq_normSq _)

end Two
end Elliptic
end ArchimedeanHeightPairing
