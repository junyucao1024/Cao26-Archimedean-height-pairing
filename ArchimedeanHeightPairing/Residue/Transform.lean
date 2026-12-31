module

public import ArchimedeanHeightPairing.Residue.Minor
import Mathlib.Tactic

/-!
# Jacobian rules for the affine, blowup and reciprocal coordinates
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Residue

open MeasureTheory Elliptic Two

open Hypersurface

variable {F : Eqn} {a b x : Three} {i j : Fin 3} {p : Plane → Three} {z : Plane}


theorem jac_left (hp : DifferentiableAt ℂ p z) :
    jac (fun w => ((p w).1,(p w).1*(p w).2.1)) z =
      (p z).1 * jac (drop 2 ∘ p) z := by
  have h := hp.hasFDerivAt
  erw [minor hp, jac, (h.fst.prodMk (h.fst.mul h.snd.fst)).fderiv,Two.det]
  simp [cross,drop]
  ring

theorem jac_right (hp : DifferentiableAt ℂ p z) :
    jac (fun w => ((p w).1*(p w).2.1,(p w).2.1)) z =
      (p z).2.1 * jac (drop 2 ∘ p) z := by
  have h := hp.hasFDerivAt
  erw [minor hp, jac, ((h.fst.mul h.snd.fst).prodMk h.snd.fst).fderiv,Two.det]
  simp [cross,drop]
  ring

theorem jac_ratio (hp : DifferentiableAt ℂ p z) (h₀ : (p z).2.2 ≠ 0) :
    jac (fun w => ((p w).1,(p w).2.1 / (p w).2.2)) z =
      ((p z).2.2 * jac (drop 2 ∘ p) z + (p z).2.1 * jac (drop 1 ∘ p) z) / (p z).2.2 ^ 2 := by
  have h := hp.hasFDerivAt
  have h' := (hasDerivAt_inv h₀).comp_hasFDerivAt z h.snd.snd
  simp only [div_eq_mul_inv]
  erw [minor hp,minor hp,jac,(h.fst.prodMk (h.snd.fst.mul h')).fderiv,Two.det]
  simp [cross,drop]
  field_simp
  ring

@[expose] def swap (u : Plane) : Plane := (u.1⁻¹,u.1⁻¹ ^ 4 * u.2)

theorem jac_swap (hz : z.1 ≠ 0) : jac swap z = -(z.1 ^ 6)⁻¹ := by
  have h := (hasDerivAt_inv hz).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℂ))
  have h' := h.prodMk ((h.pow 4).mul hasFDerivAt_snd)
  rw [jac,show fderiv ℂ swap z = _ from h'.fderiv,Two.det]
  simp [horiz,vert]
  ring

theorem inv_jac {m : Plane → Plane} (hm : DifferentiableAt ℂ m z) (hz : (m z).1 ≠ 0) :
    jac (swap ∘ m) z = -(m z).1⁻¹ ^ 6 * jac m z := by
  have h : DifferentiableAt ℂ swap (m z) := by unfold swap; fun_prop
  rw [Two.chain hm h,jac_swap hz,inv_pow]

end ArchimedeanHeightPairing.Residue
