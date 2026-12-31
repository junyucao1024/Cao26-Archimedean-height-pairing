module

public import ArchimedeanHeightPairing.Residue.Atlas
import Mathlib.Tactic

/-!
# The cyclic Jacobian minors of a parametrized hypersurface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Residue

open MeasureTheory Elliptic Two

open Hypersurface

variable {F : Eqn} {a b x : Three} {i j : Fin 3} {p : Plane → Three} {z : Plane}


@[expose] def axis (i : Fin 3) : Three := ![(1,0,0),(0,1,0),(0,0,1)] i

theorem partialAt_eq (hf : DifferentiableAt ℂ F x) (i : Fin 3) :
    partialAt F i x = fderiv ℂ F x (axis i) := by
  have hp : HasDerivAt (put i (drop i x)) (axis i) (read i x) := by
    have h := hasDerivAt_id' (𝕜 := ℂ) (read i x)
    have hc (c : ℂ) := hasDerivAt_const (read i x) c
    fin_cases i
    · exact h.prodMk ((hc _).prodMk (hc _))
    · exact (hc _).prodMk (h.prodMk (hc _))
    · exact (hc _).prodMk ((hc _).prodMk h)
  have he := hf.hasFDerivAt.comp_hasDerivAt_of_eq (read i x) hp (put_drop i x).symm
  exact he.deriv

theorem analytic_partialAt (hf : AnalyticAt ℂ F x) (i : Fin 3) :
    AnalyticAt ℂ (partialAt F i) x := by
  have h : ContDiffAt ℂ ω (fun y => fderiv ℂ F y (axis i)) x :=
    ((show ContDiffAt ℂ ω F x from hf.contDiffAt).fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  apply h.analyticAt.congr
  filter_upwards [hf.eventually_analyticAt] with y hy
  exact (partialAt_eq hy.differentiableAt i).symm

theorem expansion (L : Three →L[ℂ] ℂ) (a : Three) :
    L a = L (axis 0) * a.1 + L (axis 1) * a.2.1 + L (axis 2) * a.2.2 := by
  have h : a = a.1 • axis 0 + a.2.1 • axis 1 + a.2.2 • axis 2 := by
    ext <;> simp [axis]
  conv_lhs => rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

@[expose] def cross (a b : Three) (i : Fin 3) :=
  (drop i a).1 * (drop i b).2 - (drop i a).2 * (drop i b).1

theorem cross_relation {L : Three →L[ℂ] ℂ} (ha : L a = 0) (hb : L b = 0)
    (i j : Fin 3) : L (axis i) * cross a b j = L (axis j) * cross a b i := by
  rw [expansion] at ha hb
  fin_cases i <;> fin_cases j <;> simp [cross,drop]
  · linear_combination a.2.2 * hb - b.2.2 * ha
  · linear_combination b.2.1 * ha - a.2.1 * hb
  · linear_combination b.2.2 * ha - a.2.2 * hb
  · linear_combination a.1 * hb - b.1 * ha
  · linear_combination a.2.1 * hb - b.2.1 * ha
  · linear_combination b.1 * ha - a.1 * hb

theorem minor (hp : DifferentiableAt ℂ p z) (i : Fin 3) :
    jac (drop i ∘ p) z = cross (fderiv ℂ p z horiz) (fderiv ℂ p z vert) i := by
  have h := hp.hasFDerivAt
  rw [jac,Two.det]
  fin_cases i
  · erw [(h.snd.fst.prodMk h.snd.snd).fderiv]; rfl
  · erw [(h.snd.snd.prodMk h.fst).fderiv]; rfl
  · erw [(h.fst.prodMk h.snd.fst).fderiv]; rfl

theorem tangent (hf : DifferentiableAt ℂ F (p z)) (hp : DifferentiableAt ℂ p z)
    (he : ∀ᶠ w in 𝓝 z, F (p w) = 0) (v : Plane) :
    fderiv ℂ F (p z) (fderiv ℂ p z v) = 0 := by
  have h : F ∘ p =ᶠ[𝓝 z] fun _ => 0 := he
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hf hp, fderiv_const_apply] at hd
  exact congrArg (fun L => L v) hd

theorem residue (hf : DifferentiableAt ℂ F (p z)) (hp : DifferentiableAt ℂ p z)
    (he : ∀ᶠ w in 𝓝 z, F (p w) = 0) (hi : partialAt F i (p z) ≠ 0) (j : Fin 3) :
    jac (drop j ∘ p) z = (jac (drop i ∘ p) z / partialAt F i (p z)) *
      partialAt F j (p z) := by
  rw [div_mul_eq_mul_div,eq_div_iff hi,minor hp,minor hp,partialAt_eq hf,partialAt_eq hf,
    mul_comm, mul_comm (cross _ _ i)]
  exact cross_relation (tangent hf hp he horiz) (tangent hf hp he vert) i j

end ArchimedeanHeightPairing.Residue
