module

public import ArchimedeanHeightPairing.Residue.Transform
import Mathlib.Tactic

/-!
# Residues on the four local equations of the minimal surface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}

open Elliptic Two Residue

namespace Kind
variable {k : Kind} {m : Plane → Three} {z : Plane} {i : Fin 3}


/-- The affine coordinates before the blowup. -/
@[expose] def xyz (k : Kind) (q : Three) : Three :=
  match k with
  | ordinary => q
  | infinity => (q.1,q.2.1 / q.2.2,q.2.2⁻¹)
  | alongBase => (q.1,q.1 * q.2.1,q.1 * q.2.2)
  | alongX => (q.1 * q.2.1,q.2.1,q.2.1 * q.2.2)

@[expose] def sign (k : Kind) : ℂ := if k = infinity then -1 else 1

@[expose] def den (n : ℕ) (b : Fin 2) (a : Three) :=
  2 * a.2.2 + (W n b a.1).a₁ * a.2.1

theorem section_u (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (sectionEq n b) 1 (s,u,v) =
      (W n b s).a₁ * v - (3 * u^2 + (W n b s).a₄ * v ^ 2) := by
  let C := W n b s
  have h := hasDerivAt_id' u
  have h₁ := ((h.const_mul C.a₁).mul_const v).const_add v
  have h₂ := ((hasDerivAt_pow 3 u).add ((h.const_mul C.a₄).mul_const (v^2))).add_const
    (C.a₆*v^3)
  exact (h₁.sub h₂).deriv.trans (by dsimp [C]; ring)

theorem exceptional_base (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (eqn n b alongBase) 2 (s,u,v) = 2 * v + u := by
  have h := hasDerivAt_id' v
  have hd := (((((h.mul (h.add_const u)).sub_const 2).sub_const (s*u^3)).add_const
    (s*u)).add_const (6*s^4)).sub_const (s^10)
  exact hd.deriv.trans (by ring)

theorem exceptional_x (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (eqn n b alongX) 2 (s,u,v) = 2 * v + 1 := by
  have h := hasDerivAt_id' v
  have hd := (((((h.mul (h.add_const 1)).sub_const (2*s^2)).sub_const u).add_const
    (u*s^2)).add_const (6*u^4*s^6)).sub_const (u^10*s^12)
  exact hd.deriv.trans (by ring)

theorem ratio (he : sectionEq n b (s,u,v) = 0) (hv : v ≠ 0) (L : ℂ) :
    (v * (L * partialAt (sectionEq n b) 2 (s,u,v)) +
      u * (L * partialAt (sectionEq n b) 1 (s,u,v))) / v ^ 2 =
        den n b (xyz infinity (s,u,v)) * (-1 * L) := by
  rw [section_v,section_u]
  simp only [den,xyz]
  simp only [sectionEq] at he
  field_simp
  linear_combination 3 * L * he

theorem xyz_jac (hm : DifferentiableAt ℂ m z)
    (he : ∀ᶠ a in 𝓝 z, eqn n b k (m a) = 0) (hi : partialAt (eqn n b k) i (m z) ≠ 0)
    (hb : k = alongBase ∨ k = alongX → b = 0) (hv : k = infinity → (m z).2.2 ≠ 0) :
    jac ((drop 2 ∘ xyz k) ∘ m) z = den n b (xyz k (m z)) *
      (sign k * (jac (drop i ∘ m) z / partialAt (eqn n b k) i (m z))) := by
  have h := residue (analytic n b k (m z)).differentiableAt hm he hi
  cases k with
  | ordinary =>
    change jac (drop 2 ∘ m) z = _
    rw [h 2]
    have h' : partialAt (eqn n b ordinary) 2 (m z) = den n b (xyz ordinary (m z)) :=
      affine_v n b _ _ _
    rw [h']
    simp [sign,mul_comm]
  | infinity =>
    change jac (fun w => ((m w).1,(m w).2.1 / (m w).2.2)) z = _
    rw [jac_ratio hm (hv rfl),h 2,h 1]
    exact ratio (s := (m z).1) (u := (m z).2.1) (v := (m z).2.2) (n := n) (b := b)
      he.self_of_nhds (hv rfl) _
  | alongBase =>
    obtain rfl := hb (.inl rfl)
    change jac (fun w => ((m w).1,(m w).1 * (m w).2.1)) z = _
    rw [jac_left hm,h 2,show partialAt (eqn n 0 alongBase) 2 (m z) = _ from
      exceptional_base n 0 (m z).1 (m z).2.1 (m z).2.2]
    simp [sign,den,xyz,W_finite,model,ArchimedeanHeightPairing.Cubic.normal]
    ring
  | alongX =>
    obtain rfl := hb (.inr rfl)
    change jac (fun w => ((m w).1 * (m w).2.1,(m w).2.1)) z = _
    rw [jac_right hm,h 2,show partialAt (eqn n 0 alongX) 2 (m z) = _ from
      exceptional_x n 0 (m z).1 (m z).2.1 (m z).2.2]
    simp [sign,den,xyz,W_finite,model,ArchimedeanHeightPairing.Cubic.normal]
    ring

end Kind
end ArchimedeanHeightPairing.Weierstrass
