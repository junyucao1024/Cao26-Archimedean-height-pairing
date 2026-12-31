module

public import ArchimedeanHeightPairing.Residue.Equations
import Mathlib.Tactic

/-!
# The rational Weierstrass coordinates on a common dense set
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


@[expose] def readFinite (n : ℕ) (a : Space) : Three :=
  let y := Function.invFun (chart n 0) a
  (y.1,vec y.2.1 2 0,vec y.2.1 2 1)

@[expose] def down (b : Fin 2) (q : Three) : Three :=
  if b = 0 then q else (q.1⁻¹,q.1⁻¹^4*q.2.1,q.1⁻¹^6*q.2.2)

@[expose] def orientation (b : Fin 2) : ℂ := if b = 0 then 1 else -1

@[expose] def good (n : ℕ) (a : Space) : Prop :=
  ∃ x : Raw, chart n 0 x = a ∧ x.1 ≠ 0 ∧ x.2.1.rep 2 ≠ 0 ∧ den n 0 (readFinite n a) ≠ 0

theorem read_point (s u v : ℂ) (e : P2) :
    readFinite n (chart n 0 (s,pair u v,e)) = (s,u,v) := by
  simp [readFinite,Function.leftInverse_invFun (injective n 0) (s,pair u v,e),pair_vec]

theorem read_chart (b : Fin 2) (s u v : ℂ) (e : P2) (hs : s ≠ 0) :
    readFinite n (chart n b (s,pair u v,e)) = down b (s,u,v) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact read_point _ _ _ _
  rw [← chart_overlap n (show (0 : Fin 2) ≠ 1 from zero_ne_one)
    (x := (s,pair u v,e)) hs]
  simp only [Scroll.change,Shift.act_pair,read_point]
  rfl

theorem avail (h : good n (chart n b x)) : x.1 ≠ 0 ∧ x.2.1.rep 2 ≠ 0 := by
  obtain ⟨y,he,hs,hp,_⟩ := h
  by_cases hb : b = 0
  · subst b
    obtain rfl := injective n 0 he
    exact ⟨hs,hp⟩
  obtain ⟨_,rfl⟩ := (same hb).mp he.symm
  have ha : act Scroll.weight y.1⁻¹ y.2.1 = pair (y.1⁻¹^4 * vec y.2.1 2 0)
      (y.1⁻¹^6 * vec y.2.1 2 1) := by rw [← Shift.act_pair,pair_of_last hp]
  exact ⟨inv_ne_zero hs,by simp only [Scroll.change,ha]; exact pair_last _ _⟩

theorem avail_lift (h : good n (chart n b (lift n b k q))) :
    (xyz k q).1 ≠ 0 ∧ (k = infinity → q.2.2 ≠ 0) := by
  obtain ⟨hs,hp⟩ := avail h
  refine ⟨by cases k <;> exact hs,?_⟩
  rintro rfl
  exact (line_coord (pole_ne q.2.1 q.2.2) 2).mp hp

theorem read_lift (hs : (xyz k q).1 ≠ 0) (hv : k = infinity → q.2.2 ≠ 0) :
    readFinite n (chart n b (lift n b k q)) = down b (xyz k q) := by
  have he : (lift n b k q).2.1 = pair (xyz k q).2.1 (xyz k q).2.2 := by
    cases k <;> try rfl
    have h : (pole q.2.1 q.2.2).rep 2 ≠ 0 := (line_coord (pole_ne _ _) 2).mpr (hv rfl)
    change pole q.2.1 q.2.2 = pair (q.2.1 / q.2.2) (q.2.2⁻¹)
    simpa [pole,vec_triple (pole_ne _ _),div_eq_mul_inv,mul_comm] using
      (pair_of_last h).symm
  have h₁ : (lift n b k q).1 = (xyz k q).1 := by cases k <;> rfl
  have h' : lift n b k q =
      ((xyz k q).1,pair (xyz k q).2.1 (xyz k q).2.2,(lift n b k q).2.2) :=
    Prod.ext h₁ (Prod.ext he rfl)
  rw [h']
  exact read_chart _ _ _ _ _ hs

theorem xyz_hol (hv : k = infinity → q.2.2 ≠ 0) : ContDiffAt ℂ ω (xyz k) q := by
  cases k <;> simp at hv <;> unfold xyz <;> fun_prop

theorem finite_jac (hm : DifferentiableAt ℂ m z)
    (he : ∀ᶠ a in 𝓝 z, eqn n b k (m a) = 0) (hi : partialAt (eqn n b k) i (m z) ≠ 0)
    (hb : k = alongBase ∨ k = alongX → b = 0) (hv : k = infinity → (m z).2.2 ≠ 0)
    (hs : (xyz k (m z)).1 ≠ 0) :
    jac ((drop 2 ∘ down b ∘ xyz k) ∘ m) z =
      den n 0 (down b (xyz k (m z))) * (orientation b * sign k /
        partialAt (eqn n b k) i (m z) * jac (drop i ∘ m) z) := by
  have h := xyz_jac hm he hi hb hv
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · change jac ((drop 2 ∘ xyz k) ∘ m) z = _
    rw [h]
    simp only [down,orientation,ite_true,one_mul]
    ring
  have hd := ((drop_hol (p := xyz k (m z)) 2).differentiableAt.comp _ <|
    (xyz_hol hv).differentiableAt (by simp)).comp z hm
  change jac (Residue.swap ∘ ((drop 2 ∘ xyz k) ∘ m)) z = _
  rw [inv_jac hd hs,h]
  simp [drop,down,orientation,den,W_finite,W_infty,model,opposite,ArchimedeanHeightPairing.Cubic.normal]
  field_simp

end Kind
end ArchimedeanHeightPairing.Weierstrass
