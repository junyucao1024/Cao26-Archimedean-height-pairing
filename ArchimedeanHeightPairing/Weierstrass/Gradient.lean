module

public import ArchimedeanHeightPairing.Weierstrass.Centre
import Mathlib.Tactic

/-!
# The gradient criterion on the plane cubic charts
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


open ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2

theorem affine_u (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (affine n b) 1 (s,u,v) =
      (W n b s).a₁ * v - (3 * u^2 + (W n b s).a₄) := by
  let C := W n b s
  have h := hasDerivAt_id' u
  have h₁ := ((h.const_mul C.a₁).mul_const v).const_add (v ^ 2)
  have h₂ := ((hasDerivAt_pow 3 u).add (h.const_mul C.a₄)).add_const C.a₆
  exact (h₁.sub h₂).deriv.trans (by dsimp [C]; ring)

theorem affine_v (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (affine n b) 2 (s,u,v) = 2 * v + (W n b s).a₁ * u := by
  let C := W n b s
  have h := (hasDerivAt_pow 2 v).add ((hasDerivAt_id' v).const_mul (C.a₁*u))
  exact (h.sub_const (u^3 + C.a₄*u + C.a₆)).deriv.trans (by dsimp [C]; ring)

theorem section_v (n : ℕ) (b : Fin 2) (s u v : ℂ) :
    partialAt (sectionEq n b) 2 (s,u,v) =
      1 + (W n b s).a₁ * u - (2 * (W n b s).a₄ * u * v + 3 * (W n b s).a₆ * v ^ 2) := by
  let C := W n b s
  have h := hasDerivAt_id' v
  have h₁ := h.add (h.const_mul (C.a₁*u))
  have h₂ := (((hasDerivAt_pow 2 v).const_mul (C.a₄*u)).const_add (u^3)).add
    ((hasDerivAt_pow 3 v).const_mul C.a₆)
  exact (h₁.sub h₂).deriv.trans (by dsimp [C]; ring)

theorem vertical (h : Smooth (W n b s) (pair u v)) :
    partialAt (affine n b) 1 (s,u,v) ≠ 0 ∨ partialAt (affine n b) 2 (s,u,v) ≠ 0 := by
  have h₂ : (W n b s).a₂ = 0 := by unfold W; split <;> rfl
  have h₃ : (W n b s).a₃ = 0 := by unfold W; split <;> rfl
  rw [smooth_pair,Affine.nonsingular_iff'] at h
  simpa [affine_u,affine_v,h₂,h₃] using h.2

theorem affine_one : affine 1 0 = fun q => remarkC2AffineEquation q.1 q.2.1 q.2.2 := by
  ext q
  simp [affine,W,model,ArchimedeanHeightPairing.Cubic.normal,remarkC2AffineEquation]
  ring

theorem affine_two : affine 2 0 = fun q => appCAffineEquation q.1 q.2.1 q.2.2 := by
  ext q
  simp [affine,W,model,ArchimedeanHeightPairing.Cubic.normal,appCAffineEquation]
  ring

theorem affine_smooth (hn : n = 1 ∨ n = 2)
    (h : affine n 0 (s,u,v) = 0) (ha : arrow n 0 s (pair u v).rep ≠ 0) :
    ∃ i, partialAt (affine n 0) i (s,u,v) ≠ 0 := by
  by_contra! he
  rcases hn with rfl | rfl
  · rw [affine_one] at h he
    exact remarkC2_smooth_everywhere s u v ⟨h,he 0,he 1,he 2⟩
  rw [affine_two] at h he
  obtain ⟨rfl,rfl,rfl⟩ := (appC_singular_locus s u v).mp ⟨h,he 0,he 1,he 2⟩
  exact ha (arrow_zero.mpr ⟨⟨rfl,rfl⟩,rfl,rfl⟩)

theorem infinity_elliptic (hn : n = 1 ∨ n = 2) : (W n 1 0).IsElliptic := by
  rw [W_infty,opposite_zero hn]
  exact ⟨isUnit_iff_ne_zero.mpr infinityFiber_Delta_ne_zero⟩

theorem affine_regular (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ s = 0)
    (h : affine n b (s,u,v) = 0) (ha : arrow n b s (pair u v).rep ≠ 0) :
    ∃ i, partialAt (affine n b) i (s,u,v) ≠ 0 := by
  by_cases ht : b = 0
  · subst b
    exact affine_smooth hn h ha
  have h₁ : b = 1 := by omega
  have h₀ := hb.resolve_left ht
  subst b s
  let := infinity_elliptic hn
  rcases vertical (on_affine.mpr h).smooth with hi|hi
  · exact ⟨1,hi⟩
  · exact ⟨2,hi⟩

end ArchimedeanHeightPairing.Weierstrass
