module

public import ArchimedeanHeightPairing.Residue.Extend
import Mathlib.Tactic

/-!
# A nowhere vanishing holomorphic two-form on each resolved Weierstrass surface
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


open Kind
variable {hn : n = 1 ∨ n = 2}

theorem dense_off_finite {X : Type*} [TopologicalSpace X] [T1Space X] {S T : Set X}
    (hc : IsPreconnected S) (hn : S.Nontrivial) (hf : (S \ T).Finite) : S ⊆ closure T := by
  intro x hx
  by_contra he
  obtain ⟨y,hy,hne⟩ := hn.exists_ne x
  let V := (closure T)ᶜ ∩ ((S \ T) \ {x})ᶜ
  have ho : IsOpen V :=
    isClosed_closure.isOpen_compl.inter hf.sdiff.isClosed.isOpen_compl
  have hv : x ∈ V := ⟨he,fun h => h.2 rfl⟩
  have ha : S ⊆ V ∪ {x}ᶜ := by
    intro z _
    by_cases h : z = x
    · exact .inl (h.symm ▸ hv)
    exact .inr h
  obtain ⟨z,hz,⟨ht,ha'⟩,hz'⟩ :=
    hc _ _ ho isClosed_singleton.isOpen_compl ha ⟨x,hx,hv⟩ ⟨y,hy,hne⟩
  exact ha' ⟨⟨hz,fun h => ht (subset_closure h)⟩,hz'⟩

theorem nontrivial_fibre (hn : n = 1 ∨ n = 2) (s : ℂ) :
    ((data hn).π ⁻¹' {(s : Elliptic.Base)}).Nontrivial := by
  have ha := smooth_origin (W n 0 s)
  have hb : Smooth (W n 0 s) (pair 2 (Shift.Sign.forward.second 0 s)) :=
    smooth_pair.mpr (Shift.Sign.forward.smooth hn s)
  exact ⟨_,base_up hn hb,_,base_up hn ha,
    fun he => pair_ne_origin _ _ (up_inj hn 0 s hb ha he)⟩

open Polynomial in
theorem finite_branch (b c : ℂ) : {u : ℂ | u^3 + b*u+c + (u/2)^2 = 0}.Finite := by
  let P : Polynomial ℂ := Polynomial.X^3 + C b * Polynomial.X + C c +
    (Polynomial.X * C ((2:ℂ)⁻¹)) ^ 2
  have hp : P.natDegree = 3 := by unfold P; compute_degree!
  have hn : P ≠ 0 := fun h => by simp [h] at hp
  simpa [Polynomial.IsRoot.def,P,div_eq_mul_inv,mul_comm (2:ℂ)⁻¹] using Polynomial.finite_setOfPred_isRoot hn

theorem finite_exception (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) (h : (model n s).IsElliptic) :
    ((data hn).π ⁻¹' {(s : Elliptic.Base)} \ locus hn).Finite := by
  let : (W n 0 s).IsElliptic := h
  let B := model n s
  have hf := (finite_branch B.a₄ B.a₆).image (fun u => up hn 0 s (pair u (-(u/2))))
  refine (hf.insert (up hn 0 s origin)).subset ?_
  rintro a ⟨ha,ha'⟩
  obtain ⟨p,hp,rfl⟩ := up_onto hn (s := s) h a ha
  rcases options hp with rfl | ⟨u,v,rfl⟩
  · exact mem_insert _ _
  have h₀ : 2*v + u = 0 := by
    by_contra hne
    apply ha'
    have hh : Smooth (W n 0 s) (pair u v) := hp.smooth
    rw [up_eq hn hh]
    refine ⟨(s,pair u v,direction n 0 s (pair u v)),rfl,hs,pair_last _ _,?_⟩
    change den n 0 (readFinite n (Scroll.chart n 0 (s,pair u v,_))) ≠ 0
    rw [read_point]
    simpa [den,W_finite,model,ArchimedeanHeightPairing.Cubic.normal] using hne
  have hv : v = -(u/2) := by linear_combination h₀ / 2
  subst v
  refine .inr ⟨u,?_,rfl⟩
  have he := on_affine.mp hp
  change (-(u/2))^2 + 1 * u * (-(u/2)) - (u^3 + B.a₄ * u + B.a₆) = 0 at he
  change u^3 + B.a₄ * u + B.a₆ + (u/2)^2 = 0
  linear_combination -he

variable [ChartedSpace Plane (Surface hn)] [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))

include H

theorem dense_locus : Dense (locus hn) := by
  have hd := Shift.Sign.avoid H _ ((bad_finite hn).insert OnePoint.infty)
  apply dense_iff_closure_eq.mpr
  refine eq_univ_of_univ_subset ?_
  rw [← hd.closure_eq]
  apply closure_minimal _ isClosed_closure
  intro a ha
  have hm : (data hn).π a ≠ OnePoint.infty ∧ (data hn).π a ∉ bad n :=
    not_or.mp ha
  obtain ⟨s,hs⟩ := OnePoint.ne_infty_iff_exists.mp hm.1
  have h : (model n s).IsElliptic := by
    by_contra hh
    exact hm.2 (hs ▸ mem_bad.mpr hh)
  have hs' : s ≠ 0 := by rintro rfl; exact center_singular hn h
  exact dense_off_finite (connected hn _).2 (nontrivial_fibre hn s)
    (finite_exception hn hs' h) (show (data hn).π a = ↑s from hs.symm)

theorem volume : Nonempty (Elliptic.Symplectic Plane (Surface hn)) :=
  Residue.symplectic (dense_locus H) den_ne (everywhere H)

end ArchimedeanHeightPairing.Weierstrass
