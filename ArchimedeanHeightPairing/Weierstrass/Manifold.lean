module

public import ArchimedeanHeightPairing.Weierstrass.Gradient
import Mathlib.Tactic

/-!
# Smoothness and projectivity of both resolved elliptic surfaces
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


namespace Kind

theorem cover (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ x.1 = 0) (hx : x ∈ resolved n b) :
    ∃ k, valid n b k x ∧ ∃ i, partialAt (eqn n b k) i (project k x) ≠ 0 := by
  obtain ⟨s,p,e⟩ := x
  change b = 0 ∨ s = 0 at hb
  have ho := on hx
  by_cases h : arrow n b s p.rep = 0
  · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := arrow_zero.mp h
    rcases conic_cover (exceptional_iff.mp hx) with he|he
    · have hv : valid 2 0 alongBase (0,pair 0 0,e) := ⟨⟨rfl,rfl⟩,pair_last _ _,he⟩
      refine ⟨_,hv,?_⟩
      rcases smooth_sChart_exceptional (vec e 2 0) (vec e 2 1) (eqn_zero hx hv) with hd|hd
      · exact ⟨1,hd⟩
      · exact ⟨2,hd⟩
    have hv : valid 2 0 alongX (0,pair 0 0,e) := ⟨⟨rfl,rfl⟩,pair_last _ _,he⟩
    refine ⟨_,hv,?_⟩
    have he' := eqn_zero hx hv
    simp only [project,pair_vec] at he' ⊢
    rcases smooth_uChart_centralFiber (vec e 0 2) 0 (vec e 0 1) (Or.inl rfl) he' with h₀|h₁|h₂
    · exact ⟨0,h₀⟩
    · exact ⟨1,h₁⟩
    · exact ⟨2,h₂⟩
  rcases options ho with rfl|⟨u,v,rfl⟩
  · refine ⟨infinity,⟨origin_middle,h⟩,2,?_⟩
    simp [eqn,project,origin_vec,section_v]
  refine ⟨ordinary,⟨pair_last _ _,h⟩,?_⟩
  simpa [eqn,project,pair_vec] using affine_regular hn hb (on_affine.mp ho) h

theorem regular (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ x.1 = 0) (hx : x ∈ resolved n b) :
    Regular R Plane (resolved n b) x := by
  obtain ⟨k,hk,i,hi⟩ := cover hn hb hx
  exact (germ hx hk).regular
    (Hypersurface.regular (analytic n b k _) (eqn_zero hx hk) ⟨i,hi⟩)

end Kind

theorem change_germ (hn : n = 1 ∨ n = 2) (h : b ≠ d) (hx : x ∈ resolved n b) (h₀ : x.1 ≠ 0) :
    Germ R R (resolved n b) (resolved n d) x (Scroll.change n) (Scroll.change n) := by
  have h₁ : (Scroll.change n x).1 ≠ 0 := inv_ne_zero h₀
  refine ⟨hx,change_hol n h₀,change_hol n h₁,?_,?_⟩
  · filter_upwards [(continuous_fst.continuousAt (x := x)).eventually_ne h₀] with y hy hy'
    exact ⟨(data hn).overlap h.symm hy hy',involution n hy⟩
  filter_upwards [(continuous_fst.continuousAt (x := Scroll.change n x)).eventually_ne h₁]
    with y hy hy'
  exact ⟨(data hn).overlap h hy hy',involution n hy⟩

theorem regular (hn : n = 1 ∨ n = 2) (b : Fin 2) (x : Raw) (hx : x ∈ resolved n b) :
    Regular R Plane (resolved n b) x := by
  by_cases h : b = 0 ∨ x.1 = 0
  · exact Kind.regular hn h hx
  have he := change_germ hn (not_or.mp h).1 hx (not_or.mp h).2
  exact he.regular (Kind.regular hn (Or.inl rfl) he.image)

/-- These are the actual closed submanifolds of projective space given by the equations. -/
theorem atlas (hn : n = 1 ∨ n = 2) :
    ∃ _c : ChartedSpace Plane (Surface hn), IsManifold 𝓘(ℂ,Plane) ω (Surface hn) ∧
      Induced (Fin 35 → ℂ) Plane (Surface hn) :=
  Embedded.atlas ((data hn).regular (regular hn))

theorem kahler (hn : n = 1 ∨ n = 2) [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] (H : Induced (Fin 35 → ℂ) Plane (Surface hn)) :
    Background Plane (Polarization.frames Plane (Subtype.val : Surface hn → Scroll.Space)) :=
  Embedded.projective H

end ArchimedeanHeightPairing.Weierstrass
