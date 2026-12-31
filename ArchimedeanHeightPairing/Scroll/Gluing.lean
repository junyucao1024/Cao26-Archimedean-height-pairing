module

public import ArchimedeanHeightPairing.Scroll.Transition
import Mathlib.Tactic

/-!
# Gluing analytic loci in the two scroll charts
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}

open Embedded

variable {x y : Raw} {z : Space}


structure Data (n : ℕ) where
  patch : Fin 2 → Set Raw
  overlap : ∀ {b d}, b ≠ d → ∀ {x : Raw}, x.1 ≠ 0 → x ∈ patch d → change n x ∈ patch b

namespace Data

variable (D : Data n)

@[expose] def points : Set Space := {z | ∃ b, ∃ x ∈ D.patch b, chart n b x = z}

theorem mem (h : x ∈ D.patch b) : chart n b x ∈ D.points := ⟨b,x,h,rfl⟩

theorem mem_iff : chart n b x ∈ D.points ↔ x ∈ D.patch b := by
  refine ⟨?_,D.mem⟩
  rintro ⟨d,y,hy,he⟩
  by_cases h : b = d
  · subst d
    exact injective n b he ▸ hy
  obtain ⟨hn,rfl⟩ := (same h).mp he.symm
  exact D.overlap h hn hy

theorem in_patch (hz : z ∈ D.points) (hi : z.rep (index (b,0,i,j)) ≠ 0) :
    extract b i j z ∈ D.patch b ∧ chart n b (extract b i j z) = z := by
  obtain ⟨d,y,hy,rfl⟩ := hz
  have e : ∃ u ∈ D.patch b, chart n b u = chart n d y := by
    by_cases h : b = d
    · exact ⟨y,h.symm ▸ hy,by rw [h]⟩
    have hn : y.1 ≠ 0 := by
      intro he
      rw [chart,he] at hi
      exact hi (embed_zero h)
    exact ⟨_,D.overlap h hn hy,chart_overlap n h hn⟩
  obtain ⟨u,hu,he⟩ := e
  rw [←he] at hi ⊢
  rw [left hi]
  exact ⟨hu,rfl⟩

theorem germ (hx : x ∈ D.patch b) (hi : x.2.1.rep i ≠ 0) (hj : x.2.2.rep j ≠ 0) :
    Germ R J (D.patch b) D.points x (chart n b) (extract b i j) := by
  have h : (chart n b x).rep (index (b,0,i,j)) ≠ 0 := embed_coord.mpr ⟨hi,hj⟩
  refine ⟨hx,chart_hol n b x,extract_hol h,?_,?_⟩
  · filter_upwards [((chart_hol n b x).continuousAt.eventually (coord_open h))] with y hy hy'
    exact ⟨D.mem hy',left hy⟩
  filter_upwards [coord_open h] with u hu hu'
  exact D.in_patch hu' hu

theorem regular {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (h : ∀ b, ∀ x ∈ D.patch b, Regular R B (D.patch b) x) :
    ∀ z ∈ D.points, Regular J B D.points z := by
  rintro _ ⟨b,x,hx,rfl⟩
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have hg := D.germ hx hi hj
  exact hg.symm.regular (by rw [hg.at_center]; exact h b x hx)

theorem compact (h : ∀ b, IsClosed (D.patch b)) : IsCompact D.points := by
  let K : Set Raw := closedBall (0:ℂ) 1 ×ˢ univ
  have hc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have he : D.points = ⋃ b, chart n b '' (K ∩ D.patch b) := by
    ext z
    simp only [mem_iUnion,mem_image]
    constructor
    · rintro ⟨b,x,hx,rfl⟩
      by_cases h₁ : ‖x.1‖ ≤ 1
      · exact ⟨b,x,⟨⟨mem_closedBall_zero_iff.mpr h₁,trivial⟩,hx⟩,rfl⟩
      have hn : x.1 ≠ 0 := fun e => h₁ (by simp [e])
      obtain ⟨d,hd⟩ := exists_ne b
      refine ⟨d,change n x,⟨⟨mem_closedBall_zero_iff.mpr ?_,trivial⟩,
        D.overlap hd hn hx⟩,chart_overlap n hd hn⟩
      change ‖x.1⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h₁)
    rintro ⟨b,x,hx,rfl⟩
    exact D.mem hx.2
  rw [he]
  exact isCompact_iUnion fun b => (hc.inter_right (h b)).image (chart_hol n b).continuous

end Data

end ArchimedeanHeightPairing.Scroll
