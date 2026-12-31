module

public import ArchimedeanHeightPairing.Horizontal.Normalize
public import ArchimedeanHeightPairing.Holder.Vertical
import ArchimedeanHeightPairing.FibreAnalysis.Central.Dense
import Mathlib.Tactic

/-!
# Local equations of a horizontal section

The hypotheses on the equation are geometric. Its holomorphic
local defining function is a nonzero germ, its zero set is finite
on each fibre, and its log norm differs from log |g|² by a smooth
weight wherever the section is nonzero. Values at the zero set are
irrelevant to the integral.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}

structure Equation (D : Degeneration E X 1) (H : X → ℝ) where
  U : Opens X
  g : X → ℂ
  hol : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g x
  germ : ∀ x ∈ U, ¬∀ᶠ y in 𝓝 x, g y = 0
  finite : ∀ t, {x | x ∈ U ∧ D.π x = t ∧ g x = 0}.Finite
  w : X → ℝ
  smooth : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ w x
  eq : ∀ x ∈ U, g x ≠ 0 → H x = ell (g x) + w x

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem nonconstant (D : Degeneration E X 1) (x : X) (t : ℂ) :
    ¬∀ᶠ y in 𝓝 x, D.π y = t := by
  intro he
  have hx := he.self_of_nhds
  have hd : ‖t‖ < 1 := hx ▸ D.disc x
  have ho : IsClopen (interior (level D.π t)) := by
    have hh := Central.isClopen_vanishing (D.holomorphic.sub (contMDiff_const (c := t)))
    have h : (fun x => D.π x - t) ⁻¹' {0} = level D.π t :=
      Set.ext fun _ => sub_eq_zero
    rwa [h] at hh
  have hc : level D.π t ⊆ interior (level D.π t) :=
    (D.connected t hd).2.subset_isClopen ho ⟨x, hx, mem_interior_iff_mem_nhds.mpr he⟩
  have h := D.eventually_in hd isOpen_interior hc
  obtain ⟨s, hs, hs', hh⟩ := (eventually_mem_nhdsWithin.and
    (((isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hd)).and h).filter_mono
      (nhdsWithin_le_nhds (s := {t}ᶜ)))).exists
  obtain ⟨y, hy⟩ := (D.connected s (mem_ball_zero_iff.mp hs')).1
  exact hs ((show D.π y = s from hy).symm.trans (show D.π y = t from interior_subset (hh hy)))

theorem Equation.dense (Q : Equation D H) (t : ℂ) :
    Dense {x : Q.U | (D.π x.val - t) * Q.g x.val ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hx⟩
  have ho := Q.U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hm := ho.eventually_mem (mem_image_of_mem Subtype.val hx)
  have hn : ∃ y ∈ Subtype.val '' V, Q.g y ≠ 0 := by
    by_contra! h
    exact Q.germ x x.property (hm.mono h)
  obtain ⟨y, hy, hgy⟩ := hn
  have ha := (Q.hol y (Subtype.coe_image_subset _ _ hy)).continuousAt.eventually_ne hgy
  by_contra h
  apply nonconstant D y t
  filter_upwards [ho.eventually_mem hy, ha] with z hz hg
  obtain ⟨u, hu, rfl⟩ := hz
  exact by_contra fun h' => h ⟨u, hu, mul_ne_zero (sub_ne_zero.mpr h') hg⟩

end ArchimedeanHeightPairing.Horizontal
