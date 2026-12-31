module

public import ArchimedeanHeightPairing.Horizontal.Integral
import Mathlib.Tactic

/-!
# Reassembling the two sectors in a chart
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}
variable {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc
variable [IsManifold 𝓘(ℂ, E) ω X]
namespace Model

variable (R : Model Q t Y) {α : Form E X} {r : ℝ} {V : Frame X}

variable (c : Cross E R.π) {j d : Bool} {i k : Bool × ℂ} {y z : ℂ}

variable [Nonempty Y] [T2Space X] [MeasurableSpace X] [BorelSpace X] {w : Y → ℝ}

@[expose] def window (r : ℝ) := {y | y ∈ c.e.source ∧ c.e y ∈ ball 0 r}

omit [Nonempty Y] [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem window_mem (hr : 0 < r) : R.window c r ∈ 𝓝 c.centre := by
  exact c.source.and ((c.chart c.mem).continuousAt.eventually
    (isOpen_ball.eventually_mem (by rw [c.at_centre]; exact mem_ball_self hr)))

@[expose] def LocalIntegral (α : Form E X) (w : Y → ℝ) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (R.part α w s) (Fibre.μ D (s+t))) ∧
    Holder.Expansion (fun s => ∫ x, R.part α w s x ∂Fibre.μ D (s+t)) 0

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem support {x : level D.π (s+t)} (hw : tsupport w ⊆ R.window c r)
    (h : R.part α w s x ≠ 0) :
    x.val ∈ Q.good t ∧ R.inv x.val ∈ c.e.source ∧ c.e (R.inv x.val) ∈ ball 0 r := by
  have hx : x.val ∈ Q.good t := by_contra fun hh => h (R.part_bad hh)
  rw [R.part_good hx] at h
  exact ⟨hx, hw (subset_tsupport w (left_ne_zero_of_mul (left_ne_zero_of_mul h)))⟩

variable {R c}

namespace Panel
variable (P : R.Panel c r α)
include P

theorem one (ht : ‖t‖ < 1) (hn : c.n = 0)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (hu : tsupport w ⊆ R.window c r) :
    R.LocalIntegral α w := by
  have h (s : ℂ) : Function.support (R.part α w s) ⊆ R.zone c r false s := by
    intro x hx
    have he := R.support c hu hx
    exact ⟨he.1, he.2.1, he.2.2, Or.inl hn⟩
  obtain ⟨hm, hi⟩ := P.holder ht hw false
  refine ⟨hm.mono fun s hs => (integrableOn_iff_integrable_of_support_subset
    (h s)).mp hs.2, hi.congr (Eventually.of_forall fun s => ?_)⟩
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => not_ne_iff.mp
    fun h' => hx (h s h')

theorem two (ht : ‖t‖ < 1) (hn : c.n ≠ 0) (P' : R.Panel (c.flip hn) r α)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (hu : tsupport w ⊆ R.window c r) :
    R.LocalIntegral α w := by
  let d := c.flip hn
  have h (s : ℂ) : Function.support (R.part α w s) ⊆
      R.zone c r false s ∪ R.zone d r true s := by
    intro x hx
    have he := R.support c hu hx
    rcases le_or_gt ‖(c.e (R.inv x.val)).1‖ ‖(c.e (R.inv x.val)).2‖ with h|h
    · exact Or.inl ⟨he.1, he.2.1, he.2.2, Or.inr h⟩
    · exact Or.inr ⟨he.1, he.2.1, plane_ball.mpr (plane_ball.mp he.2.2).symm, Or.inr h⟩
  have hd (s : ℂ) : Disjoint (R.zone c r false s) (R.zone d r true s) := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    exact not_lt_of_ge (show ‖(c.e (R.inv x.val)).1‖ ≤ ‖(c.e (R.inv x.val)).2‖ from
      h₁.2.2.2.resolve_left hn) (h₂.2.2.2.resolve_left c.pos.ne')
  obtain ⟨hm, hi⟩ := P.holder ht hw false
  obtain ⟨hm', hi'⟩ := P'.holder ht hw true
  refine ⟨?_, (hi.add hi').congr ?_ (add_zero _)⟩
  · filter_upwards [hm, hm'] with s hs hs'
    exact (integrableOn_iff_integrable_of_support_subset (h s)).mp (hs.2.union hs'.2)
  · filter_upwards [hm, hm'] with s hs hs'
    rw [← setIntegral_union (hd s) hs'.1 hs.2 hs'.2]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => not_ne_iff.mp
      fun h' => hx (h s h')

end Panel

variable (R)
theorem around (ht : ‖t‖ < 1) (α : Form E X) {y : Y} (hy : R.π y = 0) :
    ∃ U ∈ 𝓝 y, ∀ w : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w → tsupport w ⊆ U →
      R.LocalIntegral α w := by
  obtain ⟨c, a, b, hc, h⟩ := R.normal y (sub_eq_zero.mp hy)
  have h₁ := R.panel_near (c := c) α h
  by_cases hn : c.n = 0
  · obtain ⟨r, ⟨P⟩⟩ := h₁.exists
    exact ⟨_, hc ▸ R.window_mem c P.pos, fun _ => P.one ht hn⟩
  have h₂ := R.panel_near (c := c.flip hn) α h.swap
  obtain ⟨r, ⟨P⟩, ⟨P'⟩⟩ := (h₁.and h₂).exists
  exact ⟨_, hc ▸ R.window_mem c P.pos, fun _ => P.two ht hn P'⟩

end Model
end ArchimedeanHeightPairing.Horizontal
