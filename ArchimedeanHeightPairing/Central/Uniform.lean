module

public import ArchimedeanHeightPairing.Central.Truncate
import Mathlib.Tactic

/-!
# Convergence from a uniform bound on the tails

For any positive tolerance one truncation works for all sufficiently
large indices. The functions are allowed to have either sign.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X} {L M ε q : ℝ}


theorem dist_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm,← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x) (μ := μ)

@[expose] def Tails (D : Degeneration E X 1) (b : ℕ → ℂ) (U : X → ℝ) :=
  ∀ ε > (0 : ℝ), ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in atTop, mean D (fun x => |U x - truncate M (U x)|) (b n) ≤ ε

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
include H hb hu hc

theorem of_tails (ht : Tails D b U) :
    Integrable u ν ∧ Tendsto (mean D U ∘ b) atTop (𝓝 (∫ x, u x ∂ν)) := by
  have hi : Integrable u ν := by
    obtain ⟨M,hm,he⟩ := ht 1 one_pos
    have hj := (H.truncate_limit hb hu hc hm).1
    have hk : Integrable (u - truncate M ∘ u) ν :=
      (H.tail hb hu hc he).1.mono' ((H.measurable hb hu).sub hj.1)
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).le)
    simpa only [sub_add_cancel] using hk.add hj
  refine ⟨hi,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hd
  obtain ⟨M,hm,he⟩ := ht (δ/3) (by positivity)
  obtain ⟨hj,hl⟩ := H.truncate_limit hb hu hc hm
  have hk := (dist_integral hi hj).trans (H.tail hb hu hc he).2
  filter_upwards [eventually_regular hb,hc,he,Metric.tendsto_nhds.mp hl (δ/3) (by positivity)]
    with n hs hh hu' hl'
  have hm' := (dist_integral (moving_integrable hs.1 hs.2 hh)
    (moving_integrable (D := D) (U := truncate M ∘ U) hs.1 hs.2
      ((truncate_continuous M).comp hh))).trans hu'
  apply lt_of_le_of_lt (dist_triangle4 _ (mean D (truncate M ∘ U) (b n))
    (∫ x, truncate M (u x) ∂ν) _)
  rw [dist_comm] at hk
  exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hm' hl') hk)
    (by ring)

end Volume

end ArchimedeanHeightPairing.Central
