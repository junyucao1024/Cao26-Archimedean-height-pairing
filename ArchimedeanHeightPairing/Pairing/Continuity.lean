module

public import ArchimedeanHeightPairing.Regular.Continuity
import Mathlib.Tactic

/-!
# Continuous extension of the renormalized height

Continuity is on the entire open unit disc. Boundedness in the
removability criterion is local at zero, or equivalently on any smaller
closed disc, since there are no conditions at the outer boundary.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

open ArchimedeanHeightPairing.Regular

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {h : ℂ → ℝ}

/-- The actual continuous extension, with the manuscript's logarithm. -/
@[expose] def Extends (h : ℂ → ℝ) (c : ℝ) : Prop :=
  ∃ f : ℂ → ℝ, ContinuousOn f (ball 0 1) ∧
    ∀ s, s ≠ 0 → ‖s‖ < 1 → h s = c * ell s + f s

variable {c : ℝ}

theorem Extends.finite (he : Extends h c) : FinitePart h c := by
  obtain ⟨f, hf, h⟩ := he
  refine ⟨f 0, ((hf.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) one_pos)] with z hz hz'
  rw [h z hz (mem_ball_zero_iff.mp hz'), add_sub_cancel_left]

theorem Extends.unique {d : ℝ} (he : Extends h c) (hd : Extends h d) : c = d :=
  he.finite.unique hd.finite

theorem Extends.bounded (he : Extends h 0) {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, ∀ s, s ≠ 0 → ‖s‖ ≤ r → |h s| ≤ C := by
  obtain ⟨f, hf, h⟩ := he
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.mono (closedBall_subset_ball hr))
  refine ⟨C, fun s hs ht => ?_⟩
  rw [h s hs (ht.trans_lt hr), zero_mul, zero_add]
  exact hC _ (mem_closedBall_zero_iff.mpr ht)

theorem Extends.plain (he : Extends h 0) :
    ∃ f : ℂ → ℝ, ContinuousOn f (ball 0 1) ∧ ∀ s, s ≠ 0 → ‖s‖ < 1 → h s = f s := by
  simpa only [Extends, zero_mul, zero_add] using he

namespace Height

variable (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
include hh hα hβ

theorem extends_of_finite (hc : FinitePart h c) : Extends h c := by
  obtain ⟨b, hb⟩ := hc
  let f : ℂ → ℝ := fun s => if s = 0 then b else h s - c * ell s
  have he (s : ℂ) (hs : s ≠ 0) : f s = h s - c * ell s := ite_eq_right hs
  refine ⟨f, fun s hs => ContinuousAt.continuousWithinAt ?_, fun s hs _ => by rw [he _ hs]; ring⟩
  by_cases hn : s = 0
  · subst s
    rw [continuousAt_iff_punctured_nhds, show f 0 = b from ite_eq_left rfl]
    exact hb.congr' ((eventually_mem_nhdsWithin).mono fun z hz => (he z hz).symm)
  exact ((hh.regular hα hβ hn (mem_ball_zero_iff.mp hs)).sub
    (continuousAt_const.mul (ell_smooth hn).continuousAt)).congr
    ((isOpen_ne.eventually_mem hn).mono fun z hz => (he z hz).symm)

/-- General central fibre, without a reducedness condition. -/
theorem extension : ∃! c : ℝ, Extends h c := by
  obtain ⟨c, hc, _⟩ := hh.singular hα hβ
  have he := hh.extends_of_finite hα hβ hc
  exact ⟨c, he, fun _ hd => hd.unique he⟩

theorem removable_iff :
    Extends h 0 ↔ ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |h s| ≤ C := by
  constructor
  · intro he
    obtain ⟨C, hC⟩ := he.bounded (by norm_num : (1 : ℝ) / 2 < 1)
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with s hs ht
    exact hC s hs (mem_closedBall_zero_iff.mp ht)
  · rintro ⟨C, hC⟩
    obtain ⟨c, hc, _⟩ := hh.extension hα hβ
    rwa [← hc.finite.zero_of_bounded hC]

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y] [T2Space Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    {R : Resolution B Y D 0} (A : Branches B R.π)

theorem formula : Extends h (A.coefficient (R.ambient α) (R.ambient β)) :=
  hh.extends_of_finite hα hβ (hh.asymptotic hα hβ A)

theorem neutral (hz : A.deg (R.ambient α) = 0 ∨ A.deg (R.ambient β) = 0) : Extends h 0 := by
  have he := hh.formula hα hβ A
  rwa [A.coefficient_zero hz] at he

end Height
end ArchimedeanHeightPairing
