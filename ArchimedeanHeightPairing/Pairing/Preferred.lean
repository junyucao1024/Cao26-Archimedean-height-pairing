module

public import ArchimedeanHeightPairing.Vertical.Inverse
public import ArchimedeanHeightPairing.Spectrum.Pairing
import Mathlib.Tactic

/-!
# The preferred solution as a family

We keep the smooth metric on the original fibres. Its spectral
estimates bound the potential paired against densities measured
upstairs, with no lower bound required for the pulled-back metric.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc

namespace Resolution

variable {R : Resolution B Y D t} {F J : DiscForm Y}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α β : Form E X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem ambient_density (R : Resolution B Y D t) (hs : Admissible t s) (α : Form E X) :
    IsDensity α D (s+t) (R.den s (R.ambient α)) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  obtain ⟨a, ha⟩ := density_exists G α
  rw [(R.from_density hs.1 ha).den_eq G]
  exact ha

structure Family (R : Resolution B Y D t) (α : Form E X) where
  u : ∀ s : ℂ, level D.π (s+t) → ℝ
  preferred : ∀ s, Admissible t s → ∀ G : MetricFibre D (s + t),
    let := G.atlas
    let := G.manifold
    let := G.compact
    Preferred G.g (R.den s (R.ambient α)) (u s)

theorem family (R : Resolution B Y D t) (hα : FibreTrivial D α) : Nonempty (R.Family α) := by
  classical
  have h (s : ℂ) : ∃ u : level D.π (s+t) → ℝ, Admissible t s → ∀ G : MetricFibre D (s + t),
      let := G.atlas
      let := G.manifold
      let := G.compact
      Preferred G.g (R.den s (R.ambient α)) u := by
    by_cases hs : Admissible t s
    · obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
      obtain ⟨u, hu, _⟩ := hα.preferred hs.2.1 hs.2.2 G (R.ambient_density hs α)
      refine ⟨u, fun _ W => ?_⟩
      have he := G.topPower_unique hs.2.1 (volume_top G) (volume_top W)
      have hd := G.trace_iff.mpr hu.1
      refine ⟨W.trace_iff.mp hd, ?_⟩
      change (∫ x, u x ∂W.volume) = 0
      rw [← he]
      exact hu.2
    exact ⟨0, fun h => (hs h).elim⟩
  choose u hu using h
  exact ⟨u, hu⟩

namespace Family

variable (U : R.Family α)

@[expose] def test (F : DiscForm Y) (s : ℂ) :=
  ∫ x, U.u s x * R.den s F x ∂vol (D := D) (t := t) s

theorem pair_eq (hs : Admissible t s) (G : MetricFibre D (s+t)) (F : DiscForm Y) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    U.test F s = pair G.g (U.u s) (R.den s F) := by
  rw [test, vol_eq hs G]
  rfl

theorem height {h : ℂ → ℝ} (hh : Height D α β h) (hs : Admissible t s) :
    U.test (R.ambient β) s = h (s+t) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  rw [U.pair_eq hs G]
  exact (hh.value hs.2.1 hs.2.2 G (R.ambient_density hs α) (R.ambient_density hs β)
    (U.preferred s hs G).1).symm

theorem test_sub (hs : Admissible t s) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hJ : ∀ y, DiscForm.SmoothAt B J y) :
    U.test (F - J) s = U.test F s - U.test J s := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [U.pair_eq hs G, U.pair_eq hs G, U.pair_eq hs G, R.den_sub hs hF hJ]
  exact pair_neg_second _ (U.preferred s hs G).1.1.continuous
    (R.den_continuous hs hF) (R.den_continuous hs hJ)

theorem bound (hs : Admissible t s) (hF : ∀ y, DiscForm.SmoothAt B F y)
    {C : ℝ} (hc : ∀ x, |U.u s x| ≤ C) : |U.test F s| ≤ R.mass F s * C := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [U.pair_eq hs G, Spectral.pair_comm G.g, Resolution.mass, vol_eq hs G]
  exact pair_bound G.g (R.den_continuous hs hF) (U.preferred s hs G).1.1.continuous hc

@[expose] def Growth := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x,
  |U.u s x| ≤ C * logLength s

theorem growth [SecondCountableTopology X] {R : Resolution B Y D 0} (U : R.Family α) :
    U.Growth := by
  obtain ⟨K, _, hK⟩ := uniform_estimates D
  obtain ⟨C, hc, hC⟩ := density_uniform D α
  refine ⟨|K.total C|, abs_nonneg _, ?_⟩
  filter_upwards [admissible_near R.inside, tendsto_logLength.eventually (eventually_ge_atTop 1),
    eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1/2))] with s hs hl hd x
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨W⟩ := exists_eigenbasis G.g one_pos
  have ht : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have he := hK _ hs.2.1 ht G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at he
  exact (he.total_bound (U.preferred s hs G) hl hc.le
    (hC _ ht G _ (R.ambient_density hs α)) x).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (zero_le_one.trans hl))

end Family
end Resolution
end ArchimedeanHeightPairing
