module

public import ArchimedeanHeightPairing.Spectrum.Bridge
import Mathlib.Tactic

/-!
# The two frequency bands on the given family

Keep a simultaneous projection of the preferred function and its
Laplacian. The estimates below hold for every choice of ordered
orthonormal bases. There is no continuity assumption on individual
eigenfunctions.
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

variable {R : Resolution B Y D 0} {F J : DiscForm Y}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α β : Form E X}

open ArchimedeanHeightPairing.Branches

variable {A : Branches B R.π} [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [SecondCountableTopology X]

variable {U : R.Family α} {V : R.Family β}

namespace Family


structure Modes (U : R.Family α) where
  low : ∀ s : ℂ, level D.π (s + 0) → ℝ
  source : ∀ s : ℂ, level D.π (s + 0) → ℝ
  spectrum : ∀ s, Admissible 0 s → ∃ G : MetricFibre D (s + 0),
    let := G.atlas
    let := G.manifold
    let := G.compact
    ∃ W : Eigenbasis G.g, low s = proj W (Central.count E D.π) (U.u s) ∧
      source s = proj W (Central.count E D.π) (R.den s (R.ambient α))

omit [SecondCountableTopology X] [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem modes (U : R.Family α) : Nonempty U.Modes := by
  have h (s : ℂ) : ∃ l a : level D.π (s + 0) → ℝ,
      Admissible 0 s → ∃ G : MetricFibre D (s + 0),
        let := G.atlas
        let := G.manifold
        let := G.compact
        ∃ W : Eigenbasis G.g, l = proj W (Central.count E D.π) (U.u s) ∧
          a = proj W (Central.count E D.π) (R.den s (R.ambient α)) := by
    by_cases hs : Admissible 0 s
    · obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
      let := G.atlas
      let := G.manifold
      let := G.compact
      let := G.connected
      obtain ⟨W⟩ := exists_eigenbasis G.g one_pos
      exact ⟨_, _, fun _ => ⟨G, W, rfl, rfl⟩⟩
    exact ⟨0, 0, fun he => (hs he).elim⟩
  choose l a ha using h
  exact ⟨l, a, ha⟩

namespace Modes

variable (P : U.Modes)

@[expose] def high (s : ℂ) := U.u s - P.low s

@[expose] def lowIntegral (F : DiscForm Y) (s : ℂ) :=
  ∫ x, P.low s x * R.den s F x ∂vol (D := D) (t := 0) s

@[expose] def highIntegral (F : DiscForm Y) (s : ℂ) :=
  ∫ x, P.high s x * R.den s F x ∂vol (D := D) (t := 0) s

omit [SecondCountableTopology X] [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem integrals (hs : Admissible 0 s) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    U.test F s = P.lowIntegral F s + P.highIntegral F s := by
  obtain ⟨G, W, he, _⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [U.pair_eq hs G, lowIntegral, highIntegral, vol_eq hs G]
  change pair G.g _ _ = pair G.g (P.low s) _ + pair G.g (P.high s) _
  rw [high, he, Heat.pair_sub G.g (U.preferred s hs G).1.1.continuous
    (proj_smooth _ _ _).continuous (R.den_continuous hs hF), add_sub_cancel]

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
/-- Constants for the preferred solution, including its high projection.
The high estimate is stated for every upper bound on the datum. -/
theorem general : ∃ C H : ℝ, 0 ≤ C ∧ 0 < H ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ x, |P.low s x| ≤ C * logLength s) ∧
    (∀ a, (∀ x, |R.den s (R.ambient α) x| ≤ a) → ∀ x, |P.high s x| ≤ H * a) := by
  obtain ⟨K, hn, hK⟩ := uniform_estimates D
  obtain ⟨C, _, hC⟩ := density_uniform D α
  refine ⟨|K.general C|, K.H, abs_nonneg _, K.high, ?_⟩
  filter_upwards [admissible_near R.inside, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs hd
  obtain ⟨G, W, he, _⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have ht : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hh := hK _ hs.2.1 ht G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at hh
  have hu := U.preferred s hs G
  rw [high, he, ← hn]
  exact ⟨fun x => (hh.low_le hu (hC _ ht G _ (R.ambient_density hs α)) x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) hh.pos.le), hh.high hu⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem high_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, |P.high s x| ≤ C := by
  obtain ⟨_, H, _, hH, hh⟩ := P.general
  obtain ⟨C, hc, hC⟩ := density_uniform D α
  refine ⟨H * C, by positivity, ?_⟩
  filter_upwards [admissible_near R.inside, hh, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs h hd
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have ht : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  exact h.2 _ (hC _ ht G _ (R.ambient_density hs α))

theorem improved (N : Neutral A (R.ambient α)) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∀ x, |P.low s x| ≤ C) ∧ (∀ x, |P.source s x| ≤ T / logLength s) := by
  obtain ⟨K, hn, hK⟩ := uniform_estimates D
  obtain ⟨C, hc, ht⟩ := N.tests
  refine ⟨_, _, K.improved_nonneg hc, K.sourceError_nonneg hc, ?_⟩
  filter_upwards [admissible_near R.inside, ht, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs h hd
  obtain ⟨G, W, he, he'⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hv : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hh := hK _ hs.2.1 hv G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at hh
  have hu := U.preferred s hs G
  rw [he, he', ← hn]
  exact ⟨hh.proj_improved hu (h G) hc, hh.proj_small hu (h G) hc⟩

end Modes
end Family
end Resolution
end ArchimedeanHeightPairing
