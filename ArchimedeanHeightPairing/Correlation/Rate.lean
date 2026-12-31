module

public import ArchimedeanHeightPairing.Correlation.Moments
import Mathlib.Tactic

/-!
# Testing the small eigenfunctions on a degenerating family

The coefficient with index j equals the sum of its model contributions
and a small error. The limit estimate on the remainder is uniform in
the choice of basis. We state it for one fixed smooth form at a time.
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

theorem Rapid.rate {f : ℂ → ℝ} (h : Rapid f) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), |f s| ≤ 1 / logLength s := by
  have hh := h.length.tendsto.abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds one_pos),
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs hl
  rw [abs_mul, abs_of_pos hl] at hs
  rw [le_div_iff₀ hl, mul_comm]
  exact hs.le



open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

variable {F J : DiscForm Y} {i : A.Index}

theorem Labels.model_rate {A : Branches B R.π} (L : A.Labels)
     (hF : ∀ y, DiscForm.SmoothAt B F y) (hf : A.Supported (A.deg F)) (C : Irreducible D) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      |pair G.g (L.upsilon C s) (R.den s F) - A.coefficients F C| ≤ 1 / logLength s := by
  filter_upwards [admissible_near R.inside,
    Rapid.rate (L.moment C hF hf (d := 1) one_ne_zero)] with s hs h G
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [A.coefficients_eq]
  simpa only [pair, pow_one, vol_eq hs G] using! h

theorem comparison_rate (hF : ∀ y, DiscForm.SmoothAt B F y) (hf : A.Supported (A.deg F))
    (hJ : ∀ y, DiscForm.SmoothAt B J y) (h : ∀ i, A.share (F - J - A.average F i • R.area) i = 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      Heat.mass G.g (R.den s F - R.den s J -
        combine (fun C => A.isolated.upsilon C s) (A.coefficients F)) ≤ 1 / logLength s := by
  have hh := A.compare (fun y => (hF y).sub (hJ y)) _ h
  filter_upwards [admissible_near R.inside, hh.rate] with s hs h' G
  let := G.atlas
  let := G.manifold
  let := G.compact
  have h₀ := (le_abs_self _).trans h'
  rw [vol_eq hs G, A.reconstruction hf, R.den_sub hs hF hJ] at h₀
  exact h₀

variable [SecondCountableTopology X]

theorem coefficient_estimate (α : Form E X) (h : Reduced D) :
    ∃ T : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        let f := fun C => A.isolated.upsilon C s
        let a := R.den s (R.ambient α)
        |pair G.g a (W.vec j) - leading W f (A.coefficients (R.ambient α)) j| ≤ T / logLength s ∧
        |pair G.g (residual W f j) a| ≤ (T + Fintype.card (Irreducible D) * 2) / logLength s := by
  have hF := R.ambient_smooth α
  have hf := A.supported α
  obtain ⟨J, hJ, hz, hm⟩ := A.lift_zero_mean hF hf
  obtain ⟨N⟩ := neutral_exists hJ hz
  obtain ⟨T, _, ht⟩ := N.tests
  obtain ⟨K, hn, hk⟩ := uniform_estimates D
  obtain ⟨_, _, he⟩ := A.isolated.uniform_tests
  refine ⟨K.modeError T + K.U, ?_⟩
  filter_upwards [admissible_near R.inside, he, ht, A.comparison_rate hF hf hJ hm,
    eventually_all.mpr (A.isolated.model_rate hF hf), eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs he' ht' hc hr hd G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro W j hj hj'
  have hv : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hh := hk _ hs.2.1 hv G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at hh
  have ha := R.den_smooth hs hF G
  have heq := detail hh (ht' G) (he' G).smooth ha (R.den_smooth hs hJ G) (hc G) hj
    (by rwa [hn, count_reduced h])
  exact ⟨heq, residual_test W (he' G) ha (fun C => hr C G) heq⟩

theorem scaled_residual (α : Form E X) (h : Reduced D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) *
          |pair G.g (residual W (fun C => A.isolated.upsilon C s) j) (R.den s (R.ambient α))| < ε := by
  obtain ⟨T, ht⟩ := A.coefficient_estimate α h
  let P := T + Fintype.card (Irreducible D) * 2
  filter_upwards [ht, tendsto_logLength.eventually (eventually_gt_atTop 0),
    (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually
      (eventually_gt_atTop (P / ε))] with s hs hl hp G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro W j hj hj'
  have hh : P < ε * Real.sqrt (logLength s) := (div_lt_iff₀' hε).mp hp
  refine (mul_le_mul_of_nonneg_left (hs G W j hj hj').2 (Real.sqrt_nonneg _)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hl]
  have h' := mul_lt_mul_of_pos_left hh (Real.sqrt_pos.mpr hl)
  rw [mul_left_comm _ ε, Real.mul_self_sqrt hl.le] at h'
  exact h'

end Branches
end ArchimedeanHeightPairing
