module

public import ArchimedeanHeightPairing.Correlation.Trace
public import ArchimedeanHeightPairing.Model.Energy
import Mathlib.Tactic

/-!
# Uniform control of the tests on the actual fibres

The norm error is smaller than every inverse power of log length.
A single constant works for all components and all ordered bases.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches.Labels

variable {R : Resolution B Y D 0} {A : Branches B R.π}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    (L : A.Labels)

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

theorem norm_rate (C : Irreducible D) : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      |pair G.g (L.upsilon C s) (L.upsilon C s) - 1| ≤ 1 / logLength s := by
  have h := (Rapid.length (L.norm C)).tendsto.abs
  rw [abs_zero] at h
  filter_upwards [admissible_near R.inside, h.eventually (gt_mem_nhds one_pos),
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs hh hl G
  let := G.atlas
  let := G.manifold
  let := G.compact
  change |logLength s * ((∫ x, L.upsilon C s x ^ 2 ∂vol (D := D) (t := 0) s) - 1)| < 1 at hh
  rw [abs_mul, abs_of_pos hl, vol_eq hs G] at hh
  dsimp only
  rw [le_div_iff₀ hl, mul_comm]
  simpa only [pair, sq] using! hh.le

omit [BorelSpace X] in
theorem test_orthogonal (C T : Irreducible D) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      C ≠ T → pair G.g (L.upsilon C s) (L.upsilon T s) = 0 := by
  by_cases h : C = T
  · exact Eventually.of_forall fun _ _ hn => (hn h).elim
  filter_upwards [L.disjoint h] with s hs G _
  let := G.atlas
  let := G.manifold
  let := G.compact
  have he (x) : L.upsilon C s x * L.upsilon T s x = 0 := by
    by_contra hh
    exact disjoint_left.mp hs (subset_tsupport _ (left_ne_zero_of_mul hh))
      (subset_tsupport _ (right_ne_zero_of_mul hh))
  simp [pair, he]

theorem uniform_tests :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      Tests G.g (fun C => L.upsilon C s) (P / logLength s) := by
  choose K hk h using L.energy
  let P := 1 + ∑ C, K C
  have h₁ : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hk i)
  have h₂ (C) : K C ≤ P := by
    exact (Finset.single_le_sum (f := K) (fun i _ => hk i) (Finset.mem_univ C)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨P, zero_lt_one.trans_le h₁, ?_⟩
  filter_upwards [eventually_all.mpr h, eventually_all.mpr L.norm_rate,
    eventually_all.mpr (fun C => eventually_all.mpr (L.test_orthogonal C)),
    tendsto_logLength.eventually (eventually_gt_atTop P)] with s he hm ho hl G
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hp := zero_lt_one.trans (h₁.trans_lt hl)
  exact ⟨fun i => (he i G).1, fun i j => ho i j G,
    fun i => (hm i G).trans (div_le_div_of_nonneg_right h₁ hp.le),
    fun i => (he i G).2.trans (div_le_div_of_nonneg_right (h₂ i) hp.le),
    (div_le_one hp).mpr hl.le⟩

end Branches.Labels
end ArchimedeanHeightPairing
