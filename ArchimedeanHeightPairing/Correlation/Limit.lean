module

public import ArchimedeanHeightPairing.Correlation.Neutral
public import ArchimedeanHeightPairing.Correlation.Fourier
public import ArchimedeanHeightPairing.Spectrum.Family
import Mathlib.Tactic

/-!
# The vanishing of the low integral by the correlation argument

Use a single eigenbasis on each smooth fibre. The constants do not
depend on its choice and the proof needs no lift of eigenvectors
through a multiple eigenvalue.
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

namespace Modes

variable (P : U.Modes) (N : Neutral A (R.ambient α)) (M : Neutral A (R.ambient β))



include N M in
theorem correlation_limit (h : Reduced D) :
    Tendsto (P.lowIntegral (R.ambient β)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨K, hn, hk⟩ := uniform_estimates D
  have hc := K.lower
  have hp : (0 : ℝ) < K.N := Nat.cast_pos.mpr K.count
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / 2 * K.c / (K.N * (2 * Real.pi))
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : K.N * (2 * Real.pi * δ / K.c) = ε/2 := by
    unfold δ
    field_simp
  filter_upwards [admissible_near R.inside, A.scaled_moment h N.zero hδ,
    A.scaled_moment h M.zero one_pos, eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs ha hb hd
  obtain ⟨G, W, hw, _⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hv : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hh := hk _ hs.2.1 hv G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at hh
  have he' := hh.low_product (U.preferred s hs G) (R.den_smooth hs M.datum G) hδ
    (fun j hj hj' => ha G W j hj (by rwa [← count_reduced h, ← hn]))
    (fun j hj hj' => hb G W j hj (by rwa [← count_reduced h, ← hn]))
  rw [dist_zero_right, Real.norm_eq_abs, lowIntegral, vol_eq hs G, hw, ← hn]
  exact he'.trans_lt (heq.trans_lt (half_lt_self he))

end Modes
end Family
end Resolution
end ArchimedeanHeightPairing
