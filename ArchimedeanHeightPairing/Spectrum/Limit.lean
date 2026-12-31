module

public import ArchimedeanHeightPairing.Correlation.Limit
public import ArchimedeanHeightPairing.Strict.Formula
import Mathlib.Tactic

/-!
# Low and high integrals of component-neutral forms

The low integral tends to zero. In the high integral we use the
central Poisson test for the second form. Both defects have size
O(1/L) and the remaining integral converges by specialization of
the local logarithmic integrals. This argument gives the value of
the limit and works with arbitrary multiplicities.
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

include N in
theorem little_o {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, |P.low s x| < ε * Real.sqrt (logLength s) := by
  obtain ⟨C, _, _, _, h⟩ := P.improved N
  have ht := (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually
    (eventually_gt_atTop (C / ε))
  filter_upwards [h, ht] with s hs ht' x
  exact (hs.1 x).trans_lt ((div_lt_iff₀' hε).mp ht')

include P N in
theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, |U.u s x| ≤ C := by
  obtain ⟨C, _, hc, _, h⟩ := P.improved N
  obtain ⟨T, ht, h'⟩ := P.high_bound
  refine ⟨C + T, add_nonneg hc ht, ?_⟩
  filter_upwards [h, h'] with s hs hs' x
  have he : U.u s x = P.low s x + P.high s x := by simp [high]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hs.1 x) (hs' x))

variable (V)

include V N M in
theorem rates : ∃ C T : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    |P.lowIntegral (R.ambient β) s| ≤ C / logLength s ∧
    |P.highIntegral (R.ambient β) s - R.integral (R.ambient α) M.L.H s / ell s| ≤
      T / logLength s := by
  obtain ⟨K, hn, hK⟩ := uniform_estimates D
  obtain ⟨a, ha, he⟩ := density_uniform D α
  obtain ⟨r, hr, ht⟩ := N.tests
  obtain ⟨d, hd, ht'⟩ := M.tests
  refine ⟨K.V * K.improved d * K.sourceError r,
    d * (K.H * a) + K.V * d * K.sourceError r, ?_⟩
  filter_upwards [admissible_near R.inside, ht, ht', eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs h h' hh
  obtain ⟨G, W, hp, _⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hv : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hh).le
  have hk := hK _ hs.2.1 hv G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at hk
  have hu := U.preferred s hs G
  have hw := V.preferred s hs G
  have h₁ := hk.low_pairing hu hw (h G) (h' G) hr hd
  have h₂ := hk.high_pairing hu hw (h G) (h' G) hr ha.le (he _ hv G _ (R.ambient_density hs α))
  rw [lowIntegral, highIntegral, vol_eq hs G, high, hp, ← hn, ← M.integral_eq hs G]
  exact ⟨h₁, h₂⟩

theorem limit_of_rate {f : ℂ → ℝ} {C : ℝ}
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |f s| ≤ C / logLength s) :
    Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hi := (tendsto_inv_atTop_zero.comp tendsto_logLength).const_mul C
  rw [mul_zero] at hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (h.mono fun s hs => by rw [Real.norm_eq_abs]; exact hs.trans_eq (div_eq_mul_inv _ _)) hi

include V N M in
theorem limits :
    Tendsto (P.lowIntegral (R.ambient β)) (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    Tendsto (P.highIntegral (R.ambient β)) (𝓝[≠] (0 : ℂ)) (𝓝 (A.value (R.ambient α) false M.v)) := by
  obtain ⟨C, T, he⟩ := P.rates V N M
  have ht := limit_of_rate (f := fun s => P.highIntegral (R.ambient β) s -
    R.integral (R.ambient α) M.L.H s / ell s) (C := T) (he.mono fun _ h => h.2)
  refine ⟨?_, ?_⟩
  · by_cases hd : Reduced D
    · exact P.correlation_limit N M hd
    exact limit_of_rate (C := C) (he.mono fun _ h => h.1)
  simpa only [sub_add_cancel, zero_add] using!
    ht.add (M.integral_limit (R.ambient_smooth α))

include P V N M in
theorem central :
    Tendsto (U.test (R.ambient β)) (𝓝[≠] (0 : ℂ)) (𝓝 (A.value (R.ambient α) false M.v)) := by
  obtain ⟨hl, hh⟩ := P.limits V N M
  have h := hl.add hh
  rw [zero_add] at h
  exact h.congr' ((admissible_near R.inside).mono fun _ hs =>
    (P.integrals hs (R.ambient_smooth β)).symm)

end Modes
end Family
end Resolution

theorem Height.central_value {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [SecondCountableTopology X]
    {α β : Form E X} {h : ℂ → ℝ} (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) (hz : A.degree α = 0) (M : Resolution.Neutral A (R.ambient β)) :
    Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 (A.value (R.ambient α) false M.v)) := by
  obtain ⟨N⟩ := Resolution.neutral_exists (R.ambient_smooth α) ((A.degree_zero α).mp hz)
  obtain ⟨U⟩ := R.family hα
  obtain ⟨V⟩ := R.family hβ
  obtain ⟨P⟩ := U.modes
  apply (P.central V N M).congr'
  filter_upwards [admissible_near R.inside] with s hs
  exact (U.height hh hs).trans (congrArg h (add_zero s))

end ArchimedeanHeightPairing
