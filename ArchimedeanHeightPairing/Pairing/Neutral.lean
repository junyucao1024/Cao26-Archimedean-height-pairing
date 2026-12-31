module

public import ArchimedeanHeightPairing.Pairing.Preferred
import Mathlib.Tactic

/-!
# Central Poisson tests for component-neutral data

Solve on each normalized component. The bridge carries the resulting
functions to the nearby fibres. Its two curvature coefficients P,J
have distinct roles. F − P vanishes tangentially, and the residual J
has total weighted degree zero, so it can itself be corrected.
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

open ArchimedeanHeightPairing.Branches

variable {A : Branches B R.π} [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y]

structure Neutral (A : Branches B R.π) (F : DiscForm Y) where
  v : A.Point → ℝ
  smooth : Smooth 1 v
  L : A.Bridge v
  P : DiscForm Y
  J : DiscForm Y
  datum : ∀ y, DiscForm.SmoothAt B F y
  first : ∀ y, DiscForm.SmoothAt B P y
  second : ∀ y, DiscForm.SmoothAt B J y
  zero : A.deg F = 0
  agreement : A.TangentialZero (F - P)
  potential : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s + t),
    let := G.atlas
    let := G.manifold
    Potential G.g (ell s • R.den s P + R.den s J) (R.lifted L.H s)

omit [MeasurableSpace X] [BorelSpace X] in
theorem neutral_exists (hF : ∀ y, DiscForm.SmoothAt B F y) (h : A.deg F = 0) :
    Nonempty (Neutral A F) := by
  obtain ⟨v, hv, he⟩ := A.solve (fun y _ => (hF y).toRegularAt) h
  obtain ⟨L⟩ := A.bridge_exists v hv
  obtain ⟨P, J, hp, hj, he', hh, _⟩ := L.decompose hv
  refine ⟨v, hv, L, P, J, hF, hp, hj, h, ?_, R.eventually_potential hp hj hh⟩
  intro z
  rw [Pi.sub_apply, Pi.sub_apply, he', he, sub_self]

namespace Neutral

variable (N : Neutral A F)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem error_smooth (y : Y) : DiscForm.SmoothAt B (F - N.P) y :=
  (N.datum y).sub (N.first y)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem first_zero : A.deg N.P = 0 := by
  have h := N.agreement.deg fun y _ => (N.error_smooth y).toRegularAt
  rw [A.deg_sub (fun y _ => (N.datum y).toRegularAt)
    (fun y _ => (N.first y).toRegularAt), N.zero, zero_sub, neg_eq_zero] at h
  exact h

theorem second_zero : A.total (A.deg N.J) = 0 := by
  have hp := A.signed N.first
  rw [N.first_zero, show A.total 0 = 0 by simp [Branches.total]] at hp
  have h : Tendsto (fun s => ell s * R.total N.P s + R.total N.J s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (A.total (A.deg N.J))) := by
    simpa only [zero_add] using hp.rapid.log.tendsto.add (A.signed N.second).tendsto
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [admissible_near R.inside, N.potential] with s hs hn
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  exact (R.total_split hs N.first N.second G (hn G)).symm

theorem error_rapid : Rapid (R.mass (F - N.P)) := N.agreement.rapid N.error_smooth

theorem integral_limit (hJ : ∀ y, DiscForm.SmoothAt B J y) :
    Tendsto (fun s => R.integral J N.L.H s / ell s) (𝓝[≠] (0 : ℂ))
      (𝓝 (A.value J false N.v)) :=
  (Branches.logarithmic N.L N.smooth hJ).scaled

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem testing (U : R.Family α) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ell s * U.test N.P s + U.test N.J s = R.integral (R.ambient α) N.L.H s := by
  filter_upwards [admissible_near R.inside, N.potential] with s hs hn
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hu := (U.preferred s hs G).1
  have he := (hn G).symmetry hu
  rw [U.pair_eq hs G, U.pair_eq hs G, Resolution.integral, vol_eq hs G]
  rw [Spectral.pair_comm G.g (U.u s) (_ + _),
    pair_add_left G.g ((R.den_smooth hs N.first G).smul _) (R.den_smooth hs N.second G) hu.1,
    pair_smul_left, Spectral.pair_comm G.g (R.den s N.P),
    Spectral.pair_comm G.g (R.den s N.J)] at he
  exact he.symm

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem compare (U : R.Family α) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), U.test F s = U.test (F - N.P) s +
      (R.integral (R.ambient α) N.L.H s / ell s - U.test N.J s / ell s) := by
  filter_upwards [admissible_near R.inside, N.testing U,
    ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs he hl
  rw [U.test_sub hs N.datum N.first, ← he, add_div, mul_div_cancel_left₀ _ hl.ne]
  ring

end Neutral
end Resolution
end ArchimedeanHeightPairing
