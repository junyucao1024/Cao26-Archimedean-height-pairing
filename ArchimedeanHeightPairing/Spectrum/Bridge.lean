module

public import ArchimedeanHeightPairing.Pairing.Neutral
import Mathlib.Tactic

/-!
# Bounded Poisson tests on the nearby fibres

Divide the interpolation by the base logarithm. The resulting
potential is uniformly bounded. The error in its negative ddᶜ has
mass O(1/L), where L = log(1/|s|). The tangential error is much
smaller, so the rate comes from the gluing term J alone.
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

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem mass_defect (g : KahlerForm 1 M) {a b c : M → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (r : ℝ) :
    Heat.mass g (a - (b + r • c)) ≤ Heat.mass g (a - b) + |r| * Heat.mass g c := by
  rw [Heat.mass, Heat.mass, Heat.mass, ← integral_const_mul, ← integral_add
    (Poisson.integrable g (ha.sub hb).abs) ((Poisson.integrable g hc.abs).const_mul _)]
  apply integral_mono (Poisson.integrable g (ha.sub (hb.add (continuous_const.mul hc))).abs)
    ((Poisson.integrable g (ha.sub hb).abs).add ((Poisson.integrable g hc.abs).const_mul _))
  intro x
  change |a x - (b x + r * c x)| ≤ |a x - b x| + |r| * |c x|
  rw [← sub_sub, ← abs_mul]
  exact abs_sub _ _

end

namespace Neutral

variable (N : Neutral A F)

/-- Test obtained by interpolation of the component potentials. -/
@[expose] def function (s : ℂ) := (ell s)⁻¹ • R.lifted N.L.H s

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, |N.function s x| ≤ C := by
  obtain ⟨C, hc, h⟩ := R.bridge_bound N.L
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs hl x
  rw [function, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, ell_abs hl.le, inv_mul_le_iff₀
    (by positivity)]
  exact (hs x).trans (by nlinarith)

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem defect (hs : Admissible t s) (G : MetricFibre D (s+t)) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    Heat.mass G.g (R.den s F - (R.den s N.P + (ell s)⁻¹ • R.den s N.J)) ≤
      R.mass (F - N.P) s + |(ell s)⁻¹| * R.mass N.J s := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Resolution.mass, Resolution.mass, vol_eq hs G, R.den_sub hs N.datum N.first]
  exact mass_defect G.g (R.den_continuous hs N.datum) (R.den_continuous hs N.first)
    (R.den_continuous hs N.second) _

theorem tests : ∃ T : ℝ, 0 ≤ T ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+t),
      let := G.atlas
      let := G.manifold
      let := G.compact
      TestAt G.g (logLength s) (R.den s F) T (N.function s) := by
  obtain ⟨C, hc, hh⟩ := N.bounded
  obtain ⟨M, hm, hj⟩ := A.bounded N.second
  refine ⟨C + 1 + M, by positivity, ?_⟩
  filter_upwards [admissible_near R.inside, N.potential, hh, hj,
    N.error_rapid.length.tendsto.eventually (gt_mem_nhds one_pos),
    tendsto_logLength.eventually (eventually_gt_atTop 0),
    ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs hp hb hj' he hl hl' G
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hd := (hp G).smul (ell s)⁻¹
  rw [smul_add, inv_smul_smul₀ hl'.ne] at hd
  refine ⟨fun x => (hb x).trans (by linarith), _, hd, (N.defect hs G).trans ?_⟩
  rw [abs_inv, ell_abs hl.le, le_div_iff₀ hl, add_mul]
  have hh' : (2 * logLength s)⁻¹ * R.mass N.J s * logLength s = R.mass N.J s / 2 := by
    field_simp
  rw [hh']
  change logLength s * R.mass (F - N.P) s < 1 at he
  linarith

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem integral_eq (hs : Admissible t s) (G : MetricFibre D (s+t)) (J : DiscForm Y) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    pair G.g (N.function s) (R.den s J) = R.integral J N.L.H s / ell s := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  rw [function, pair_smul_left, Resolution.integral, vol_eq hs G, div_eq_inv_mul]
  rfl

end Neutral
end Resolution
end ArchimedeanHeightPairing
