module

public import ArchimedeanHeightPairing.Pairing.Limit
public import ArchimedeanHeightPairing.Bridge.Bound
import Mathlib.Tactic

/-!
# Correcting the potential by a vertical divisor

On the modification the corrected curvature need not descend to a smooth
form. We can still subtract the logarithmic potential on every smooth
fibre. A key cancellation is that the resulting potential divided by
log |s|² has zero pairing in the limit with any test of total degree zero.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff Matrix

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc

variable {R : Resolution B Y D 0} {F J : DiscForm Y}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α β : Form E X}
    {A : Branches B R.π} [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y] [SecondCountableTopology X]

namespace Resolution.Family

variable (U : R.Family α) (A)

@[expose] def adjusted (s : ℂ) :=
  U.u s - R.lifted (A.divisor (A.correction (R.ambient α))).L.H s

@[expose] def against (F : DiscForm Y) (s : ℂ) :=
  U.test F s - R.integral F (A.divisor (A.correction (R.ambient α))).L.H s

omit [SecondCountableTopology X] [BorelSpace X] in
theorem adjusted_potential :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      Potential G.g (R.den s (A.corrected (R.ambient α))) (U.adjusted A s) := by
  let V := A.divisor (A.correction (R.ambient α))
  filter_upwards [admissible_near R.inside,V.potential] with s hs h G
  let := G.atlas
  let := G.manifold
  rw [Branches.corrected,R.den_sub hs (R.ambient_smooth α) V.smooth]
  exact (U.preferred s hs G).1.sub (h G)

omit [SecondCountableTopology X] in
theorem against_eq (hF : ∀ y, DiscForm.SmoothAt B F y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      U.against A F s = pair G.g (U.adjusted A s) (R.den s F) := by
  let V := A.divisor (A.correction (R.ambient α))
  filter_upwards [admissible_near R.inside,V.potential] with s hs h G
  dsimp only
  let := G.atlas
  let := G.manifold
  let := G.compact
  change U.against A F s = pair G.g (U.u s - R.lifted V.L.H s) (R.den s F)
  rw [Heat.pair_sub G.g (U.preferred s hs G).1.1.continuous (h G).1.continuous
    (R.den_continuous hs hF), against, U.pair_eq hs G, Resolution.integral, vol_eq hs G]
  rfl

theorem adjusted_bound :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, |U.adjusted A s x| ≤ C * logLength s := by
  obtain ⟨C,_,h⟩ := U.growth
  obtain ⟨T,_,h'⟩ := R.bridge_bound (A.divisor (A.correction (R.ambient α))).L
  refine ⟨C+T,?_⟩
  filter_upwards [h,h'] with s hs hs' x
  rw [adjusted,Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hs x) (hs' x))

theorem against_error (N : Neutral A F) :
    Tendsto (U.against A (F - N.P)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨C,h⟩ := U.adjusted_bound A
  apply Rapid.tendsto
  apply (N.error_rapid.length.const_mul C).mono
  filter_upwards [h,admissible_near R.inside,U.against_eq A N.error_smooth,
    U.adjusted_potential A] with s hc hs he hp
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [he G, Spectral.pair_comm G.g, Resolution.mass, vol_eq hs G]
  exact (pair_bound G.g (R.den_continuous hs N.error_smooth) (hp G).1.continuous hc).trans_eq
    (by change Heat.mass G.g (R.den s (F - N.P)) * (C * logLength s) =
          C * (logLength s * Heat.mass G.g (R.den s (F - N.P)))
        ring)

theorem against_scaled (hα : FibreTrivial D α) (hJ : ∀ y, DiscForm.SmoothAt B J y)
    (hz : A.total (A.deg J) = 0) :
    Tendsto (fun s => U.against A J s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have h := (U.growth.scaled hJ hz).sub
    (A.divisor_expansion (A.correction (R.ambient α)) hJ).scaled
  rw [A.coefficient_symm hz (A.ambient_zero hα), Branches.coefficient, sub_self] at h
  exact h.congr (fun _ => (sub_div _ _ _).symm)

omit [SecondCountableTopology X] in
theorem against_split (N : Neutral A F) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), U.against A F s = U.against A (F-N.P) s +
      (R.integral (A.corrected (R.ambient α)) N.L.H s / ell s - U.against A N.J s / ell s) := by
  filter_upwards [admissible_near R.inside,N.potential,U.adjusted_potential A,
    U.against_eq A N.error_smooth,U.against_eq A N.datum,U.against_eq A N.second,
    ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs hn hu hr hf hj hl
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  have he := (hn G).symmetry (hu G)
  rw [Spectral.pair_comm G.g (U.adjusted A s) (_ + _),
    pair_add_left G.g ((R.den_smooth hs N.first G).smul _) (R.den_smooth hs N.second G) (hu G).1,
    pair_smul_left, Spectral.pair_comm G.g (R.den s N.P),
    Spectral.pair_comm G.g (R.den s N.J)] at he
  rw [hf G, hr G, hj G, R.den_sub hs N.datum N.first,
    pair_neg_second G.g (hu G).1.continuous (R.den_continuous hs N.datum)
      (R.den_continuous hs N.first)]
  change _ = _ + ((∫ x, R.lifted N.L.H s x * R.den s (A.corrected (R.ambient α)) x
    ∂vol (D := D) (t := 0) s) / _ - _)
  rw [vol_eq hs G]
  change _ = _ + (pair G.g (R.lifted N.L.H s) (R.den s (A.corrected (R.ambient α))) / _ - _)
  rw [he, add_div, mul_div_cancel_left₀ _ hl.ne]
  ring

/-- Both corrected forms have zero component degrees. The limiting pairing
is the sum over the normalized components, counted with multiplicity. -/
theorem corrected_limit (hα : FibreTrivial D α) (N : Neutral A F) :
    Tendsto (U.against A F) (𝓝[≠] (0 : ℂ))
      (𝓝 (A.value (A.corrected (R.ambient α)) false N.v)) := by
  have h := (U.against_error A N).add
    ((N.integral_limit (A.smooth_corrected (R.ambient_smooth α))).sub
      (U.against_scaled A hα N.second N.second_zero))
  rw [sub_zero, zero_add] at h
  exact h.congr' ((U.against_split A N).mono fun _ he => he.symm)

end Resolution.Family
end ArchimedeanHeightPairing
