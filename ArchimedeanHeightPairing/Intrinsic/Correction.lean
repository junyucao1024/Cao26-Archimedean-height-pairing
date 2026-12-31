module

public import ArchimedeanHeightPairing.Intrinsic.Weights
public import ArchimedeanHeightPairing.Intrinsic.Realization
import Mathlib.Tactic

/-!
# Replacing the resolved curvature by an ambient form

Subtract the bounded Poisson test of the degree-zero difference.
This changes the potential by O(1), preserving all logarithmic
orders, and leaves a curvature error O(1/L) in total variation.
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

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

open scoped Classical Matrix

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]

variable [SecondCountableTopology X]
variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X]

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {α β γ : Form E X} {H K : X → ℝ} {C T : Irreducible D}

open Resolution

namespace Branches

variable {a : A.Index → ℝ} (U : Vertical (A := A) a)
    (N : Resolution.Neutral A (U.γ - R.ambient γ))

@[expose] def downstairs (x : X) : ℝ :=
  U.L.H (R.inv x) - (ell (D.π x))⁻¹ * N.L.H (R.inv x)

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem downstairs_eq (s : ℂ) :
    downstairs U N ∘ (Subtype.val : level D.π (s+0) → X) =
    R.lifted U.L.H s - N.function s := by
  funext x
  rw [Function.comp_apply, downstairs, show D.π x.val = s from (show D.π x.val = s+0 from x.property).trans (add_zero s)]
  rfl

omit [SecondCountableTopology X] in
theorem downstairs_bound :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), CurvatureBound D γ (downstairs U N) (logLength s) M s := by
  obtain ⟨B,hb,hu⟩ := R.bridge_bound U.L
  obtain ⟨T,ht,hv⟩ := N.tests
  refine ⟨B + T, add_nonneg hb ht, ?_⟩
  filter_upwards [hu,hv,U.potential,admissible_near R.inside,
    tendsto_logLength.eventually (eventually_ge_atTop 1)] with s hu hv hp hs hl
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨hb',b,hpot,herr⟩ := hv G
  have h₀ : 0 < logLength s := lt_of_lt_of_le one_pos hl
  rw [R.den_sub hs U.smooth (R.ambient_smooth γ)] at herr
  have he : CurvatureBound D γ (downstairs U N) (logLength s) (B+T) (s+0) := by
    refine ⟨fun x => ?_, R.den s U.γ - b, ?_, ?_⟩
    · change |(downstairs U N ∘ Subtype.val) x| ≤ _
      rw [downstairs_eq, Pi.sub_apply, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hu x)
        ((hb' x).trans (le_mul_of_one_le_right ht hl)))
    · rw [downstairs_eq]
      exact G.trace_iff.mpr ((hp G).sub hpot)
    · rw [Fibre.μ_eq D G hs.2.1, (Fibre.represents D γ G).unique G (R.ambient_density hs γ)]
      rw [sub_right_comm] at herr
      exact herr.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hb) h₀.le)
  rwa [add_zero] at he

omit [SecondCountableTopology X] in
theorem downstairs_integral (α : Form E X) :
    Fibre.integral D α (downstairs U N) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s => R.integral (R.ambient α) U.L.H s - R.integral (R.ambient α) N.L.H s / ell s := by
  obtain ⟨_,_,ht⟩ := N.tests
  filter_upwards [admissible_near R.inside,U.potential,ht] with s hs hu hv
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  have h : Fibre.integral D α (downstairs U N) (s+0) =
      R.integral (R.ambient α) U.L.H s - R.integral (R.ambient α) N.L.H s / ell s := by
    rw [Fibre.equiv D α G hs.2.1 _ (R.ambient_density hs α)]
    change pair G.g (downstairs U N ∘ Subtype.val) (R.den s (R.ambient α)) = _
    rw [downstairs_eq, Heat.pair_sub G.g (hu G).1.continuous (hv G).smooth.continuous
      (R.den_continuous hs (R.ambient_smooth α)), N.integral_eq hs G, Resolution.integral, Resolution.integral, vol_eq hs G]
    rfl
  rwa [add_zero] at h

end Branches
end ArchimedeanHeightPairing
