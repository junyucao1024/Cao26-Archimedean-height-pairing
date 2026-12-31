module

public import ArchimedeanHeightPairing.Pairing.Asymptotic
public import ArchimedeanHeightPairing.Pairing.Corrected
import Mathlib.Tactic

/-!
# The value of the finite part

First correct both forms. The pairing of the two corrected forms has
a central value given by a Poisson solution on the normalization.
The two remaining vertical integrals contribute their finite parts.
Only the integral against the uncorrected form has a logarithmic term.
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


namespace Branches

variable (A)

@[expose] def verticalTerm (F J : DiscForm Y) :=
  R.integral J (A.divisor (A.correction F)).L.H

omit [SecondCountableTopology X] in
theorem mixed_limit (hβ : FibreTrivial D β) (F : DiscForm Y) :
    ∃ b, Specializes (A.verticalTerm F (A.corrected (R.ambient β))) b := by
  have h := A.divisor_expansion (A.correction F) (A.smooth_corrected (R.ambient_smooth β))
  rw [A.neutral (R.ambient_smooth β) (A.ambient_zero hβ), dotProduct_zero] at h
  exact h.finite

omit [SecondCountableTopology X] in
theorem last_limit (hα : FibreTrivial D α) (hβ : FibreTrivial D β) :
    ∃ c, Specializes (fun s => A.verticalTerm (R.ambient β) (R.ambient α) s -
      ell s * A.coefficient (R.ambient α) (R.ambient β)) c := by
  rw [A.coefficient_symm (A.ambient_zero hα) (A.ambient_zero hβ)]
  exact A.divisor_expansion (A.correction (R.ambient β)) (R.ambient_smooth α)

end Branches

namespace Height

variable (A) {h : ℂ → ℝ} (hh : Height D α β h)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β)

include hh in
omit [SecondCountableTopology X] in
theorem two_sided (U : R.Family α) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), h s =
      U.against A (A.corrected (R.ambient β)) s +
      A.verticalTerm (R.ambient α) (A.corrected (R.ambient β)) s +
      A.verticalTerm (R.ambient β) (R.ambient α) s := by
  filter_upwards [admissible_near R.inside, U.split A (R.ambient_smooth β)] with s hs ht
  rw [U.height hh hs, add_zero] at ht
  rw [ht, Resolution.Family.against, Branches.verticalTerm, sub_add_cancel]
  rfl

include hh hα hβ

/-- Formula for the finite part with explicit terms and a specified logarithmic
coefficient. The first term is a pairing on the normalization. -/
theorem finite_part_value :
    ∃ (N : Resolution.Neutral A (A.corrected (R.ambient β))) (b c : ℝ),
      Specializes (A.verticalTerm (R.ambient α) (A.corrected (R.ambient β))) b ∧
      Specializes (fun s => A.verticalTerm (R.ambient β) (R.ambient α) s -
        ell s * A.coefficient (R.ambient α) (R.ambient β)) c ∧
      Tendsto (fun s => h s - A.coefficient (R.ambient α) (R.ambient β) * ell s)
        (𝓝[≠] (0 : ℂ)) (𝓝 (A.value (A.corrected (R.ambient α)) false N.v + b + c)) := by
  obtain ⟨U⟩ := R.family hα
  obtain ⟨N⟩ := Resolution.neutral_exists (A.smooth_corrected (R.ambient_smooth β))
    (A.neutral (R.ambient_smooth β) (A.ambient_zero hβ))
  obtain ⟨b,hb⟩ := A.mixed_limit hβ (R.ambient α)
  obtain ⟨c,hc⟩ := A.last_limit hα hβ
  refine ⟨N,b,c,hb,hc,(((U.corrected_limit A hα N).add hb.tendsto).add hc.tendsto).congr' ?_⟩
  filter_upwards [hh.two_sided A U] with s hs
  rw [hs]
  ring

theorem two_sided_asymptotic :
    FinitePart h (A.coefficient (R.ambient α) (R.ambient β)) := by
  obtain ⟨_,_,_,_,_,h⟩ := hh.finite_part_value A hα hβ
  exact ⟨_,h⟩

end Height
end ArchimedeanHeightPairing
