module

public import ArchimedeanHeightPairing.NonHolder.AppendixB
public import ArchimedeanHeightPairing.NonHolder.AppendixC.Algebra
public import ArchimedeanHeightPairing.NonHolder.AppendixC.Dynamics
public import ArchimedeanHeightPairing.NonHolder.Modulus

/-!
# Local estimates for the two examples

These statements concern coordinates, equations and scalar integrals. The
geometric examples on a common surface are constructed in `Examples`.
-/

@[expose] public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff Real Topology

namespace ArchimedeanHeightPairing.NonHolder
open Core

/-- Specialization to the single nodal fibre. -/
def RemarkB3IrreducibleI1NonHolderProp : Prop :=
  (∀ (r₁ r₂ ε : ℝ) (a b : ℝ → ℝ),
    1 < r₁ → r₁ < r₂ → 0 < ε → ε < 1 → ε ≤ r₁ / r₂ →
    IsZeroMeanBumpOn r₁ r₂ a → IsZeroMeanBumpOn r₁ r₂ b →
      (∀ s ∈ puncturedDisk ε, ∃ φ : ℂ → ℝ, IsTateFiberPotential r₁ 1 a s φ) ∧
      (∀ s ∈ puncturedDisk ε, ∀ φ : ℂ → ℝ, IsTateFiberPotential r₁ 1 a s φ →
        tateFiberPairingIntegral r₁ 1 b s φ =
          pairingConst a b -
            (firstMoment a * firstMoment b) / 2 * (1 / Real.log (‖s‖⁻¹))) ∧
      (let P : ℂ → ℝ := fun s =>
        if s = 0 then pairingConst a b
        else pairingConst a b -
          (firstMoment a * firstMoment b) / 2 * (1 / Real.log (‖s‖⁻¹))
       ContinuousOn P (openDisk ε) ∧
       IsLogHolderNearZero P ∧
       (firstMoment a * firstMoment b ≠ 0 → ¬ IsHolderAtZero P ∧ ¬ IsHolderNearZero P)) ∧
      (∀ (ε' : ℝ) (ρ : ℂ → ℝ),
        0 < ε' → ε' < ε → ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
        (∀ s ∈ openDisk ε', ρ s = 1) →
        ∀ s ∈ puncturedDisk ε', ∀ φ : ℂ → ℝ, IsTateFiberPotential r₁ 1 a s φ →
          tateFiberPairingIntegral r₁ 1 (fun x => ρ s * b x) s (fun ζ => ρ s * φ ζ) =
            tateFiberPairingIntegral r₁ 1 b s φ)) ∧
  (∀ r₁ r₂ : ℝ, 1 < r₁ → r₁ < r₂ →
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Set.Ioo (Real.log r₁) (Real.log r₂) ∧
      (∀ x : ℝ, 0 ≤ χ x) ∧ (∃ x : ℝ, 0 < χ x) ∧
      IsZeroMeanBumpOn r₁ r₂ (deriv χ) ∧
      0 < firstMoment (deriv χ) * firstMoment (deriv χ))

theorem nodal_example : RemarkB3IrreducibleI1NonHolderProp := by
  have h := AppendixB.propNonHolderExample_proof
  refine ⟨fun r₁ r₂ ε a b hr₁ hr₁₂ hε0 hε1 hεle ha hb => ?_, h.2⟩
  have h1 := h.1 1 r₁ r₂ ε a b le_rfl hr₁ hr₁₂ hε0 hε1 (by simpa using hεle) ha hb
  simpa only [Nat.cast_one, mul_one] using h1

/-- All eighteen model estimates in a single proof audit. -/
theorem estimates :
    LogModulusConcaveAndCoordStepProp ∧ AppendixB.LocalEstimates ∧
    AppendixC.AlgebraicEstimates ∧ AppendixC.AnalyticEstimates ∧ RemarkB3IrreducibleI1NonHolderProp :=
  ⟨logModulusConcaveAndCoordStep_proof,AppendixB.local_estimates,AppendixC.algebraic_estimates,
    AppendixC.analytic_estimates,nodal_example⟩

end ArchimedeanHeightPairing.NonHolder
