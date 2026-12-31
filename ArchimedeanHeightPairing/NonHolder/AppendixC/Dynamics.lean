module

public import ArchimedeanHeightPairing.NonHolder.AppendixC.SemiFlatCurrent
public import ArchimedeanHeightPairing.NonHolder.AppendixC.HarmonicRemovable
public import ArchimedeanHeightPairing.NonHolder.AppendixC.SNCFiberIntegral
public import ArchimedeanHeightPairing.NonHolder.AppendixC.PropDynamical

@[expose] public section
noncomputable section

/-!
# Analytic estimates for the dynamical pairing
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core

def AnalyticEstimates : Prop :=
  SemiFlatCurrentConvergenceStepProp ∧
  TateAndHarmonicExtensionStepProp ∧
  SNCFiberIntegralHolderStepProp ∧
  PropNonHolderDynamicalProp ∧
  RemarkC2DynamicalNonHolderProp

/-- Complete proof of `AnalyticEstimates`. -/
theorem analytic_estimates : AnalyticEstimates :=
  ⟨semiFlatCurrentConvergenceStep_proof,
   tateAndHarmonicExtensionStep_proof,
   sncFiberIntegralHolderStep_proof,
   propNonHolderDynamical_proof,
   remarkC2DynamicalNonHolder_proof⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC
