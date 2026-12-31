module

public import ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants
public import ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
public import ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier
public import ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2
public import ArchimedeanHeightPairing.NonHolder.AppendixC.FiniteIndexSubgroup

@[expose] public section
noncomputable section

/-!
# Algebraic identities for the Weierstrass equations
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core

def AlgebraicEstimates : Prop :=
  AppCWeierstrassK3StepProp ∧
  BlowupI2.AppCA1BlowupI2StepProp ∧
  AppCSectionAndMultiplierStepProp ∧
  RemarkC2IrreducibleI1Prop ∧
  FiniteIndexSubgroup.FiniteIndexSubgroupStepProp

theorem algebraic_estimates : AlgebraicEstimates :=
  ⟨WeierstrassInvariants.appCWeierstrassK3Step_proof,
    BlowupI2.appCA1BlowupI2Step_proof,
    SectionAndMultiplier.appCSectionAndMultiplierStep_proof,
    RemarkC2.remarkC2IrreducibleI1_proof,
    FiniteIndexSubgroup.finiteIndexSubgroupStep_proof⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC
