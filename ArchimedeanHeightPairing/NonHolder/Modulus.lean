module

public import ArchimedeanHeightPairing.NonHolder.Modulus.LogConcavity
public import ArchimedeanHeightPairing.NonHolder.Modulus.HolderObstruction

@[expose] public section
noncomputable section

/-!
# The logarithmic modulus under analytic coordinate changes
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder

theorem logModulusConcaveAndCoordStep_proof :
    ArchimedeanHeightPairing.NonHolder.Core.LogModulusConcaveAndCoordStepProp :=
  ArchimedeanHeightPairing.NonHolder.Modulus.modulus_estimates

end ArchimedeanHeightPairing.NonHolder
