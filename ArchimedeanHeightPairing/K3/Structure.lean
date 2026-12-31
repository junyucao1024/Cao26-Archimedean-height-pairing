module

public import ArchimedeanHeightPairing.K3.Cech
public import TauCeti.Topology.Sheaves.Cohomology.Cech
import Mathlib.Tactic

/-!
# The K3 condition on the projective Weierstrass models
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Elliptic Two

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.Topology

local notation "𝒪ₓ" => (holomorphicStructureSheafModules 𝓘(ℂ,E) X)


/-- The derived functor of global sections applied to the sheaf of holomorphic
functions with its native complex vector space structure. -/
@[expose] def IrregularityZero (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  IsZero (((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat ℂ)).rightDerived 1).obj
    (holomorphicStructureSheafModules 𝓘(ℂ,E) X))

theorem irregularity [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ω X]
    [T2Space X] [CompactSpace X] (h : Cousin E X) : IrregularityZero E X :=
  (cech_zero h).of_iso ((cechCohomologyIsoRightDerivedΓ 1).app
    (holomorphicStructureSheafModules 𝓘(ℂ,E) X)).symm

/-- The complex surface definition of K3. The symplectic atlas trivializes
the canonical line by the two-form with coefficient one in each chart. -/
@[expose] def IsK3 (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
  IsManifold 𝓘(ℂ,Plane) ω X ∧ Nonempty (Elliptic.Symplectic Plane X) ∧
    IrregularityZero Plane X

end ArchimedeanHeightPairing.K3

namespace ArchimedeanHeightPairing.Weierstrass

open Embedded

variable {n : ℕ} {hn : n = 1 ∨ n = 2} [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] (H : Induced (Fin 35 → ℂ) Plane (Surface hn))

include H

theorem isK3 : K3.IsK3 (Surface hn) := by
  let : CompactSpace (Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  obtain ⟨S⟩ := volume H
  refine ⟨inferInstance,total_connected H,inferInstance,inferInstance,inferInstance,
    ⟨S⟩,K3.irregularity ?_⟩
  exact K3.cousin S (MetricForm.kahler (fibration H).kahler) (no_differential H)

end ArchimedeanHeightPairing.Weierstrass
