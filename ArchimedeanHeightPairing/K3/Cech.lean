module

public import ArchimedeanHeightPairing.K3.Cousin
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Cech.Splitting
public import TauCeti.Topology.Sheaves.Cech.Pushforward
import Mathlib.Tactic

/-!
# Vanishing of first Čech cohomology of the holomorphic structure sheaf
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


theorem difference {U : PointOpenCover X} (c : CechOne.cocycles₁ (𝒪ₓ).obj U.opens)
    {g : X → X → ℂ}
    (hg : ∀ i j (x : X) (hi : x ∈ U.opens i) (hj : x ∈ U.opens j),
      c.val i j ⟨x,hi,hj⟩ = g j x - g i x)
    {x i j : X} (hi : x ∈ U.opens i) (hj : x ∈ U.opens j) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (g j - g i) x := by
  let V := U.opens i ⊓ U.opens j
  have hx : x ∈ V := ⟨hi,hj⟩
  have hf := (holomorphicStructureSheafModules.contMDiff (c.val i j) ⟨x,hx⟩).extend_subtypeVal 0
  apply hf.congr_of_eventuallyEq
  filter_upwards [V.isOpen.eventually_mem hx] with y hy
  exact (hg i j y hy.1 hy.2).symm.trans
    (Subtype.val_injective.extend_apply _ _ (⟨y,hy⟩ : V)).symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ω X] [T2Space X] [CompactSpace X]

theorem kill (hc : Cousin E X) (U : PointOpenCover X)
    (c : CechOne.cocycles₁ (𝒪ₓ).obj U.opens) :
    CechOne.toHomology (𝒪ₓ).obj U.opens c = 0 := by
  let : IsManifold ((𝓘(ℂ,E)).restrictScalars ℝ) ∞ X := by
    rw [modelWithCornersSelf_restrictScalars]
    infer_instance
  obtain ⟨S,hS,he⟩ := IsOpenCover.exists_linear_contMDiffOn_splitting
    (I := 𝓘(ℂ,E)) (X := X) U.isOpenCover
  simp only [modelWithCornersSelf_restrictScalars] at hS
  have hs (x : X) : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (S c x) y ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (S c y - S c x) y := by
    filter_upwards [(U.opens x).isOpen.eventually_mem (U.mem_opens x)] with y hy
    exact ⟨(hS c x).contMDiffAt ((U.opens x).isOpen.mem_nhds hy),
      difference c (he c) hy (U.mem_opens y)⟩
  obtain ⟨u,hu⟩ := hc _ hs
  refine holomorphicStructureSheafModules.toHomology_eq_zero_of_contMDiffOn_sub c (he c) u ?_
  intro i x hi
  have hd := difference c (he c) (U.mem_opens x) hi
  have h := hd.add (hu x)
  rw [sub_add_sub_cancel] at h
  exact h.contMDiffWithinAt

theorem cech_zero (hc : Cousin E X) :
    IsZero ((Topology.cechCohomology (TopCat.of X) (ModuleCat ℂ) 1).obj (𝒪ₓ).obj) := by
  refine isZero_cechCohomology_one_of_forall_exists_d₀₁_eq (𝒪ₓ).obj ?_
  intro U c h
  exact (CechOne.toHomology_eq_zero_iff _ U.opens ⟨c,h⟩).mp (kill hc U ⟨c,h⟩)

end ArchimedeanHeightPairing.K3
