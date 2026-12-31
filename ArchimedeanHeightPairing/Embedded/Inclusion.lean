module

public import ArchimedeanHeightPairing.Embedded.Atlas
import Mathlib.Tactic

/-!
# Holomorphic maps into an embedded surface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Embedded

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace Y] [ChartedSpace B Y] [TopologicalSpace Z] [ChartedSpace C Z]
    {S : Set X} {T : Set Y} {U : Set Z} {x : X} {f : X → Y} {g : Y → X}



namespace Induced

variable [ChartedSpace B S] (H : Induced A B S)

include H

theorem hol : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,A) ω (Subtype.val : S → X) := by
  intro a
  refine contMDiffAt_iff_source.mpr ?_
  exact ((H a).inverse _ ((chartAt B a).map_source (mem_chart_source _ _))).contMDiffWithinAt

theorem test {k : Z → S} {z : Z} (h : ContMDiffAt 𝓘(ℂ,C) 𝓘(ℂ,A) ω
    (Subtype.val ∘ k) z) : ContMDiffAt 𝓘(ℂ,C) 𝓘(ℂ,B) ω k z := by
  obtain ⟨u,hu,ha⟩ := (H (k z)).forward _ (mem_chart_source _ _)
  apply contMDiffAt_iff_target.mpr
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℂ,C) 𝓘(ℂ,B) ω (chartAt B (k z) ∘ k) z
  rw [hu]
  exact ha.comp (f := Subtype.val ∘ k) z h

theorem into_hol {k : Z → X} {z : Z} (a : S)
    (h : ContMDiffAt 𝓘(ℂ,C) 𝓘(ℂ,A) ω k z) (hs : ∀ᶠ w in 𝓝 z, k w ∈ S) :
    ContMDiffAt 𝓘(ℂ,C) 𝓘(ℂ,B) ω (into S a ∘ k) z :=
  H.test (h.congr_of_eventuallyEq (hs.mono fun _ hw => into_val hw))

theorem injective [IsManifold 𝓘(ℂ,B) ω S] (a : S) :
    Function.Injective (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,A) (Subtype.val : S → X) a) := by
  obtain ⟨u,hu,ha⟩ := (H a).forward _ (mem_chart_source _ _)
  have h := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℂ,B))
    (mem_extChartAt_source a)).injective
  change Function.Injective (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B a) a) at h
  rw [hu,mfderiv_comp _ (ha.mdifferentiableAt (by simp))
    ((H.hol a).mdifferentiableAt (by simp))] at h
  exact fun _ _ e => h (congrArg (mfderiv 𝓘(ℂ,A) 𝓘(ℂ,B) u a.val) e)

end Induced

open Polarization in
theorem projective {n : ℕ} {S : Set (CP n)} [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) ω S]
    (H : Induced (Fin n → ℂ) B S) :
    Background B (frames B (Subtype.val : S → CP n)) :=
  background H.hol H.injective

end ArchimedeanHeightPairing.Embedded
