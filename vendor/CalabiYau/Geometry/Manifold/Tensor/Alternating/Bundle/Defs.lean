-- Adapted for Lean 4.37.1. See vendor-licenses/calabiyau/SOURCE.txt.
-- Extracted from https://github.com/qinz1yang/differential-geometry.git @ 7a48598d35109aa99d1cc678e2724c213cdf4ff3: DifferentialGeometry/Tensor/Alternating/Bundle/Defs.lean
-- Locally modified.
/-
Copyright © 2023 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth
Coauthors: Jack McCarthy
-/
module
public import CalabiYau.Geometry.Manifold.Tensor.Alternating.Composition
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle

@[expose] public section


noncomputable section

open Bundle Set ContinuousAlternatingMap

section defs

variable (𝕜 : Type*) [CommSemiring 𝕜] (ι : Type*) [Fintype ι]
variable {B : Type*}

protected abbrev Bundle.continuousAlternatingMap (_F₁ : Type*) (E₁ : B → Type*)
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    (_F₂ : Type*) (E₂ : B → Type*) [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [∀ x, TopologicalSpace (E₂ x)] (x : B) : Type _ :=
  E₁ x [⋀^ι]→L[𝕜] E₂ x

notation3 "⋀^" ι "⟮" 𝕜 "; " F₁ ", " E₁ "; " F₂ ", " E₂ "⟯" =>
  Bundle.continuousAlternatingMap 𝕜 ι F₁ E₁ F₂ E₂

end defs

-- Mathlib 4.37 supplies the coordinate-change theorem and both smooth bundle instances.
notation "𝒜⟮" 𝕜 "," ι ";" F₁ "," E₁ ";" F₂ "," E₂ "⟯" =>
  Bundle.TotalSpace (F₁ [⋀^ι]→L[𝕜] F₂) ⋀^ι⟮𝕜; F₁, E₁; F₂, E₂⟯

namespace ContinuousAlternatingMap

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end ContinuousAlternatingMap

open scoped Topology Manifold ContDiff

noncomputable section charted

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {m : ℕ}

open Bundle Set Function Filter
namespace CalabiYau

@[instance_reducible]
def seminormedAddCommGroupTangentSpace (x : M) : SeminormedAddCommGroup (TangentSpace IM x) :=
  inferInstanceAs (SeminormedAddCommGroup EM)

attribute [local instance] seminormedAddCommGroupTangentSpace

@[instance_reducible]
def normedAddCommGroupTangentSpace (x : M) : NormedAddCommGroup (TangentSpace IM x) :=
  inferInstanceAs (NormedAddCommGroup EM)

attribute [local instance] normedAddCommGroupTangentSpace

@[instance_reducible]
def normedSpaceTangentSpace (x : M) : NormedSpace ℝ (TangentSpace IM x) :=
  inferInstanceAs (NormedSpace ℝ EM)

attribute [local instance] normedSpaceTangentSpace

lemma continuousAlternatingMap_trivializationAt_apply (m : ℕ) (x₀ x : M)
    (L : Bundle.continuousAlternatingMap ℝ (Fin m) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ) x) :
    (trivializationAt (EM [⋀^Fin m]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin m) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀ ⟨x, L⟩).2 =
      L.compContinuousLinearMap ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  ext v
  simp [ContinuousAlternatingMap.inCoordinates]

end CalabiYau

instance ChartedSpace.alternatingBundle : ChartedSpace (ModelProd HM (EM [⋀^Fin m]→L[ℝ] ℝ))
    𝒜⟮ℝ,Fin m;EM,TangentSpace IM;ℝ,Bundle.Trivial M ℝ⟯ := inferInstance

end charted

noncomputable section curryBundle

open Bundle Set
open scoped Manifold ContDiff Topology

namespace ContinuousAlternatingMap

universe uE uH uM uF uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)]
variable [∀ x, NormedSpace ℝ (V x)]
variable [totalSpaceTopology : TopologicalSpace (TotalSpace F V)]
variable [fiberBundle : FiberBundle F V]
variable [vectorBundle : VectorBundle ℝ F V]
variable [smoothVectorBundle : ContMDiffVectorBundle ∞ F V I]

private theorem trivializationAt_apply
    (m : ℕ) (x₀ x : M)
    (L : Bundle.continuousAlternatingMap ℝ (Fin m) F V ℝ
      (Bundle.Trivial M ℝ) x) :
    (trivializationAt (F [⋀^Fin m]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin m) F V ℝ
        (Bundle.Trivial M ℝ)) x₀ ⟨x, L⟩).2 =
      L.compContinuousLinearMap ((trivializationAt F V x₀).symmL ℝ x) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  ext v
  simp [ContinuousAlternatingMap.inCoordinates]

noncomputable local instance curryTopology (m : ℕ) :
    TopologicalSpace (TotalSpace
      (F →L[ℝ] F [⋀^Fin m]→L[ℝ] ℝ)
      (fun x : M => V x →L[ℝ] V x [⋀^Fin m]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    F V (F [⋀^Fin m]→L[ℝ] ℝ)
      (fun x : M => V x [⋀^Fin m]→L[ℝ] ℝ)

noncomputable local instance curryFiber (m : ℕ) :
    FiberBundle (F →L[ℝ] F [⋀^Fin m]→L[ℝ] ℝ)
      (fun x : M => V x →L[ℝ] V x [⋀^Fin m]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    F V (F [⋀^Fin m]→L[ℝ] ℝ)
      (fun x : M => V x [⋀^Fin m]→L[ℝ] ℝ)

end ContinuousAlternatingMap

end curryBundle
