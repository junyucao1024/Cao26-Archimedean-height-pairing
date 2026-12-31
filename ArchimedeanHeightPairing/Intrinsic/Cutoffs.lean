module

public import ArchimedeanHeightPairing.Strict.Characterization
public import ArchimedeanHeightPairing.Fibre.Weight
public import ArchimedeanHeightPairing.Surface.Cutoff
import ArchimedeanHeightPairing.FibreAnalysis.Green.Volume
import Mathlib.Tactic

/-!
# Separating one irreducible component

The cutoffs vanish on all the other components. On the normalization
of the chosen component they approach one except at finitely many points.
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

namespace Irreducible

variable (C : Irreducible D)

@[expose] def others : Set X := ⋃ T : {T : Irreducible D // T ≠ C}, T.val.val

@[expose] def Separates (χ : ℕ → X → ℝ) : Prop :=
  (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ n)) ∧
  (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
  (∀ n x, x ∈ others C → χ n x = 0) ∧
  ∀ x ∈ C.val, x ∉ others C → ∀ᶠ n in atTop, χ n x = 1

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X] in
theorem closed : IsClosed C.val :=
  (analytic_iff.mp (mem_components_iff.mp C.property).1.1).2.1

omit [SecondCountableTopology X] [T2Space X] in
theorem closed_others : IsClosed (others C) :=
  isClosed_iUnion_of_finite fun T => closed T.val

theorem separates : ∃ χ, Separates C χ := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : SigmaCompactSpace X := inferInstance
  let : IsManifold 𝓘(ℝ, E) ∞ X :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω X)).of_le (by simp)
  let U : TopologicalSpace.Opens X := ⟨(others C)ᶜ, (closed_others C).isOpen_compl⟩
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice U
  have h (n) := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    (closed_others C) ((K.isCompact n).image continuous_subtypeVal).isClosed
    (disjoint_left.mpr fun _ hx ⟨p, _, he⟩ => p.property (he.symm ▸ hx))
  choose χ hz ho hh using h
  refine ⟨fun n => χ n, fun n => (χ n).contMDiff, hh, fun n x hx =>
    ((hz n).filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, fun x _ hx => ?_⟩
  obtain ⟨m, hm⟩ := K.exists_mem ⟨x,hx⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ((ho n).filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ (K.subset hn hm)))).self_of_nhds

end Irreducible

namespace Branches

variable (A) (C : Irreducible D)

omit [SecondCountableTopology X] in
theorem other_preimage :
    (A.curve (A.strictTransform C) ⁻¹' Irreducible.others C).Finite := by
  rw [Irreducible.others, preimage_iUnion]
  refine finite_iUnion fun T => (Curve.preimage_or_all (A.curve_hol _)
    (mem_components_iff.mp T.val.property).1.1).resolve_right fun h => ?_
  change A.support (A.strictTransform C) ⊆ T.val.val at h
  rw [A.strictTransform_image] at h
  exact T.property (Subtype.ext ((mem_components_iff.mp C.property).2 _
      (mem_components_iff.mp T.val.property).1 h))

omit [SecondCountableTopology X] in
theorem eventually_one {χ : ℕ → X → ℝ} (h : Irreducible.Separates C χ) :
    ∀ᵐ z ∂(A.metric (A.strictTransform C)).volume,
      ∀ᶠ n in atTop, χ n (A.curve (A.strictTransform C) z) = 1 := by
  let : NullSingletonClass (A.metric (A.strictTransform C)).volume :=
    ⟨Green.volume_singleton _ one_pos⟩
  apply ae_iff.mpr
  refine measure_mono_null (fun z hz => ?_) ((A.other_preimage C).measure_zero _)
  exact by_contra fun hn => hz (h.2.2.2 _ (A.strictTransform_image C ▸
    (show A.curve (A.strictTransform C) z ∈ A.support (A.strictTransform C) from mem_range_self _)) hn)

end Branches
end ArchimedeanHeightPairing
