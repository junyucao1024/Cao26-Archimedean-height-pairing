module

public import ArchimedeanHeightPairing.Fibre.Reparam
import Mathlib.Tactic

/-!
# Gluing signed changes of variables

A local identity on all measurable subsets gives a global identity.
We keep the integrability assumptions explicit. In particular this
argument does not require positivity of the densities.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ArchimedeanHeightPairing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
    {μ : Measure M} {ν : Measure N} {f : M → ℝ} {g : N → ℝ}

theorem local_integral [CompactSpace M] (e : M ≃ₜ N)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (h : ∀ x, ∃ U ∈ 𝓝 x, MeasurableSet U ∧ ∀ S ⊆ U, MeasurableSet S →
      (∫ x in S, f x ∂μ) = ∫ y in e '' S, g y ∂ν) :
    (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  let P (T : Set M) := ∃ U, T ⊆ U ∧ MeasurableSet U ∧ ∀ S ⊆ U, MeasurableSet S →
    (∫ x in S, f x ∂μ) = ∫ y in e '' S, g y ∂ν
  have hp : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, MeasurableSet.empty, ?_⟩
      intro S hs _
      simp [subset_empty_iff.mp hs]
    · rintro U V hs ⟨W, hw, h'⟩
      exact ⟨W, hs.trans hw, h'⟩
    · rintro U V ⟨U', hu, hm, h₁⟩ ⟨V', hv, hn, h₂⟩
      refine ⟨U' ∪ V', union_subset_union hu hv, hm.union hn, ?_⟩
      intro S hs hS
      have he : S = (S ∩ U') ∪ (S \ U') := (inter_union_sdiff S U').symm
      have hd : Disjoint (S ∩ U') (S \ U') :=
        disjoint_left.mpr fun _ h h' => h'.2 h.2
      have hv' : S \ U' ⊆ V' := fun _ h => (hs h.1).resolve_left h.2
      have hme : MeasurableSet (e '' (S \ U')) := e.measurableEmbedding.measurableSet_image'
        (hS.diff hm)
      rw [he, image_union, setIntegral_union hd (hS.diff hm) hf.integrableOn hf.integrableOn,
        setIntegral_union (disjoint_image_of_injective e.injective hd) hme hg.integrableOn
          hg.integrableOn, h₁ _ inter_subset_right (hS.inter hm), h₂ _ hv' (hS.diff hm)]
    intro x _
    obtain ⟨U, hu, hm, hh⟩ := h x
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, U, Subset.rfl, hm, hh⟩
  obtain ⟨_, hs, _, h'⟩ := hp
  simpa using h' univ hs MeasurableSet.univ

end ArchimedeanHeightPairing
