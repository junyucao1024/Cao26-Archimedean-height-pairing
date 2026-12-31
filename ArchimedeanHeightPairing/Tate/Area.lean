module

public import ArchimedeanHeightPairing.Fibre.Measurable
import Mathlib.Tactic

/-!
# Integration in a fundamental domain crossing several metric charts
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {D : Degeneration E X 1} {s : ℂ}
    {p : ℂ → level D.π s} {K S : Set ℂ}

/-- The chart need only be one-to-one on the measurable part used for integration.
The support of the metric need not be contained in a single potential chart. -/
theorem integrate (G : MetricFibre D s) (hK : IsCompact K) (hS : MeasurableSet S)
    (hsub : S ⊆ K) (hp : ∀ z ∈ K, Disc E p z) (hinj : InjOn p S)
    {f : level D.π s → ℝ} (hf : Continuous f) {g : ℂ → ℝ}
    (he : ∀ z ∈ S, ∀ V ∈ D.frames, (p z).val ∈ V.domain → areaFactor V p z * f (p z) = g z) :
    MeasurableSet (p '' S) ∧ IntegrableOn g S ∧
      (∫ x in p '' S, f x ∂G.volume) = ∫ z in S, g z := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hi : Integrable f G.volume := hf.integrable_of_hasCompactSupport (μ := G.g.volume)
    (HasCompactSupport.of_compactSpace _)
  let good := fun B : Set ℂ => MeasurableSet (p '' B) ∧ IntegrableOn g B ∧
    (∫ x in p '' B, f x ∂G.volume) = ∫ z in B, g z
  have add (A B : Set ℂ) (ha : A ⊆ S) (hb : B ⊆ S) (hm : MeasurableSet B)
      (hd : Disjoint A B) (hu : good A) (hv : good B) : good (A ∪ B) := by
    have hd' : Disjoint (p '' A) (p '' B) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← hinj.image_inter ha hb, hd.inter_eq, Set.image_empty]
    unfold good
    rw [image_union, setIntegral_union hd hm hu.2.1 hv.2.1,
      setIntegral_union hd' hv.1 hi.integrableOn hi.integrableOn, hu.2.2,hv.2.2]
    exact ⟨hu.1.union hv.1,hu.2.1.union hv.2.1,rfl⟩
  let ok := fun L : Set ℂ => ∃ U : Set ℂ, IsOpen U ∧ L ⊆ U ∧
    ∀ B, MeasurableSet B → B ⊆ S → B ⊆ U → good B
  suffices h : ok K by
    obtain ⟨U,_,hk,hh⟩ := h
    exact hh S hS Subset.rfl (hsub.trans hk)
  apply hK.induction_on (p := ok)
  · refine ⟨∅,isOpen_empty,Subset.rfl,?_⟩
    intro B _ _ h
    rw [subset_empty_iff.mp h]
    simp [good]
  · rintro A B h ⟨U,hu,hk,hh⟩
    exact ⟨U,hu,h.trans hk,hh⟩
  · rintro L M ⟨U,hu,hL,h₁⟩ ⟨V,hv,hM,h₂⟩
    refine ⟨U ∪ V,hu.union hv,union_subset_union hL hM,?_⟩
    intro B hm hb h
    have ht : B \ U ⊆ V := fun z hz => (h hz.1).resolve_left hz.2
    have hg := h₁ (B ∩ U) (hm.inter hu.measurableSet) (inter_subset_left.trans hb)
      inter_subset_right
    have hg' := h₂ (B \ U) (hm.diff hu.measurableSet) (sdiff_subset.trans hb) ht
    have ha := add _ _ (inter_subset_left.trans hb) (sdiff_subset.trans hb)
      (hm.diff hu.measurableSet) (disjoint_sdiff_self_right.mono_left inter_subset_right) hg hg'
    rwa [inter_union_sdiff] at ha
  · intro z hz
    obtain ⟨V,hv,hx⟩ := D.kahler.cover (p z).val
    have hh := (hp z hz).1.continuousAt.eventually (V.isOpen.eventually_mem hx)
    obtain ⟨U,hu,ho,hm⟩ := _root_.mem_nhds_iff.mp hh
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm),U,ho,Subset.rfl,?_⟩
    intro B hB hb hn
    exact disc_integral G hB (fun _ hy => hp _ (hsub (hb hy))) (hinj.mono hb)
      hv (fun _ hy => hu (hn hy)) hf (fun _ hy => he _ (hb hy) _ hv (hu (hn hy)))

end ArchimedeanHeightPairing.Tate
