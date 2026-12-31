module

public import ArchimedeanHeightPairing.Fibration.Pairing
public import ArchimedeanHeightPairing.Horizontal.Equation
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic

/-!
# Nullity of the union of exceptional fibres

In a surface chart use one-variable isolated zeros on vertical slices.
The exceptional slices are themselves contained in the zero set of one
nonzero horizontal slice. This works for arbitrary multiplicities.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Current

theorem line_ae {S : Set ℂ} (hm : MeasurableSet S) (hc : IsPreconnected S)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f S) {z : ℂ} (hz : z ∈ S) (hn : f z ≠ 0) :
    ∀ᵐ w : ℂ ∂volume.restrict S, f w ≠ 0 :=
  ae_restrict_le_codiscreteWithin hm
    ((hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left (fun h => hn (h hz)))

theorem plane_ae {S T : Set ℂ} (hs : IsOpen S) (ht : IsOpen T) (hc : IsPreconnected S)
    (hd : IsPreconnected T) {g : Plane → ℂ} (hg : AnalyticOnNhd ℂ g (S ×ˢ T))
    (hn : ∃ z ∈ S ×ˢ T, g z ≠ 0) :
    ∀ᵐ w : Plane ∂volume.restrict (S ×ˢ T), g w ≠ 0 := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hne⟩ := hn
  have ha : AnalyticOnNhd ℂ (fun t => g (t,y)) S :=
    fun z hz => (hg (z,y) ⟨hz,hy⟩).comp (f := fun t => (t,y)) (x := z) ((contDiffAt_id (n := ω)).prodMk contDiffAt_const).analyticAt
  have hb (x : ℂ) (hx : x ∈ S) : AnalyticOnNhd ℂ (fun t => g (x,t)) T :=
    fun z hz => (hg (x,z) ⟨hx,hz⟩).comp (f := fun t => (x,t)) (x := z) ((contDiffAt_const (n := ω)).prodMk contDiffAt_id).analyticAt
  have hm := hg.continuousOn.isOpen_inter_preimage (hs.prod ht) (isOpen_ne (x := (0 : ℂ)))
  suffices h : ∀ᵐ z ∂(volume.restrict S).prod (volume.restrict T),
      z ∈ S ×ˢ T ∧ g z ≠ 0 by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    exact h.mono fun _ hz => hz.2
  apply (Measure.ae_prod_iff_ae_ae hm.measurableSet).mpr
  filter_upwards [ae_restrict_mem hs.measurableSet, line_ae hs.measurableSet hc ha hx hne]
    with x hx h
  filter_upwards [ae_restrict_mem ht.measurableSet, line_ae ht.measurableSet hd (hb x hx) hy h]
    with t ht h
  exact ⟨⟨hx,ht⟩,h⟩

end Current

namespace Fibration

variable [CompactSpace X] [T2Space B] (F : Fibration E X B)

theorem not_constant (x : X) (b : B) : ¬∀ᶠ y in 𝓝 x, F.π y = b := by
  intro h
  obtain ⟨c⟩ := F.chart b
  have hx : x ∈ c.region := show F.π x ∈ c.U by rw [h.self_of_nhds]; exact c.here
  apply Horizontal.nonconstant c.family ⟨x,hx⟩ 0
  filter_upwards [continuous_subtypeVal.continuousAt.eventually h] with y hy
  exact (congrArg c.z hy).trans c.center

end Fibration
end ArchimedeanHeightPairing
