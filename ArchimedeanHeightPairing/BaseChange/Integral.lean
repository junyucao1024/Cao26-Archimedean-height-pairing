module

public import ArchimedeanHeightPairing.BaseChange.Param
import Mathlib.Tactic

/-!
# Invariance of fibre integrals

The two fibre metrics can be unrelated. Each area weight cancels
with its own density in the product of the two.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {D' : Degeneration B Y 1}

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, B) ω Y]
    [T2Space X] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]

namespace FibreMap

variable {p : FibreMap D D' s t} {α : Form B Y} {β : Form E X}
    {a u : level D'.π t → ℝ} {b : level D.π s → ℝ}

theorem Pulls.patch (h : p.Pulls α β) (ha : IsDensity α D' t a)
    (hb : IsDensity β D s b) (G : MetricFibre D s) (G' : MetricFibre D' t)
    (hu : Continuous u) {q : Line → level D.π s} {V : Frame X} {W : Frame Y}
    {K : Set Line} (hk : MeasurableSet K) (hi : InjOn q K)
    (hq : ∀ z ∈ K, Param E q z)
    (hv : V ∈ D.frames) (hx : ∀ z ∈ K, (q z).val ∈ V.domain)
    (hw : W ∈ D'.frames) (hy : ∀ z ∈ K, (p.e (q z)).val ∈ W.domain) :
    (∫ x in q '' K, u (p.e x) * b x ∂G.volume) =
      ∫ y in p.e '' (q '' K), u y * a y ∂G'.volume := by
  let := G.atlas
  let := G.manifold
  let := G'.atlas
  let := G'.manifold
  have hq' : ∀ z ∈ K, Param B (p.e ∘ q) z := fun z hz => p.param (hq z hz)
  have hi' : InjOn (p.e ∘ q) K := p.e.injective.comp_injOn hi
  have hc : Continuous b := (hb.smooth G).continuous
  have hc' : Continuous a := (ha.smooth G').continuous
  rw [image_image]
  refine (patch_integral G hk hq hi hv hx ((hu.comp p.e.continuous).mul hc)).2.trans <|
    Eq.trans ?_ (patch_integral G' hk hq' hi' hw hy (hu.mul hc')).2.symm
  apply setIntegral_congr_fun hk
  intro z hz
  have he := h.weights ha hb (hq z hz) hv (hx z hz) hw (hy z hz)
  dsimp only [Function.comp_apply, Pi.mul_apply]
  linear_combination u (p.e (q z)) * he

theorem Pulls.integral (h : p.Pulls α β) (ha : IsDensity α D' t a)
    (hb : IsDensity β D s b) (G : MetricFibre D s) (G' : MetricFibre D' t)
    (hu : Continuous u) :
    (∫ x, u (p.e x) * b x ∂G.volume) = ∫ y, u y * a y ∂G'.volume := by
  classical
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G'.atlas
  let := G'.manifold
  let := G'.compact
  refine local_integral p.e (Poisson.integrable G.g ((hu.comp p.e.continuous).mul
    (hb.smooth G).continuous)) (Poisson.integrable G'.g (hu.mul (ha.smooth G').continuous)) ?_
  intro x
  let c := chartAt Line x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hq : Param E c.symm (c x) := G.realizes.param x
  obtain ⟨V, hv, hx'⟩ := D.kahler.cover x.val
  obtain ⟨W, hw, hy'⟩ := D'.kahler.cover (p.e x).val
  have ho : ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ Param E c.symm z ∧
      (c.symm z).val ∈ V.domain ∧ (p.e (c.symm z)).val ∈ W.domain := by
    rw [← c.left_inv hx] at hx' hy'
    exact (c.open_target.eventually_mem (c.map_source hx)).and ((param_near hq).and
      ((hq.1.continuousAt.eventually (V.isOpen.eventually_mem hx')).and
        ((p.param hq).1.continuousAt.eventually (W.isOpen.eventually_mem hy'))))
  obtain ⟨U, hs, hu', hxU⟩ := _root_.mem_nhds_iff.mp ho
  have ht : U ⊆ c.target := fun _ h' => (hs h').1
  have hopen := c.isOpen_image_symm_of_subset_target hu' ht
  refine ⟨_, hopen.mem_nhds ⟨_, hxU, c.left_inv hx⟩, hopen.measurableSet, ?_⟩
  intro S hS hm
  let K := U ∩ c.symm ⁻¹' S
  have hk : MeasurableSet K := by
    have hh := (c.continuousOn_symm.mono ht).measurable_piecewise
      (continuousOn_const (c := x)) hu'.measurableSet
    have he : K = U ∩ (U.piecewise c.symm (fun _ => x)) ⁻¹' S := by
      ext z
      by_cases hz : z ∈ U <;> simp [K, hz]
    exact he.symm ▸ hu'.measurableSet.inter (hh hm)
  have he : c.symm '' K = S := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hS hy
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  rw [← he]
  exact h.patch ha hb G G' hu hk (c.symm.injOn.mono (inter_subset_left.trans ht))
    (fun _ hz => (hs hz.1).2.1) hv (fun _ hz => (hs hz.1).2.2.1) hw
      (fun _ hz => (hs hz.1).2.2.2)

end FibreMap
end ArchimedeanHeightPairing
