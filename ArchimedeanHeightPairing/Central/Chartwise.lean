module

public import ArchimedeanHeightPairing.Central.Joint
import Mathlib.Tactic

/-!
# Chart description of central convergence

At each regular point it suffices to use a single trivialization.
The resulting convergence is locally uniform in every submersion
chart. This equivalence requires no elliptic equation.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem slice_continuous (hu : ContinuousOn u (reg D)) (hz : toLine z ∈ C.domain 0) :
    ContinuousAt (slice C u 0) z := by
  apply (hu _ (reg_p hz)).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(p_continuous hz).tendsto.comp
    (f := fun z => ((0:ℂ),z)) (tendsto_const_nhds.prodMk_nhds tendsto_id),?_⟩
  have ht : ContinuousAt (fun z => ((0:ℂ),toLine z)) z :=
    continuousAt_const.prodMk toLine.continuous.continuousAt
  exact (ht.eventually (C.chart.open_target.eventually_mem hz)).mono fun _ hz' => reg_p hz'

theorem moving_chart (hb : Tendsto b atTop (𝓝[≠] 0)) (hz : toLine z ∈ C.domain 0) :
    Tendsto (fun w : ℕ × ℂ => (w.1,p C (b w.1) w.2)) (atTop ×ˢ 𝓝 z)
      (moving D b (p C 0 z)) := by
  have h := (tendsto_nhdsWithin_iff.mp hb).1.comp
    (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝 z))
  refine tendsto_inf.mpr ⟨tendsto_fst.prodMk ((p_continuous hz).tendsto.comp
    (h.prodMk_nhds tendsto_snd)),tendsto_principal.mpr ?_⟩
  have ht := h.prodMk_nhds (toLine.continuous.continuousAt.tendsto.comp tendsto_snd)
  exact (ht.eventually (C.chart.open_target.eventually_mem hz)).mono fun _ hz' => level_p hz'

theorem Joint.chart (hu : Joint D b U u) (hb : Tendsto b atTop (𝓝[≠] 0))
    (C : Box E D.π 1) : TendstoLocallyUniformlyOn (samples C U b) (slice C u 0) atTop
      (toLine ⁻¹' C.domain 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have ht := (hu _ (reg_p hz)).comp (moving_chart hb hz)
  have hs := (slice_continuous (hu.continuous hb) hz).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z))
  exact ((hs.prodMk_nhds ht).mono_right (nhds_le_uniformity _)).mono_left
    (prod_mono le_rfl nhdsWithin_le_nhds)

theorem joint_iff_chart (hb : Tendsto b atTop (𝓝[≠] 0)) :
    Joint D b U u ↔ ∀ x ∈ reg D, ∃ C : Box E D.π 1,
      x ∈ C.chart.source ∧ ContinuousAt (slice C u 0) (coord C x) ∧
      ∃ S ∈ 𝓝 (coord C x), TendstoUniformlyOn (samples C U b) (slice C u 0) atTop S := by
  constructor
  · rintro h x ⟨he,C,hc⟩
    have hz := mem_coord hc he
    have ho : IsOpen (toLine ⁻¹' C.domain 0) :=
      C.chart.open_target.preimage (continuous_const.prodMk toLine.continuous)
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    exact ⟨C,hc,slice_continuous (h.continuous hb) hz,_,closedBall_mem_nhds _ hr,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
        (h.chart hb C) _ hs (isCompact_closedBall ..)⟩
  intro h x hx
  obtain ⟨C,hc,hf,S,hs,hu⟩ := h x hx
  have ht := moving_local hc hs hf hu
  rwa [slice,Function.comp_apply,recover hc hx.1] at ht

end ArchimedeanHeightPairing.Central
