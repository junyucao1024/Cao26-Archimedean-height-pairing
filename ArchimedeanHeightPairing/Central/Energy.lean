module

public import ArchimedeanHeightPairing.Central.Joint
import Mathlib.Tactic

/-!
# The central Dirichlet integrand

Convergence of the two partial derivatives and the positive chart
Jacobian give a well-defined density in the limit. Its coordinate
identity holds pointwise in every regular chart.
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

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem moving_coord {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {K : Set ℂ}
    (hc : x ∈ C.chart.source) (hk : K ∈ 𝓝 (coord C x)) (hg : ContinuousAt g (coord C x))
    (ht : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun w => f w.1 (coord C w.2)) (moving D b x) (𝓝 (g (coord C x))) := by
  have hz := (coord_hol hc).continuousAt.tendsto.comp (moving_snd (D := D) (b := b))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := half_pos hε
  filter_upwards [hz.eventually hk,Metric.tendsto_nhds.mp (hg.tendsto.comp hz) _ he,
    moving_fst.eventually (Metric.tendstoUniformlyOn_iff.mp ht _ he)] with w hs hd hu
  exact (dist_triangle _ (g (coord C w.2)) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt (hu _ hs)) hd).trans_eq (add_halves ε))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem moving_pair (hb : Tendsto b atTop (𝓝[≠] 0)) (hc : x ∈ C.chart.source) :
    Tendsto (fun w => (b w.1,coord C w.2)) (moving D b x) (𝓝 (0,coord C x)) :=
  ((tendsto_nhdsWithin_iff.mp hb).1.comp moving_fst).prodMk_nhds
    ((coord_hol hc).continuousAt.tendsto.comp moving_snd)

@[expose] def Differential (D : Degeneration E X 1) (u e : X → ℝ) : Prop :=
  ∀ (C : Box E D.π 1) (V : Frame X), V ∈ D.frames → ∀ z, Valid C V 0 z →
    area C V 0 z * e (p C 0 z) = grad (slice C u 0) z

variable [T2Space X] [MeasurableSpace X]
    (h : Hypotheses D U T) (hb : Tendsto b atTop (𝓝[≠] 0))
    (hu : LocalLimit D b U T u)
include h hb hu

theorem differential_at (hc : x ∈ C.chart.source) (hx : D.π x = 0)
    (hv : V ∈ D.frames) (hm : x ∈ V.domain) :
    Tendsto (action D U T ∘ Prod.snd) (moving D b x)
      (𝓝 (grad (slice C u 0) (coord C x) / area C V 0 (coord C x))) := by
  have hc' := Valid.coord hc hx hm
  obtain ⟨r,hr,_,hd,hl,_⟩ := hu C V hv _ hc'
  have hh := hd _ (mem_closedBall_self hr.le)
  have ht (i) := moving_coord (b := b) hc (closedBall_mem_nhds _ hr)
    (g := Interior.D i (slice C u 0)) ((hh.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const) ((hl (1/2) (by norm_num) (by norm_num)).der i)
  have hg := ((ht 0).pow 2).add ((ht 1).pow 2)
  have hp := moving_pair hb hc
  have ha := (hc'.continuous hv).tendsto.comp hp
  obtain ⟨_,hL⟩ := h.bounds
  apply (hg.div ha (hc'.pos hv).ne').congr'
  filter_upwards [hp.eventually hc'.near,moving_snd.eventually
    (C.chart.open_source.eventually_mem hc),moving_eq,
    moving_fst.eventually (hb.eventually hL)] with w hw hs he hl
  change grad (slice C U (b w.1)) (coord C w.2) / area C V (b w.1) (coord C w.2) = _
  rw [← hl.grad_formula hw hv,recover hs he,mul_div_cancel_left₀ _ (hw.pos hv).ne']
  rfl

theorem differential : ∃ e, Joint D b (action D U T) e ∧ Differential D u e ∧
    ∀ x ∉ reg D, e x = 0 := by
  obtain ⟨e,he,hz⟩ := Joint.of_local (D := D) (b := b) (v := action D U T) (by
    rintro x ⟨hx,C,hc⟩
    obtain ⟨_,hv,hm⟩ := D.kahler.cover x
    exact ⟨_,differential_at h hb hu hc hx hv hm⟩)
  refine ⟨e,he,?_,hz⟩
  intro C V hv z hz
  let := moving_neBot hb (reg_p hz.1)
  have hh := differential_at h hb hu (C.chart.map_target hz.1) (level_p hz.1) hv hz.2
  change Tendsto _ _ (𝓝 (grad (slice C u 0) (coord C (p C 0 z)) /
    area C V 0 (coord C (p C 0 z)))) at hh
  rw [coord_p hz.1] at hh
  rw [tendsto_nhds_unique (he _ (reg_p hz.1)) hh,mul_div_cancel₀ _ (hz.pos hv).ne']

end ArchimedeanHeightPairing.Central
