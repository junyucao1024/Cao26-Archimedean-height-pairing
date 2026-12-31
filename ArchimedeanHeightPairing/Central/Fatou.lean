module

public import ArchimedeanHeightPairing.Central.Lower
import Mathlib.Tactic

/-!
# Fatou's inequality for the degenerating volume measures

We only need convergence against smooth test functions. For each
compact subset of the regular locus the smooth minorants converge
uniformly there. Ordinary Fatou on the fixed central measure then
allows concentration of energy at the missing points.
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

theorem fatou_real {M : Type*} [MeasurableSpace M] {ν : Measure M}
    {f : ℕ → M → ℝ} {v : M → ℝ} {L : ℝ} (hi : ∀ n, Integrable (f n) ν)
    (hm : ∀ n, Measurable (f n)) (hn : ∀ n x, 0 ≤ f n x)
    (hl : ∀ n, (∫ x, f n x ∂ν) ≤ L)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Integrable v ν ∧ (∫ x, v x ∂ν) ≤ L := by
  have h0 : 0 ≤ L := (integral_nonneg (hn 0)).trans (hl 0)
  have hv : 0 ≤ᵐ[ν] v := ht.mono fun x hx =>
    ge_of_tendsto hx (Eventually.of_forall fun n => hn n x)
  have he : (∫⁻ x, ENNReal.ofReal (v x) ∂ν) ≤ ENNReal.ofReal L := by
    apply le_trans _ ((lintegral_liminf_le (μ := ν) (u := atTop) (f := fun n x =>
      ENNReal.ofReal (f n x)) (fun n => (hm n).ennreal_ofReal)).trans
        (liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently))
    · exact lintegral_mono_ae (ht.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.ge)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hl n)
  have h : Integrable v ν := ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) ht,
    (hasFiniteIntegral_iff_ofReal hv).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h hv] at he
  exact ⟨h,(ENNReal.ofReal_le_ofReal_iff h0).mp he⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {L : ℝ}

@[expose] def mean (D : Degeneration E X 1) (U : X → ℝ) (s : ℂ) :=
  ∫ x : level D.π s, U x.val ∂Fibre.μ D s

structure Volume (D : Degeneration E X 1) (ν : Measure X) : Prop where
  finite : IsFiniteMeasure ν
  regular : ∀ᵐ x ∂ν, x ∈ reg D
  smooth : ∀ χ : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ χ →
    Tendsto (mean D χ) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, χ x ∂ν))

theorem moving_integrable (ht : t ≠ 0) (ht' : ‖t‖ < 1)
    (hc : Continuous (U ∘ (Subtype.val : level D.π t → X))) :
    Integrable (U ∘ Subtype.val) (Fibre.μ D t) := by
  obtain ⟨G⟩ := D.metric ht ht'
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Fibre.μ_eq D G ht]
  exact Poisson.integrable G.g hc

theorem eventually_regular (hb : Tendsto b atTop (𝓝[≠] 0)) :
    ∀ᶠ n in atTop, b n ≠ 0 ∧ ‖b n‖ < 1 :=
  hb.eventually (p := fun z => z ≠ 0 ∧ ‖z‖ < 1) (by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0:ℂ) zero_lt_one)] with s hs ht
    exact ⟨hs,mem_ball_zero_iff.mp ht⟩)

namespace Volume

variable (H : Volume D ν)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem integrable (H : Volume D ν) {f : X → ℝ} (hf : Continuous f) : Integrable f ν := by
  let := H.finite
  have he : ν.restrict (level D.π 0) = ν :=
    Measure.restrict_eq_self_of_ae_mem (H.regular.mono fun _ hx => hx.1)
  rw [← he]
  exact ContinuousOn.integrableOn_compact (D.compact (by simp)) hf.continuousOn

variable [SecondCountableTopology X]

include H in
theorem fatou (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hn : ∀ᶠ n in atTop, ∀ y, D.π y = b n → 0 ≤ U y)
    (hl : ∃ᶠ n in atTop, mean D U (b n) ≤ L) :
    Integrable u ν ∧ (∫ x, u x ∂ν) ≤ L := by
  obtain ⟨K,hK,hm⟩ := exhaustion D
  choose f hf hpos hnear hle using fun n =>
    smooth_lower hb hu hn (hK n).1 (hK n).2 (by positivity : 0 < (1:ℝ)/(n+1))
  refine fatou_real (fun n => H.integrable (hf n).continuous)
    (fun n => (hf n).continuous.measurable) hpos (fun n => ?_) ?_
  · apply le_of_tendsto_of_frequently ((H.smooth _ (hf n)).comp hb)
    apply (hl.and_eventually ((hle n).and (hc.and (eventually_regular hb)))).mono
    rintro m ⟨hl',hh,hc',hs,hs'⟩
    exact (integral_mono (moving_integrable (D := D) hs hs'
      (U := f n) ((hf n).continuous.comp continuous_subtypeVal))
        (moving_integrable hs hs' hc') (fun x => hh _ x.property)).trans hl'
  filter_upwards [H.regular] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm x hx,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with n hk hn
  rw [Real.dist_eq]
  exact (hnear n x hk).trans_lt hn

end Volume

end ArchimedeanHeightPairing.Central
