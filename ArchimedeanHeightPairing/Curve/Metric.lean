module

public import ArchimedeanHeightPairing.Fibre.Param
public import ArchimedeanHeightPairing.FibreAnalysis.Fibre.GraphMetric
import PshLines.LeviForm
import Mathlib.Tactic

/-!
# A Kähler metric on a compact complex curve

On the normalization, the pullback of the original metric can vanish
identically on an exceptional component. Construct a new metric by
adding finitely many nonnegative local forms. Closedness in real
dimension two is automatic.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ContinuousAlternatingMap
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]

theorem closed (A : FormField Line M 2) : A.IsClosed := by
  have hd : Module.finrank ℝ Line = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [Line]
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  apply (A.extDeriv x).toAlternatingMap.map_linearDependent v
  intro h
  have he := h.fintype_card_le_finrank
  rw [hd, Fintype.card_fin] at he
  norm_num at he

theorem mul_smooth {A : FormField Line M 2} (ha : A.IsSmooth) {f : M → ℝ}
    (hf : Smooth 1 f) : FormField.IsSmooth (fun x => f x • A x) := by
  intro x
  let e := extChartAt 𝓘(ℝ, Line) x
  have he : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn
  have hh : FormField.chartRep (fun x => f x • A x) x =
      fun z => f (e.symm z) • A.chartRep x z := by
    funext z
    rw [FormField.chartRep, ContinuousAlternatingMap.compContinuousLinearMap_smul]
    rfl
  rw [hh]
  exact he.smul (ha x)

theorem coord_pos {x y : M} (hy : y ∈ (chartAt Line x).source) :
    (mddbar 1 (fun z => ‖chartAt Line x z‖ ^ 2) y).IsPositive := by
  let e := chartAt Line x
  let d := chartAt Line y
  let w := d y
  let F := e ∘ d.symm
  have hw : w ∈ d.target := d.map_source (mem_chart_source _ _)
  have h₀ : d.symm w = y := d.left_inv (mem_chart_source _ _)
  have he : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) ω e y :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy)
  have hd : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) ω d.symm w :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds hw)
  have hf : ContDiffAt ℂ ω F w := (he.comp_of_eq hd h₀).contDiffAt
  have hh : ContDiffAt ℂ ω (d ∘ e.symm) (F w) := by
    have ht : F w ∈ e.target := e.map_source (h₀.symm ▸ hy)
    have h : e.symm (F w) ∈ d.source := by
      change e.symm (e (d.symm w)) ∈ _
      rw [h₀, e.left_inv hy]
      exact mem_chart_source _ _
    have h₁ : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) ω d (e.symm (F w)) :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds h)
    exact (h₁.comp _ (contMDiffOn_chart_symm.contMDiffAt
      (e.open_target.mem_nhds ht))).contDiffAt
  have hleft : (d ∘ e.symm) ∘ F =ᶠ[𝓝 w] id := by
    filter_upwards [d.open_target.eventually_mem hw,
      hd.continuousAt.eventually (e.open_source.eventually_mem (show d.symm w ∈ e.source by
        rwa [h₀]))] with z hz hz'
    simp only [F, Function.comp_apply, e.left_inv hz', d.right_inv hz, id_eq]
  have hi : Function.Injective (fderiv ℂ F w) := by
    have h := hleft.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (hh.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      fderiv_id] at h
    exact Function.LeftInverse.injective (g := fderiv ℂ (d ∘ e.symm) (F w))
      fun v => congrArg (fun L => L v) h
  let ρ := fun z : Line => ‖z‖ ^ 2
  have hρ : ContDiffAt ℝ 2 ρ (F w) := (contDiff_norm_sq ℝ).contDiffAt
  have h₂ := hf.of_le (m := 2) (by simp)
  have h₃ := hρ.comp w (h₂.restrict_scalars ℝ)
  change (ddbar (ρ ∘ F) w).IsPositive
  refine ⟨isOneOne_ddbar h₃, fun v hv => ?_⟩
  rw [ddbar_eval h₃, levi_comp hρ h₂]
  apply half_pos
  have h := PshLines.leviForm_norm_sq_pos (F w) (v := fderiv ℂ F w v)
    (fun h => hv (hi (h.trans (_root_.map_zero _).symm)))
  rw [PshLines.leviForm, PshLines.realHessian_eq_fderiv, PshLines.realHessian_eq_fderiv] at h
  simpa only [zero_mul] using! (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h

variable [CompactSpace M] [T2Space M]

/-- Nonnegative everywhere, positive near the chosen point. -/
theorem local_form (x : M) :
    ∃ A : FormField Line M 2, A.IsSmooth ∧ A.IsNonneg ∧
      ∀ᶠ y in 𝓝 x, (A y).IsPositive := by
  let e := chartAt Line x
  let u := fun z => ‖e z‖ ^ 2
  have hx : x ∈ e.source := mem_chart_source _ _
  have hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Line) 𝓘(ℝ) ∞ u y := by
    filter_upwards [e.open_source.eventually_mem hx] with y hy
    exact (contDiff_norm_sq ℝ).comp_contMDiffAt
      (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy))
  obtain ⟨f, hf, he⟩ := extend_smooth_germ hu
  have hp : ∀ᶠ y in 𝓝 x, (mddbar 1 f y).IsPositive := by
    filter_upwards [he.eventuallyEq_nhds, e.open_source.eventually_mem hx] with y hy hy'
    rw [mddbar_congr hy]
    exact coord_pos hy'
  obtain ⟨U, hs, ho, hm⟩ := mem_nhds_iff.mp hp
  have hd : Disjoint Uᶜ {x} := disjoint_singleton_right.mpr (not_not.mpr hm)
  obtain ⟨χ, h0, h1, hc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Line) (n := ⊤) ho.isClosed_compl isClosed_singleton hd
  refine ⟨fun y => χ y • mddbar 1 f y, mul_smooth (isSmooth_mddbar hf) χ.contMDiff, ?_, ?_⟩
  · intro y
    dsimp only
    by_cases h : χ y = 0
    · rw [h, zero_smul]
      exact ⟨isOneOne_zero, fun _ => le_rfl⟩
    have hy : y ∈ U := by
      by_contra hn
      exact h ((h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hn))).self_of_nhds)
    exact ((hs hy).smul (lt_of_le_of_ne (hc y).1 (Ne.symm h))).isNonneg
  · filter_upwards [hp, h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with y hy hy'
    rwa [hy', one_smul]

theorem metric (M : Type*) [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [CompactSpace M] [T2Space M] : Nonempty (KahlerForm 1 M) := by
  let p := fun U : Set M => ∃ A : FormField Line M 2, A.IsSmooth ∧
    A.IsNonneg ∧ ∀ y ∈ U, (A y).IsPositive
  have h : p univ := by
    refine isCompact_univ.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨0, FormField.isSmooth_zero, fun _ => ⟨isOneOne_zero, fun _ => le_rfl⟩,
        fun _ h => (notMem_empty _ h).elim⟩
    · rintro U V h ⟨A, ha, hn, hp⟩
      exact ⟨A, ha, hn, fun _ hy => hp _ (h hy)⟩
    · rintro U V ⟨A, ha, hn, hp⟩ ⟨C, hc, hd, hh⟩
      refine ⟨A + C, ha.add hc, fun y => ⟨(hn y).1.add (hd y).1,
        fun v => add_nonneg ((hn y).2 v) ((hd y).2 v)⟩, fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact (hp y hy).add_isNonneg (hd y)
      · rw [add_comm]
        exact (hh y hy).add_isNonneg (hn y)
    · intro x _
      obtain ⟨A, ha, hn, hp⟩ := local_form x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hp, A, ha, hn, fun _ h => h⟩
  obtain ⟨A, ha, _, hp⟩ := h
  exact ⟨⟨A, ha, fun x => hp x (mem_univ x), closed A⟩⟩

end ArchimedeanHeightPairing.Curve
