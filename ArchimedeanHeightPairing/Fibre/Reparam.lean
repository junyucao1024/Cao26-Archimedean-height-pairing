module

public import ArchimedeanHeightPairing.Fibre.Disc
import Mathlib.Tactic

/-!
# A reference disc through every point

These results permit a smooth form on a modification to be measured
using the original fibre metric, with no ambient metric on the
modification.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {π : X → ℂ} {s : ℂ} {z : ℂ}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem param_disc {q : Line → level π s} (h : Param E q (toLine z)) :
    Disc E (q ∘ toLine) z := by
  obtain ⟨hf, r, hr, he⟩ := h
  refine ⟨hf.comp (f := toLine) z toLine_analytic.contDiffAt.contMDiffAt,
    toLine.symm ∘ r, fromLine_analytic.contDiffAt.contMDiffAt.comp _ hr, ?_⟩
  filter_upwards [toLine.continuous.continuousAt.eventually he] with w hw
  exact (congrArg toLine.symm hw).trans (toLine.symm_apply_apply w)

theorem disc_near {q : ℂ → level π s} (h : Disc E q z) :
    ∀ᶠ w in 𝓝 z, Disc E q w := by
  obtain ⟨hf, r, hr, he⟩ := h
  filter_upwards [holomorphic_near hf, hf.continuousAt.eventually (holomorphic_near hr),
    he.eventuallyEq_nhds] with w h h' he'
  exact ⟨h, r, h', he'⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem disc_through (G : MetricFibre D s) (x : level D.π s) :
    ∃ (p : ℂ → level D.π s) (w : ℂ), Disc E p w ∧ p w = x ∧
      ∀ q : ℂ → level D.π s, ∀ z : ℂ, Disc E q z → q z = x →
        ∃ f : ℂ → ℂ, ContDiffAt ℂ ω f z ∧ f z = w ∧ p ∘ f =ᶠ[𝓝 z] q := by
  obtain ⟨p, w, hp, hw, h⟩ := through G x
  obtain ⟨t, rfl⟩ := toLine.surjective w
  refine ⟨p ∘ toLine, t, param_disc hp, hw, ?_⟩
  intro q z hq hz
  obtain ⟨f, hf, he, h'⟩ := h (liftLine q) (toLine z) hq.param (by rwa [liftLine_apply])
  refine ⟨toLine.symm ∘ f ∘ toLine, fromLine_analytic.contDiffAt.comp _
    (hf.comp z toLine_analytic.contDiffAt), ?_, ?_⟩
  · simp only [Function.comp_apply, he, LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [toLine.continuous.continuousAt.eventually h'] with y hy
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  exact hy.trans (liftLine_apply q y)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem smooth_of_disc (G : MetricFibre D s) {u : level D.π s → ℝ}
    (hu : ∀ q z, Disc E q z → ContDiffAt ℝ ∞ (u ∘ q) z) :
    let := G.atlas
    let := G.manifold
    Smooth 1 u := by
  apply smooth_on_fibre G
  intro q w hw
  obtain ⟨z, rfl⟩ := toLine.surjective w
  have h := hu _ _ (param_disc hw)
  have hs := ((fromLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt
    (x := toLine z)
  have ht := h.comp_of_eq (toLine z) hs (mapsTo_univ _ _) (toLine.symm_apply_apply z)
  simpa only [Function.comp_assoc, LinearIsometryEquiv.self_comp_symm, Function.comp_id] using! ht

theorem area_positive {q : ℂ → level D.π s} (hq : Disc E q z) {V : Frame X}
    (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) : 0 < areaFactor V q z := by
  obtain ⟨hf, r, hr, he⟩ := hq
  exact half_pos (D.kahler.positive_pull hf hr he hv hx one_ne_zero)

theorem area_comp {p q : ℂ → level D.π s} {f : ℂ → ℂ} {V W : Frame X}
    (hp : Disc E p (f z)) (hv : V ∈ D.frames) (hx : (p (f z)).val ∈ V.domain)
    (hq : Disc E q z) (hw : W ∈ D.frames) (hy : (q z).val ∈ W.domain)
    (hf : ContDiffAt ℂ ω f z) (he : p ∘ f =ᶠ[𝓝 z] q) :
    areaFactor W q z = ‖fderiv ℂ f z 1‖ ^ 2 * areaFactor V p (f z) := by
  have hx' : (q z).val ∈ V.domain := by rwa [← he.eq_of_nhds]
  have h : V.pot ∘ Subtype.val ∘ q =ᶠ[𝓝 z] (V.pot ∘ Subtype.val ∘ p) ∘ f :=
    he.symm.fun_comp (V.pot ∘ Subtype.val)
  have hd := D.kahler.smooth_pull hp.1 hv hx
  have hh := levi_complex (V.pot ∘ Subtype.val ∘ p) (f z) 1 (fderiv ℂ f z 1)
  rw [smul_eq_mul, mul_one] at hh
  rw [areaFactor, areaFactor, D.kahler.agree_pull hq.1 hw hy hv hx', levi_congr h,
    levi_comp (hd.of_le (by simp)) (hf.of_le (by simp)), hh, mul_div_assoc]

end ArchimedeanHeightPairing
