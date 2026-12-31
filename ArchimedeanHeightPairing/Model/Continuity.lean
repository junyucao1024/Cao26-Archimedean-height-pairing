module

public import ArchimedeanHeightPairing.Model.Specialization
public import ArchimedeanHeightPairing.Bridge.Bound
import Mathlib.Tactic

/-!
# Joint continuity and the regions of constancy

Work on the modification. Over the punctured disc the inverse of
the modification gives a continuous family on the original space.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

variable {z : A.Point} {d : ℕ}

theorem Bridge.continuous_off (L : A.Bridge v) (i : level R.π 0) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 → ContinuousAt L.H y := by
  let c := A.atCentre i
  have h := L.data i
  filter_upwards [h.first, h.second, c.e.open_source.eventually_mem (A.chart_source i.property),
    eventually_eventually_nhds.mpr h.eq] with y hp hq hm he hn
  have hf : ContinuousAt (fun z => A.factor v i * ell (c.e z).2) y := by
    by_cases h₀ : c.n = 0
    · have hz : A.factor v i = 0 := by simp [factor, show (A.atCentre i).n = 0 from h₀]
      simp only [hz, zero_mul]
      exact continuousAt_const
    exact continuousAt_const.mul (c.smooth_snd hm (c.snd_ne hm h₀ hn)).self.continuousAt
  apply (((hp.continuousAt.mul ((ell_smooth hn).continuousAt.comp R.continuous.continuousAt)).add
    hq.continuousAt).add hf).congr
  filter_upwards [he, R.continuous.continuousAt.eventually (isOpen_ne.eventually_mem hn)] with z hz hz'
  exact (hz hz').symm

theorem Bridge.joint (L : A.Bridge v) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, D.π x = s + t →
      ContinuousAt (fun p => L.H (R.inv p) / ell (D.π p - t)) x := by
  have h := R.nearby (fun y => R.π y ≠ 0 → ContinuousAt L.H y)
    (fun x hx => L.continuous_off ⟨x, hx⟩)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
    ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs hy hl x hx
  have hn : D.π x ≠ t := val_ne hs ⟨x, hx⟩
  have he : D.π x - t = s := by rw [hx, add_sub_cancel_right]
  exact ((hy _ ((R.inv_base hn).trans he)) (((R.inv_base hn).trans he).trans_ne hs)).comp
    (R.inv_continuous hn) |>.div ((ell_smooth (he.trans_ne hs)).continuousAt.comp (f := fun z => D.π z - t)
      (D.continuous.continuousAt.sub continuousAt_const)) (by simpa only [Function.comp_apply, he]
        using hl.ne)

theorem near_log (i : level R.π 0) (M : ℝ) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 → M < logLength (R.π y) := by
  have h := tendsto_logLength.eventually (eventually_gt_atTop M)
  have h' : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → M < logLength s := eventually_nhdsWithin_iff.mp h
  exact (show Tendsto R.π (𝓝 i.val) (𝓝 0) by
    simpa only [show R.π i.val = 0 from i.property] using R.continuous.tendsto i.val).eventually h'

theorem Bridge.constant_of_factor_eq_zero (L : A.Bridge (a ∘ A.label)) (ha : ∀ j, a j = 0 ∨ a j = 1)
    (i : level R.π 0) (hn : A.factor (a ∘ A.label) i = 0) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
      Model.step (L.H y / ell (R.π y)) = a (A.label (A.primary i)) := by
  have h := L.data i
  let M := |L.q i i.val| + 1
  have hp : 0 < M := by unfold M; positivity
  filter_upwards [h.constant a rfl, h.eq, near_log i (4 * M),
    h.second.self.continuousAt.abs.eventually (gt_mem_nhds
      (show |L.q i i.val| < M from lt_add_one _))] with y he hy hl hq hn'
  have ht := Model.edge (s := R.π y) (y := 1) (k := 0) (a := a (A.label (A.primary i)))
    (q := L.q i y) (by linarith [hl hn']) (by linarith [hl hn']) (by
      rw [Model.radius, norm_one, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by unfold Model.δ; exact neg_nonpos.mpr (by positivity))
        (by linarith [hl hn'])) (by simp)
  have hh := Model.close (d := 1) one_ne_zero (ha _) ht
  simpa only [hy hn', he, hn, zero_mul, add_zero,
    Function.comp_apply, pow_one] using hh

theorem Bridge.constant_away (L : A.Bridge (a ∘ A.label)) (ha : ∀ j, a j = 0 ∨ a j = 1)
    (i : level R.π 0) (hn : (A.atCentre i).n = 0) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
      Model.step (L.H y / ell (R.π y)) = a (A.label (A.primary i)) :=
  L.constant_of_factor_eq_zero ha i (by simp [factor, hn])

end Branches
end ArchimedeanHeightPairing
