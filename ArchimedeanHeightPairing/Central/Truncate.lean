module

public import ArchimedeanHeightPairing.Central.Mean
import Mathlib.Tactic

/-!
# Uniform integrability on moving levels

A bounded truncation has convergent integrals by the square estimate.
Fatou controls its distance to the limiting function by the same
tail bound as on the moving levels.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X} {L M ε q : ℝ}


@[expose] def truncate (M x : ℝ) := max (-M) (min M x)

theorem truncate_continuous (M) : Continuous (truncate M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem truncate_abs (hM : 0 ≤ M) (x) : |truncate M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem truncate_error (hM : 0 ≤ M) (x) : |x - truncate M x| = max (|x|-M) 0 := by
  unfold truncate
  rcases le_or_gt x (-M) with h|h
  · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    ring
  rcases le_or_gt x M with k|k
  · rw [min_eq_right k,max_eq_right h.le,sub_self,abs_zero,
      max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h.le,k⟩))]
  rw [min_eq_left k.le,max_eq_right (by linarith),abs_of_pos (by linarith),
    abs_of_pos (by linarith),max_eq_left (by linarith)]

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
include H hb hu hc

theorem bounded (hm : ∀ᶠ n in atTop, ∀ᵐ x ∂Fibre.μ D (b n), |U x.val| ≤ M) :
    Integrable u ν ∧ Tendsto (mean D U ∘ b) atTop (𝓝 (∫ x, u x ∂ν)) := by
  let := H.finite
  let K := ∫ _ : X, M^2 ∂ν
  have hl : ∀ᶠ n in atTop, mean D (fun x => U x ^ 2) (b n) ≤ K+1 := by
    have he := (H.smooth (fun _ => M^2) contMDiff_const).comp hb
    filter_upwards [he.eventually (gt_mem_nhds (lt_add_one K)),hm,hc,eventually_regular hb]
      with n h hM hC hs
    apply le_trans _ h.le
    exact integral_mono_ae (moving_integrable (D := D) (U := fun x => U x^2) hs.1 hs.2 (hC.pow 2))
      (moving_integrable (D := D) (U := fun _ => M^2) hs.1 hs.2 continuous_const)
      (hM.mono fun x hx => sq_le_sq.mpr (hx.trans (le_abs_self _)))
  exact ⟨(H.square hb hu hc hl).1.integrable (by norm_num),H.converge hb hu hc hl⟩

theorem truncate_limit (hM : 0 ≤ M) :
    Integrable (truncate M ∘ u) ν ∧ Tendsto (mean D (truncate M ∘ U) ∘ b) atTop
      (𝓝 (∫ x, truncate M (u x) ∂ν)) :=
  H.bounded hb (fun x hx => (truncate_continuous M).continuousAt.tendsto.comp (hu x hx))
    (hc.mono fun _ h => (truncate_continuous M).comp h)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => truncate_abs hM _)

theorem tail (he : ∀ᶠ n in atTop, mean D (fun x => |U x - truncate M (U x)|) (b n) ≤ ε) :
    Integrable (fun x => |u x - truncate M (u x)|) ν ∧
      (∫ x, |u x - truncate M (u x)| ∂ν) ≤ ε :=
  H.fatou (U := fun x => |U x - truncate M (U x)|) hb (fun x hx => ((hu x hx).sub
    ((truncate_continuous M).continuousAt.tendsto.comp (hu x hx))).abs)
    (hc.mono fun _ h => (h.sub ((truncate_continuous M).comp h)).abs)
    (Eventually.of_forall fun _ _ _ => abs_nonneg _) he.frequently

end Volume

end ArchimedeanHeightPairing.Central
