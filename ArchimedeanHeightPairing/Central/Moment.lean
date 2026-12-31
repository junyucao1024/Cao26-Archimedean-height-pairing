module

public import ArchimedeanHeightPairing.Central.Uniform
import Mathlib.Tactic

/-!
# The tail estimate for a finite power greater than one

An Lᵖ moment bound gives an error at most L M^(1−p) above
level M. The estimate is uniform on varying metric fibres.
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


theorem truncate_le (hM : 0 < M) (hq : 1 < q) (x : ℝ) :
    M ^ (q-1) * |x - truncate M x| ≤ |x| ^ q := by
  rw [truncate_error hM.le]
  by_cases hh : |x| ≤ M
  · rw [max_eq_right (sub_nonpos.mpr hh),mul_zero]
    positivity
  have h := lt_of_not_ge hh
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  calc
    _ ≤ |x| ^ (q-1) * |x| :=
      mul_le_mul (Real.rpow_le_rpow hM.le h.le (sub_nonneg.mpr hq.le))
        (sub_le_self _ hM.le) (sub_nonneg.mpr h.le) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one (hM.trans h).ne',div_mul_cancel₀ _ (hM.trans h).ne']

omit [SecondCountableTopology X] in
theorem tails_of_moment (hq : 1 < q) (hb : Tendsto b atTop (𝓝[≠] 0))
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hl : ∀ᶠ n in atTop, mean D (fun x => |U x| ^ q) (b n) ≤ L) : Tails D b U := by
  intro ε hε
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually (eventually_gt_atTop (L/ε)))).exists
  refine ⟨M,hM.le,?_⟩
  filter_upwards [hc,hl,eventually_regular hb] with n h h' hs
  have hq' := zero_lt_one.trans hq
  have hi := moving_integrable (D := D) (U := fun x => |U x| ^ q) hs.1 hs.2
    (h.abs.rpow_const (fun _ => Or.inr hq'.le))
  have hj := moving_integrable (D := D) (U := fun x => |U x - truncate M (U x)|)
    hs.1 hs.2 (h.sub ((truncate_continuous M).comp h)).abs
  apply le_of_mul_le_mul_left _ (show 0 < M ^ (q-1) by positivity)
  refine le_trans ?_ (h'.trans ((div_lt_iff₀ hε).mp hm).le)
  rw [mean,← integral_const_mul]
  exact integral_mono (hj.const_mul _) hi (fun x => truncate_le hM hq (U x.val))

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
include H hb hu hc

theorem of_moment (hq : 1 < q) (hl : ∀ᶠ n in atTop, mean D (fun x => |U x| ^ q) (b n) ≤ L) :
    Integrable u ν ∧ Tendsto (mean D U ∘ b) atTop (𝓝 (∫ x, u x ∂ν)) :=
  H.of_tails hb hu hc (tails_of_moment hq hb hc hl)

end Volume

end ArchimedeanHeightPairing.Central
