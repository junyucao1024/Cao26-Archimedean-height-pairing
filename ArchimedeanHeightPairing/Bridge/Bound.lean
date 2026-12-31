module

public import ArchimedeanHeightPairing.Surface.Family
import Mathlib.Tactic

/-!
# Uniform size of an interpolated potential

On a small polydisc both coordinate logarithms are nonpositive.
The monomial equation bounds each weighted logarithm by the logarithm
of the base up to an additive constant. This holds on the entire
annulus, including both ends.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

theorem ell_nonpos {s : ℂ} (h : ‖s‖ ≤ 1) : ell s ≤ 0 := by
  rw [ell_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (norm_nonneg _) h)

theorem ell_abs {s : ℂ} (h : 0 ≤ logLength s) : |ell s| = 2 * logLength s := by
  rw [ell_length, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h]

theorem Cross.bound_log (c : Cross B π) :
    ∀ᶠ y in 𝓝 c.centre, π y ≠ 0 →
      |(c.n : ℝ) * ell (c.e y).2| ≤ |ell (π y)| + |ell c.a| := by
  have hh : Tendsto c.e (𝓝 c.centre) (𝓝 0) := by
    simpa using (c.e.continuousAt c.mem).tendsto
  filter_upwards [c.source, hh.fst_nhds.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)),
    hh.snd_nhds.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with y hy hx hz hn
  have hx' : (c.m : ℝ) * ell (c.e y).1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (ell_nonpos hx.le)
  have hz' : (c.n : ℝ) * ell (c.e y).2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (ell_nonpos hz.le)
  rw [abs_of_nonpos hz']
  linarith [c.log_eq hy hn, neg_le_abs (ell (π y)), le_abs_self (ell c.a)]

namespace Branches

variable {A : Branches B π} {v : A.Point → ℝ} {i : level π 0} {H p q : Y → ℝ}

theorem Presentation.bound (h : A.Presentation v i H p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 i.val, π y ≠ 0 →
      |H y| ≤ C * (1 + |ell (π y)|) := by
  let c := A.atCentre i
  let a := |p i.val| + 1
  let b := |q i.val| + 1
  let d := |A.jump v i|
  let e := |ell c.a|
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hd : 0 ≤ d := abs_nonneg _
  have he : 0 ≤ e := abs_nonneg _
  have hp : |p i.val| < a := lt_add_one _
  have hq : |q i.val| < b := lt_add_one _
  have hl := c.bound_log
  rw [show c.centre = i.val from A.centre_at i] at hl
  refine ⟨a + b + d * (1 + e), by positivity, ?_⟩
  filter_upwards [h.eq, hl, h.first.self.continuousAt.abs.eventually (gt_mem_nhds hp),
    h.second.self.continuousAt.abs.eventually (gt_mem_nhds hq)] with y hy hl hp' hq' hn
  rw [hy hn, factor, mul_assoc (A.jump v i)]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul (A.jump v i)]
  have hl' : d * |(c.n : ℝ) * ell (c.e y).2| ≤ d * (|ell (π y)| + e) :=
    mul_le_mul_of_nonneg_left (hl hn) hd
  have h₁ : |p y| * |ell (π y)| ≤ a * |ell (π y)| :=
    mul_le_mul_of_nonneg_right hp'.le (abs_nonneg _)
  apply (add_le_add (add_le_add h₁ hq'.le) hl').trans
  have h₂ := abs_nonneg (ell (π y))
  nlinarith [mul_nonneg hb h₂, mul_nonneg (mul_nonneg hd he) h₂]

theorem Bridge.bound (L : A.Bridge v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, π x = 0 → ∀ᶠ y in 𝓝 x, π y ≠ 0 →
      |L.H y| ≤ C * (1 + |ell (π y)|) := by
  let Q := fun C : ℝ => fun y => π y ≠ 0 → |L.H y| ≤ C * (1 + |ell (π y)|)
  let P := fun U : Set Y => ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ᶠ y in 𝓝 x, Q C y
  have h : P (level π 0) := by
    refine A.compact.induction_on (p := P)
      ⟨0, le_rfl, fun _ hx => (notMem_empty _ hx).elim⟩ ?_ ?_ ?_
    · rintro U V h ⟨C, hc, h'⟩
      exact ⟨C, hc, fun _ hx => h' _ (h hx)⟩
    · rintro U V ⟨C, hc, h⟩ ⟨D, _, h'⟩
      refine ⟨max C D, hc.trans (le_max_left _ _), ?_⟩
      rintro x (hx | hx)
      · exact (h x hx).mono fun _ h hn => (h hn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (h' x hx).mono fun _ h hn => (h hn).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro x hx
      obtain ⟨C, hc, hh⟩ := (L.data ⟨x, hx⟩).bound
      have hi : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, Q C z := eventually_eventually_nhds.mpr hh
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hi, C, hc, fun _ h => h⟩
  exact h

end Branches

namespace Resolution

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {t : ℂ}
    (R : Resolution B Y D t) {A : Branches B R.π} {v : A.Point → ℝ}

theorem bridge_bound (L : A.Bridge v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x,
      |R.lifted L.H s x| ≤ C * logLength s := by
  obtain ⟨C, hc, h⟩ := L.bound
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [(R.nearby _ h).filter_mono nhdsWithin_le_nhds,
    tendsto_logLength.eventually (eventually_ge_atTop 1),
    self_mem_nhdsWithin] with s hs hl hn x
  have he := R.up_base hn x
  have hh := hs _ he (he.trans_ne hn)
  rw [he, ell_abs (zero_le_one.trans hl)] at hh
  exact hh.trans (by nlinarith)

end Resolution
end ArchimedeanHeightPairing
