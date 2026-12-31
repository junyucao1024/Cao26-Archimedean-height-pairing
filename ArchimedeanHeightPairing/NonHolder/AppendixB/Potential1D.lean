module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

/-!
# The one-dimensional potential and a compactly supported witness
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open MeasureTheory Set Filter Metric
open scoped ContDiff Real Topology

section ZeroMeanBumpBasics

lemma zeroMeanBump_eq_zero_of_le_log_r₁ {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) {x : ℝ} (hx : x ≤ Real.log r₁) : a x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact not_lt.mpr hx (ha.2.2.1 hmem).1

lemma zeroMeanBump_eq_zero_of_ge_log_r₂ {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) {x : ℝ} (hx : Real.log r₂ ≤ x) : a x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact not_lt.mpr hx (ha.2.2.1 hmem).2

lemma zeroMeanBump_continuous {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) : Continuous a :=
  ha.1.continuous

lemma zeroMeanBump_integrable {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) : Integrable a volume :=
  (zeroMeanBump_continuous ha).integrable_of_hasCompactSupport ha.2.1

lemma zeroMeanBump_integrable_mul_id {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) : Integrable (fun t : ℝ => t * a t) volume :=
  (continuous_id.mul (zeroMeanBump_continuous ha)).integrable_of_hasCompactSupport
    (ha.2.1.mul_left)

/-- Compactness of `tsupport a ⊆ (log r₁, log r₂)` gives a positive margin `δ > 0`. -/
lemma zeroMeanBump_exists_margin {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (hr₁ : 1 < r₁) (hr : r₁ < r₂) (ha : IsZeroMeanBumpOn r₁ r₂ a) :
    ∃ δ : ℝ, 0 < δ ∧ Real.log r₁ + δ < Real.log r₂ - δ ∧
      tsupport a ⊆ Set.Ioo (Real.log r₁ + δ) (Real.log r₂ - δ) := by
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log (by linarith) hr
  by_cases hne : (tsupport a).Nonempty
  · have hcomp : IsCompact (tsupport a) := ha.2.1
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := hcomp.exists_isMinOn hne continuousOn_id
    obtain ⟨x_max, hx_max_mem, hx_max⟩ := hcomp.exists_isMaxOn hne continuousOn_id
    have h1 : Real.log r₁ < x_min := (ha.2.2.1 hx_min_mem).1
    have h2 : x_max < Real.log r₂ := (ha.2.2.1 hx_max_mem).2
    have hle : x_min ≤ x_max := hx_min hx_max_mem
    set δ : ℝ := min ((x_min - Real.log r₁) / 2) ((Real.log r₂ - x_max) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · have hδ1 : δ ≤ (x_min - Real.log r₁) / 2 := min_le_left _ _
      have hδ2 : δ ≤ (Real.log r₂ - x_max) / 2 := min_le_right _ _
      linarith
    · intro x hx
      have hδ1 : δ ≤ (x_min - Real.log r₁) / 2 := min_le_left _ _
      have hδ2 : δ ≤ (Real.log r₂ - x_max) / 2 := min_le_right _ _
      have hxmin : x_min ≤ x := hx_min hx
      have hxmax : x ≤ x_max := hx_max hx
      exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨(Real.log r₂ - Real.log r₁) / 4, by linarith, by linarith, ?_⟩
    rw [hne]
    exact Set.empty_subset _

/-- Integral of a function supported in `(a, b)` over `ℝ` equals its interval integral on `a..b`. -/
lemma integral_eq_intervalIntegral_of_tsupport_subset {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hsupp : tsupport f ⊆ Set.Ioo a b) :
    (∫ x : ℝ, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hx ⟨(hsupp hmem).1, (hsupp hmem).2.le⟩

/-- Split `∫_{Iic x} g` as `∫_{a..x} g` when `g` vanishes on `Iic a`. -/
private lemma setIntegral_Iic_eq_intervalIntegral_of_zero_le {a x : ℝ} {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_zero : ∀ t ≤ a, g t = 0) :
    (∫ t in Set.Iic x, g t) = ∫ t in a..x, g t := by
  by_cases hx : a ≤ x
  · rw [intervalIntegral.integral_of_le hx]
    have hunion : Set.Iic x = Set.Iic a ∪ Set.Ioc a x := (Set.Iic_union_Ioc_eq_Iic hx).symm
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a x) := Set.Iic_disjoint_Ioc le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
    have h0 : (∫ t in Set.Iic a, g t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hg_zero t ht)
    rw [h0, zero_add]
  · push Not at hx
    have hL : (∫ t in Set.Iic x, g t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hg_zero t (le_trans ht hx.le))
    have hR : (∫ t in a..x, g t) = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hg_zero t ht.2)
    rw [hL, hR]

end ZeroMeanBumpBasics

section SecondAntiderivCalculus

/-- First antiderivative `G_a(x) = ∫_{-∞}^x a(t) dt`. -/
noncomputable def firstAntideriv (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, a t

lemma firstAntideriv_eq_intervalIntegral {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) (x : ℝ) :
    firstAntideriv a x = ∫ t in (Real.log r₁)..x, a t :=
  setIntegral_Iic_eq_intervalIntegral_of_zero_le (zeroMeanBump_integrable ha)
    (fun _ ht => zeroMeanBump_eq_zero_of_le_log_r₁ ha ht)

lemma secondAntideriv_eq_intervalIntegral {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) (x : ℝ) :
    secondAntideriv a x =
      x * (∫ t in (Real.log r₁)..x, a t) - ∫ t in (Real.log r₁)..x, t * a t := by
  unfold secondAntideriv
  have h1 : IntegrableOn (fun t : ℝ => x * a t) (Set.Iic x) volume :=
    ((zeroMeanBump_integrable ha).const_mul x).integrableOn
  have h2 : IntegrableOn (fun t : ℝ => t * a t) (Set.Iic x) volume :=
    (zeroMeanBump_integrable_mul_id ha).integrableOn
  have hsplit : (fun t : ℝ => (x - t) * a t) = (fun t : ℝ => x * a t - t * a t) := by
    funext t; ring
  rw [hsplit, integral_sub h1 h2, integral_const_mul]
  have hfirst : (∫ t in Set.Iic x, a t) = ∫ t in (Real.log r₁)..x, a t :=
    firstAntideriv_eq_intervalIntegral ha x
  have hsecond : (∫ t in Set.Iic x, t * a t) = ∫ t in (Real.log r₁)..x, t * a t :=
    setIntegral_Iic_eq_intervalIntegral_of_zero_le (zeroMeanBump_integrable_mul_id ha)
      (fun _ ht => by simp [zeroMeanBump_eq_zero_of_le_log_r₁ ha ht])
  rw [hfirst, hsecond]

lemma hasDerivAt_firstAntideriv {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) (x : ℝ) :
    HasDerivAt (firstAntideriv a) (a x) x := by
  have hfun : firstAntideriv a = fun y => ∫ t in (Real.log r₁)..y, a t :=
    funext (firstAntideriv_eq_intervalIntegral ha)
  rw [hfun]
  have hcont := zeroMeanBump_continuous ha
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable (Real.log r₁) x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
    hcont.continuousAt

lemma hasDerivAt_secondAntideriv {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) (x : ℝ) :
    HasDerivAt (secondAntideriv a) (firstAntideriv a x) x := by
  have hfun : secondAntideriv a = fun y =>
      y * firstAntideriv a y - ∫ t in (Real.log r₁)..y, t * a t := by
    funext y
    rw [secondAntideriv_eq_intervalIntegral ha y, firstAntideriv_eq_intervalIntegral ha y]
  rw [hfun]
  have hd1 : HasDerivAt (fun y : ℝ => y * firstAntideriv a y)
      (1 * firstAntideriv a x + x * a x) x :=
    (hasDerivAt_id x).mul (hasDerivAt_firstAntideriv ha x)
  have hcont_mul : Continuous (fun t : ℝ => t * a t) :=
    continuous_id.mul (zeroMeanBump_continuous ha)
  have hd2 : HasDerivAt (fun y : ℝ => ∫ t in (Real.log r₁)..y, t * a t) (x * a x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_mul.intervalIntegrable (Real.log r₁) x)
      (hcont_mul.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont_mul.continuousAt
  have hval : 1 * firstAntideriv a x + x * a x - x * a x = firstAntideriv a x := by ring
  rw [← hval]
  exact hd1.sub hd2

lemma deriv_secondAntideriv {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) :
    deriv (secondAntideriv a) = firstAntideriv a :=
  funext (fun x => (hasDerivAt_secondAntideriv ha x).deriv)

lemma deriv_deriv_secondAntideriv {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) (x : ℝ) :
    deriv (deriv (secondAntideriv a)) x = a x := by
  rw [deriv_secondAntideriv ha]
  exact (hasDerivAt_firstAntideriv ha x).deriv

private lemma contDiff_infty_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ ∞ f') :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous (fun x => (hf x).differentiableAt))
  | succ k =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hf x).differentiableAt, fun h => by simp at h, ?_⟩
    have hdeq : deriv f = f' := funext (fun x => (hf x).deriv)
    rw [hdeq]
    exact hf'.of_le (by simp)

lemma contDiff_secondAntideriv {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) :
    ContDiff ℝ ∞ (secondAntideriv a) := by
  have hfirst : ContDiff ℝ ∞ (firstAntideriv a) :=
    contDiff_infty_of_hasDerivAt (hasDerivAt_firstAntideriv ha) ha.1
  exact contDiff_infty_of_hasDerivAt (hasDerivAt_secondAntideriv ha) hfirst

lemma secondAntideriv_eq_zero_of_le {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) {x : ℝ} (hx : x ≤ Real.log r₁) :
    secondAntideriv a x = 0 := by
  unfold secondAntideriv
  refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
  simp [zeroMeanBump_eq_zero_of_le_log_r₁ ha (le_trans ht hx)]

lemma secondAntideriv_eq_neg_firstMoment_of_ge {r₁ r₂ : ℝ} {a : ℝ → ℝ}
    (ha : IsZeroMeanBumpOn r₁ r₂ a) {x : ℝ} (hx : Real.log r₂ ≤ x) :
    secondAntideriv a x = -firstMoment a := by
  unfold secondAntideriv firstMoment
  have h1 : IntegrableOn (fun t : ℝ => x * a t) (Set.Iic x) volume :=
    ((zeroMeanBump_integrable ha).const_mul x).integrableOn
  have h2 : IntegrableOn (fun t : ℝ => t * a t) (Set.Iic x) volume :=
    (zeroMeanBump_integrable_mul_id ha).integrableOn
  have hsplit : (fun t : ℝ => (x - t) * a t) = (fun t : ℝ => x * a t - t * a t) := by
    funext t; ring
  rw [hsplit, integral_sub h1 h2, integral_const_mul]
  have hint_a : (∫ t in Set.Iic x, a t) = ∫ t : ℝ, a t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
    have hgt : x < t := not_le.mp ht
    exact zeroMeanBump_eq_zero_of_ge_log_r₂ ha (le_trans hx hgt.le)
  have hint_xa : (∫ t in Set.Iic x, t * a t) = ∫ t : ℝ, t * a t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)
    have hgt : x < t := not_le.mp ht
    simp [zeroMeanBump_eq_zero_of_ge_log_r₂ ha (le_trans hx hgt.le)]
  rw [hint_a, hint_xa, ha.2.2.2, mul_zero, zero_sub]

end SecondAntiderivCalculus

section PeriodicLiftSmoothness

lemma periodicLift_add_period (x₁ L : ℝ) (hL : L ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    periodicLift x₁ L f (x + L) = periodicLift x₁ L f x := by
  unfold periodicLift
  have h1 : (x + L - x₁) / L = (x - x₁) / L + 1 := by field_simp [hL]; ring
  rw [h1, Int.fract_add_one]

lemma periodicLift_sub_period (x₁ L : ℝ) (hL : L ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    periodicLift x₁ L f (x - L) = periodicLift x₁ L f x := by
  have h := periodicLift_add_period x₁ L hL f (x - L)
  simpa using h.symm

lemma periodicLift_eq_on_Ico {x₁ L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    {x : ℝ} (hx1 : x₁ ≤ x) (hx2 : x < x₁ + L) :
    periodicLift x₁ L f x = f x := by
  unfold periodicLift
  have h0 : 0 ≤ (x - x₁) / L := div_nonneg (by linarith) hL.le
  have h1 : (x - x₁) / L < 1 := (div_lt_one hL).mpr (by linarith)
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, div_mul_cancel₀ _ hL.ne']
  ring_nf

lemma periodicLift_eq_shift {x₁ L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (x : ℝ) (k : ℤ)
    (h1 : x₁ + (k : ℝ) * L ≤ x) (h2 : x < x₁ + ((k : ℝ) + 1) * L) :
    periodicLift x₁ L f x = f (x - (k : ℝ) * L) := by
  unfold periodicLift
  have hdiv1 : (k : ℝ) ≤ (x - x₁) / L := (le_div_iff₀ hL).mpr (by linarith)
  have hdiv2 : (x - x₁) / L < (k : ℝ) + 1 := (div_lt_iff₀ hL).mpr (by linarith)
  have hfl : ⌊(x - x₁) / L⌋ = k := Int.floor_eq_iff.mpr ⟨hdiv1, hdiv2⟩
  rw [Int.fract, hfl, sub_mul, div_mul_cancel₀ _ hL.ne']
  congr 1
  ring

/-- Smooth `L`-periodic gluing of `phi(x) = -secondAntideriv a x - (M_a / L)(x - x₁)` across
`x₁ + ℤ·L`, proving `ContDiff ℝ ∞` and `(periodicLift x₁ L phi)'' = -periodicLift x₁ L a`. -/
theorem contDiff_and_second_deriv_periodicLift {r₁ r₂ L : ℝ} {a : ℝ → ℝ}
    (hr₁ : 1 < r₁) (hr : r₁ < r₂) (ha : IsZeroMeanBumpOn r₁ r₂ a)
    (hL_gt : Real.log r₂ < Real.log r₁ + L) :
    let x₁ : ℝ := Real.log r₁
    let phi : ℝ → ℝ := fun x => -secondAntideriv a x - (firstMoment a / L) * (x - x₁)
    ContDiff ℝ ∞ (periodicLift x₁ L phi) ∧
    (∀ x : ℝ, deriv (deriv (periodicLift x₁ L phi)) x = -periodicLift x₁ L a x) := by
  set x₁ : ℝ := Real.log r₁
  set phi : ℝ → ℝ := fun x => -secondAntideriv a x - (firstMoment a / L) * (x - x₁)
  have hlog_lt : x₁ < Real.log r₂ := Real.log_lt_log (by linarith) hr
  have hL_pos : 0 < L := by linarith
  obtain ⟨δ, hδ_pos, _hδ_mid, htsupp_δ⟩ := zeroMeanBump_exists_margin hr₁ hr ha
  have hphi_cinf : ContDiff ℝ ∞ phi :=
    (contDiff_secondAntideriv ha).neg.sub
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hphi_deriv1 : ∀ y : ℝ, HasDerivAt phi (-firstAntideriv a y - firstMoment a / L) y := by
    intro y
    have h1 := (hasDerivAt_secondAntideriv ha y).neg
    have h2 : HasDerivAt (fun t : ℝ => (firstMoment a / L) * (t - x₁)) (firstMoment a / L) y := by
      simpa using ((hasDerivAt_id y).sub_const x₁).const_mul (firstMoment a / L)
    exact h1.sub h2
  have hphi_deriv2 : ∀ y : ℝ, deriv (deriv phi) y = -a y := by
    intro y
    have hdeq : deriv phi = fun t => -firstAntideriv a t - firstMoment a / L :=
      funext (fun t => (hphi_deriv1 t).deriv)
    rw [hdeq]
    have h2 : HasDerivAt (fun t => -firstAntideriv a t - firstMoment a / L) (-a y) y := by
      simpa using (hasDerivAt_firstAntideriv ha y).neg.sub_const (firstMoment a / L)
    exact h2.deriv
  have hloc : ∀ x : ℝ,
      ContDiffAt ℝ ∞ (periodicLift x₁ L phi) x ∧
      deriv (deriv (periodicLift x₁ L phi)) x = -periodicLift x₁ L a x := by
    intro x
    set k : ℤ := ⌊(x - x₁) / L⌋
    have hk_le : x₁ + (k : ℝ) * L ≤ x := by
      have := Int.floor_le ((x - x₁) / L)
      have := (le_div_iff₀ hL_pos).mp this
      linarith
    have hk_lt : x < x₁ + ((k : ℝ) + 1) * L := by
      have := Int.lt_floor_add_one ((x - x₁) / L)
      have := (div_lt_iff₀ hL_pos).mp this
      linarith
    rcases lt_or_eq_of_le hk_le with hstrict | heq
    · have hIoo_nhds : Set.Ioo (x₁ + (k : ℝ) * L) (x₁ + ((k : ℝ) + 1) * L) ∈ 𝓝 x :=
        Ioo_mem_nhds hstrict hk_lt
      have hEv : periodicLift x₁ L phi =ᶠ[𝓝 x] (fun y => phi (y - (k : ℝ) * L)) := by
        filter_upwards [hIoo_nhds] with y hy
        exact periodicLift_eq_shift hL_pos phi y k hy.1.le hy.2
      have hshift_cinf : ContDiffAt ℝ ∞ (fun y : ℝ => phi (y - (k : ℝ) * L)) x :=
        hphi_cinf.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
      refine ⟨hshift_cinf.congr_of_eventuallyEq hEv, ?_⟩
      have hEv1 : deriv (periodicLift x₁ L phi) =ᶠ[𝓝 x]
          deriv (fun y : ℝ => phi (y - (k : ℝ) * L)) := hEv.deriv
      have hEv2 : deriv (deriv (periodicLift x₁ L phi)) =ᶠ[𝓝 x]
          deriv (deriv (fun y : ℝ => phi (y - (k : ℝ) * L))) := hEv1.deriv
      rw [hEv2.eq_of_nhds]
      have hderiv_shift1 : deriv (fun y : ℝ => phi (y - (k : ℝ) * L)) =
          fun y => deriv phi (y - (k : ℝ) * L) := by
        funext y
        have hd := (hphi_deriv1 (y - (k : ℝ) * L)).comp y ((hasDerivAt_id' y).sub_const ((k : ℝ) * L))
        change deriv (phi ∘ fun z : ℝ => z - (k : ℝ) * L) y = deriv phi (y - (k : ℝ) * L)
        rw [hd.deriv, (hphi_deriv1 (y - (k : ℝ) * L)).deriv, mul_one]
      have hderiv_shift2 : deriv (fun y : ℝ => deriv phi (y - (k : ℝ) * L)) x =
          deriv (deriv phi) (x - (k : ℝ) * L) := by
        have hdeq : deriv phi = fun t => -firstAntideriv a t - firstMoment a / L :=
          funext (fun t => (hphi_deriv1 t).deriv)
        have hhd : HasDerivAt (deriv phi) (-a (x - (k : ℝ) * L)) (x - (k : ℝ) * L) := by
          rw [hdeq]
          simpa using (hasDerivAt_firstAntideriv ha (x - (k : ℝ) * L)).neg.sub_const
            (firstMoment a / L)
        have hcomp := hhd.comp x ((hasDerivAt_id' x).sub_const ((k : ℝ) * L))
        rw [hphi_deriv2 (x - (k : ℝ) * L)]
        change deriv (deriv phi ∘ fun z : ℝ => z - (k : ℝ) * L) x = -a (x - (k : ℝ) * L)
        rw [hcomp.deriv, mul_one]
      rw [hderiv_shift1, hderiv_shift2, hphi_deriv2 (x - (k : ℝ) * L),
        periodicLift_eq_shift hL_pos a x k hk_le hk_lt]
    · set η : ℝ := min (min (δ / 2) ((x₁ + L - Real.log r₂) / 2)) (L / 2)
      have hη_pos : 0 < η := lt_min (lt_min (half_pos hδ_pos) (by linarith)) (half_pos hL_pos)
      have hη_le_δ : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hη_le_gap : η ≤ (x₁ + L - Real.log r₂) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hη_le_L : η ≤ L / 2 := min_le_right _ _
      have hEv : periodicLift x₁ L phi =ᶠ[𝓝 x]
          (fun y : ℝ => -(firstMoment a / L) * (y - x)) := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self x hη_pos) (lt_add_of_pos_right x hη_pos)] with y hy
        by_cases hyx : x ≤ y
        · have hy1 : x₁ + (k : ℝ) * L ≤ y := by linarith
          have hy2 : y < x₁ + ((k : ℝ) + 1) * L := by linarith [hy.2]
          rw [periodicLift_eq_shift hL_pos phi y k hy1 hy2]
          dsimp only [phi]
          have hF0 : secondAntideriv a (y - (k : ℝ) * L) = 0 := by
            unfold secondAntideriv
            refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
            have hat : a t = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hmem
              have hlt : x₁ + δ < t := (htsupp_δ hmem).1
              have htle : t ≤ y - (k : ℝ) * L := ht
              linarith [hy.2]
            simp [hat]
          rw [hF0, neg_zero, zero_sub]
          have hsub : y - (k : ℝ) * L - x₁ = y - x := by linarith
          rw [hsub]
          ring
        · push Not at hyx
          have hy1 : x₁ + ((k - 1 : ℤ) : ℝ) * L ≤ y := by push_cast; linarith [hy.1]
          have hy2 : y < x₁ + (((k - 1 : ℤ) : ℝ) + 1) * L := by push_cast; linarith
          rw [periodicLift_eq_shift hL_pos phi y (k - 1) hy1 hy2]
          dsimp only [phi]
          have hge : Real.log r₂ ≤ y - ((k - 1 : ℤ) : ℝ) * L := by push_cast; linarith [hy.1]
          rw [secondAntideriv_eq_neg_firstMoment_of_ge ha hge, neg_neg]
          have hsub : y - ((k - 1 : ℤ) : ℝ) * L - x₁ = (y - x) + L := by push_cast; linarith
          rw [hsub]
          field_simp [hL_pos.ne']
          ring
      have haff_cinf : ContDiffAt ℝ ∞ (fun y : ℝ => -(firstMoment a / L) * (y - x)) x :=
        contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
      refine ⟨haff_cinf.congr_of_eventuallyEq hEv, ?_⟩
      have hEv2 : deriv (deriv (periodicLift x₁ L phi)) =ᶠ[𝓝 x]
          deriv (deriv (fun y : ℝ => -(firstMoment a / L) * (y - x))) := hEv.deriv.deriv
      rw [hEv2.eq_of_nhds]
      have hd1 : deriv (fun y : ℝ => -(firstMoment a / L) * (y - x)) =
          fun _ => -(firstMoment a / L) := by
        funext y
        have h := ((hasDerivAt_id' y).sub_const x).const_mul (-(firstMoment a / L))
        rw [h.deriv, mul_one]
      rw [hd1, deriv_const]
      have ha_zero : periodicLift x₁ L a x = 0 := by
        rw [periodicLift_eq_shift hL_pos a x k hk_le hk_lt]
        have hux : x - (k : ℝ) * L = x₁ := by linarith
        rw [hux]
        exact zeroMeanBump_eq_zero_of_le_log_r₁ ha le_rfl
      rw [ha_zero, neg_zero]
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (hloc x).1), fun x => (hloc x).2⟩

end PeriodicLiftSmoothness

section BumpWitness

/-- Explicit nonnegative bump witness `χ ∈ C_c^∞((log r₁, log r₂))` with `a = deriv χ` satisfying
`IsZeroMeanBumpOn r₁ r₂ (deriv χ)` and `0 < firstMoment (deriv χ) * firstMoment (deriv χ)`. -/
theorem exists_nonneg_bump_witness {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hr : r₁ < r₂) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Set.Ioo (Real.log r₁) (Real.log r₂) ∧
      (∀ x : ℝ, 0 ≤ χ x) ∧ (∃ x : ℝ, 0 < χ x) ∧
      IsZeroMeanBumpOn r₁ r₂ (deriv χ) ∧
      0 < firstMoment (deriv χ) * firstMoment (deriv χ) := by
  set x₁ : ℝ := Real.log r₁
  set x₂ : ℝ := Real.log r₂
  have hx_lt : x₁ < x₂ := Real.log_lt_log (by linarith) hr
  set c : ℝ := (x₁ + x₂) / 2
  set R : ℝ := (x₂ - x₁) / 3
  set r : ℝ := R / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_lt_R : r < R := half_lt_self hR_pos
  let f : ContDiffBump c := ⟨r, R, hr_pos, hr_lt_R⟩
  let χ : ℝ → ℝ := fun x => f x
  have hχ_cinf : ContDiff ℝ ∞ χ := f.contDiff
  have hχ_comp : HasCompactSupport χ := f.hasCompactSupport
  have hχ_tsupp : tsupport χ ⊆ Set.Ioo x₁ x₂ := by
    change tsupport (f : ℝ → ℝ) ⊆ Set.Ioo x₁ x₂
    rw [f.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    dsimp only [f, c, R] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hχ_nonneg : ∀ x : ℝ, 0 ≤ χ x := fun x => f.nonneg
  have hχ_pos_c : 0 < χ c := by
    have h1 : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self hr_pos.le)
    show 0 < f c
    rw [h1]
    exact zero_lt_one
  have hχ_zero_x1 : χ x₁ = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (lt_irrefl x₁) (hχ_tsupp hmem).1
  have hχ_zero_x2 : χ x₂ = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (lt_irrefl x₂) (hχ_tsupp hmem).2
  have hdχ_cinf : ContDiff ℝ ∞ (deriv χ) := by
    rw [contDiff_infty]
    intro n
    have hsucc : ContDiff ℝ ((n : WithTop ℕ∞) + 1) χ := hχ_cinf.of_le (by simp)
    exact (contDiff_succ_iff_deriv.mp hsucc).2.2
  have hdχ_tsupp_sub : tsupport (deriv χ) ⊆ tsupport χ := by
    have hsupp_sub : Function.support (deriv χ) ⊆ tsupport χ := by
      intro x hx
      by_contra hnot
      have hEv : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hderiv0 : deriv χ x = 0 := by
        have h1 := hEv.deriv.eq_of_nhds
        simpa using h1
      exact hx hderiv0
    exact closure_minimal hsupp_sub (isClosed_tsupport χ)
  have hdχ_tsupp : tsupport (deriv χ) ⊆ Set.Ioo x₁ x₂ := hdχ_tsupp_sub.trans hχ_tsupp
  have hdχ_comp : HasCompactSupport (deriv χ) :=
    hχ_comp.of_isClosed_subset (isClosed_tsupport (deriv χ)) hdχ_tsupp_sub
  have hdχ_int0 : (∫ x : ℝ, deriv χ x) = 0 := by
    rw [integral_eq_intervalIntegral_of_tsupport_subset hx_lt.le hdχ_tsupp]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hχ_cinf.differentiable (by simp)).differentiableAt.hasDerivAt)
      (hdχ_cinf.continuous.intervalIntegrable x₁ x₂)]
    rw [hχ_zero_x2, hχ_zero_x1, sub_self]
  have hzb : IsZeroMeanBumpOn r₁ r₂ (deriv χ) :=
    ⟨hdχ_cinf, hdχ_comp, hdχ_tsupp, hdχ_int0⟩
  have hM_eq : firstMoment (deriv χ) = -(∫ x : ℝ, χ x) := by
    unfold firstMoment
    have htsupp_mul : tsupport (fun x : ℝ => x * deriv χ x) ⊆ Set.Ioo x₁ x₂ :=
      (tsupport_mul_subset_right (f := fun x : ℝ => x) (g := deriv χ)).trans hdχ_tsupp
    rw [integral_eq_intervalIntegral_of_tsupport_subset hx_lt.le htsupp_mul]
    rw [integral_eq_intervalIntegral_of_tsupport_subset hx_lt.le hχ_tsupp]
    have hderiv_prod : ∀ x ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun t : ℝ => t * χ t) (1 * χ x + x * deriv χ x) x := by
      intro x _
      exact (hasDerivAt_id x).mul (hχ_cinf.differentiable (by simp)).differentiableAt.hasDerivAt
    have hint_sum : (∫ x in x₁..x₂, (1 * χ x + x * deriv χ x)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
        (((continuous_const.mul hχ_cinf.continuous).add
          (continuous_id.mul hdχ_cinf.continuous)).intervalIntegrable x₁ x₂)]
      rw [hχ_zero_x2, hχ_zero_x1, mul_zero, mul_zero, sub_self]
    have hcont_mul : Continuous (fun x : ℝ => x * deriv χ x) :=
      continuous_id.mul hdχ_cinf.continuous
    have hadd : (∫ x in x₁..x₂, (1 * χ x + x * deriv χ x)) =
        (∫ x in x₁..x₂, χ x) + ∫ x in x₁..x₂, x * deriv χ x := by
      have h1 : (fun x : ℝ => 1 * χ x + x * deriv χ x) = fun x => χ x + x * deriv χ x := by
        funext x; ring
      rw [h1, intervalIntegral.integral_add (hχ_cinf.continuous.intervalIntegrable x₁ x₂)
        (hcont_mul.intervalIntegrable x₁ x₂)]
    linarith
  have hint_χ_pos : 0 < ∫ x : ℝ, χ x :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hχ_cinf.continuous
      (hχ_cinf.continuous.integrable_of_hasCompactSupport hχ_comp)
      hχ_nonneg hχ_pos_c.ne'
  have hM_sq_pos : 0 < firstMoment (deriv χ) * firstMoment (deriv χ) := by
    rw [hM_eq]
    nlinarith
  exact ⟨χ, hχ_cinf, hχ_comp, hχ_tsupp, hχ_nonneg, ⟨c, hχ_pos_c⟩, hzb, hM_sq_pos⟩

end BumpWitness

end ArchimedeanHeightPairing.NonHolder.AppendixB
