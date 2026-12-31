module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic

/-!
# Moving phases in Betti coordinates

At a fixed fibre choose integral representatives of the translates
in a bounded parallelogram. Keep the same integers while moving
the base by δ/n. The limiting phase changes by δ times the shear.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Betti

variable {U : Set ℂ} {τ t : ℂ → ℂ} {s : ℂ}

@[expose] def y (τ t : ℂ → ℂ) (s : ℂ) := (t s).im / (τ s).im
@[expose] def x (τ t : ℂ → ℂ) (s : ℂ) := (t s).re - y τ t s * (τ s).re
@[expose] def shear (τ t : ℂ → ℂ) (s : ℂ) : ℂ := deriv t s - y τ t s * deriv τ s

theorem expand (h : 0 < (τ s).im) (t : ℂ → ℂ) :
    t s = (x τ t s : ℂ) + y τ t s * τ s := by
  apply Complex.ext
  · simp [x]
  · simp [y, h.ne']

@[expose] def frac (r : ℝ) (n : ℕ) : ℝ := Int.fract (n * r)
@[expose] def cut (r : ℝ) (n : ℕ) : ℤ := ⌊n * r⌋
@[expose] def drift (s δ : ℂ) (n : ℕ) := s + δ / n

@[expose] def shift (τ t : ℂ → ℂ) (s : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  n * t w - cut (x τ t s) n - cut (y τ t s) n * τ w

theorem split (r : ℝ) (n : ℕ) :
    (frac r n : ℂ) = n * (r:ℂ) - cut r n := by
  simp only [frac, cut, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_natCast]

theorem shift_center (h : 0 < (τ s).im) (t : ℂ → ℂ) (n : ℕ) :
    shift τ t s n s = (frac (x τ t s) n : ℂ) + frac (y τ t s) n * τ s := by
  rw [shift, expand h t, split, split]
  ring

theorem cluster_along (h : 0 < (τ s).im) (t : ℂ → ℂ) (j : ℕ → ℕ) :
    ∃ (σ : ℂ) (k : ℕ → ℕ), Tendsto k atTop atTop ∧
      Tendsto (fun i => shift τ t s (j (k i)) s) atTop (𝓝 σ) := by
  let z (n : ℕ) := (frac (x τ t s) n,frac (y τ t s) n)
  have hq (r : ℝ) (n) : frac r n ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨a,_,k,hk,he⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := z ∘ j) (fun n => ⟨hq _ _,hq _ _⟩)
  refine ⟨(a.1:ℂ) + a.2 * τ s, k, hk.tendsto_atTop, ?_⟩
  simp_rw [shift_center h]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp he.fst_nhds).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp he.snd_nhds).mul_const (τ s))

theorem cluster (h : 0 < (τ s).im) (t : ℂ → ℂ) :
    ∃ (σ : ℂ) (k : ℕ → ℕ), Tendsto k atTop atTop ∧
      Tendsto (fun i => shift τ t s (k i) s) atTop (𝓝 σ) :=
  cluster_along h t id

theorem inverse : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop

theorem drift_lim (s δ : ℂ) : Tendsto (drift s δ) atTop (𝓝 s) := by
  unfold drift
  simpa [div_eq_mul_inv] using (inverse.const_mul δ).const_add s

theorem cut_lim (r : ℝ) : Tendsto (fun n => (cut r n : ℂ) / n) atTop (𝓝 (r : ℂ)) := by
  have he : Tendsto (fun n => frac r n / (n:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => div_nonneg (Int.fract_nonneg _) (by positivity))
      (fun n => div_le_div_of_nonneg_right (Int.fract_lt_one _).le (Nat.cast_nonneg n))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h := (Complex.continuous_ofReal.tendsto _).comp he
  simp only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast, split,
    Complex.ofReal_zero] at h
  have ht := h.const_sub (r:ℂ)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem diff_lim (h : DifferentiableAt ℂ t s) (δ : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (t (drift s δ n) - t s)) atTop (𝓝 (δ * deriv t s)) := by
  by_cases hd : δ = 0
  · simp [drift, hd]
  have ht : Tendsto (fun n : ℕ => δ / (n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [div_eq_mul_inv] using inverse.const_mul δ,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero hd (by exact_mod_cast hn.ne')
  apply ((h.hasDerivAt.tendsto_slope_zero.comp ht).const_mul δ).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply, smul_eq_mul, drift]
  field_simp

theorem move {k : ℕ → ℕ} {σ : ℂ} (hk : Tendsto k atTop atTop)
    (h : Tendsto (fun i => shift τ t s (k i) s) atTop (𝓝 σ))
    (ha : DifferentiableAt ℂ τ s) (ht : DifferentiableAt ℂ t s) (δ : ℂ) :
    Tendsto (fun i => shift τ t s (k i) (drift s δ (k i))) atTop
      (𝓝 (σ + δ * shear τ t s)) := by
  have he := (h.add ((diff_lim ht δ).comp hk)).sub
    (((cut_lim (y τ t s)).mul (diff_lim ha δ)).comp hk)
  rw [show σ + δ * deriv t s - (y τ t s : ℂ) * (δ * deriv τ s) =
    σ + δ * shear τ t s by unfold shear; ring] at he
  apply he.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  have hn : (k i:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  simp only [Function.comp_apply, shift]
  field_simp
  ring

end ArchimedeanHeightPairing.Betti
