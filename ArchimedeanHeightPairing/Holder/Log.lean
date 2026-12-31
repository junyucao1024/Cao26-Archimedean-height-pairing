module

public import ArchimedeanHeightPairing.Holder.Extend
import all ArchimedeanHeightPairing.Asymptotic.Rapid
import Mathlib.Tactic

/-!
# Multiplication by a logarithm

Split a pair of parameters according as both are far from the puncture
or both are close to it at the square root of the Hölder scale.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing
namespace Holder

variable {f g : ℂ → ℝ} {s t : ℂ} {a b C ρ : ℝ} {n m : ℕ}

theorem Value.specializes (h : Value f a) : Specializes f a := by
  obtain ⟨r, p, C, hr, hp, _, he⟩ := h.extend
  have H : Rapid (fun s => Real.exp (-p * logLength s)) := fun k => by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k p hp).comp tendsto_logLength
  refine (H.const_mul C).mono ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with s hs hn
  have hn' : s ≠ 0 := hn
  have hh := he s hs 0 (mem_ball_self hr)
  rw [fill_of_ne hn', fill_zero, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hn'),
    mul_comm] at hh
  simpa only [logLength, neg_mul_neg, mul_comm] using hh

theorem Expansion.asymptotic (h : Expansion f a) : ArchimedeanHeightPairing.Expansion f a := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hb.specializes⟩

theorem ell_diff (hp : 0 < ρ) (hs : ρ ≤ ‖s‖) (ht : ρ ≤ ‖t‖) :
    |ell s - ell t| ≤ 2 * (‖s - t‖ / ρ) := by
  have H : ∀ x y : ℂ, ρ ≤ ‖x‖ → ρ ≤ ‖y‖ →
      Real.log ‖x‖ - Real.log ‖y‖ ≤ ‖x - y‖ / ρ := by
    intro x y hx hy
    have hx' := hp.trans_le hx
    have hy' := hp.trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne']
    calc
      _ ≤ ‖x‖ / ‖y‖ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (‖x‖ - ‖y‖) / ‖y‖ := by field_simp
      _ ≤ ‖x - y‖ / ‖y‖ := div_le_div_of_nonneg_right (norm_sub_norm_le _ _) hy'.le
      _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hp hy
  rw [ell_eq, ell_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨H s t hs ht, ?_⟩) (by norm_num)
  rw [norm_sub_rev]
  exact H t s ht hs

theorem log_scale (hp : 0 < ρ) (h : ‖s‖ ≤ 1) (he : ρ ^ (2 * n) ≤ ‖s‖) :
    |ell s| * ρ ≤ 4 * n := by
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hh
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h'
  rw [ell_eq, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.log_nonpos (norm_nonneg _) h)), ← le_div_iff₀ hp, div_eq_mul_inv]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (show 0 ≤ ρ⁻¹ + Real.log ρ by linarith)]

theorem log_point (hn : 0 < n) (hc : 0 ≤ C)
    (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1) (hp : 0 < ρ)
    (he : ‖s‖ ≤ ρ ^ (2*n)) (hf : |f s - a| ≤ C * ‖s‖ ^ (n : ℝ)⁻¹) :
    |ell s * (f s - a)| ≤ 4 * n * C * ρ := by
  let q := ‖s‖ ^ ((↑(2*n) : ℝ)⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (norm_pos_iff.mpr hs) _
  have hq' : q ^ (2*n) = ‖s‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)
  have hle := (pow_le_pow_iff_left₀ hq.le hp.le (by positivity : 2*n ≠ 0)).mp (hq'.le.trans he)
  have hh : ‖s‖ ^ (n : ℝ)⁻¹ = q ^ 2 := by
    apply (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp
    rw [Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne', ← pow_mul, hq']
  rw [hh] at hf
  rw [abs_mul]
  calc
    _ ≤ |ell s| * (C * q ^ 2) := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
    _ = |ell s| * q * C * q := by ring
    _ ≤ 4 * n * C * ρ := by
      have := log_scale hq hs' hq'.le
      gcongr

theorem log_pair (hn : 0 < n) (hc : 0 ≤ C)
    (hs : s ≠ 0) (ht : t ≠ 0) (hs' : ‖s‖ ≤ 1) (ht' : ‖t‖ ≤ 1)
    (hf : |f s - a| ≤ C * ‖s‖ ^ (n : ℝ)⁻¹) (hg : |f t - a| ≤ C * ‖t‖ ^ (n : ℝ)⁻¹)
    (h : Bound f n C s t) :
    Bound (fun z => ell z * (f z - a)) (4*n) ((16*n+2)*C) s t := by
  intro δ hp hd he
  dsimp
  have hpow : δ ^ (2*n) ≤ δ :=
    (pow_le_pow_of_le_one hp.le hd (show 1 ≤ 2*n by omega)).trans (pow_one _).le
  have he' : ‖s - t‖ ≤ δ^(2*n) :=
    he.trans (pow_le_pow_of_le_one hp.le hd (by omega))
  by_cases hh : δ ^ (2*n) ≤ ‖s‖ ∧ δ ^ (2*n) ≤ ‖t‖
  · have h1 := h (δ^2) (by positivity) (pow_le_one₀ hp.le hd) (by rwa [← pow_mul])
    have h2 : |f t - a| ≤ C := hg.trans
      (mul_le_of_le_one_right hc (Real.rpow_le_one (norm_nonneg _) ht' (by positivity)))
    have h3 : |ell s - ell t| ≤ 2 * δ := by
      refine (ell_diff (by positivity) hh.1 hh.2).trans (mul_le_mul_of_nonneg_left
        (le_trans ?_ hpow) (by positivity))
      rw [div_le_iff₀ (by positivity), ← pow_add, show 2*n + 2*n = 4*n by omega]
      exact he
    have h4 : |ell s| * |f s - f t| ≤ 4 * n * C * δ := by
      calc
        _ ≤ |ell s| * (C * δ ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |ell s| * δ * C * δ := by ring
        _ ≤ _ := by
          have := log_scale hp hs' hh.1
          gcongr
    rw [show ell s * (f s - a) - ell t * (f t - a) =
      ell s * (f s - f t) + (ell s - ell t) * (f t - a) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have H := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    linarith [show 0 ≤ (n : ℝ)*C*δ by positivity]
  have htow : 2 * δ ^ (2*n) ≤ (2*δ) ^ (2*n) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have H : ‖s‖ ≤ (2*δ) ^ (2*n) ∧ ‖t‖ ≤ (2*δ) ^ (2*n) := by
    have hst := norm_sub_norm_le s t
    have hts := norm_sub_norm_le t s
    rw [norm_sub_rev] at hts
    by_cases hh' : δ^(2*n) ≤ ‖s‖
    · have := not_le.mp fun ht'' => hh ⟨hh', ht''⟩
      constructor <;> linarith
    have := not_le.mp hh'
    constructor <;> linarith
  refine (abs_sub _ _).trans ?_
  linarith [log_point hn hc hs hs' (by positivity) H.1 hf,
    log_point hn hc ht ht' (by positivity) H.2 hg, mul_nonneg hc hp.le]

theorem Value.log (h : Value f a) : Expansion (fun s => ell s * f s) a := by
  have H : Near (fun z => ell z * (f z - a)) := by
    obtain ⟨n, hn, C, hc, r, hr, hr', he⟩ := h.estimates
    refine ⟨4*n, by positivity, (16*n+2)*C, by positivity, ball 0 r ∩ {0}ᶜ,
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin, ?_⟩
    rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
    change s ≠ 0 at hs'
    change t ≠ 0 at ht'
    have h0 := mem_ball_self (x := (0 : ℂ)) hr
    have ha := he s hs 0 h0
    have hb := he t ht 0 h0
    have hab := he s hs t ht
    rw [fill_of_ne hs', fill_zero, sub_zero] at ha
    rw [fill_of_ne ht', fill_zero, sub_zero] at hb
    rw [fill_of_ne hs', fill_of_ne ht'] at hab
    exact log_pair hn hc hs' ht' (by linarith [mem_ball_zero_iff.mp hs])
      (by linarith [mem_ball_zero_iff.mp ht]) ha hb (of_rpow hn hc hab)
  refine ⟨0, (Value.mk H (Rapid.log h.specializes).tendsto).congr ?_⟩
  exact Eventually.of_forall fun s => mul_sub _ _ _

end Holder
end ArchimedeanHeightPairing
