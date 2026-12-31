module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue
public import ArchimedeanHeightPairing.NonHolder.Core

@[expose] public section
noncomputable section

/-!
# The section, its central parameter and the order of translation
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier

open Filter Metric Set ArchimedeanHeightPairing.NonHolder.Core
open scoped Topology

/-! ## 1. Global Section `σ₁(s) = (2, -4 + s^6)` & Rational Parametrization of `C_0^∘` -/

lemma section1_on_weierstrass (s : ℂ) :
    appCAffineEquation s (appCSection1 s).1 (appCSection1 s).2 = 0 := by
  unfold appCAffineEquation appCSection1
  ring

lemma section1_at_zero :
    appCSection1 0 = (2, -4) ∧ (2 : ℂ) ≠ 0 ∧ (-4 : ℂ) / ((2 : ℂ) + (-4 : ℂ)) = 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold appCSection1
  norm_num

lemma rational_coordinate_bijection :
    let C0Affine : Set (ℂ × ℂ) := { p | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 ∧ p ≠ (0, 0) }
    let w0Map : ℂ × ℂ → ℂ := fun p => p.2 / (p.1 + p.2)
    let w0Inv : ℂ → ℂ × ℂ := fun w => (w / (1 - w) ^ 2, w ^ 2 / (1 - w) ^ 3)
    Set.BijOn w0Map C0Affine (cStar \ {(1 : ℂ)}) ∧
    (∀ p ∈ C0Affine, p.1 + p.2 ≠ 0 ∧ w0Inv (w0Map p) = p) ∧
    (∀ w ∈ cStar \ {(1 : ℂ)}, w0Inv w ∈ C0Affine ∧ w0Map (w0Inv w) = w) ∧
    w0Map (2, -4) = 2 ∧
    Tendsto (fun U : ℂ => (1 : ℂ) / (U + 1)) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  dsimp only
  set C0Affine : Set (ℂ × ℂ) := { p | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 ∧ p ≠ (0, 0) }
  let w0Map : ℂ × ℂ → ℂ := fun p => p.2 / (p.1 + p.2)
  let w0Inv : ℂ → ℂ × ℂ := fun w => (w / (1 - w) ^ 2, w ^ 2 / (1 - w) ^ 3)
  have hp_coords : ∀ p ∈ C0Affine, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 := by
    rintro ⟨u, v⟩ ⟨heq, hne⟩
    have hu : u ≠ 0 := by
      intro h0; subst h0
      have hv2 : v * v = 0 := by simpa [sq] using heq
      have hv0 : v = 0 := mul_self_eq_zero.mp hv2
      exact hne (Prod.ext rfl hv0)
    have hv : v ≠ 0 := by
      intro h0; subst h0
      have hu3 : u * (u * u) = 0 := by
        have h : u ^ 3 = 0 := by simpa using heq.symm
        linear_combination h
      rcases mul_eq_zero.mp hu3 with h1 | h2
      · exact hu h1
      · exact hu (mul_self_eq_zero.mp h2)
    have huv : u + v ≠ 0 := by
      intro h0
      have hfac : v * (u + v) = u ^ 3 := by linear_combination heq
      rw [h0, mul_zero] at hfac
      have hu3 : u * (u * u) = 0 := by linear_combination -hfac
      rcases mul_eq_zero.mp hu3 with h1 | h2
      · exact hu h1
      · exact hu (mul_self_eq_zero.mp h2)
    exact ⟨hu, hv, huv⟩
  have hleft : ∀ p ∈ C0Affine, p.1 + p.2 ≠ 0 ∧ w0Inv (w0Map p) = p := by
    intro p hp
    rcases p with ⟨u, v⟩
    rcases hp with ⟨heq, hne⟩
    rcases hp_coords (u, v) ⟨heq, hne⟩ with ⟨hu, hv, huv⟩
    dsimp only at heq hu hv huv
    refine ⟨huv, ?_⟩
    have h1m : 1 - v / (u + v) = u / (u + v) := by
      field_simp [huv]
      ring
    ext
    · dsimp only [w0Inv, w0Map]
      rw [h1m]
      field_simp [hu, huv]
      linear_combination heq
    · dsimp only [w0Inv, w0Map]
      rw [h1m]
      field_simp [hu, huv]
      linear_combination heq
  have hright : ∀ w ∈ cStar \ {(1 : ℂ)}, w0Inv w ∈ C0Affine ∧ w0Map (w0Inv w) = w := by
    intro w hw
    have hw0 : w ≠ 0 := hw.1
    have hw1 : w ≠ 1 := hw.2
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [w0Inv]
      field_simp [h1w]
      ring
    · intro h0
      have hfst : w / (1 - w) ^ 2 = 0 := congrArg Prod.fst h0
      exact hw0 ((div_eq_zero_iff.mp hfst).resolve_right (pow_ne_zero 2 h1w))
    · dsimp only [w0Map, w0Inv]
      have hsum : w / (1 - w) ^ 2 + w ^ 2 / (1 - w) ^ 3 = w / (1 - w) ^ 3 := by
        field_simp [h1w]
        ring
      rw [hsum]
      field_simp [hw0, h1w]
  have hmaps : Set.MapsTo w0Map C0Affine (cStar \ {(1 : ℂ)}) := by
    intro p hp
    rcases hp_coords p hp with ⟨hu, hv, huv⟩
    refine ⟨div_ne_zero hv huv, ?_⟩
    intro h1
    have hEq : p.2 = p.1 + p.2 := (div_eq_one_iff_eq huv).mp h1
    exact hu (by linear_combination -hEq)
  have hbij : Set.BijOn w0Map C0Affine (cStar \ {(1 : ℂ)}) := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (hleft p₁ hp₁).2
      have h2 := (hleft p₂ hp₂).2
      rw [← h1, ← h2, hEq]
    · intro w hw
      exact ⟨w0Inv w, (hright w hw).1, (hright w hw).2⟩
  have hval : w0Map (2, -4) = 2 := by
    dsimp only [w0Map]
    norm_num
  have htend : Tendsto (fun U : ℂ => (1 : ℂ) / (U + 1)) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun U : ℂ => (1 : ℂ) / (U + 1)) 0 := by
      apply ContinuousAt.div continuousAt_const
      · exact continuousAt_id.add continuousAt_const
      · norm_num
    simpa using hcont.tendsto
  exact ⟨hbij, hleft, hright, hval, htend⟩

/-! ## 2. Elementary Irrationality of `√2` & Non-Torsion Multiplier Lemmas -/

/-- Strong descent: `2 * a^2 ≠ b^2` for any nonzero integer `a` and any integer `b`. -/
private lemma two_mul_sq_ne_sq_nat : ∀ (a b : ℕ), 0 < a → 2 * a ^ 2 ≠ b ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha heq
    have hb_even : 2 ∣ b := by
      by_contra hodd
      have hb_mod : b % 2 = 1 := by omega
      have hsq_mod : (b ^ 2) % 2 = 1 := by
        rw [sq, Nat.mul_mod, hb_mod]
      have hlhs_mod : (2 * a ^ 2) % 2 = 0 := by omega
      omega
    obtain ⟨b', rfl⟩ := hb_even
    have ha_sq : a ^ 2 = 2 * b' ^ 2 := by
      have : 2 * a ^ 2 = 2 * (2 * b' ^ 2) := by linear_combination heq
      omega
    have ha_even : 2 ∣ a := by
      by_contra hodd
      have ha_mod : a % 2 = 1 := by omega
      have hsq_mod : (a ^ 2) % 2 = 1 := by
        rw [sq, Nat.mul_mod, ha_mod]
      have hrhs_mod : (2 * b' ^ 2) % 2 = 0 := by omega
      omega
    obtain ⟨a', rfl⟩ := ha_even
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < 2 * a' := by omega
    have hstep : 2 * a' ^ 2 = b' ^ 2 := by
      have : 2 * (2 * a' ^ 2) = 2 * b' ^ 2 := by linear_combination ha_sq
      omega
    exact ih a' ha'_lt b' ha'_pos hstep

private lemma sqrt_two_ne_rat (ℓ : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt 2 ≠ (ℓ : ℝ) / (k : ℝ) := by
  intro heq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (k : ℝ) * Real.sqrt 2 = (ℓ : ℝ) := by
    rw [heq, mul_div_cancel₀ _ hk_pos.ne']
  have hsq_real : (2 : ℝ) * (k : ℝ) ^ 2 = (ℓ : ℝ) ^ 2 := by
    calc (2 : ℝ) * (k : ℝ) ^ 2 = ((k : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ = (ℓ : ℝ) ^ 2 := by rw [hmul]
  have hsq_int : (2 : ℤ) * (k : ℤ) ^ 2 = ℓ ^ 2 := by exact_mod_cast hsq_real
  have hsq_nat : 2 * k ^ 2 = ℓ.natAbs ^ 2 := by
    zify
    rw [sq_abs]
    exact hsq_int
  exact two_mul_sq_ne_sq_nat k ℓ.natAbs (by omega) hsq_nat

/-- Every non-trivial interval `(a, b)` not containing `0` contains a real number `x` that is not
equal to `(ℓ : ℝ) / (k : ℝ)` for any `ℓ : ℤ` and `k ≥ 1`. -/
private lemma exists_irrational_in_Ioo_of_not_zero {a b : ℝ} (hab : a < b)
    (h0 : (0 < a) ∨ (b < 0)) :
    ∃ x ∈ Set.Ioo a b, ∀ (ℓ : ℤ) (k : ℕ), 1 ≤ k → x ≠ (ℓ : ℝ) / (k : ℝ) := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / (b - a))
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos hrt2_pos hgap) hN
  have hN_nat_pos : 1 ≤ N := by
    have : (0 : ℕ) < N := Nat.cast_pos.mp hN_pos
    omega
  set step : ℝ := Real.sqrt 2 / (N : ℝ) with hstep_def
  have hstep_pos : 0 < step := div_pos hrt2_pos hN_pos
  have hstep_lt : step < b - a := by
    rw [hstep_def, div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hgap).mp hN
    linarith
  let m : ℤ := ⌊a / step⌋ + 1
  let x : ℝ := (m : ℝ) * step
  have hx_gt : a < x := by
    have hlt : a / step < (m : ℝ) := by
      dsimp only [m]
      exact_mod_cast Int.lt_floor_add_one (a / step)
    have := (div_lt_iff₀ hstep_pos).mp hlt
    linarith
  have hx_lt : x < b := by
    have hle : (⌊a / step⌋ : ℝ) ≤ a / step := Int.floor_le (a / step)
    have hle2 : (⌊a / step⌋ : ℝ) * step ≤ a := (le_div_iff₀ hstep_pos).mp hle
    have hx_eq : x = (⌊a / step⌋ : ℝ) * step + step := by
      dsimp only [x, m]
      push_cast
      ring
    linarith
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hx0 : x = 0 := by simp [x, hm0]
    rcases h0 with ha | hb <;> linarith
  refine ⟨x, ⟨hx_gt, hx_lt⟩, ?_⟩
  intro ℓ k hk hx_rat
  have hm_real_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hk_real_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEq : Real.sqrt 2 = ((ℓ * (N : ℤ) : ℤ) : ℝ) / ((m.natAbs * k : ℕ) : ℝ) ∨
      Real.sqrt 2 = ((-(ℓ * (N : ℤ)) : ℤ) : ℝ) / ((m.natAbs * k : ℕ) : ℝ) := by
    have h1 : (m : ℝ) * Real.sqrt 2 / (N : ℝ) = (ℓ : ℝ) / (k : ℝ) := by
      simpa [x, step, mul_div_assoc] using hx_rat
    have h2 : (m : ℝ) * (k : ℝ) * Real.sqrt 2 = (ℓ : ℝ) * (N : ℝ) := by
      field_simp [hN_pos.ne', hk_real_ne] at h1
      linarith
    rcases Int.natAbs_eq m with hm_pos | hm_neg
    · left
      have hm_cast : (m : ℝ) = (m.natAbs : ℝ) := by
        calc (m : ℝ) = ((m.natAbs : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hm_pos
          _ = (m.natAbs : ℝ) := Int.cast_natCast m.natAbs
      have hm_nat_ne : (m.natAbs : ℝ) ≠ 0 := by rw [← hm_cast]; exact hm_real_ne
      rw [hm_cast] at h2
      push_cast
      field_simp [hm_nat_ne, hk_real_ne]
      linarith
    · right
      have hm_cast : (m : ℝ) = -(m.natAbs : ℝ) := by
        calc (m : ℝ) = ((-(m.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hm_neg
          _ = -(m.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      have hm_nat_ne : (m.natAbs : ℝ) ≠ 0 := by
        intro hz; apply hm_real_ne; rw [hm_cast, hz, neg_zero]
      rw [hm_cast] at h2
      push_cast
      field_simp [hm_nat_ne, hk_real_ne]
      linarith
  have hmk_pos : 1 ≤ m.natAbs * k := by
    have : 1 ≤ m.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm_ne)
    exact Nat.mul_pos this (by omega)
  rcases hEq with hpos | hneg
  · exact sqrt_two_ne_rat (ℓ * (N : ℤ)) (m.natAbs * k) hmk_pos hpos
  · exact sqrt_two_ne_rat (-(ℓ * (N : ℤ))) (m.natAbs * k) hmk_pos hneg

/-- Continuity of `μ` and `ψ` at `0` from `IsHolomorphicUnitOn (openDisk ε)`. -/
private lemma continuousAt_zero_of_holomorphicUnit {ε : ℝ} {f : ℂ → ℂ} (hε : 0 < ε)
    (hf : IsHolomorphicUnitOn (openDisk ε) f) : ContinuousAt f 0 :=
  (hf.1.continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds (zero_mem_openDisk hε))

/-- For a holomorphic unit `μ` with `μ 0 ∈ {2, 2⁻¹}`, near `0` its norm is bounded away from
`0`, `1`, and `∞`. -/
private lemma mu_norm_bounds_near_zero {ε : ℝ} {μ : ℂ → ℂ} (hε : 0 < ε)
    (hμ : IsHolomorphicUnitOn (openDisk ε) μ) (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      (∀ s ∈ openDisk δ, (1 / 3 : ℝ) ≤ ‖μ s‖ ∧ ‖μ s‖ ≤ 3) ∧
      ((∀ s ∈ openDisk δ, (3 / 2 : ℝ) < ‖μ s‖) ∨ (∀ s ∈ openDisk δ, ‖μ s‖ < (3 / 4 : ℝ))) := by
  have hcont : ContinuousAt (fun s => ‖μ s‖) 0 :=
    (continuousAt_zero_of_holomorphicUnit hε hμ).norm
  rcases hμ0 with h2 | hhalf
  · have hnorm0 : ‖μ 0‖ = 2 := by rw [h2]; norm_num
    have hmem : Set.Ioo (3 / 2 : ℝ) 3 ∈ 𝓝 ‖μ 0‖ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hmem)
    refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, min_le_right _ _, ?_, Or.inl ?_⟩
    · intro s hs
      have hball : s ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hs
      have hIoo := hδ₀ hball
      exact ⟨by linarith [hIoo.1], le_of_lt hIoo.2⟩
    · intro s hs
      have hball : s ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hs
      exact (hδ₀ hball).1
  · have hnorm0 : ‖μ 0‖ = 1 / 2 := by rw [hhalf]; norm_num
    have hmem : Set.Ioo (1 / 3 : ℝ) (3 / 4 : ℝ) ∈ 𝓝 ‖μ 0‖ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hmem)
    refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, min_le_right _ _, ?_, Or.inr ?_⟩
    · intro s hs
      have hball : s ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hs
      have hIoo := hδ₀ hball
      exact ⟨le_of_lt hIoo.1, by linarith [hIoo.2]⟩
    · intro s hs
      have hball : s ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hs
      exact (hδ₀ hball).2

/-- For `q(s) = s^2 * ψ(s)` with `ψ` continuous at `0`, `‖q(s)‖ → 0` as `s → 0`. -/
private lemma tendsto_q_norm_zero {ε : ℝ} {ψ : ℂ → ℂ} (hε : 0 < ε)
    (hψ : IsHolomorphicUnitOn (openDisk ε) ψ) :
    Tendsto (fun s : ℂ => ‖s ^ 2 * ψ s‖) (𝓝 0) (𝓝 0) := by
  have hcont_q : ContinuousAt (fun s : ℂ => s ^ 2 * ψ s) 0 :=
    (continuousAt_id.pow 2).mul (continuousAt_zero_of_holomorphicUnit hε hψ)
  simpa using hcont_q.norm.tendsto

/-- Part 4(a) of `AppCSectionAndMultiplierStepProp`: for every fixed `k ≥ 1`, there exists `δ`
such that `(μ s)^k ≠ (s^2 * ψ s)^ℓ` for all `s ∈ puncturedDisk δ` and all `ℓ : ℤ`. -/
lemma multiplier_nonTorsion_fixed_k {ε : ℝ} {μ ψ : ℂ → ℂ} (hε : 0 < ε)
    (hμ : IsHolomorphicUnitOn (openDisk ε) μ) (hψ : IsHolomorphicUnitOn (openDisk ε) ψ)
    (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹)
    (hq : ∀ s ∈ puncturedDisk ε, 0 < ‖s ^ 2 * ψ s‖ ∧ ‖s ^ 2 * ψ s‖ < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ s ∈ puncturedDisk δ, ∀ ℓ : ℤ, (μ s) ^ k ≠ (s ^ 2 * ψ s) ^ ℓ := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hμ_bnd, hμ_ne1⟩ := mu_norm_bounds_near_zero hε hμ hμ0
  have hη_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
  have hq_tend := tendsto_q_norm_zero hε hψ
  have hmem : Set.Iio ((1 / 3 : ℝ) ^ k) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hq_tend (hmem))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le : δ ≤ ε := le_trans (min_le_left _ _) hδ₁_le
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro s hs ℓ hEq
  have hs_open1 : s ∈ openDisk δ₁ := openDisk_mono (min_le_left _ _) (puncturedDisk_subset_openDisk δ hs)
  have hs_open2 : s ∈ Metric.ball (0 : ℂ) δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) (puncturedDisk_subset_openDisk δ hs)
  have hs_puncε : s ∈ puncturedDisk ε := puncturedDisk_mono hδ_le hs
  have hq_pos : 0 < ‖s ^ 2 * ψ s‖ := (hq s hs_puncε).1
  have hq_lt1 : ‖s ^ 2 * ψ s‖ < 1 := (hq s hs_puncε).2
  have hq_small : ‖s ^ 2 * ψ s‖ < (1 / 3 : ℝ) ^ k := hδ₂ hs_open2
  have hμ_ge : (1 / 3 : ℝ) ≤ ‖μ s‖ := (hμ_bnd s hs_open1).1
  have hμ_le : ‖μ s‖ ≤ 3 := (hμ_bnd s hs_open1).2
  have hnorm_eq : ‖μ s‖ ^ k = ‖s ^ 2 * ψ s‖ ^ ℓ := by
    have h := congrArg norm hEq
    simpa [norm_pow, norm_zpow] using h
  rcases lt_trichotomy ℓ 0 with hℓ_neg | rfl | hℓ_pos
  · -- ℓ < 0: ‖q(s)‖^ℓ ≥ ‖q(s)‖⁻¹ > 3^k ≥ ‖μ(s)‖^k
    set m : ℕ := (-ℓ).toNat
    have hm_pos : 1 ≤ m := by omega
    have hℓ_eq : ℓ = -(m : ℤ) := by omega
    have hq_pow_le : ‖s ^ 2 * ψ s‖ ^ m ≤ ‖s ^ 2 * ψ s‖ := by
      calc ‖s ^ 2 * ψ s‖ ^ m ≤ ‖s ^ 2 * ψ s‖ ^ 1 :=
            pow_le_pow_of_le_one hq_pos.le hq_lt1.le hm_pos
        _ = ‖s ^ 2 * ψ s‖ := pow_one _
    have hq_inv_gt : (3 : ℝ) ^ k < (‖s ^ 2 * ψ s‖ ^ m)⁻¹ := by
      have h1 : ‖s ^ 2 * ψ s‖ ^ m < ((3 : ℝ) ^ k)⁻¹ := by
        calc ‖s ^ 2 * ψ s‖ ^ m ≤ ‖s ^ 2 * ψ s‖ := hq_pow_le
          _ < (1 / 3 : ℝ) ^ k := hq_small
          _ = ((3 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      have hpos_m : 0 < ‖s ^ 2 * ψ s‖ ^ m := pow_pos hq_pos m
      have hpos_3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      calc (3 : ℝ) ^ k = (((3 : ℝ) ^ k)⁻¹)⁻¹ := (inv_inv _).symm
        _ < (‖s ^ 2 * ψ s‖ ^ m)⁻¹ := inv_strictAnti₀ hpos_m h1
    have hμ_pow_le : ‖μ s‖ ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hμ_le k
    have hzpow_eq : ‖s ^ 2 * ψ s‖ ^ ℓ = (‖s ^ 2 * ψ s‖ ^ m)⁻¹ := by
      rw [hℓ_eq, zpow_neg, zpow_natCast]
    linarith
  · -- ℓ = 0: ‖μ(s)‖^k ≠ 1
    rw [zpow_zero] at hnorm_eq
    rcases hμ_ne1 with hgt | hlt
    · have h1 : (1 : ℝ) < ‖μ s‖ := by linarith [hgt s hs_open1]
      have hpow_gt : (1 : ℝ) < ‖μ s‖ ^ k := one_lt_pow₀ h1 (by omega)
      linarith
    · have h1 : ‖μ s‖ < 1 := by linarith [hlt s hs_open1]
      have hpow_lt : ‖μ s‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) h1 (by omega)
      linarith
  · -- ℓ > 0: ‖q(s)‖^ℓ ≤ ‖q(s)‖ < (1/3)^k ≤ ‖μ(s)‖^k
    set m : ℕ := ℓ.toNat
    have hm_pos : 1 ≤ m := by omega
    have hℓ_eq : ℓ = (m : ℤ) := by omega
    have hq_pow_le : ‖s ^ 2 * ψ s‖ ^ m ≤ ‖s ^ 2 * ψ s‖ := by
      calc ‖s ^ 2 * ψ s‖ ^ m ≤ ‖s ^ 2 * ψ s‖ ^ 1 :=
            pow_le_pow_of_le_one hq_pos.le hq_lt1.le hm_pos
        _ = ‖s ^ 2 * ψ s‖ := pow_one _
    have hμ_pow_ge : (1 / 3 : ℝ) ^ k ≤ ‖μ s‖ ^ k :=
      pow_le_pow_left₀ (by norm_num) hμ_ge k
    have hzpow_eq : ‖s ^ 2 * ψ s‖ ^ ℓ = ‖s ^ 2 * ψ s‖ ^ m := by
      rw [hℓ_eq, zpow_natCast]
    linarith

/-- Part 4(b) of `AppCSectionAndMultiplierStepProp`: in every arbitrarily small punctured disk
around `0`, there exists a parameter `s` where `μ(s)` is simultaneously non-torsion of all
orders `k ≥ 1` modulo `q(s) = s^2 * ψ(s)`. -/
lemma multiplier_simultaneous_nonTorsion {ε : ℝ} {μ ψ : ℂ → ℂ} (hε : 0 < ε)
    (hμ : IsHolomorphicUnitOn (openDisk ε) μ) (hψ : IsHolomorphicUnitOn (openDisk ε) ψ)
    (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹)
    (hq : ∀ s ∈ puncturedDisk ε, 0 < ‖s ^ 2 * ψ s‖ ∧ ‖s ^ 2 * ψ s‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ∃ s ∈ puncturedDisk r, ∀ k : ℕ, 1 ≤ k → ∀ ℓ : ℤ, (μ s) ^ k ≠ (s ^ 2 * ψ s) ^ ℓ := by
  obtain ⟨δ, hδ_pos, hδ_le, hμ_bnd, hμ_ne1⟩ := mu_norm_bounds_near_zero hε hμ hμ0
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro r hr_pos hr_lt
  let F : ℝ → ℝ := fun t => Real.log ‖μ (t : ℂ)‖ / Real.log ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖
  -- Helper: any t ∈ (0, r) gives (t : ℂ) ∈ puncturedDisk δ ⊆ puncturedDisk ε
  have ht_mem : ∀ t : ℝ, 0 < t → t < r → (t : ℂ) ∈ puncturedDisk δ := by
    intro t ht0 htr
    rw [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact ⟨lt_trans htr hr_lt, Complex.ofReal_ne_zero.mpr ht0.ne'⟩
  have hlogq_neg : ∀ t : ℝ, 0 < t → t < r → Real.log ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ < 0 := by
    intro t ht0 htr
    have hp := puncturedDisk_mono hδ_le (ht_mem t ht0 htr)
    exact Real.log_neg (hq _ hp).1 (hq _ hp).2
  have hlogμ_ne : ∀ t : ℝ, 0 < t → t < r →
      (0 < Real.log ‖μ (t : ℂ)‖) ∨ (Real.log ‖μ (t : ℂ)‖ < 0) := by
    intro t ht0 htr
    have ho : (t : ℂ) ∈ openDisk δ := puncturedDisk_subset_openDisk δ (ht_mem t ht0 htr)
    have hpos : 0 < ‖μ (t : ℂ)‖ := lt_of_lt_of_le (by norm_num) (hμ_bnd _ ho).1
    rcases hμ_ne1 with hgt | hlt
    · exact Or.inl (Real.log_pos (by linarith [hgt _ ho]))
    · exact Or.inr (Real.log_neg hpos (by linarith [hlt _ ho]))
  -- Pick t₁ = r / 2 ∈ (0, r)
  set t₁ : ℝ := r / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  have ht₁_lt : t₁ < r := by dsimp only [t₁]; linarith
  have hFt₁_ne : F t₁ ≠ 0 := by
    dsimp only [F]
    have hden_ne : Real.log ‖(t₁ : ℂ) ^ 2 * ψ (t₁ : ℂ)‖ ≠ 0 := (hlogq_neg t₁ ht₁_pos ht₁_lt).ne
    have hnum_ne : Real.log ‖μ (t₁ : ℂ)‖ ≠ 0 := by
      rcases hlogμ_ne t₁ ht₁_pos ht₁_lt with h | h
      · exact h.ne'
      · exact h.ne
    exact div_ne_zero hnum_ne hden_ne
  -- Since ‖q(t)‖ → 0 as t → 0+, we can pick t₂ ∈ (0, t₁) with |F t₂| < |F t₁|
  have hM_pos : 0 < Real.log 3 / |F t₁| := div_pos (Real.log_pos (by norm_num)) (abs_pos.mpr hFt₁_ne)
  have hexp_pos : 0 < Real.exp (-(Real.log 3 / |F t₁|)) := Real.exp_pos _
  have hq_tend := tendsto_q_norm_zero hε hψ
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.mem_nhds_iff.mp (hq_tend (Iio_mem_nhds hexp_pos))
  set t₂ : ℝ := min (t₁ / 2) (δ₂ / 2)
  have ht₂_pos : 0 < t₂ := lt_min (by positivity) (by positivity)
  have ht₂_lt_t₁ : t₂ < t₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₂_lt_r : t₂ < r := lt_trans ht₂_lt_t₁ ht₁_lt
  have ht₂_ball : (t₂ : ℂ) ∈ Metric.ball (0 : ℂ) δ₂ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₂_pos.le]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq_t₂_lt : ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖ < Real.exp (-(Real.log 3 / |F t₁|)) := hδ₂ ht₂_ball
  have hq_t₂_pos : 0 < ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖ :=
    (hq _ (puncturedDisk_mono hδ_le (ht_mem t₂ ht₂_pos ht₂_lt_r))).1
  have hlogq_t₂_lt : Real.log ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖ < -(Real.log 3 / |F t₁|) := by
    calc Real.log ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖
        < Real.log (Real.exp (-(Real.log 3 / |F t₁|))) := Real.log_lt_log hq_t₂_pos hq_t₂_lt
      _ = -(Real.log 3 / |F t₁|) := Real.log_exp _
  have hlogμ_t₂_abs : |Real.log ‖μ (t₂ : ℂ)‖| ≤ Real.log 3 := by
    have ho : (t₂ : ℂ) ∈ openDisk δ := puncturedDisk_subset_openDisk δ (ht_mem t₂ ht₂_pos ht₂_lt_r)
    have h1 : (1 / 3 : ℝ) ≤ ‖μ (t₂ : ℂ)‖ := (hμ_bnd _ ho).1
    have h2 : ‖μ (t₂ : ℂ)‖ ≤ 3 := (hμ_bnd _ ho).2
    have hpos : 0 < ‖μ (t₂ : ℂ)‖ := by linarith
    rw [abs_le]
    constructor
    · calc -(Real.log 3) = Real.log (1 / 3 : ℝ) := by rw [one_div, Real.log_inv]
        _ ≤ Real.log ‖μ (t₂ : ℂ)‖ := Real.log_le_log (by norm_num) h1
    · exact Real.log_le_log hpos h2
  have hFt₂_abs_lt : |F t₂| < |F t₁| := by
    dsimp only [F]
    rw [abs_div]
    have hden_abs : Real.log 3 / |F t₁| < |Real.log ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖| := by
      rw [abs_of_neg (hlogq_neg t₂ ht₂_pos ht₂_lt_r)]
      linarith
    have hden_pos : 0 < |Real.log ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖| :=
      lt_trans hM_pos hden_abs
    rw [div_lt_iff₀ hden_pos]
    calc |Real.log ‖μ (t₂ : ℂ)‖| ≤ Real.log 3 := hlogμ_t₂_abs
      _ = |F t₁| * (Real.log 3 / |F t₁|) := by
          rw [mul_div_cancel₀ _ (abs_pos.mpr hFt₁_ne).ne']
      _ < |F t₁| * |Real.log ‖(t₂ : ℂ) ^ 2 * ψ (t₂ : ℂ)‖| :=
          mul_lt_mul_of_pos_left hden_abs (abs_pos.mpr hFt₁_ne)
  -- Continuity of F on [t₂, t₁]
  have hF_cont : ContinuousOn F (Set.Icc t₂ t₁) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ht₂_pos ht.1
    have htr : t < r := lt_of_le_of_lt ht.2 ht₁_lt
    have ho : (t : ℂ) ∈ openDisk ε :=
      openDisk_mono hδ_le (puncturedDisk_subset_openDisk δ (ht_mem t ht0 htr))
    have hμ_cont : ContinuousAt (fun x : ℝ => ‖μ (x : ℂ)‖) t :=
      ((hμ.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ho)).comp
        Complex.continuous_ofReal.continuousAt).norm
    have hψ_cont : ContinuousAt (fun x : ℝ => ψ (x : ℂ)) t :=
      (hψ.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ho)).comp
        Complex.continuous_ofReal.continuousAt
    have hq_cont : ContinuousAt (fun x : ℝ => ‖(x : ℂ) ^ 2 * ψ (x : ℂ)‖) t :=
      ((Complex.continuous_ofReal.continuousAt.pow 2).mul hψ_cont).norm
    have hμ_ne0 : ‖μ (t : ℂ)‖ ≠ 0 :=
      (lt_of_lt_of_le (by norm_num) (hμ_bnd _ (puncturedDisk_subset_openDisk δ (ht_mem t ht0 htr))).1).ne'
    have hq_ne0 : ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ ≠ 0 :=
      (hq _ (puncturedDisk_mono hδ_le (ht_mem t ht0 htr))).1.ne'
    have hden_ne0 : Real.log ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ ≠ 0 := (hlogq_neg t ht0 htr).ne
    exact ((hμ_cont.log hμ_ne0).div (hq_cont.log hq_ne0) hden_ne0).continuousWithinAt
  -- F has strict constant sign on (0, r), so F t₁ and F t₂ have the same sign and F t₁ ≠ F t₂
  have hex_x : ∃ x ∈ Set.Icc (min (F t₁) (F t₂)) (max (F t₁) (F t₂)),
      ∀ (ℓ : ℤ) (k : ℕ), 1 ≤ k → x ≠ (ℓ : ℝ) / (k : ℝ) := by
    have hsign_same : (0 < F t₁ ∧ 0 < F t₂) ∨ (F t₁ < 0 ∧ F t₂ < 0) := by
      rcases hμ_ne1 with hgt | hlt
      · right
        have h1 : 0 < Real.log ‖μ (t₁ : ℂ)‖ :=
          Real.log_pos (by linarith [hgt _ (puncturedDisk_subset_openDisk δ (ht_mem t₁ ht₁_pos ht₁_lt))])
        have h2 : 0 < Real.log ‖μ (t₂ : ℂ)‖ :=
          Real.log_pos (by linarith [hgt _ (puncturedDisk_subset_openDisk δ (ht_mem t₂ ht₂_pos ht₂_lt_r))])
        exact ⟨div_neg_of_pos_of_neg h1 (hlogq_neg t₁ ht₁_pos ht₁_lt),
          div_neg_of_pos_of_neg h2 (hlogq_neg t₂ ht₂_pos ht₂_lt_r)⟩
      · left
        have h1pos : 0 < ‖μ (t₁ : ℂ)‖ :=
          lt_of_lt_of_le (by norm_num) (hμ_bnd _ (puncturedDisk_subset_openDisk δ (ht_mem t₁ ht₁_pos ht₁_lt))).1
        have h2pos : 0 < ‖μ (t₂ : ℂ)‖ :=
          lt_of_lt_of_le (by norm_num) (hμ_bnd _ (puncturedDisk_subset_openDisk δ (ht_mem t₂ ht₂_pos ht₂_lt_r))).1
        have h1 : Real.log ‖μ (t₁ : ℂ)‖ < 0 :=
          Real.log_neg h1pos (by linarith [hlt _ (puncturedDisk_subset_openDisk δ (ht_mem t₁ ht₁_pos ht₁_lt))])
        have h2 : Real.log ‖μ (t₂ : ℂ)‖ < 0 :=
          Real.log_neg h2pos (by linarith [hlt _ (puncturedDisk_subset_openDisk δ (ht_mem t₂ ht₂_pos ht₂_lt_r))])
        exact ⟨div_pos_of_neg_of_neg h1 (hlogq_neg t₁ ht₁_pos ht₁_lt),
          div_pos_of_neg_of_neg h2 (hlogq_neg t₂ ht₂_pos ht₂_lt_r)⟩
    have hlt_minmax : min (F t₁) (F t₂) < max (F t₁) (F t₂) := by
      have hne : F t₁ ≠ F t₂ := by
        intro heq; rw [heq] at hFt₂_abs_lt; exact lt_irrefl _ hFt₂_abs_lt
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hnot0 : 0 < min (F t₁) (F t₂) ∨ max (F t₁) (F t₂) < 0 := by
      rcases hsign_same with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (lt_min h1 h2)
      · exact Or.inr (max_lt h1 h2)
    obtain ⟨x, hx_mem, hx_irr⟩ := exists_irrational_in_Ioo_of_not_zero hlt_minmax hnot0
    exact ⟨x, ⟨hx_mem.1.le, hx_mem.2.le⟩, hx_irr⟩
  obtain ⟨x, hx_Icc, hx_irr⟩ := hex_x
  -- Apply Intermediate Value Theorem on [t₂, t₁]
  have hx_img : x ∈ F '' Set.Icc t₂ t₁ := by
    rcases le_total (F t₂) (F t₁) with hle | hle
    · apply intermediate_value_Icc ht₂_lt_t₁.le hF_cont
      rwa [min_eq_right hle, max_eq_left hle] at hx_Icc
    · apply intermediate_value_Icc' ht₂_lt_t₁.le hF_cont
      rwa [min_eq_left hle, max_eq_right hle] at hx_Icc
  obtain ⟨t, ht_Icc, hFt_eq⟩ := hx_img
  have ht_pos : 0 < t := lt_of_lt_of_le ht₂_pos ht_Icc.1
  have ht_lt_r : t < r := lt_of_le_of_lt ht_Icc.2 ht₁_lt
  refine ⟨(t : ℂ), ?_, ?_⟩
  · rw [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact ⟨ht_lt_r, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
  · intro k hk ℓ hEq
    have hnorm_eq : ‖μ (t : ℂ)‖ ^ k = ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ ^ ℓ := by
      have h := congrArg norm hEq
      simpa [norm_pow, norm_zpow] using h
    have hlog_eq : Real.log (‖μ (t : ℂ)‖ ^ k) = Real.log (‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ ^ ℓ) :=
      congrArg Real.log hnorm_eq
    rw [Real.log_pow, Real.log_zpow] at hlog_eq
    have hden_ne : Real.log ‖(t : ℂ) ^ 2 * ψ (t : ℂ)‖ ≠ 0 := (hlogq_neg t ht_pos ht_lt_r).ne
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_eq : x = (ℓ : ℝ) / (k : ℝ) := by
      rw [← hFt_eq]
      dsimp only [F]
      rw [div_eq_div_iff hden_ne hk_ne]
      linarith
    exact hx_irr ℓ k hk hx_eq

/-! ## 3. Main Theorem (`AppCSectionAndMultiplierStepProp`) -/

theorem appCSectionAndMultiplierStep_proof : AppCSectionAndMultiplierStepProp := by
  refine ⟨section1_on_weierstrass,
    section1_at_zero,
    rational_coordinate_bijection,
    fun ε μ ψ hε hμ hψ hμ0 hq =>
      ⟨fun k hk => multiplier_nonTorsion_fixed_k hε hμ hψ hμ0 hq k hk,
       multiplier_simultaneous_nonTorsion hε hμ hψ hμ0 hq⟩⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier
