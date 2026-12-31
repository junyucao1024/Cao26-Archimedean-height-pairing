module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ArchimedeanHeightPairing.NonHolder.Core

@[expose] public section
noncomputable section

/-!
# Invariants and singular locus of the first Weierstrass equation
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants

open Polynomial ArchimedeanHeightPairing.NonHolder.Core

/-! ## 1. Mod-`p` Separability Lifting to `ℂ[X]` (Zero `native_decide`) -/

/-- Clear denominators of a polynomial in `ℚ[X]` to obtain an integer polynomial `g` with
`g.map (Int.castRingHom ℚ) = C (D : ℚ) * f` for a nonzero natural number `D`. -/
private lemma exists_int_poly_clearing_den (f : Polynomial ℚ) :
    ∃ (D : ℕ) (g : Polynomial ℤ), D ≠ 0 ∧
      g.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f := by
  let D : ℕ := f.support.prod (fun i => (f.coeff i).den)
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (f.coeff i).pos)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let g : Polynomial ℤ :=
    ∑ i ∈ f.support, Polynomial.monomial i ((f.coeff i).num * ((D / (f.coeff i).den : ℕ) : ℤ))
  refine ⟨D, g, hD_ne, ?_⟩
  ext n
  simp only [g, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_C_mul]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp only [Finsupp.single_eq_same, map_mul, eq_intCast, Int.cast_natCast]
      have hdvd : (f.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hn
      have hden_ne : ((f.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff n).den_nz
      have hmul : ((D / (f.coeff n).den : ℕ) : ℚ) * ((f.coeff n).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hnum : ((f.coeff n).num : ℚ) = f.coeff n * ((f.coeff n).den : ℚ) := by
        calc ((f.coeff n).num : ℚ)
            = ((f.coeff n).num : ℚ) / ((f.coeff n).den : ℚ) * ((f.coeff n).den : ℚ) :=
                (div_mul_cancel₀ _ hden_ne).symm
          _ = f.coeff n * ((f.coeff n).den : ℚ) := by rw [Rat.num_div_den]
      calc ((f.coeff n).num : ℚ) * ((D / (f.coeff n).den : ℕ) : ℚ)
          = (f.coeff n) * (((D / (f.coeff n).den : ℕ) : ℚ) * ((f.coeff n).den : ℚ)) := by
              rw [hnum]; ring
        _ = (D : ℚ) * f.coeff n := by rw [hmul]; ring
    · intro b _ hbn
      simp [hbn]
    · intro hna; exact absurd hn hna
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_sum]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ n := fun h => hn (h ▸ hb)
    simp [hbn]

/-- If `P ∈ ℤ[X]` has leading coefficient non-zero modulo a prime `p` and its reduction
`P mod p ∈ (ZMod p)[X]` is separable, then `P` embedded in `ℂ[X]` is separable. -/
lemma separable_map_complex_of_mod_prime {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ)
    (hlc : (P.leadingCoeff : ZMod p) ≠ 0)
    (hsep_mod : (P.map (Int.castRingHom (ZMod p))).Separable) :
    (P.map (Int.castRingHom ℂ)).Separable := by
  have hcomp : P.map (Int.castRingHom ℂ) =
      (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [hcomp, Polynomial.separable_map]
  set Pq : Polynomial ℚ := P.map (Int.castRingHom ℚ) with hPq_def
  by_contra hnot
  rw [Polynomial.Separable] at hnot
  set d : Polynomial ℚ := EuclideanDomain.gcd Pq Pq.derivative with hd_def
  have hd_dvd_P : d ∣ Pq := EuclideanDomain.gcd_dvd_left Pq Pq.derivative
  have hd_dvd_dP : d ∣ Pq.derivative := EuclideanDomain.gcd_dvd_right Pq Pq.derivative
  have hnot_unit_d : ¬ IsUnit d := by
    intro hu
    apply hnot
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdA Pq Pq.derivative,
      (u⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdB Pq Pq.derivative, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Pq Pq.derivative
    calc ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * EuclideanDomain.gcdA Pq Pq.derivative * Pq +
          ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * EuclideanDomain.gcdB Pq Pq.derivative *
            Pq.derivative
        = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
            (Pq * EuclideanDomain.gcdA Pq Pq.derivative +
              Pq.derivative * EuclideanDomain.gcdB Pq Pq.derivative) := by ring
      _ = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * d := by rw [← hbez]
      _ = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * (u : Polynomial ℚ) := by rw [← hu_eq]
      _ = 1 := Units.inv_mul u
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero, Int.cast_zero] at hlc
    exact hlc rfl
  have hPq_ne : Pq ≠ 0 := by
    intro h0
    have hlc0 : Pq.leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    have hlc_eq : Pq.leadingCoeff = (P.leadingCoeff : ℚ) := by
      rw [hPq_def, Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      rfl
    rw [hlc_eq] at hlc0
    exact hP_ne (Polynomial.leadingCoeff_eq_zero.mp (Int.cast_eq_zero.mp hlc0))
  have hd_ne : d ≠ 0 := fun h0 => hPq_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_P))
  have hd_deg_pos : 1 ≤ d.natDegree := by
    by_contra hlt
    push Not at hlt
    have hdeg0 : d.natDegree = 0 := Nat.lt_one_iff.mp hlt
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hd_ne hnot_unit_d
    have hc_ne : d.coeff 0 ≠ 0 := fun hc => hd_ne (by rw [hc, map_zero])
    exact hnot_unit_d (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne))
  obtain ⟨D, g₀, hD_ne, hg₀_map⟩ := exists_int_poly_clearing_den d
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hg₀_map
    have hCD_ne : Polynomial.C (D : ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_ne)
    exact mul_ne_zero hCD_ne hd_ne hg₀_map.symm
  let g : Polynomial ℤ := g₀.primPart
  have hg_prim : g.IsPrimitive := Polynomial.isPrimitive_primPart g₀
  have hg₀_eq : Polynomial.C g₀.content * g = g₀ :=
    (Polynomial.eq_C_content_mul_primPart g₀).symm
  have hcont_ne : g₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hg₀_ne
  have hg_map_assoc : ∃ c : ℚ, c ≠ 0 ∧ g.map (Int.castRingHom ℚ) = Polynomial.C c * d := by
    refine ⟨(D : ℚ) / (g₀.content : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr hD_ne)
      (Int.cast_ne_zero.mpr hcont_ne), ?_⟩
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hg₀_eq
    rw [Polynomial.map_mul, Polynomial.map_C, hg₀_map] at h1
    have hc_ne : (g₀.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
    calc g.map (Int.castRingHom ℚ)
        = Polynomial.C ((g₀.content : ℚ)⁻¹) *
            (Polynomial.C (g₀.content : ℚ) * g.map (Int.castRingHom ℚ)) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = Polynomial.C ((g₀.content : ℚ)⁻¹) * (Polynomial.C (D : ℚ) * d) := by
              simpa using congrArg (Polynomial.C ((g₀.content : ℚ)⁻¹) * ·) h1
      _ = Polynomial.C ((D : ℚ) / (g₀.content : ℚ)) * d := by
              rw [← mul_assoc, ← Polynomial.C_mul, div_eq_inv_mul, mul_comm]
  obtain ⟨c, hc_ne, hg_map⟩ := hg_map_assoc
  have hgq_dvd_Pq : g.map (Int.castRingHom ℚ) ∣ Pq := by
    obtain ⟨q, hq⟩ := hd_dvd_P
    refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
    rw [hg_map, hq]
    calc d * q = (Polynomial.C c * Polynomial.C c⁻¹) * (d * q) := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
      _ = Polynomial.C c * d * (Polynomial.C c⁻¹ * q) := by ring
  have hgq_dvd_dPq : g.map (Int.castRingHom ℚ) ∣ P.derivative.map (Int.castRingHom ℚ) := by
    have hder : Pq.derivative = P.derivative.map (Int.castRingHom ℚ) := by
      rw [hPq_def, Polynomial.derivative_map]
    rw [← hder]
    obtain ⟨q, hq⟩ := hd_dvd_dP
    refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
    rw [hg_map, hq]
    calc d * q = (Polynomial.C c * Polynomial.C c⁻¹) * (d * q) := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
      _ = Polynomial.C c * d * (Polynomial.C c⁻¹ * q) := by ring
  have hg_dvd_P : g ∣ P :=
    (hg_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr hgq_dvd_Pq
  have hg_dvd_dP : g ∣ P.derivative :=
    (hg_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr hgq_dvd_dPq
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hgp_dvd_Pp : g.map φ ∣ P.map φ := Polynomial.map_dvd φ hg_dvd_P
  have hgp_dvd_dPp : g.map φ ∣ (P.map φ).derivative := by
    rw [Polynomial.derivative_map]
    exact Polynomial.map_dvd φ hg_dvd_dP
  have hgp_unit : IsUnit (g.map φ) := hsep_mod.isUnit_of_dvd' hgp_dvd_Pp hgp_dvd_dPp
  have hgp_deg0 : (g.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgp_unit
  obtain ⟨qP, hqP⟩ := hg_dvd_P
  have hglc_ne : φ g.leadingCoeff ≠ 0 := by
    intro h0
    have hlc_mul : P.leadingCoeff = g.leadingCoeff * qP.leadingCoeff := by
      rw [hqP, Polynomial.leadingCoeff_mul]
    have : φ P.leadingCoeff = 0 := by rw [hlc_mul, map_mul, h0, zero_mul]
    exact hlc this
  have hdeg_eq : (g.map φ).natDegree = g.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]
    exact hglc_ne
  have hg_deg_eq_d : g.natDegree = d.natDegree := by
    have h1 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
    rw [← h1, hg_map, Polynomial.natDegree_C_mul hc_ne]
  omega

/-! ## 2. Explicit Polynomial Identities for `appCWeierstrassPolyCurve` -/

lemma appC_a_degrees :
    appCWeierstrassPolyCurve.a₁.natDegree ≤ 2 ∧
      appCWeierstrassPolyCurve.a₂.natDegree ≤ 4 ∧
      appCWeierstrassPolyCurve.a₃.natDegree ≤ 6 ∧
      appCWeierstrassPolyCurve.a₄.natDegree ≤ 8 ∧
      appCWeierstrassPolyCurve.a₆.natDegree ≤ 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [appCWeierstrassPolyCurve]
  · simp [appCWeierstrassPolyCurve]
  · simp [appCWeierstrassPolyCurve]
  · simp [appCWeierstrassPolyCurve]
  · change (2 * X ^ 2 - 6 * X ^ 6 + X ^ 12 : Polynomial ℂ).natDegree ≤ 12
    compute_degree!

lemma appC_c4_eq : appCWeierstrassPolyCurve.c₄ = 1 + 48 * X ^ 2 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    appCWeierstrassPolyCurve]
  ring

lemma appC_c4_separable : appCWeierstrassPolyCurve.c₄.Separable := by
  rw [appC_c4_eq, Polynomial.Separable]
  have hder : Polynomial.derivative (1 + 48 * X ^ 2 : Polynomial ℂ) = 96 * X := by
    simp [Polynomial.derivative_pow, map_ofNat]
    ring
  rw [hder]
  refine ⟨1, Polynomial.C (-(1 / 2 : ℂ)) * X, ?_⟩
  have hc : Polynomial.C (-(1 / 2 : ℂ)) * (96 : Polynomial ℂ) = -48 := by
    rw [← map_ofNat Polynomial.C 96, ← Polynomial.C_mul]
    have hnum : (-(1 / 2 : ℂ)) * (96 : ℂ) = -48 := by norm_num
    rw [hnum, map_neg, map_ofNat]
  calc (1 : Polynomial ℂ) * (1 + 48 * X ^ 2) + Polynomial.C (-(1 / 2 : ℂ)) * X * (96 * X)
      = 1 + 48 * X ^ 2 + (Polynomial.C (-(1 / 2 : ℂ)) * 96) * X ^ 2 := by ring
    _ = 1 := by rw [hc]; ring

/-! ## 3. Infinity Chart & Smoothness of the Fiber at `s = ∞` -/

lemma infinity_chart_identity (s u v : ℂ) (hs : s ≠ 0) :
    let w : ℂ := s⁻¹
    let uTilde : ℂ := w ^ 4 * u
    let vTilde : ℂ := w ^ 6 * v
    w ^ 12 * appCAffineEquation s u v =
      vTilde ^ 2 + w ^ 2 * uTilde * vTilde -
        (uTilde ^ 3 - w ^ 6 * uTilde + (2 * w ^ 10 - 6 * w ^ 6 + 1)) := by
  dsimp only
  unfold appCAffineEquation
  field_simp [hs]

lemma infinityFiber_Delta_ne_zero : infinityFiberCurve.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, infinityFiberCurve]
  norm_num

/-! ## 4. Discriminant `Δ = X^2 Δ₀`, Degree `24`, Mod-`5` Separability, & Non-Constant `j` -/

/-- Integer polynomial model of `Δ₀(s)`. -/
noncomputable def appCDelta0Int : Polynomial ℤ :=
  -432 * X ^ 22 + 5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
    10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2

/-- Complex polynomial `Δ₀(s) = Δ(s) / s^2`. -/
noncomputable def appCDelta0 : Polynomial ℂ :=
  appCDelta0Int.map (Int.castRingHom ℂ)

lemma appCDelta0_eq :
    appCDelta0 = -432 * X ^ 22 + 5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
      10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2 := by
  simp [appCDelta0, appCDelta0Int]

lemma appC_Delta_eq_X_sq_mul_Delta0 :
    appCWeierstrassPolyCurve.Δ = X ^ 2 * appCDelta0 := by
  rw [appCDelta0_eq]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, appCWeierstrassPolyCurve]
  ring

lemma appCDelta0_eval_zero : appCDelta0.eval 0 = -2 := by
  rw [appCDelta0_eq]
  simp

lemma appC_Delta_natDegree : appCWeierstrassPolyCurve.Δ.natDegree = 24 := by
  rw [appC_Delta_eq_X_sq_mul_Delta0, appCDelta0_eq]
  have hexp :
      X ^ 2 * (-432 * X ^ 22 + 5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
        10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2 : Polynomial ℂ) =
      Polynomial.C (-432 : ℂ) * X ^ 24 +
        (5184 * X ^ 18 - 1800 * X ^ 14 - 15553 * X ^ 12 +
          10800 * X ^ 8 + 70 * X ^ 6 - 1871 * X ^ 4 - 2 * X ^ 2) := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hexp]
  have hlt :
      (5184 * X ^ 18 - 1800 * X ^ 14 - 15553 * X ^ 12 +
        10800 * X ^ 8 + 70 * X ^ 6 - 1871 * X ^ 4 - 2 * X ^ 2 : Polynomial ℂ).natDegree <
      (Polynomial.C (-432 : ℂ) * X ^ 24).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow 24 (-432 : ℂ) (by norm_num)]
    have hle :
        (5184 * X ^ 18 - 1800 * X ^ 14 - 15553 * X ^ 12 +
          10800 * X ^ 8 + 70 * X ^ 6 - 1871 * X ^ 4 - 2 * X ^ 2 : Polynomial ℂ).natDegree ≤ 18 := by
      compute_degree!
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul_X_pow 24 (-432 : ℂ) (by norm_num)]

lemma appCDelta0Int_leadingCoeff : appCDelta0Int.leadingCoeff = -432 := by
  have hexp :
      appCDelta0Int = Polynomial.C (-432 : ℤ) * X ^ 22 +
        (5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
          10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2) := by
    unfold appCDelta0Int
    simp only [map_neg, map_ofNat]
    ring
  rw [hexp]
  have hlt :
      (5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
        10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2 : Polynomial ℤ).natDegree <
      (Polynomial.C (-432 : ℤ) * X ^ 22).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow 22 (-432 : ℤ) (by norm_num)]
    have hle :
        (5184 * X ^ 16 - 1800 * X ^ 12 - 15553 * X ^ 10 +
          10800 * X ^ 6 + 70 * X ^ 4 - 1871 * X ^ 2 - 2 : Polynomial ℤ).natDegree ≤ 16 := by
      compute_degree!
    omega
  rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
    Polynomial.leadingCoeff_C_mul_X_pow]

lemma appCDelta0_mod5_separable :
    (appCDelta0Int.map (Int.castRingHom (ZMod 5))).Separable := by
  let φ : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    have h5c : (5 : ZMod 5) = 0 := by decide
    rw [← map_ofNat Polynomial.C 5, h5c, map_zero]
  let P5Z : Polynomial ℤ := -2 * X ^ 22 - X ^ 16 + 2 * X ^ 10 - X ^ 2 - 2
  let dP5Z : Polynomial ℤ := X ^ 21 - X ^ 15 - 2 * X
  let uZ : Polynomial ℤ :=
    -2 * X ^ 20 + X ^ 18 + X ^ 16 + 2 * X ^ 14 - 2 * X ^ 12 - 2 * X ^ 10 + X ^ 2 + 2
  let vZ : Polynomial ℤ :=
    X ^ 21 + 2 * X ^ 19 + 2 * X ^ 17 - 2 * X ^ 15 - X ^ 13 - X ^ 11 - X ^ 9 + 2 * X ^ 3 - 2 * X
  let qZ : Polynomial ℤ :=
    X ^ 42 - X ^ 36 - X ^ 30 + X ^ 28 + X ^ 26 + X ^ 24 - 2 * X ^ 22 - X ^ 20 - 2 * X ^ 18 +
      2 * X ^ 12 + 2 * X ^ 10 - X ^ 4 - 1
  have hP_cong : appCDelta0Int = P5Z + 5 * (-86 * X ^ 22 + 1037 * X ^ 16 - 360 * X ^ 12 -
      3111 * X ^ 10 + 2160 * X ^ 6 + 14 * X ^ 4 - 374 * X ^ 2) := by
    unfold appCDelta0Int P5Z
    ring
  have hP_mod : appCDelta0Int.map φ = P5Z.map φ := by
    rw [hP_cong, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h5, zero_mul, add_zero]
  have hdP_eq : (P5Z.map φ).derivative = dP5Z.map φ := by
    have hdZ : P5Z.derivative = dP5Z + 5 * (-9 * X ^ 21 - 3 * X ^ 15 + 4 * X ^ 9) := by
      simp only [P5Z, dP5Z, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_neg, Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      ring
    rw [Polynomial.derivative_map, hdZ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_ofNat, h5, zero_mul, add_zero]
  have hbezZ : uZ * P5Z + vZ * dP5Z = 1 + 5 * qZ := by
    dsimp only [uZ, vZ, P5Z, dP5Z, qZ]
    ring
  rw [Polynomial.Separable, hP_mod, hdP_eq]
  refine ⟨uZ.map φ, vZ.map φ, ?_⟩
  have hbez5 := congrArg (Polynomial.map φ) hbezZ
  simpa [Polynomial.map_add, Polynomial.map_mul, h5] using hbez5

lemma appCDelta0_separable : appCDelta0.Separable := by
  have hlc5 : ((-432 : ℤ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply separable_map_complex_of_mod_prime (p := 5) appCDelta0Int
  · rw [appCDelta0Int_leadingCoeff]
    exact hlc5
  · exact appCDelta0_mod5_separable

lemma appC_jInvariant_nonconstant :
    ∃ s₁ s₂ : ℂ,
      (appCWeierstrassCurve s₁).Δ ≠ 0 ∧ (appCWeierstrassCurve s₂).Δ ≠ 0 ∧
      (appCWeierstrassCurve s₁).c₄ ^ 3 / (appCWeierstrassCurve s₁).Δ ≠
        (appCWeierstrassCurve s₂).c₄ ^ 3 / (appCWeierstrassCurve s₂).Δ := by
  refine ⟨1, Complex.I, ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, appCWeierstrassCurve]
    norm_num
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, appCWeierstrassCurve]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [hI2]
        _ = -1 := by norm_num
    have hI12 : Complex.I ^ 12 = 1 := by
      calc Complex.I ^ 12 = (Complex.I ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hI6]
        _ = 1 := by norm_num
    rw [hI2, hI6, hI12]
    norm_num
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, appCWeierstrassCurve]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [hI2]
        _ = -1 := by norm_num
    have hI12 : Complex.I ^ 12 = 1 := by
      calc Complex.I ^ 12 = (Complex.I ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hI6]
        _ = 1 := by norm_num
    rw [hI2, hI6, hI12]
    norm_num

/-! ## 5. Exact Singular Locus of the Affine Weierstrass Surface -/

lemma hasDerivAt_appCAffine_s (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => appCAffineEquation t u v)
      (2 * s * u - 4 * s + 36 * s ^ 5 - 12 * s ^ 11) s := by
  unfold appCAffineEquation
  have hconst : HasDerivAt (fun _ : ℂ => v ^ 2 + u * v) 0 s := hasDerivAt_const s _
  have hu3 : HasDerivAt (fun _ : ℂ => u ^ 3) 0 s := hasDerivAt_const s _
  have h1 : HasDerivAt (fun t : ℂ => t ^ 2 * u) ((2 * s ^ 1) * u) s :=
    (hasDerivAt_pow 2 s).mul_const u
  have h2 : HasDerivAt (fun t : ℂ => 2 * t ^ 2) (2 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul (2 : ℂ)
  have h3 : HasDerivAt (fun t : ℂ => 6 * t ^ 6) (6 * (6 * s ^ 5)) s :=
    (hasDerivAt_pow 6 s).const_mul (6 : ℂ)
  have h4 : HasDerivAt (fun t : ℂ => t ^ 12) (12 * s ^ 11) s := hasDerivAt_pow 12 s
  convert hconst.sub ((hu3.sub h1).add ((h2.sub h3).add h4)) using 1
  ring

lemma hasDerivAt_appCAffine_u (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => appCAffineEquation s t v) (v - 3 * u ^ 2 + s ^ 2) u := by
  unfold appCAffineEquation
  have hv2 : HasDerivAt (fun _ : ℂ => v ^ 2) 0 u := hasDerivAt_const u _
  have huv : HasDerivAt (fun t : ℂ => t * v) (1 * v) u := (hasDerivAt_id u).mul_const v
  have hu3 : HasDerivAt (fun t : ℂ => t ^ 3) (3 * u ^ 2) u := hasDerivAt_pow 3 u
  have hs2u : HasDerivAt (fun t : ℂ => s ^ 2 * t) (s ^ 2 * 1) u :=
    (hasDerivAt_id u).const_mul (s ^ 2)
  have hc : HasDerivAt (fun _ : ℂ => 2 * s ^ 2 - 6 * s ^ 6 + s ^ 12) 0 u := hasDerivAt_const u _
  convert (hv2.add huv).sub ((hu3.sub hs2u).add hc) using 1
  ring

lemma hasDerivAt_appCAffine_v (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => appCAffineEquation s u t) (2 * v + u) v := by
  unfold appCAffineEquation
  have hv2 : HasDerivAt (fun t : ℂ => t ^ 2) (2 * v ^ 1) v := hasDerivAt_pow 2 v
  have huv : HasDerivAt (fun t : ℂ => u * t) (u * 1) v := (hasDerivAt_id v).const_mul u
  have hc : HasDerivAt (fun _ : ℂ => u ^ 3 - s ^ 2 * u + (2 * s ^ 2 - 6 * s ^ 6 + s ^ 12)) 0 v :=
    hasDerivAt_const v _
  convert (hv2.add huv).sub hc using 1
  ring

/-- Universal Weierstrass singular-locus discriminant identity: whenever a point `(s, u, v)`
is singular on `v^2 + u v = u^3 + a₄ u + a₆` with `a₄' u + a₆' = 0`, both the discriminant `Δ`
and its derivative `Δ'` vanish at `s`. -/
private lemma weierstrass_sing_implies_Delta_and_deriv_zero
    (u v a₄ a₆ da₄ da₆ : ℂ)
    (hW : v ^ 2 + u * v - (u ^ 3 + a₄ * u + a₆) = 0)
    (hWu : v - 3 * u ^ 2 - a₄ = 0)
    (hWv : 2 * v + u = 0)
    (hWs : -(da₄ * u + da₆) = 0) :
    let b₄ := 2 * a₄
    let b₆ := 4 * a₆
    let b₈ := a₆ - a₄ ^ 2
    let Δ := -b₈ - 8 * b₄ ^ 3 - 27 * b₆ ^ 2 + 9 * b₄ * b₆
    let dΔ := (-1 + 72 * a₄ - 864 * a₆) * da₆ +
      (2 * a₄ - 192 * a₄ ^ 2 + 72 * a₆) * da₄
    Δ = 0 ∧ dΔ = 0 := by
  dsimp only
  have hv : v = -(u / 2) := by linear_combination hWv / 2
  have ha₄ : a₄ = -(u / 2) - 3 * u ^ 2 := by linear_combination -hWu + hWv / 2
  have ha₆ : a₆ = 2 * u ^ 3 + u ^ 2 / 4 := by
    rw [hv, ha₄] at hW
    linear_combination -hW
  constructor
  · rw [ha₄, ha₆]; ring
  · rw [ha₄, ha₆]
    have hda₆ : da₆ = -(da₄ * u) := by linear_combination -hWs
    rw [hda₆]
    ring

lemma appC_singular_locus (s u v : ℂ) :
    (appCAffineEquation s u v = 0 ∧
      deriv (fun t => appCAffineEquation t u v) s = 0 ∧
      deriv (fun t => appCAffineEquation s t v) u = 0 ∧
      deriv (fun t => appCAffineEquation s u t) v = 0) ↔
    (s = 0 ∧ u = 0 ∧ v = 0) := by
  rw [(hasDerivAt_appCAffine_s s u v).deriv,
    (hasDerivAt_appCAffine_u s u v).deriv,
    (hasDerivAt_appCAffine_v s u v).deriv]
  constructor
  · rintro ⟨hW, hWs, hWu, hWv⟩
    by_cases hs : s = 0
    · subst hs
      have hu : u = -2 * v := by linear_combination hWv
      rw [hu] at hWu hW
      have hv_eq : v * (1 - 12 * v) = 0 := by linear_combination hWu
      rcases mul_eq_zero.mp hv_eq with rfl | h12
      · exact ⟨rfl, by linear_combination hu, rfl⟩
      · have hv_val : v = 1 / 12 := by linear_combination -h12 / 12
        rw [hv_val] at hW
        unfold appCAffineEquation at hW
        norm_num at hW
    · exfalso
      have hW' : v ^ 2 + u * v - (u ^ 3 + (-s ^ 2) * u + (2 * s ^ 2 - 6 * s ^ 6 + s ^ 12)) = 0 := by
        unfold appCAffineEquation at hW
        linear_combination hW
      have hWu' : v - 3 * u ^ 2 - (-s ^ 2) = 0 := by linear_combination hWu
      have hWs' : -((-2 * s) * u + (4 * s - 36 * s ^ 5 + 12 * s ^ 11)) = 0 := by
        linear_combination hWs
      have ⟨hΔ, hdΔ⟩ := weierstrass_sing_implies_Delta_and_deriv_zero
        u v (-s ^ 2) (2 * s ^ 2 - 6 * s ^ 6 + s ^ 12) (-2 * s) (4 * s - 36 * s ^ 5 + 12 * s ^ 11)
        hW' hWu' hWv hWs'
      have hΔ_eval : appCWeierstrassPolyCurve.Δ.eval s = 0 := by
        rw [appC_Delta_eq_X_sq_mul_Delta0, appCDelta0_eq]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_ofNat]
        linear_combination hΔ
      have hdΔ_eval : (Polynomial.derivative appCWeierstrassPolyCurve.Δ).eval s = 0 := by
        have hd : Polynomial.derivative appCWeierstrassPolyCurve.Δ =
            Polynomial.derivative (X ^ 2 * appCDelta0) := by
          rw [appC_Delta_eq_X_sq_mul_Delta0]
        rw [hd, appCDelta0_eq]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
          Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
          Polynomial.derivative_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg,
          Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero,
          Nat.cast_ofNat]
        linear_combination hdΔ
      rw [appC_Delta_eq_X_sq_mul_Delta0, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X] at hΔ_eval
      have hΔ0_zero : appCDelta0.eval s = 0 :=
        (mul_eq_zero.mp hΔ_eval).resolve_left (pow_ne_zero 2 hs)
      rw [appC_Delta_eq_X_sq_mul_Delta0] at hdΔ_eval
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one, hΔ0_zero, mul_zero, zero_add] at hdΔ_eval
      have hdΔ0_zero : (Polynomial.derivative appCDelta0).eval s = 0 :=
        (mul_eq_zero.mp hdΔ_eval).resolve_left (pow_ne_zero 2 hs)
      obtain ⟨A, B, hAB⟩ := appCDelta0_separable
      have h1 := congrArg (Polynomial.eval s) hAB
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hΔ0_zero,
        hdΔ0_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
  · rintro ⟨rfl, rfl, rfl⟩
    unfold appCAffineEquation
    norm_num

/-! ## 6. Main Theorem (`AppCWeierstrassK3StepProp`) -/

theorem appCWeierstrassK3Step_proof : AppCWeierstrassK3StepProp := by
  refine ⟨appC_a_degrees,
    ⟨appC_c4_eq, appC_c4_separable⟩,
    ⟨infinity_chart_identity, infinityFiber_Delta_ne_zero⟩,
    ⟨appC_Delta_natDegree,
      ⟨appCDelta0, appC_Delta_eq_X_sq_mul_Delta0, appCDelta0_eval_zero, appCDelta0_separable⟩,
      appC_jInvariant_nonconstant⟩,
    appC_singular_locus⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants
