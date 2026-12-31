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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ArchimedeanHeightPairing.NonHolder.Core

@[expose] public section
noncomputable section

/-!
# Discriminant and section of the second Weierstrass equation
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2

open Filter Metric Polynomial Set ArchimedeanHeightPairing.NonHolder.Core
open scoped Topology

/-! ## 1. Mod-`p` Separability Lifting to `ℂ[X]` -/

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

private lemma separable_map_complex_of_mod_prime {p : ℕ} [Fact p.Prime] (P : Polynomial ℤ)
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

/-! ## 2. Global Section `σ₁`, `c₄`, and Discriminant `Δ₁` of Degree `24` -/

lemma remarkC2_section1 (s : ℂ) :
    remarkC2AffineEquation s (appCSection1 s).1 (appCSection1 s).2 = 0 := by
  unfold remarkC2AffineEquation appCSection1
  ring

lemma remarkC2_c4_eq : remarkC2WeierstrassPolyCurve.c₄ = 1 + 48 * X := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    remarkC2WeierstrassPolyCurve]
  ring

lemma remarkC2_c4_separable : remarkC2WeierstrassPolyCurve.c₄.Separable := by
  rw [remarkC2_c4_eq, Polynomial.Separable]
  have hder : Polynomial.derivative (1 + 48 * X : Polynomial ℂ) = 48 := by
    simp
  rw [hder]
  refine ⟨0, Polynomial.C ((48 : ℂ)⁻¹), ?_⟩
  rw [zero_mul, zero_add, ← map_ofNat Polynomial.C 48, ← Polynomial.C_mul]
  have h1 : ((48 : ℂ)⁻¹) * (48 : ℂ) = 1 := by norm_num
  rw [h1, map_one]

/-- Integer polynomial model of `remarkC2WeierstrassPolyCurve.Δ`. -/
noncomputable def remarkC2DeltaInt : Polynomial ℤ :=
  -432 * X ^ 24 + 5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
    10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X

lemma remarkC2_Delta_eq_map :
    remarkC2WeierstrassPolyCurve.Δ = remarkC2DeltaInt.map (Int.castRingHom ℂ) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, remarkC2WeierstrassPolyCurve, remarkC2DeltaInt, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_X, Polynomial.map_ofNat]
  ring

lemma remarkC2_Delta_natDegree : remarkC2WeierstrassPolyCurve.Δ.natDegree = 24 := by
  rw [remarkC2_Delta_eq_map]
  have hexp :
      remarkC2DeltaInt.map (Int.castRingHom ℂ) = Polynomial.C (-432 : ℂ) * X ^ 24 +
        (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
          10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X) := by
    simp only [remarkC2DeltaInt, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_ofNat, map_neg,
      map_ofNat]
    ring
  rw [hexp]
  have hlt :
      (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
        10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X : Polynomial ℂ).natDegree <
      (Polynomial.C (-432 : ℂ) * X ^ 24).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow 24 (-432 : ℂ) (by norm_num)]
    have hle :
        (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
          10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X : Polynomial ℂ).natDegree ≤ 18 := by
      compute_degree!
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul_X_pow 24 (-432 : ℂ) (by norm_num)]

lemma remarkC2DeltaInt_leadingCoeff : remarkC2DeltaInt.leadingCoeff = -432 := by
  have hexp :
      remarkC2DeltaInt = Polynomial.C (-432 : ℤ) * X ^ 24 +
        (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
          10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X) := by
    unfold remarkC2DeltaInt
    simp only [map_neg, map_ofNat]
    ring
  rw [hexp]
  have hlt :
      (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
        10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X : Polynomial ℤ).natDegree <
      (Polynomial.C (-432 : ℤ) * X ^ 24).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow 24 (-432 : ℤ) (by norm_num)]
    have hle :
        (5184 * X ^ 18 - 1800 * X ^ 13 - 15553 * X ^ 12 +
          10800 * X ^ 7 + 6 * X ^ 6 + 64 * X ^ 3 - 1871 * X ^ 2 - 2 * X : Polynomial ℤ).natDegree ≤ 18 := by
      compute_degree!
    omega
  rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
    Polynomial.leadingCoeff_C_mul_X_pow]

lemma remarkC2Delta_mod5_separable :
    (remarkC2DeltaInt.map (Int.castRingHom (ZMod 5))).Separable := by
  let φ : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    have h5c : (5 : ZMod 5) = 0 := by decide
    rw [← map_ofNat Polynomial.C 5, h5c, map_zero]
  let P5Z : Polynomial ℤ :=
    -2 * X ^ 24 - X ^ 18 + 2 * X ^ 12 + X ^ 6 - X ^ 3 - X ^ 2 - 2 * X
  let dP5Z : Polynomial ℤ :=
    2 * X ^ 23 + 2 * X ^ 17 - X ^ 11 + X ^ 5 + 2 * X ^ 2 - 2 * X - 2
  let uZ : Polynomial ℤ :=
    X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 - 2 * X ^ 18 + 2 * X ^ 17 - 2 * X ^ 15 - 2 * X ^ 14 +
      X ^ 13 - X ^ 12 - 2 * X ^ 11 - X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 + X ^ 6 - 2 * X ^ 5 +
      X ^ 2 - 1
  let vZ : Polynomial ℤ :=
    X ^ 23 + 2 * X ^ 22 - 2 * X ^ 21 - 2 * X ^ 19 + 2 * X ^ 18 + 2 * X ^ 17 + 2 * X ^ 16 -
      X ^ 15 + X ^ 14 + 2 * X ^ 12 - 2 * X ^ 9 - X ^ 8 - X ^ 7 - X ^ 6 - 2 * X ^ 4 +
      X ^ 2 - X + 2
  let qZ : Polynomial ℤ :=
    X ^ 40 + 2 * X ^ 39 + 2 * X ^ 35 + X ^ 34 + 2 * X ^ 33 - 2 * X ^ 32 - X ^ 31 - X ^ 30 +
      2 * X ^ 29 - X ^ 27 - 3 * X ^ 26 - 2 * X ^ 24 - 2 * X ^ 23 + 2 * X ^ 20 + 3 * X ^ 19 -
      X ^ 18 - X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 - 2 * X ^ 11 - X ^ 9 + X ^ 7 + X ^ 5 +
      X ^ 4 - X ^ 3 + X ^ 2 - 1
  have hP_cong : remarkC2DeltaInt = P5Z + 5 * (-86 * X ^ 24 + 1037 * X ^ 18 - 360 * X ^ 13 -
      3111 * X ^ 12 + 2160 * X ^ 7 + X ^ 6 + 13 * X ^ 3 - 374 * X ^ 2) := by
    unfold remarkC2DeltaInt P5Z
    ring
  have hP_mod : remarkC2DeltaInt.map φ = P5Z.map φ := by
    rw [hP_cong, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h5, zero_mul, add_zero]
  have hdP_eq : (P5Z.map φ).derivative = dP5Z.map φ := by
    have hdZ : P5Z.derivative =
        dP5Z + 5 * (-10 * X ^ 23 - 4 * X ^ 17 + 5 * X ^ 11 + X ^ 5 - X ^ 2) := by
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

lemma remarkC2_Delta_separable : remarkC2WeierstrassPolyCurve.Δ.Separable := by
  rw [remarkC2_Delta_eq_map]
  have hlc5 : ((-432 : ℤ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply separable_map_complex_of_mod_prime (p := 5) remarkC2DeltaInt
  · rw [remarkC2DeltaInt_leadingCoeff]
    exact hlc5
  · exact remarkC2Delta_mod5_separable

/-! ## 3. Smoothness of the Remark C.2 Affine Surface Everywhere on `ℂ^3` -/

lemma hasDerivAt_remarkC2_s (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => remarkC2AffineEquation t u v)
      (u - 2 + 36 * s ^ 5 - 12 * s ^ 11) s := by
  unfold remarkC2AffineEquation
  have hconst : HasDerivAt (fun _ : ℂ => v ^ 2 + u * v) 0 s := hasDerivAt_const s _
  have hu3 : HasDerivAt (fun _ : ℂ => u ^ 3) 0 s := hasDerivAt_const s _
  have h1 : HasDerivAt (fun t : ℂ => t * u) (1 * u) s := (hasDerivAt_id s).mul_const u
  have h2 : HasDerivAt (fun t : ℂ => 2 * t) (2 * 1) s := (hasDerivAt_id s).const_mul (2 : ℂ)
  have h3 : HasDerivAt (fun t : ℂ => 6 * t ^ 6) (6 * (6 * s ^ 5)) s :=
    (hasDerivAt_pow 6 s).const_mul (6 : ℂ)
  have h4 : HasDerivAt (fun t : ℂ => t ^ 12) (12 * s ^ 11) s := hasDerivAt_pow 12 s
  convert hconst.sub ((hu3.sub h1).add ((h2.sub h3).add h4)) using 1
  ring

lemma hasDerivAt_remarkC2_u (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => remarkC2AffineEquation s t v) (v - 3 * u ^ 2 + s) u := by
  unfold remarkC2AffineEquation
  have hv2 : HasDerivAt (fun _ : ℂ => v ^ 2) 0 u := hasDerivAt_const u _
  have huv : HasDerivAt (fun t : ℂ => t * v) (1 * v) u := (hasDerivAt_id u).mul_const v
  have hu3 : HasDerivAt (fun t : ℂ => t ^ 3) (3 * u ^ 2) u := hasDerivAt_pow 3 u
  have hsu : HasDerivAt (fun t : ℂ => s * t) (s * 1) u := (hasDerivAt_id u).const_mul s
  have hc : HasDerivAt (fun _ : ℂ => 2 * s - 6 * s ^ 6 + s ^ 12) 0 u := hasDerivAt_const u _
  convert (hv2.add huv).sub ((hu3.sub hsu).add hc) using 1
  ring

lemma hasDerivAt_remarkC2_v (s u v : ℂ) :
    HasDerivAt (fun t : ℂ => remarkC2AffineEquation s u t) (2 * v + u) v := by
  unfold remarkC2AffineEquation
  have hv2 : HasDerivAt (fun t : ℂ => t ^ 2) (2 * v ^ 1) v := hasDerivAt_pow 2 v
  have huv : HasDerivAt (fun t : ℂ => u * t) (u * 1) v := (hasDerivAt_id v).const_mul u
  have hc : HasDerivAt (fun _ : ℂ => u ^ 3 - s * u + (2 * s - 6 * s ^ 6 + s ^ 12)) 0 v :=
    hasDerivAt_const v _
  convert (hv2.add huv).sub hc using 1
  ring

lemma remarkC2_deriv_s_origin :
    deriv (fun t : ℂ => remarkC2AffineEquation t 0 0) 0 = -2 := by
  rw [(hasDerivAt_remarkC2_s 0 0 0).deriv]
  norm_num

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

lemma remarkC2_smooth_everywhere (s u v : ℂ) :
    ¬ (remarkC2AffineEquation s u v = 0 ∧
      deriv (fun t => remarkC2AffineEquation t u v) s = 0 ∧
      deriv (fun t => remarkC2AffineEquation s t v) u = 0 ∧
      deriv (fun t => remarkC2AffineEquation s u t) v = 0) := by
  rw [(hasDerivAt_remarkC2_s s u v).deriv,
    (hasDerivAt_remarkC2_u s u v).deriv,
    (hasDerivAt_remarkC2_v s u v).deriv]
  rintro ⟨hW, hWs, hWu, hWv⟩
  have hW' : v ^ 2 + u * v - (u ^ 3 + (-s) * u + (2 * s - 6 * s ^ 6 + s ^ 12)) = 0 := by
    unfold remarkC2AffineEquation at hW
    linear_combination hW
  have hWu' : v - 3 * u ^ 2 - (-s) = 0 := by linear_combination hWu
  have hWs' : -((-1 : ℂ) * u + (2 - 36 * s ^ 5 + 12 * s ^ 11)) = 0 := by
    linear_combination hWs
  have ⟨hΔ, hdΔ⟩ := weierstrass_sing_implies_Delta_and_deriv_zero
    u v (-s) (2 * s - 6 * s ^ 6 + s ^ 12) (-1) (2 - 36 * s ^ 5 + 12 * s ^ 11)
    hW' hWu' hWv hWs'
  have hΔ_eval : remarkC2WeierstrassPolyCurve.Δ.eval s = 0 := by
    rw [remarkC2_Delta_eq_map]
    simp only [remarkC2DeltaInt, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_ofNat]
    linear_combination hΔ
  have hdΔ_eval : (Polynomial.derivative remarkC2WeierstrassPolyCurve.Δ).eval s = 0 := by
    rw [remarkC2_Delta_eq_map]
    simp only [remarkC2DeltaInt, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_ofNat,
      Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_neg,
      Polynomial.derivative_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero,
      Nat.cast_ofNat]
    linear_combination hdΔ
  obtain ⟨A, B, hAB⟩ := remarkC2_Delta_separable
  have h1 := congrArg (Polynomial.eval s) hAB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hΔ_eval,
    hdΔ_eval, mul_zero, add_zero] at h1
  exact zero_ne_one h1

/-! ## 4. Infinite-Order Non-Torsion for `I_1` (`q(s) = s ψ(s)`) -/

lemma remarkC2_multiplier_nonTorsion (ε : ℝ) (μ ψ : ℂ → ℂ)
    (hε : 0 < ε) (hμ : IsHolomorphicUnitOn (openDisk ε) μ)
    (hψ : IsHolomorphicUnitOn (openDisk ε) ψ) (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹)
    (hq : ∀ s ∈ puncturedDisk ε, 0 < ‖s * ψ s‖ ∧ ‖s * ψ s‖ < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ s ∈ puncturedDisk δ, ∀ ℓ : ℤ, (μ s) ^ k ≠ (s * ψ s) ^ ℓ := by
  have hμ_cont : ContinuousAt (fun s => ‖μ s‖) 0 :=
    (hμ.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (zero_mem_openDisk hε))).norm
  have hψ_cont : ContinuousAt ψ 0 :=
    hψ.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (zero_mem_openDisk hε))
  have hμ_bounds : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ ε ∧
      (∀ s ∈ openDisk δ₁, (1 / 3 : ℝ) ≤ ‖μ s‖ ∧ ‖μ s‖ ≤ 3) ∧
      ((∀ s ∈ openDisk δ₁, (3 / 2 : ℝ) < ‖μ s‖) ∨ (∀ s ∈ openDisk δ₁, ‖μ s‖ < (3 / 4 : ℝ))) := by
    rcases hμ0 with h2 | hhalf
    · have hnorm0 : ‖μ 0‖ = 2 := by rw [h2]; norm_num
      have hmem : Set.Ioo (3 / 2 : ℝ) 3 ∈ 𝓝 ‖μ 0‖ := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hμ_cont.preimage_mem_nhds hmem)
      refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, min_le_right _ _, ?_, Or.inl ?_⟩
      · intro s hs
        have hIoo := hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hs)
        exact ⟨by linarith [hIoo.1], le_of_lt hIoo.2⟩
      · intro s hs
        exact (hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hs)).1
    · have hnorm0 : ‖μ 0‖ = 1 / 2 := by rw [hhalf]; norm_num
      have hmem : Set.Ioo (1 / 3 : ℝ) (3 / 4 : ℝ) ∈ 𝓝 ‖μ 0‖ :=
        Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (hμ_cont.preimage_mem_nhds hmem)
      refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, min_le_right _ _, ?_, Or.inr ?_⟩
      · intro s hs
        have hIoo := hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hs)
        exact ⟨le_of_lt hIoo.1, by linarith [hIoo.2]⟩
      · intro s hs
        exact (hδ₀ (Metric.ball_subset_ball (min_le_left _ _) hs)).2
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hμ_bnd, hμ_ne1⟩ := hμ_bounds
  have hq_tend : Tendsto (fun s : ℂ => ‖s * ψ s‖) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℂ => s * ψ s) 0 := continuousAt_id.mul hψ_cont
    simpa using hcont.norm.tendsto
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.mem_nhds_iff.mp (hq_tend (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ k)))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le : δ ≤ ε := le_trans (min_le_left _ _) hδ₁_le
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro s hs ℓ hEq
  have hs_open1 : s ∈ openDisk δ₁ := openDisk_mono (min_le_left _ _) (puncturedDisk_subset_openDisk δ hs)
  have hs_open2 : s ∈ Metric.ball (0 : ℂ) δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) (puncturedDisk_subset_openDisk δ hs)
  have hs_puncε : s ∈ puncturedDisk ε := puncturedDisk_mono hδ_le hs
  have hq_pos : 0 < ‖s * ψ s‖ := (hq s hs_puncε).1
  have hq_lt1 : ‖s * ψ s‖ < 1 := (hq s hs_puncε).2
  have hq_small : ‖s * ψ s‖ < (1 / 3 : ℝ) ^ k := hδ₂ hs_open2
  have hμ_ge : (1 / 3 : ℝ) ≤ ‖μ s‖ := (hμ_bnd s hs_open1).1
  have hμ_le : ‖μ s‖ ≤ 3 := (hμ_bnd s hs_open1).2
  have hnorm_eq : ‖μ s‖ ^ k = ‖s * ψ s‖ ^ ℓ := by
    have h := congrArg norm hEq
    simpa [norm_pow, norm_zpow] using h
  rcases lt_trichotomy ℓ 0 with hℓ_neg | rfl | hℓ_pos
  · set m : ℕ := (-ℓ).toNat
    have hm_pos : 1 ≤ m := by omega
    have hℓ_eq : ℓ = -(m : ℤ) := by omega
    have hq_pow_le : ‖s * ψ s‖ ^ m ≤ ‖s * ψ s‖ := by
      calc ‖s * ψ s‖ ^ m ≤ ‖s * ψ s‖ ^ 1 := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hm_pos
        _ = ‖s * ψ s‖ := pow_one _
    have hq_inv_gt : (3 : ℝ) ^ k < (‖s * ψ s‖ ^ m)⁻¹ := by
      have h1 : ‖s * ψ s‖ ^ m < ((3 : ℝ) ^ k)⁻¹ := by
        calc ‖s * ψ s‖ ^ m ≤ ‖s * ψ s‖ := hq_pow_le
          _ < (1 / 3 : ℝ) ^ k := hq_small
          _ = ((3 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      calc (3 : ℝ) ^ k = (((3 : ℝ) ^ k)⁻¹)⁻¹ := (inv_inv _).symm
        _ < (‖s * ψ s‖ ^ m)⁻¹ := inv_strictAnti₀ (pow_pos hq_pos m) h1
    have hμ_pow_le : ‖μ s‖ ^ k ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hμ_le k
    have hzpow_eq : ‖s * ψ s‖ ^ ℓ = (‖s * ψ s‖ ^ m)⁻¹ := by rw [hℓ_eq, zpow_neg, zpow_natCast]
    linarith
  · rw [zpow_zero] at hnorm_eq
    rcases hμ_ne1 with hgt | hlt
    · have hpow_gt : (1 : ℝ) < ‖μ s‖ ^ k := one_lt_pow₀ (by linarith [hgt s hs_open1]) (by omega)
      linarith
    · have hpow_lt : ‖μ s‖ ^ k < 1 :=
        pow_lt_one₀ (norm_nonneg _) (by linarith [hlt s hs_open1]) (by omega)
      linarith
  · set m : ℕ := ℓ.toNat
    have hm_pos : 1 ≤ m := by omega
    have hℓ_eq : ℓ = (m : ℤ) := by omega
    have hq_pow_le : ‖s * ψ s‖ ^ m ≤ ‖s * ψ s‖ := by
      calc ‖s * ψ s‖ ^ m ≤ ‖s * ψ s‖ ^ 1 := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hm_pos
        _ = ‖s * ψ s‖ := pow_one _
    have hμ_pow_ge : (1 / 3 : ℝ) ^ k ≤ ‖μ s‖ ^ k := pow_le_pow_left₀ (by norm_num) hμ_ge k
    have hzpow_eq : ‖s * ψ s‖ ^ ℓ = ‖s * ψ s‖ ^ m := by rw [hℓ_eq, zpow_natCast]
    linarith

/-! ## 5. Main Theorem (`RemarkC2IrreducibleI1Prop`) -/

theorem remarkC2IrreducibleI1_proof : RemarkC2IrreducibleI1Prop := by
  refine ⟨remarkC2_section1,
    ⟨remarkC2_c4_eq, remarkC2_c4_separable⟩,
    remarkC2_deriv_s_origin,
    remarkC2_smooth_everywhere,
    ⟨remarkC2_Delta_natDegree, remarkC2_Delta_separable⟩,
    remarkC2_multiplier_nonTorsion⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2
