module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ArchimedeanHeightPairing.NonHolder.Core

@[expose] public section
noncomputable section

/-!
# Finite images of integral isometries and a common even power
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC.FiniteIndexSubgroup

open Metric Set ArchimedeanHeightPairing.NonHolder.Core

def FiniteIndexSubgroupStepProp : Prop :=
  (∀ (r : ℕ) (B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ),
    (∀ x : Fin r → ℝ, x ≠ 0 →
      (∑ i : Fin r, ∑ j : Fin r, (B (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0) →
    Set.Finite { e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) | ∀ u v, B (e u) (e v) = B u v }) ∧
  (∀ {G : Type} [Group G] (r₁ r₂ : ℕ)
      (B₁ : (Fin r₁ → ℤ) →ₗ[ℤ] (Fin r₁ → ℤ) →ₗ[ℤ] ℤ)
      (B₂ : (Fin r₂ → ℤ) →ₗ[ℤ] (Fin r₂ → ℤ) →ₗ[ℤ] ℤ)
      (ρ₁ : G →* ((Fin r₁ → ℤ) ≃ₗ[ℤ] (Fin r₁ → ℤ)))
      (ρ₂ : G →* ((Fin r₂ → ℤ) ≃ₗ[ℤ] (Fin r₂ → ℤ)))
      (ρComp : G →* Equiv.Perm (Fin 2)),
    (∀ x : Fin r₁ → ℝ, x ≠ 0 →
      (∑ i, ∑ j, (B₁ (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0) →
    (∀ x : Fin r₂ → ℝ, x ≠ 0 →
      (∑ i, ∑ j, (B₂ (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0) →
    (∀ g u v, B₁ (ρ₁ g u) (ρ₁ g v) = B₁ u v) →
    (∀ g u v, B₂ (ρ₂ g u) (ρ₂ g v) = B₂ u v) →
      let G₀ : Subgroup G := ρ₁.ker ⊓ ρ₂.ker
      G₀.FiniteIndex ∧
      ∀ T : G, (∀ k : ℕ, 1 ≤ k → T ^ k ≠ 1) →
        ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ T ^ m ∈ G₀ ∧ ρComp (T ^ m) = 1 ∧
          (∀ k : ℕ, 1 ≤ k → (T ^ m) ^ k ≠ 1))

/-! ## 1. Finiteness of Integral Isometries of a Negative-Definite Bilinear Lattice -/

/-- Expansion of a vector `u : Fin r → ℤ` in the standard basis `Pi.single i 1`. -/
private lemma pi_eq_sum_single {r : ℕ} (u : Fin r → ℤ) :
    u = ∑ i : Fin r, u i • Pi.single i (1 : ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Evaluation of a `ℤ`-bilinear form `B` on `(u, u)` via its Gram matrix on the standard basis. -/
private lemma bilin_self_eq_sum {r : ℕ} (B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ)
    (u : Fin r → ℤ) :
    (B u u : ℝ) =
      ∑ i : Fin r, ∑ j : Fin r,
        (B (Pi.single i 1) (Pi.single j 1) : ℝ) * (u i : ℝ) * (u j : ℝ) := by
  have h1 : B u u = ∑ i : Fin r, ∑ j : Fin r, u i * u j * B (Pi.single i 1) (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_single u]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h1]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Coercivity lower bound on `Fin r → ℝ`: a continuous positive-definite quadratic form `Q`
satisfies `c * ‖x‖^2 ≤ Q x` for some `c > 0`. -/
private lemma exists_coercivity_const {r : ℕ} (hr : 0 < r)
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ)
    (hneg : ∀ x : Fin r → ℝ, x ≠ 0 →
      (∑ i : Fin r, ∑ j : Fin r, (B (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin r → ℝ,
      c * ‖x‖ ^ 2 ≤
        -(∑ i : Fin r, ∑ j : Fin r, (B (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) := by
  let Q : (Fin r → ℝ) → ℝ := fun x =>
    -(∑ i : Fin r, ∑ j : Fin r, (B (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j)
  have hQ_cont : Continuous Q := by
    dsimp only [Q]
    apply Continuous.neg
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hQ_pos : ∀ x : Fin r → ℝ, x ≠ 0 → 0 < Q x := fun x hx => neg_pos.mpr (hneg x hx)
  have hQ_hom : ∀ (a : ℝ) (x : Fin r → ℝ), Q (a • x) = a ^ 2 * Q x := by
    intro a x
    dsimp only [Q]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hS_ne : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty := by
    refine ⟨Pi.single ⟨0, hr⟩ (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  have hS_compact : IsCompact (Metric.sphere (0 : Fin r → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hS_compact.exists_isMinOn hS_ne hQ_cont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, h0, dist_self] at hx₀_mem
    norm_num at hx₀_mem
  refine ⟨Q x₀, hQ_pos x₀ hx₀_ne, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [Q]
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hunit : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnx_pos.ne']
    have hle : Q x₀ ≤ Q (‖x‖⁻¹ • x) := hx₀_min hunit
    rw [hQ_hom] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
    have hcancel : (‖x‖⁻¹) ^ 2 * Q x * ‖x‖ ^ 2 = Q x := by
      rw [inv_pow]
      have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx_pos.ne'
      field_simp [hsq]
    rwa [hcancel] at hmul

/-- Part 1 of `FiniteIndexSubgroupStepProp`: the integral isometry group of any
negative-definite integral bilinear lattice `ℤ^r` is finite. -/
lemma isometry_set_finite (r : ℕ) (B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] ℤ)
    (hneg : ∀ x : Fin r → ℝ, x ≠ 0 →
      (∑ i : Fin r, ∑ j : Fin r, (B (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0) :
    Set.Finite { e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) | ∀ u v, B (e u) (e v) = B u v } := by
  by_cases hr : r = 0
  · subst hr
    have hsub : Subsingleton ((Fin 0 → ℤ) ≃ₗ[ℤ] (Fin 0 → ℤ)) := by
      constructor
      intro e₁ e₂
      ext u i
      exact Fin.elim0 i
    exact Set.toFinite _
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercivity_const hr_pos B hneg
    let M : ℝ := ∑ k : Fin r, |(B (Pi.single k 1) (Pi.single k 1) : ℝ)|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (M / c))
    let Box : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
    have hBox_fin : Box.Finite := Set.finite_Icc (-(N : ℤ)) (N : ℤ)
    have : Finite Box := hBox_fin.to_subtype
    let S : Set ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) := { e | ∀ u v, B (e u) (e v) = B u v }
    have hcoord_bound : ∀ (e : S) (k i : Fin r), e.1 (Pi.single k 1) i ∈ Box := by
      intro ⟨e, he⟩ k i
      let v : Fin r → ℤ := e (Pi.single k 1)
      let vx : Fin r → ℝ := fun j => (v j : ℝ)
      have hQv : -(∑ a : Fin r, ∑ b : Fin r,
          (B (Pi.single a 1) (Pi.single b 1) : ℝ) * vx a * vx b) =
          -(B (Pi.single k 1) (Pi.single k 1) : ℝ) := by
        rw [← bilin_self_eq_sum B v]
        have hpres : B v v = B (Pi.single k 1) (Pi.single k 1) := he (Pi.single k 1) (Pi.single k 1)
        rw [hpres]
      have hle_M : -(B (Pi.single k 1) (Pi.single k 1) : ℝ) ≤ M := by
        have h1 : -(B (Pi.single k 1) (Pi.single k 1) : ℝ) ≤
            |(B (Pi.single k 1) (Pi.single k 1) : ℝ)| := neg_le_abs _
        have h2 : |(B (Pi.single k 1) (Pi.single k 1) : ℝ)| ≤ M := by
          dsimp only [M]
          exact Finset.single_le_sum
            (f := fun j : Fin r => |(B (Pi.single j 1) (Pi.single j 1) : ℝ)|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        linarith
      have hnorm_sq : c * ‖vx‖ ^ 2 ≤ M := by
        calc c * ‖vx‖ ^ 2 ≤ -(∑ a, ∑ b, (B (Pi.single a 1) (Pi.single b 1) : ℝ) * vx a * vx b) :=
              hcoerc vx
          _ = -(B (Pi.single k 1) (Pi.single k 1) : ℝ) := hQv
          _ ≤ M := hle_M
      have hnorm_le_sqrt : ‖vx‖ ≤ Real.sqrt (M / c) := by
        have h1 : ‖vx‖ ^ 2 ≤ M / c := (le_div_iff₀ hc_pos).mpr (by linarith)
        calc ‖vx‖ = Real.sqrt (‖vx‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (M / c) := Real.sqrt_le_sqrt h1
      have hcoord_le : |(v i : ℝ)| ≤ (N : ℝ) := by
        have hci : |(v i : ℝ)| ≤ ‖vx‖ := by
          simpa [vx, Real.norm_eq_abs] using norm_le_pi_norm vx i
        linarith
      have hpair := abs_le.mp hcoord_le
      refine ⟨?_, ?_⟩
      · exact_mod_cast hpair.1
      · exact_mod_cast hpair.2
    let Φ : S → (Fin r → Fin r → Box) := fun e k i => ⟨e.1 (Pi.single k 1) i, hcoord_bound e k i⟩
    have hΦ_inj : Function.Injective Φ := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      apply Subtype.ext
      apply LinearEquiv.ext
      intro u
      rw [pi_eq_sum_single u]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      ext i
      have hi := congrArg (fun f => (f k i).1) hEq
      exact hi
    have : Finite S := Finite.of_injective Φ hΦ_inj
    exact Set.toFinite S

/-! ## 2. Finite-Index Kernel `G₀` and Even Power `T ^ m` Fixing `Fin 2` -/

/-- Part 2 of `FiniteIndexSubgroupStepProp`. -/
lemma finite_index_and_even_power {G : Type} [Group G] (r₁ r₂ : ℕ)
    (B₁ : (Fin r₁ → ℤ) →ₗ[ℤ] (Fin r₁ → ℤ) →ₗ[ℤ] ℤ)
    (B₂ : (Fin r₂ → ℤ) →ₗ[ℤ] (Fin r₂ → ℤ) →ₗ[ℤ] ℤ)
    (ρ₁ : G →* ((Fin r₁ → ℤ) ≃ₗ[ℤ] (Fin r₁ → ℤ)))
    (ρ₂ : G →* ((Fin r₂ → ℤ) ≃ₗ[ℤ] (Fin r₂ → ℤ)))
    (ρComp : G →* Equiv.Perm (Fin 2))
    (hneg₁ : ∀ x : Fin r₁ → ℝ, x ≠ 0 →
      (∑ i, ∑ j, (B₁ (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0)
    (hneg₂ : ∀ x : Fin r₂ → ℝ, x ≠ 0 →
      (∑ i, ∑ j, (B₂ (Pi.single i 1) (Pi.single j 1) : ℝ) * x i * x j) < 0)
    (hpres₁ : ∀ g u v, B₁ (ρ₁ g u) (ρ₁ g v) = B₁ u v)
    (hpres₂ : ∀ g u v, B₂ (ρ₂ g u) (ρ₂ g v) = B₂ u v) :
    let G₀ : Subgroup G := ρ₁.ker ⊓ ρ₂.ker
    G₀.FiniteIndex ∧
    ∀ T : G, (∀ k : ℕ, 1 ≤ k → T ^ k ≠ 1) →
      ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ T ^ m ∈ G₀ ∧ ρComp (T ^ m) = 1 ∧
        (∀ k : ℕ, 1 ≤ k → (T ^ m) ^ k ≠ 1) := by
  dsimp only
  let G₀ : Subgroup G := ρ₁.ker ⊓ ρ₂.ker
  have hfin₁ : Set.Finite { e : (Fin r₁ → ℤ) ≃ₗ[ℤ] (Fin r₁ → ℤ) | ∀ u v, B₁ (e u) (e v) = B₁ u v } :=
    isometry_set_finite r₁ B₁ hneg₁
  have hfin₂ : Set.Finite { e : (Fin r₂ → ℤ) ≃ₗ[ℤ] (Fin r₂ → ℤ) | ∀ u v, B₂ (e u) (e v) = B₂ u v } :=
    isometry_set_finite r₂ B₂ hneg₂
  have hrange₁_fin : (ρ₁.range : Set ((Fin r₁ → ℤ) ≃ₗ[ℤ] (Fin r₁ → ℤ))).Finite :=
    hfin₁.subset (fun _ ⟨g, hg⟩ => hg ▸ hpres₁ g)
  have hrange₂_fin : (ρ₂.range : Set ((Fin r₂ → ℤ) ≃ₗ[ℤ] (Fin r₂ → ℤ))).Finite :=
    hfin₂.subset (fun _ ⟨g, hg⟩ => hg ▸ hpres₂ g)
  have : Finite ρ₁.range := hrange₁_fin.to_subtype
  have : Finite ρ₂.range := hrange₂_fin.to_subtype
  let ψ₀ : G →* ρ₁.range × ρ₂.range :=
    MonoidHom.prod ρ₁.rangeRestrict ρ₂.rangeRestrict
  have hker₀ : ψ₀.ker = G₀ := by
    ext g
    simp [ψ₀, G₀, Subgroup.mem_inf, MonoidHom.mem_ker, Prod.ext_iff, Subtype.ext_iff]
  have hG₀_fin : G₀.FiniteIndex := by
    have : Finite (G ⧸ ψ₀.ker) :=
      Finite.of_equiv ψ₀.range (QuotientGroup.quotientKerEquivRange ψ₀).symm
    have : Finite (G ⧸ G₀) := hker₀ ▸ ‹Finite (G ⧸ ψ₀.ker)›
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨hG₀_fin, ?_⟩
  intro T hT_inf
  let ψ : G →* (ρ₁.range × ρ₂.range) × Equiv.Perm (Fin 2) := MonoidHom.prod ψ₀ ρComp
  let _ : Fintype ((ρ₁.range × ρ₂.range) × Equiv.Perm (Fin 2)) := Fintype.ofFinite _
  let n : ℕ := Fintype.card ((ρ₁.range × ρ₂.range) × Equiv.Perm (Fin 2))
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨1⟩
  let m : ℕ := 2 * n
  have hm_ge : 2 ≤ m := by omega
  have hm_even : Even m := ⟨n, by omega⟩
  have hψ_pow : ψ (T ^ m) = 1 := by
    rw [map_pow]
    calc ψ T ^ (2 * n) = (ψ T ^ n) ^ 2 := by rw [pow_mul']
      _ = 1 ^ 2 := by rw [pow_card_eq_one]
      _ = 1 := one_pow 2
  have hψ₀_pow : ψ₀ (T ^ m) = 1 := congrArg Prod.fst hψ_pow
  have hComp_pow : ρComp (T ^ m) = 1 := congrArg Prod.snd hψ_pow
  have hTm_G₀ : T ^ m ∈ G₀ := by
    rw [← hker₀, MonoidHom.mem_ker]
    exact hψ₀_pow
  refine ⟨m, hm_ge, hm_even, hTm_G₀, hComp_pow, ?_⟩
  intro k hk
  rw [← pow_mul]
  exact hT_inf (m * k) (Nat.mul_pos (by omega) (by omega))

/-! ## 3. Main Theorem (`FiniteIndexSubgroupStepProp`) -/

theorem finiteIndexSubgroupStep_proof : FiniteIndexSubgroupStepProp :=
  ⟨isometry_set_finite, fun r₁ r₂ B₁ B₂ ρ₁ ρ₂ ρComp hneg₁ hneg₂ hpres₁ hpres₂ =>
    finite_index_and_even_power r₁ r₂ B₁ B₂ ρ₁ ρ₂ ρComp hneg₁ hneg₂ hpres₁ hpres₂⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC.FiniteIndexSubgroup
