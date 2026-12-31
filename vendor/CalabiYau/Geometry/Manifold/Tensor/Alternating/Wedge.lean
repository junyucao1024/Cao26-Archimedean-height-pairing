-- Adapted for Lean 4.37.1. See vendor-licenses/calabiyau/SOURCE.txt.
-- Extracted from https://github.com/qinz1yang/differential-geometry.git @ 7a48598d35109aa99d1cc678e2724c213cdf4ff3: DifferentialGeometry/Tensor/Alternating/Wedge.lean
-- Locally modified.
/-
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
Coauthors: Jack McCarthy
Modified by: Ziyang Qin
-/
module
public import CalabiYau.Geometry.Manifold.Tensor.Alternating.Wedge.Product

@[expose] public section


noncomputable section

namespace ContinuousAlternatingMap

section wedge

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {M'' : Type*} [NormedAddCommGroup M''] [NormedSpace 𝕜 M'']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {m n p m' d : ℕ}

open scoped TensorProduct

private def placementSummand (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (P : Equiv.Perm.ThreeShuffle m n p) (w : Fin (m + n + p) → M) : 𝕜 :=
  g (w ∘ P.mBlock.1.orderEmbOfFin P.mBlock.2) *
    h (w ∘ (Equiv.Perm.ThreeShuffle.nBlock P).1.orderEmbOfFin
      (Equiv.Perm.ThreeShuffle.nBlock P).2) *
      l (w ∘ (Equiv.Perm.ThreeShuffle.pBlock P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.pBlock P).2)

private theorem wedge_mul_assoc_rhs_expand (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    ((g ∧[𝕜] h) ∧[𝕜] l) w =
      ∑ q₂ : Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p),
        Equiv.Perm.sign (Quot.out q₂ : Equiv.Perm (Fin (m + n) ⊕ Fin p)) •
          ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ (Quot.out q₂ : Equiv.Perm (Fin
            (m + n) ⊕ Fin p)) ∘ Sum.inl) *
            l ((w ∘ finSumFinEquiv) ∘ (Quot.out q₂ : Equiv.Perm (Fin
              (m + n) ⊕ Fin p)) ∘ Sum.inr)) := by
  rw [wedge_product_def, uncurryFinAdd]
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  rw [uncurrySum_apply]
  simp only [_root_.sum_apply]
  rw [Finset.sum_congr rfl]
  intro q₂ _
  let σ₂ : Equiv.Perm (Fin (m + n) ⊕ Fin p) := Quot.out q₂
  change uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂
    (g ∧[𝕜] h) l)
      q₂ (w ∘ finSumFinEquiv) =
    Equiv.Perm.sign σ₂ • ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) *
      l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr))
  conv_lhs =>
    rw [← Quotient.out_eq q₂]
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  calc
    Equiv.Perm.sign σ₂ •
        (((g ∧[𝕜] h) fun i => (w ∘ finSumFinEquiv) (σ₂ (Sum.inl i))) *
          l fun i => (w ∘ finSumFinEquiv) (σ₂ (Sum.inr i))) =
        Equiv.Perm.sign σ₂ •
          ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) *
            l fun i => (w ∘ finSumFinEquiv) (σ₂ (Sum.inr i))) := by
      apply congrArg (fun s : 𝕜 => Equiv.Perm.sign σ₂ • s)
      apply congrArg (fun x : 𝕜 => x * l (fun i => (w ∘ finSumFinEquiv) (σ₂ (Sum.inr i))))
      apply congrArg (g ∧[𝕜] h)
      funext i
      rfl
    _ = Equiv.Perm.sign σ₂ •
          ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) *
            l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr)) := by
      apply congrArg (fun s : 𝕜 => Equiv.Perm.sign σ₂ • s)
      apply congrArg (fun y : 𝕜 => (g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) * y)
      apply congrArg l
      funext i
      rfl

private theorem wedge_mul_assoc_rhs_inner (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₂ : Equiv.Perm (Fin (m + n) ⊕ Fin p)) :
    ∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
      Equiv.Perm.sign σ₂ •
        uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
          ((((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) ∘ finSumFinEquiv)) *
          l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr) =
      Equiv.Perm.sign σ₂ • ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) *
          l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr)) := by
  let v₁ : Fin (m + n) → M := (w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl
  let v₂ : Fin p → M := (w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr
  change ∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
      Equiv.Perm.sign σ₂ • uncurrySum.summand
        ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
        (v₁ ∘ finSumFinEquiv) * l v₂ =
    Equiv.Perm.sign σ₂ • ((g ∧[𝕜] h) v₁ * l v₂)
  have hgh : (g ∧[𝕜] h) v₁ =
      ∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
        uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
          (v₁ ∘ finSumFinEquiv) := by
    rw [wedge_product_def, uncurryFinAdd]
    rw [ContinuousAlternatingMap.domDomCongr_apply]
    rw [uncurrySum_apply]
    simp only [_root_.sum_apply]
  calc
    (∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
        (Equiv.Perm.sign σ₂ • uncurrySum.summand
          ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
          (v₁ ∘ finSumFinEquiv)) * l v₂)
        = (Equiv.Perm.sign σ₂ • (∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
            uncurrySum.summand
              ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
              (v₁ ∘ finSumFinEquiv))) * l v₂ := by
      simp [Units.smul_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = Equiv.Perm.sign σ₂ • ((∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
          uncurrySum.summand
            ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
            (v₁ ∘ finSumFinEquiv)) * l v₂) := by
      simp [Units.smul_def, mul_assoc]
    _ = Equiv.Perm.sign σ₂ • ((g ∧[𝕜] h) v₁ * l v₂) := by
      simp [hgh, Units.smul_def]

private theorem wedge_mul_assoc_rhs_quot (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₂ : Equiv.Perm (Fin (m + n) ⊕ Fin p)) :
    Equiv.Perm.sign σ₂ •
      ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) * l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr)) =
      uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂
        (g ∧[𝕜] h) l) (Quotient.mk'' σ₂) (w ∘ finSumFinEquiv) := by
  rw [uncurrySum_summand_eval]
  simp [ContinuousLinearMap.compContinuousAlternatingMap₂_apply, ContinuousLinearMap.mul_apply']
  rfl

private theorem wedge_mul_assoc_rhs_cosets (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₂ σ₂' : Equiv.Perm (Fin (m + n) ⊕ Fin p))
    (hσ : Equiv.Perm.TwoShuffle.ofPerm σ₂ = Equiv.Perm.TwoShuffle.ofPerm σ₂') :
    Equiv.Perm.sign σ₂ •
      ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) * l ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr)) =
      Equiv.Perm.sign σ₂' •
        ((g ∧[𝕜] h) ((w ∘ finSumFinEquiv) ∘ σ₂' ∘ Sum.inl) *
          l ((w ∘ finSumFinEquiv) ∘ σ₂' ∘ Sum.inr)) := by
  rw [wedge_mul_assoc_rhs_quot g h l w σ₂]
  rw [wedge_mul_assoc_rhs_quot g h l w σ₂']
  rw [Equiv.Perm.TwoShuffle.quotient_eq_of_ofPerm_eq hσ]

private theorem wedge_mul_assoc_rhs_can_point (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (q₂ : Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p))
    (q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n)) :
    Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)).rightOuter.toPerm) •
      uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
        ((((w ∘ finSumFinEquiv) ∘ (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂,
          q₄)).rightOuter.toPerm ∘ Sum.inl) ∘
          finSumFinEquiv)) *
        l ((w ∘ finSumFinEquiv) ∘ (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂,
          q₄)).rightOuter.toPerm ∘ Sum.inr) =
      (Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)).canonicalRight) : 𝕜) •
          placementSummand g h l (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)) w := by
  let P : Equiv.Perm.ThreeShuffle m n p := Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)
  let σ₂ : Equiv.Perm (Fin (m + n) ⊕ Fin p) := P.rightOuter.toPerm
  let τ₂ : Equiv.Perm (Fin m ⊕ Fin n) := P.rightInner.toPerm
  have hτ : Quotient.mk'' τ₂ = q₄ := by
    dsimp [τ₂, P, Equiv.Perm.ThreeShuffle.leftShuffle]
    rw [Equiv.Perm.ThreeShuffle.leftAssocShuffle_rightInner]
    exact (Equiv.Perm.TwoShuffle.modSumCongrTwoShuffle m n).left_inv q₄
  change Equiv.Perm.sign σ₂ •
    uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
      ((((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) ∘ finSumFinEquiv)) * l
        ((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr) =
    (Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.canonicalRight P) : 𝕜) • placementSummand g h l P w
  have hg : (fun i => (((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) ∘ finSumFinEquiv) (τ₂ (Sum.inl i))) =
      w ∘ P.mBlock.1.orderEmbOfFin P.mBlock.2 := by
    funext i
    change w (finSumFinEquiv (σ₂ (Sum.inl (finSumFinEquiv (τ₂ (Sum.inl i)))))) =
      w (P.mBlock.1.orderEmbOfFin P.mBlock.2 i)
    rw [Equiv.Perm.TwoShuffle.toPerm_inl, Equiv.Perm.TwoShuffle.toPerm_inl]
    exact congrArg w (Equiv.Perm.ThreeShuffle.rightInner_emb P i)
  have hh : (fun j => (((w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inl) ∘ finSumFinEquiv) (τ₂ (Sum.inr j))) =
      w ∘ (Equiv.Perm.ThreeShuffle.nBlock P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.nBlock P).2 := by
    funext j
    change w (finSumFinEquiv (σ₂ (Sum.inl (finSumFinEquiv (τ₂ (Sum.inr j)))))) =
      w ((Equiv.Perm.ThreeShuffle.nBlock P).1.orderEmbOfFin (Equiv.Perm.ThreeShuffle.nBlock P).2 j)
    rw [Equiv.Perm.TwoShuffle.toPerm_inl, Equiv.Perm.TwoShuffle.toPerm_inr]
    exact congrArg w (Equiv.Perm.ThreeShuffle.rightInner_compl_emb P j)
  have hl : (w ∘ finSumFinEquiv) ∘ σ₂ ∘ Sum.inr =
      w ∘ (Equiv.Perm.ThreeShuffle.pBlock P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.pBlock P).2 := by
    funext k
    change w (finSumFinEquiv (σ₂ (Sum.inr k))) =
      w ((Equiv.Perm.ThreeShuffle.pBlock P).1.orderEmbOfFin (Equiv.Perm.ThreeShuffle.pBlock P).2 k)
    rw [Equiv.Perm.TwoShuffle.toPerm_inr]
    rfl
  rw [← hτ]
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [hg, hh, hl]
  rw [placementSummand]
  have hsign : Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.canonicalRight P) =
      Equiv.Perm.sign σ₂ * Equiv.Perm.sign τ₂ := by
    change Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.mergeRight (P.rightOuter.toPerm)
      (P.rightInner.toPerm)) =
      Equiv.Perm.sign (P.rightOuter.toPerm) * Equiv.Perm.sign (P.rightInner.toPerm)
    exact Equiv.Perm.ThreeShuffle.sign_mergeRight (P.rightOuter.toPerm) (P.rightInner.toPerm)
  rw [hsign]
  simp [Units.smul_def, smul_eq_mul, Units.val_mul, mul_assoc]

private theorem wedge_mul_assoc_rhs_can (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    ((g ∧[𝕜] h) ∧[𝕜] l) w =
      ∑ q₂ : Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p),
        ∑ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
          Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)).rightOuter.toPerm) •
            uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) q₄
              ((((w ∘ finSumFinEquiv) ∘
                (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)).rightOuter.toPerm ∘ Sum.inl) ∘
                finSumFinEquiv)) *
              l ((w ∘ finSumFinEquiv) ∘
                (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂,
                  q₄)).rightOuter.toPerm ∘ Sum.inr) := by
  rw [wedge_mul_assoc_rhs_expand]
  rw [Finset.sum_congr rfl]
  intro q₂ _
  let σ₀ : Equiv.Perm (Fin (m + n) ⊕ Fin p) :=
    (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₂)).toPerm
  have hσ₀ : Equiv.Perm.TwoShuffle.ofPerm σ₀ = Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₂) := by
    dsimp [σ₀]
    rw [Equiv.Perm.TwoShuffle.ofPerm_toPerm]
  have hσ₀' : ∀ q₄ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
      (Equiv.Perm.ThreeShuffle.leftShuffle m n p (q₂, q₄)).rightOuter.toPerm = σ₀ := by
    intro q₄
    dsimp [σ₀, Equiv.Perm.ThreeShuffle.leftShuffle]
    simp [Equiv.Perm.TwoShuffle.modSumCongrTwoShuffle]
  rw [wedge_mul_assoc_rhs_cosets g h l w (Quot.out q₂) σ₀ hσ₀.symm]
  rw [← wedge_mul_assoc_rhs_inner g h l w σ₀]
  rw [Finset.sum_congr rfl]
  intro q₄ _
  rw [← hσ₀' q₄]

private theorem wedge_mul_assoc_rhs_sum (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    ((g ∧[𝕜] h) ∧[𝕜] l) w =
      ∑ P : Equiv.Perm.ThreeShuffle m n p,
        (Equiv.Perm.sign
          (Equiv.Perm.ThreeShuffle.canonicalRight P) : 𝕜) • placementSummand g h l P w := by
  rw [wedge_mul_assoc_rhs_can]
  rw [← Finset.sum_product (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p)))
    (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin m) (Fin n)))
    (fun x : Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p) × Equiv.Perm.ModSumCongr (Fin m)
      (Fin n) =>
      Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.leftShuffle m n p x).rightOuter.toPerm) •
        uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) x.2
          ((((w ∘ finSumFinEquiv) ∘
            (Equiv.Perm.ThreeShuffle.leftShuffle m n p x).rightOuter.toPerm ∘ Sum.inl) ∘
            finSumFinEquiv)) *
          l ((w ∘ finSumFinEquiv) ∘
            (Equiv.Perm.ThreeShuffle.leftShuffle m n p x).rightOuter.toPerm ∘ Sum.inr))]
  simp only [Finset.univ_product_univ]
  rw [← Finset.sum_bij (fun x : Equiv.Perm.ModSumCongr (Fin (m + n)) (Fin p) ×
        Equiv.Perm.ModSumCongr (Fin m)
          (Fin n) => fun _ => Equiv.Perm.ThreeShuffle.leftShuffle m n p x)
    (fun x _ => Finset.mem_univ _) (by
      intro a₁ _ a₂ _ h
      exact (Equiv.Perm.ThreeShuffle.leftShuffle m n p).injective h) (by
      intro b _
      refine ⟨(Equiv.Perm.ThreeShuffle.leftShuffle m n p).symm b, Finset.mem_univ _, ?_⟩
      exact (Equiv.Perm.ThreeShuffle.leftShuffle m n p).apply_symm_apply b) (by
      intro a _
      exact wedge_mul_assoc_rhs_can_point g h l w a.1 a.2)]

private theorem wedge_mul_assoc_lhs_expand (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    (g ∧[𝕜] (h ∧[𝕜] l)) (w ∘ Fin.finAssoc.symm) =
      ∑ q₁ : Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p)),
        Equiv.Perm.sign (Quot.out q₁ : Equiv.Perm (Fin m ⊕ Fin (n + p))) •
          (g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ (Quot.out q₁ : Equiv.Perm (Fin m ⊕ Fin
            (n + p))) ∘ Sum.inl) *
            (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ (Quot.out q₁ : Equiv.Perm
              (Fin m ⊕ Fin (n + p))) ∘ Sum.inr)) := by
  rw [wedge_product_def, uncurryFinAdd]
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  rw [uncurrySum_apply]
  simp only [_root_.sum_apply]
  rw [Finset.sum_congr rfl]
  intro q₁ _
  let σ₁ : Equiv.Perm (Fin m ⊕ Fin (n + p)) := Quot.out q₁
  change uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g
    (h ∧[𝕜] l))
      q₁ ((w ∘ Fin.finAssoc.symm) ∘ finSumFinEquiv) =
    Equiv.Perm.sign σ₁ • (g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) *
      (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr))
  conv_lhs =>
    rw [← Quotient.out_eq q₁]
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rfl

private theorem wedge_mul_assoc_lhs_inner (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₁ : Equiv.Perm (Fin m ⊕ Fin (n + p))) :
    ∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
      Equiv.Perm.sign σ₁ •
        uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
          ((((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr) ∘ finSumFinEquiv)) *
          g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) =
      Equiv.Perm.sign σ₁ • (g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) *
          (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr)) := by
  let v₁ : Fin (n + p) → M := (w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr
  let v₂ : Fin m → M := (w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl
  change ∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
      Equiv.Perm.sign σ₁ • uncurrySum.summand
        ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
        (v₁ ∘ finSumFinEquiv) * g v₂ =
    Equiv.Perm.sign σ₁ • (g v₂ * (h ∧[𝕜] l) v₁)
  have hhl : (h ∧[𝕜] l) v₁ =
      ∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
        uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
          (v₁ ∘ finSumFinEquiv) := by
    rw [wedge_product_def, uncurryFinAdd]
    rw [ContinuousAlternatingMap.domDomCongr_apply]
    rw [uncurrySum_apply]
    simp only [_root_.sum_apply]
  calc
    (∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
        (Equiv.Perm.sign σ₁ • uncurrySum.summand
          ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
          (v₁ ∘ finSumFinEquiv)) * g v₂)
        = (Equiv.Perm.sign σ₁ • (∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
            uncurrySum.summand
              ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
              (v₁ ∘ finSumFinEquiv))) * g v₂ := by
      simp [Units.smul_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = Equiv.Perm.sign σ₁ • ((∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
          uncurrySum.summand
            ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
            (v₁ ∘ finSumFinEquiv)) * g v₂) := by
      simp [Units.smul_def, mul_assoc]
    _ = Equiv.Perm.sign σ₁ • (g v₂ * (h ∧[𝕜] l) v₁) := by
      rw [show (∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
            uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
              (v₁ ∘ finSumFinEquiv)) * g v₂ =
          g v₂ * (∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
            uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ h l) q₃
              (v₁ ∘ finSumFinEquiv)) from by
        rw [mul_comm]]
      simp [hhl, Units.smul_def]

private theorem wedge_mul_assoc_lhs_quot (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₁ : Equiv.Perm (Fin m ⊕ Fin (n + p))) :
    Equiv.Perm.sign σ₁ •
      ((g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) *
        (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr))) =
      uncurrySum.summand ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g (h ∧[𝕜] l))
        (Quotient.mk'' σ₁) ((w ∘ Fin.finAssoc.symm) ∘ finSumFinEquiv) := by
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rfl

private theorem wedge_mul_assoc_lhs_cosets (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (σ₁ σ₁' : Equiv.Perm (Fin m ⊕ Fin (n + p)))
    (hσ : Equiv.Perm.TwoShuffle.ofPerm σ₁ = Equiv.Perm.TwoShuffle.ofPerm σ₁') :
    Equiv.Perm.sign σ₁ •
      ((g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) *
        (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr))) =
      Equiv.Perm.sign σ₁' •
        ((g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁' ∘ Sum.inl) *
          (h ∧[𝕜] l) ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁' ∘ Sum.inr))) := by
  rw [wedge_mul_assoc_lhs_quot g h l w σ₁]
  rw [wedge_mul_assoc_lhs_quot g h l w σ₁']
  rw [Equiv.Perm.TwoShuffle.quotient_eq_of_ofPerm_eq hσ]

private theorem wedge_mul_assoc_lhs_can_point (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M)
    (q₁ : Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p)))
    (q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p)) :
    Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm) •
      Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftInner.toPerm) •
        g (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
          (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inl)) *
        h (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
          (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inr ∘
            finSumFinEquiv ∘ (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁,
              q₃)).leftInner.toPerm ∘ Sum.inl)) *
        l (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
          (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inr ∘
            finSumFinEquiv ∘ (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁,
              q₃)).leftInner.toPerm ∘ Sum.inr)) =
      (Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).canonicalLeft) : 𝕜) •
          placementSummand g h l (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)) w := by
  let P : Equiv.Perm.ThreeShuffle m n p := Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)
  let σ₁ : Equiv.Perm (Fin m ⊕ Fin (n + p)) := P.leftOuter.toPerm
  let τ₁ : Equiv.Perm (Fin n ⊕ Fin p) := P.leftInner.toPerm
  change Equiv.Perm.sign σ₁ • Equiv.Perm.sign τ₁ •
    g ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl) *
    h (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr ∘ finSumFinEquiv) ∘ τ₁ ∘ Sum.inl) *
    l (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr ∘ finSumFinEquiv) ∘ τ₁ ∘ Sum.inr) =
    (Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.canonicalLeft P) : 𝕜) • placementSummand g h l P w
  have hg : (w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inl =
      w ∘ P.mBlock.1.orderEmbOfFin P.mBlock.2 := by
    funext i
    change w (Fin.finAssoc.symm (finSumFinEquiv (σ₁ (Sum.inl i)))) =
      w (P.mBlock.1.orderEmbOfFin P.mBlock.2 i)
    rw [Equiv.Perm.TwoShuffle.toPerm_inl]
    rw [Equiv.Perm.ThreeShuffle.finAssoc_symm_finAssocOrder]
    exact congrArg w (Equiv.Perm.ThreeShuffle.leftOuter_emb P i)
  have hh : ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr ∘ finSumFinEquiv) ∘ τ₁ ∘
    Sum.inl =
      w ∘ (Equiv.Perm.ThreeShuffle.nBlock P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.nBlock P).2 := by
    funext j
    change w (Fin.finAssoc.symm (finSumFinEquiv (σ₁ (Sum.inr (finSumFinEquiv (τ₁ (Sum.inl j))))))) =
      w ((Equiv.Perm.ThreeShuffle.nBlock P).1.orderEmbOfFin (Equiv.Perm.ThreeShuffle.nBlock P).2 j)
    rw [Equiv.Perm.TwoShuffle.toPerm_inr, Equiv.Perm.TwoShuffle.toPerm_inl]
    rw [Equiv.Perm.ThreeShuffle.finAssoc_symm_finAssocOrder]
    exact congrArg w ((Equiv.Perm.ThreeShuffle.leftOuter_compl_emb P
      ((Equiv.Perm.ThreeShuffle.leftInner P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.leftInner P).2 j)).trans
      (Equiv.Perm.ThreeShuffle.leftInner_emb P j))
  have hl : ((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₁ ∘ Sum.inr ∘ finSumFinEquiv) ∘ τ₁ ∘
    Sum.inr =
      w ∘ (Equiv.Perm.ThreeShuffle.pBlock P).1.orderEmbOfFin
        (Equiv.Perm.ThreeShuffle.pBlock P).2 := by
    funext k
    change w (Fin.finAssoc.symm (finSumFinEquiv (σ₁ (Sum.inr (finSumFinEquiv (τ₁ (Sum.inr k))))))) =
      w ((Equiv.Perm.ThreeShuffle.pBlock P).1.orderEmbOfFin (Equiv.Perm.ThreeShuffle.pBlock P).2 k)
    rw [Equiv.Perm.TwoShuffle.toPerm_inr, Equiv.Perm.TwoShuffle.toPerm_inr]
    rw [Equiv.Perm.ThreeShuffle.finAssoc_symm_finAssocOrder]
    exact congrArg w ((Equiv.Perm.ThreeShuffle.leftOuter_compl_emb P
      (((Equiv.Perm.ThreeShuffle.leftInner P).1ᶜ : Finset (Fin (n + p))).orderEmbOfFin
        (by rw [Finset.card_compl, (Equiv.Perm.ThreeShuffle.leftInner P).2,
          Fintype.card_fin]; omega) k)).trans
      (Equiv.Perm.ThreeShuffle.leftInner_compl_emb P k))
  rw [hg, hh, hl]
  rw [placementSummand]
  have hsign : Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.canonicalLeft P) =
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign τ₁ := by
    change Equiv.Perm.sign (Equiv.Perm.ThreeShuffle.mergeLeft (P.leftOuter.toPerm)
      (P.leftInner.toPerm)) =
      Equiv.Perm.sign (P.leftOuter.toPerm) * Equiv.Perm.sign (P.leftInner.toPerm)
    exact Equiv.Perm.ThreeShuffle.sign_mergeLeft (P.leftOuter.toPerm) (P.leftInner.toPerm)
  rw [hsign]
  simp [Units.smul_def, Units.val_mul, mul_assoc]

private theorem wedge_mul_assoc_lhs_can (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    (g ∧[𝕜] (h ∧[𝕜] l)) (w ∘ Fin.finAssoc.symm) =
      ∑ q₁ : Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p)),
        ∑ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
          Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm) •
            Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁,
              q₃)).leftInner.toPerm) •
              g (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
                (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inl)) *
              h (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
                (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inr ∘
                  finSumFinEquiv ∘ (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁,
                    q₃)).leftInner.toPerm ∘ Sum.inl)) *
              l (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
                (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm ∘ Sum.inr ∘
                  finSumFinEquiv ∘ (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁,
                    q₃)).leftInner.toPerm ∘ Sum.inr)) := by
  rw [wedge_mul_assoc_lhs_expand]
  rw [Finset.sum_congr rfl]
  intro q₁ _
  let σ₀ : Equiv.Perm (Fin m ⊕ Fin (n + p)) :=
    (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₁)).toPerm
  have hσ₀ : Equiv.Perm.TwoShuffle.ofPerm σ₀ = Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₁) := by
    dsimp [σ₀]
    rw [Equiv.Perm.TwoShuffle.ofPerm_toPerm]
  have hσ₀' : ∀ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
      (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftOuter.toPerm = σ₀ := by
    intro q₃
    dsimp [σ₀, Equiv.Perm.ThreeShuffle.rightShuffle]
    simp [Equiv.Perm.ThreeShuffle.rightAssocShuffle_leftOuter,
      Equiv.Perm.TwoShuffle.modSumCongrTwoShuffle]
  have hτ₀' : ∀ q₃ : Equiv.Perm.ModSumCongr (Fin n) (Fin p),
      (Equiv.Perm.ThreeShuffle.rightShuffle m n p (q₁, q₃)).leftInner.toPerm =
        (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm := by
    intro q₃
    dsimp [Equiv.Perm.ThreeShuffle.rightShuffle]
    simp [Equiv.Perm.ThreeShuffle.rightAssocShuffle_leftInner,
      Equiv.Perm.TwoShuffle.modSumCongrTwoShuffle]
  rw [wedge_mul_assoc_lhs_cosets g h l w (Quot.out q₁) σ₀ hσ₀.symm]
  rw [← wedge_mul_assoc_lhs_inner g h l w σ₀]
  rw [Finset.sum_congr rfl]
  intro q₃ _
  rw [hσ₀' q₃, hτ₀' q₃]
  have hτ : Quotient.mk''
      ((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm : Equiv.Perm (Fin n ⊕ Fin p)) = q₃ := by
    exact (Equiv.Perm.TwoShuffle.quotient_eq_of_ofPerm_eq (by
      change Equiv.Perm.TwoShuffle.ofPerm ((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm) =
        Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)
      rw [Equiv.Perm.TwoShuffle.ofPerm_toPerm])).trans (Quotient.out_eq q₃)
  conv_lhs =>
    rw [← hτ]
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply,
    ContinuousLinearMap.mul_apply',
    Units.smul_def]
  have hh' : (fun i : Fin n =>
        (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₀ ∘ Sum.inr) ∘ finSumFinEquiv)
          (((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm : Equiv.Perm (Fin n ⊕ Fin p))
            (Sum.inl i))) =
      (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₀ ∘ Sum.inr ∘ finSumFinEquiv) ∘
        ((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm : Equiv.Perm
          (Fin n ⊕ Fin p)) ∘ Sum.inl) := by
    funext i
    rfl
  have hl' : (fun i : Fin p =>
        (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₀ ∘ Sum.inr) ∘ finSumFinEquiv)
          (((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm : Equiv.Perm (Fin n ⊕ Fin p))
            (Sum.inr i))) =
      (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘ σ₀ ∘ Sum.inr ∘ finSumFinEquiv) ∘
        ((Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm : Equiv.Perm
          (Fin n ⊕ Fin p)) ∘ Sum.inr) := by
    funext i
    rfl
  rw [hh', hl']
  simp only [Equiv.Perm.ThreeShuffle.finAssoc_finAssocOrder, OrderIso.coe_symm_toEquiv,
    zsmul_eq_mul]
  rw [show h (((w ∘ (Equiv.Perm.ThreeShuffle.finAssocOrder m n p).symm ∘ finSumFinEquiv) ∘
        σ₀ ∘ Sum.inr ∘ finSumFinEquiv) ∘
        (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm ∘ Sum.inl) =
      h ((w ∘ (Equiv.Perm.ThreeShuffle.finAssocOrder m n p).symm ∘ finSumFinEquiv) ∘
        σ₀ ∘ Sum.inr ∘ finSumFinEquiv ∘
        (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm ∘ Sum.inl) from rfl]
  rw [show l (((w ∘ (Equiv.Perm.ThreeShuffle.finAssocOrder m n p).symm ∘ finSumFinEquiv) ∘
        σ₀ ∘ Sum.inr ∘ finSumFinEquiv) ∘
        (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm ∘ Sum.inr) =
      l ((w ∘ (Equiv.Perm.ThreeShuffle.finAssocOrder m n p).symm ∘ finSumFinEquiv) ∘
        σ₀ ∘ Sum.inr ∘ finSumFinEquiv ∘
        (Equiv.Perm.TwoShuffle.ofPerm (Quot.out q₃)).toPerm ∘ Sum.inr) from rfl]
  ring

private theorem wedge_mul_assoc_lhs_sum (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) (w : Fin (m + n + p) → M) :
    (g ∧[𝕜] (h ∧[𝕜] l)) (w ∘ Fin.finAssoc.symm) =
      ∑ P : Equiv.Perm.ThreeShuffle m n p,
        (Equiv.Perm.sign
          (Equiv.Perm.ThreeShuffle.canonicalLeft P) : 𝕜) • placementSummand g h l P w := by
  rw [wedge_mul_assoc_lhs_can]
  rw [← Finset.sum_product (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p))))
    (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin n) (Fin p)))
    (fun x : Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p)) × Equiv.Perm.ModSumCongr (Fin n)
      (Fin p) =>
      Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftOuter.toPerm) •
        Equiv.Perm.sign ((Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftInner.toPerm) •
          g (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
            (Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftOuter.toPerm ∘ Sum.inl)) *
          h (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
            (Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftOuter.toPerm ∘ Sum.inr ∘
              finSumFinEquiv ∘
                (Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftInner.toPerm ∘ Sum.inl)) *
          l (((w ∘ Fin.finAssoc.symm ∘ finSumFinEquiv) ∘
            (Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftOuter.toPerm ∘ Sum.inr ∘
              finSumFinEquiv ∘
                (Equiv.Perm.ThreeShuffle.rightShuffle m n p x).leftInner.toPerm ∘ Sum.inr)))]
  simp only [Finset.univ_product_univ]
  rw [← Finset.sum_bij (fun x : Equiv.Perm.ModSumCongr (Fin m) (Fin (n + p)) ×
        Equiv.Perm.ModSumCongr (Fin n)
          (Fin p) => fun _ => Equiv.Perm.ThreeShuffle.rightShuffle m n p x)
    (fun x _ => Finset.mem_univ _) (by
      intro a₁ _ a₂ _ h
      exact (Equiv.Perm.ThreeShuffle.rightShuffle m n p).injective h) (by
      intro b _
      refine ⟨(Equiv.Perm.ThreeShuffle.rightShuffle m n p).symm b, Finset.mem_univ _, ?_⟩
      exact (Equiv.Perm.ThreeShuffle.rightShuffle m n p).apply_symm_apply b) (by
      intro a _
      exact wedge_mul_assoc_lhs_can_point g h l w a.1 a.2)]

theorem wedge_mul_assoc (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜)
    (l : M [⋀^Fin p]→L[𝕜] 𝕜) :
    domDomCongr Fin.finAssoc.symm (g ∧[𝕜] (h ∧[𝕜] l)) = ((g ∧[𝕜] h) ∧[𝕜] l) := by
  apply ContinuousAlternatingMap.ext
  intro w
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  rw [wedge_mul_assoc_lhs_sum g h l w]
  rw [wedge_mul_assoc_rhs_sum g h l w]
  rw [Finset.sum_congr rfl]
  intro P _
  rw [Equiv.Perm.ThreeShuffle.sign_canonicalLeft_canonicalRight P]
private lemma finAddCongr_val (i : Fin (m + n)) : (Fin.finAddCongr i).val = i.val := rfl

private lemma finAddFlip_trans_finAddCongr_eq :
    (finAddFlip.trans (Fin.finAddCongr (m := n) (n := m)) : Equiv.Perm (Fin (m + n))) =
      (_root_.finCongr (add_comm m n)).symm.permCongr (Equiv.Perm.addCasesSwapPerm n m) := by
  ext i
  by_cases h : i.val < m
  · simp [Equiv.permCongr_apply, Equiv.Perm.addCasesSwapPerm, _root_.finCongr,
      finAddFlip_apply_mk_left h, finAddCongr_val]
    simp [h]
  · have hge : m ≤ i.val := le_of_not_gt h
    simp [Equiv.permCongr_apply, Equiv.Perm.addCasesSwapPerm, _root_.finCongr,
      finAddFlip_apply_mk_right hge, finAddCongr_val]
    simp [h]

private lemma finAddFlip_trans_finAddCongr_sign :
    Equiv.Perm.sign (finAddFlip.trans (Fin.finAddCongr (m := n) (n := m)) :
      Equiv.Perm (Fin (m + n))) = (-1 : ℤˣ) ^ (m * n) := by
  rw [finAddFlip_trans_finAddCongr_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.addCasesSwapPerm_sign]
  exact congrArg (fun k : ℕ => (-1 : ℤˣ) ^ k) (Nat.mul_comm n m)

private lemma units_neg_one_pow_smul {A : Type*} [AddCommGroup A] [Module 𝕜 A] (k : ℕ) (x : A) :
    ((-1 : ℤˣ) ^ k) • x = (-1 : 𝕜) ^ k • x := by
  rw [Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul (R := 𝕜) ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) x]
  have hcast : ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : 𝕜) = (-1 : 𝕜) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show (-1 : ℤˣ) ^ (k + 1) = (-1 : ℤˣ) ^ k * (-1 : ℤˣ) from pow_succ (-1 : ℤˣ) k]
      rw [pow_succ, Units.val_mul, Int.cast_mul, ih]
      norm_num
  rw [hcast]

private theorem uncurrySum_summand_swap (g : M [⋀^Fin m]→L[𝕜] 𝕜)
    (h : M [⋀^Fin n]→L[𝕜] 𝕜) (v : Fin (n + m) → M)
    (σ : Equiv.Perm.ModSumCongr (Fin n) (Fin m)) :
    uncurrySum.summand (ContinuousLinearMap.mul 𝕜 𝕜 |>.compContinuousAlternatingMap₂ h g)
        σ (v ∘ finSumFinEquiv) =
      uncurrySum.summand (ContinuousLinearMap.mul 𝕜 𝕜 |>.compContinuousAlternatingMap₂ g h)
        (Equiv.Perm.finAddFlipEquiv (m := n) (n := m) σ)
        ((v ∘ finAddFlip) ∘ finSumFinEquiv) := by
  refine Quotient.inductionOn σ ?_
  intro σ'
  change uncurrySum.summand (ContinuousLinearMap.mul 𝕜 𝕜 |>.compContinuousAlternatingMap₂ h g)
      (Quotient.mk'' σ') (v ∘ finSumFinEquiv) =
    uncurrySum.summand (ContinuousLinearMap.mul 𝕜 𝕜 |>.compContinuousAlternatingMap₂ g h)
      (Quotient.mk'' (Equiv.Perm.sumCommPerm σ'))
      ((v ∘ finAddFlip) ∘ finSumFinEquiv)
  rw [uncurrySum_summand_eval, uncurrySum_summand_eval]
  rw [Equiv.Perm.sign_sumCommPerm]
  congr 1
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  change (h (fun i => (v ∘ finSumFinEquiv) (σ' (Sum.inl i)))) *
      (g (fun i => (v ∘ finSumFinEquiv) (σ' (Sum.inr i)))) =
    (g (fun i => ((v ∘ finAddFlip) ∘ finSumFinEquiv) ((Equiv.Perm.sumCommPerm σ') (Sum.inl i)))) *
      (h (fun i => ((v ∘ finAddFlip) ∘ finSumFinEquiv) ((Equiv.Perm.sumCommPerm σ') (Sum.inr i))))
  rw [mul_comm]
  congr 1
  · apply congrArg g
    funext j
    change v (finSumFinEquiv (σ' (Sum.inr j))) =
      v (finAddFlip (finSumFinEquiv (Equiv.sumComm (Fin n) (Fin m) (σ' (Sum.inr j)))))
    congr 1
    simpa [Equiv.sumComm] using (Fin.finAddFlip_finSumFinEquiv (m := m) (n := n)
      (Equiv.sumComm (Fin n) (Fin m) (σ' (Sum.inr j)))).symm
  · apply congrArg h
    funext i
    change v (finSumFinEquiv (σ' (Sum.inl i))) =
      v (finAddFlip (finSumFinEquiv (Equiv.sumComm (Fin n) (Fin m) (σ' (Sum.inl i)))))
    congr 1
    simpa [Equiv.sumComm] using (Fin.finAddFlip_finSumFinEquiv (m := m) (n := n)
      (Equiv.sumComm (Fin n) (Fin m) (σ' (Sum.inl i)))).symm

private theorem wedge_product_swap (g : M [⋀^Fin m]→L[𝕜] 𝕜)
    (h : M [⋀^Fin n]→L[𝕜] 𝕜) :
    (h ∧[𝕜] g) = (g ∧[𝕜] h).domDomCongr finAddFlip := by
  ext v
  rw [wedge_product_def]
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  rw [wedge_product_def]
  rw [uncurryFinAdd, uncurryFinAdd, ContinuousAlternatingMap.domDomCongr_apply,
    ContinuousAlternatingMap.domDomCongr_apply, uncurrySum_apply, uncurrySum_apply,
    _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_bij
    (fun (σ : Equiv.Perm.ModSumCongr (Fin n) (Fin m)) _ =>
      Equiv.Perm.finAddFlipEquiv (m := n) (n := m) σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    exact Equiv.injective (Equiv.Perm.finAddFlipEquiv (m := n) (n := m)) h
  · intro τ hτ
    exact ⟨(Equiv.Perm.finAddFlipEquiv (m := n) (n := m)).symm τ, by simp,
      Equiv.apply_symm_apply _ τ⟩
  · intro σ hσ
    exact uncurrySum_summand_swap g h v σ

private lemma domDomCongr_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (f : M [⋀^ι]→L[𝕜] 𝕜) :
    domDomCongr σ f = Equiv.Perm.sign σ • f := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact AlternatingMap.domDomCongr_perm (R := 𝕜) (M := M) (N' := 𝕜) (ι := ι)
    (g := f.toAlternatingMap) σ

theorem wedge_antisymm
    (g : M [⋀^Fin m]→L[𝕜] 𝕜) (h : M [⋀^Fin n]→L[𝕜] 𝕜) :
    (g ∧[𝕜] h) = ((-1 : 𝕜)^(m*n) • (h ∧[𝕜] g)).domDomCongr Fin.finAddCongr := by
  have hswap : (h ∧[𝕜] g) = (g ∧[𝕜] h).domDomCongr finAddFlip := wedge_product_swap g h
  have h₁ : (h ∧[𝕜] g).domDomCongr Fin.finAddCongr = (-1 : 𝕜) ^ (m * n) • (g ∧[𝕜] h) := by
    rw [hswap]
    rw [domDomCongr_trans (e₁ := finAddFlip) (e₂ := Fin.finAddCongr)
      (f := g ∧[𝕜] h)]
    rw [domDomCongr_perm (finAddFlip.trans (Fin.finAddCongr (m := n) (n := m)))]
    rw [finAddFlip_trans_finAddCongr_sign]
    exact units_neg_one_pow_smul (m * n) (g ∧[𝕜] h)
  rw [ContinuousAlternatingMap.domDomCongr_smul]
  rw [h₁]
  ext v
  simp only [smul_apply]
  rw [smul_smul]
  have hsq : (-1 : 𝕜) ^ (m * n) * (-1 : 𝕜) ^ (m * n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsq, one_smul]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]

open Fin

theorem wedge_self_odd_zero (g : M [⋀^Fin m]→L[𝕜] 𝕜) (m_odd : Odd m) (h2 : (2 : 𝕜) ≠ 0) :
    (g ∧[𝕜] g) = 0 := by
  let h := wedge_antisymm g g
  rw[Odd.neg_one_pow (Odd.mul m_odd m_odd)] at h
  suffices (g ∧[𝕜] g) = -(g ∧[𝕜] g) by
    rw[← sub_eq_zero, sub_neg_eq_add, DFunLike.ext_iff] at this
    ext x
    have hx : (g ∧[𝕜] g) x + (g ∧[𝕜] g) x = 0 := by
      simpa using this x
    rw [← two_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left h2
  simp only [finAddCongr, finCongr_refl, neg_smul, one_smul, domDomCongr_refl] at h
  exact h

end wedge

end ContinuousAlternatingMap
