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
public import CalabiYau.Geometry.Manifold.Tensor.Alternating.Wedge.Permutation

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

instance real_smulCommClass_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SMulCommClass ℝ ℝ (E →L[ℝ] F) :=
  ⟨by
    intro c d f
    ext x
    simp [smul_smul, mul_comm]⟩

def wedgeProduct (g : M [⋀^Fin m]→L[𝕜] N) (h : M [⋀^Fin n]→L[𝕜] N')
    (f : N →L[𝕜] N' →L[𝕜] N'') : M [⋀^Fin (m + n)]→L[𝕜] N'' :=
  uncurryFinAdd (f.compContinuousAlternatingMap₂ g h)

notation g "∧["f"]" h => wedgeProduct g h f
notation g "∧["𝕜"]" h => wedgeProduct g h (ContinuousLinearMap.mul 𝕜 𝕜)

noncomputable def covectorWedge (α : M →L[𝕜] 𝕜) (β : M [⋀^Fin n]→L[𝕜] 𝕜) :
    M [⋀^Fin (n + 1)]→L[𝕜] 𝕜 :=
  uncurryFin (α.smulRight β)

notation:70 α " ∧₁ " β => covectorWedge α β

theorem wedge_product_def {g : M [⋀^Fin m]→L[𝕜] N} {h : M [⋀^Fin n]→L[𝕜] N'}
    {f : N →L[𝕜] N' →L[𝕜] N''} {x : Fin (m + n) → M} :
    (g ∧[f] h) x = uncurryFinAdd (f.compContinuousAlternatingMap₂ g h) x :=
  rfl

open scoped TensorProduct

theorem factorial_nsmul_wedge_product_eq_alternatization
    (g : M [⋀^Fin m]→L[𝕜] N) (h : M [⋀^Fin n]→L[𝕜] N')
    (f : N →L[𝕜] N' →L[𝕜] N'') (v : Fin (m + n) → M) :
    (m.factorial * n.factorial) • (g ∧[f] h) v =
      MultilinearMap.alternatization (tensorProductMap g h f).toMultilinearMap v := by
  let φ : N ⊗[𝕜] N' →ₗ[𝕜] N'' := TensorProduct.lift
    { toFun := fun n => (f n).toLinearMap
      map_add' := by intro x y; ext; simp [map_add]
      map_smul' := by intro c x; ext; simp [map_smul] }
  have hφ : ∀ a b, φ (a ⊗ₜ[𝕜] b) = f a b := fun _ _ => rfl
  have h_factor : (tensorProductMap g h f).toMultilinearMap =
      (φ.compMultilinearMap (MultilinearMap.domCoprod
        g.toAlternatingMap.toMultilinearMap h.toAlternatingMap.toMultilinearMap)).domDomCongr finSumFinEquiv := by
    ext x; simp [tensorProductMap, MultilinearMap.domDomCongr_apply,
      LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, hφ]; rfl
  rw [h_factor, ContinuousAlternatingMap.alternatization_domDomCongr,
    LinearMap.compMultilinearMap_alternatization,
    MultilinearMap.domCoprod_alternatization_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    smul_apply, map_nsmul]
  change _ = _ • φ ((g.toAlternatingMap.domCoprod h.toAlternatingMap) (v ∘ ⇑finSumFinEquiv))
  rw [show φ ((g.toAlternatingMap.domCoprod h.toAlternatingMap) (v ∘ ⇑finSumFinEquiv)) =
    (uncurrySum (f.compContinuousAlternatingMap₂ g h)) (v ∘ ⇑finSumFinEquiv) from
    congr_fun (congr_arg DFunLike.coe
      (lift_comp_domCoprod_eq_uncurrySum g h f φ hφ)) _]; rfl

theorem wedge_product_eq_alternatization [CharZero 𝕜]
    (g : M [⋀^Fin m]→L[𝕜] N) (h : M [⋀^Fin n]→L[𝕜] N')
    (f : N →L[𝕜] N' →L[𝕜] N'') (v : Fin (m + n) → M) :
    (g ∧[f] h) v = ((↑(m.factorial * n.factorial) : 𝕜))⁻¹ •
      MultilinearMap.alternatization (tensorProductMap g h f).toMultilinearMap v := by
  have h_ne : (↑(m.factorial * n.factorial) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos n)).ne'
  have h_eq := factorial_nsmul_wedge_product_eq_alternatization g h f v
  rw [← h_eq, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ h_ne]

theorem wedge_product_mul {g : M [⋀^Fin m]→L[𝕜] 𝕜} {h : M [⋀^Fin n]→L[𝕜] 𝕜} {x : Fin (m + n) → M} :
    (g ∧[ContinuousLinearMap.mul 𝕜 𝕜] h) x =
    uncurryFinAdd ((ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h) x :=
  rfl

theorem add_wedge (g₁ g₂ : M [⋀^Fin m]→L[𝕜] N)
    (h : M [⋀^Fin n]→L[𝕜] N') (f : N →L[𝕜] N' →L[𝕜] N'') :
      ((g₁ + g₂) ∧[f] h) = (g₁ ∧[f] h) + (g₂ ∧[f] h) := by
  ext x
  rw[add_apply, wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    _root_.sum_apply, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  refine Quotient.inductionOn σ fun σ₁ => ?_
  repeat rw [uncurrySum_summand_eval]
  repeat rw [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [add_apply, map_add]
  let u : Fin m → M := fun i => (x ∘ ⇑finSumFinEquiv) (σ₁ (Sum.inl i))
  let v : Fin n → M := fun i => (x ∘ ⇑finSumFinEquiv) (σ₁ (Sum.inr i))
  let z : N' := h v
  change Equiv.Perm.sign σ₁ • (f (g₁ u) z + f (g₂ u) z) =
    Equiv.Perm.sign σ₁ • f (g₁ u) z + Equiv.Perm.sign σ₁ • f (g₂ u) z
  exact smul_add (Equiv.Perm.sign σ₁) (f (g₁ u) z) (f (g₂ u) z)

theorem wedge_add (g : M [⋀^Fin m]→L[𝕜] N)
    (h₁ h₂ : M [⋀^Fin n]→L[𝕜] N') (f : N →L[𝕜] N' →L[𝕜] N'') :
      (g ∧[f] (h₁ + h₂)) = (g ∧[f] h₁) + (g ∧[f] h₂) := by
  ext x
  rw[add_apply, wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    _root_.sum_apply, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  refine Quotient.inductionOn σ fun σ₁ => ?_
  repeat rw [uncurrySum_summand_eval]
  repeat rw [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [add_apply, map_add, smul_add]

theorem smul_wedge (c : 𝕜) (g : M [⋀^Fin m]→L[𝕜] N)
    (h : M [⋀^Fin n]→L[𝕜] N') (f : N →L[𝕜] N' →L[𝕜] N'') :
      ((c • g) ∧[f] h) = c • (g ∧[f] h) := by
  ext x
  rw [smul_apply, wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    _root_.sum_apply, _root_.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  refine Quotient.inductionOn σ fun σ₁ => ?_
  repeat rw [uncurrySum_summand_eval]
  repeat rw [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [smul_apply, f.map_smul, smul_comm]
  rfl

theorem wedge_smul (c : 𝕜) (g : M [⋀^Fin m]→L[𝕜] N)
    (h : M [⋀^Fin n]→L[𝕜] N') (f : N →L[𝕜] N' →L[𝕜] N'') :
      (g ∧[f] (c • h)) = c • (g ∧[f] h) := by
  ext x
  rw [smul_apply, wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    wedge_product_def, uncurryFinAdd, domDomCongr_apply, uncurrySum_apply,
    _root_.sum_apply, _root_.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  refine Quotient.inductionOn σ fun σ₁ => ?_
  repeat rw [uncurrySum_summand_eval]
  repeat rw [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [smul_apply, ContinuousLinearMap.map_smul, smul_comm]

theorem norm_wedge_product_le (g : M [⋀^Fin m]→L[𝕜] N) (h : M [⋀^Fin n]→L[𝕜] N')
    (f : N →L[𝕜] N' →L[𝕜] N'') :
    ‖g ∧[f] h‖ ≤
      Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) * (‖f‖ * ‖g‖ * ‖h‖) := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖uncurryFinAdd (f.compContinuousAlternatingMap₂ g h) v‖ ≤ _
  rw [uncurryFinAdd, ContinuousAlternatingMap.domDomCongr_apply, uncurrySum_apply,
      _root_.sum_apply]
  have key : ∀ q : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
      ‖uncurrySum.summand (f.compContinuousAlternatingMap₂ g h) q
          (v ∘ ⇑finSumFinEquiv)‖ ≤ (‖f‖ * ‖g‖ * ‖h‖) * ∏ i, ‖v i‖ := by
    intro q
    induction q using Quotient.inductionOn with | h σ =>
    rw [uncurrySum_summand_eval]
    have hsign : ∀ z : N'', ‖(Equiv.Perm.sign σ : ℤˣ) • z‖ = ‖z‖ := fun z => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign]
    change ‖f (g (fun i => (v ∘ ⇑finSumFinEquiv) (σ (Sum.inl i))))
            (h (fun i => (v ∘ ⇑finSumFinEquiv) (σ (Sum.inr i))))‖ ≤ _
    calc ‖f (g _) (h _)‖
        ≤ ‖f‖ * ‖g (fun i => (v ∘ ⇑finSumFinEquiv) (σ (Sum.inl i)))‖ *
            ‖h (fun i => (v ∘ ⇑finSumFinEquiv) (σ (Sum.inr i)))‖ := f.le_opNorm₂ _ _
      _ ≤ ‖f‖ * (‖g‖ * ∏ i, ‖(v ∘ ⇑finSumFinEquiv) (σ (Sum.inl i))‖) *
            (‖h‖ * ∏ i, ‖(v ∘ ⇑finSumFinEquiv) (σ (Sum.inr i))‖) := by
          gcongr
          · exact g.le_opNorm _
          · exact h.le_opNorm _
      _ = ‖f‖ * ‖g‖ * ‖h‖ *
            ((∏ i, ‖(v ∘ ⇑finSumFinEquiv) (σ (Sum.inl i))‖) *
              ∏ i, ‖(v ∘ ⇑finSumFinEquiv) (σ (Sum.inr i))‖) := by ring
      _ = ‖f‖ * ‖g‖ * ‖h‖ * ∏ k : Fin m ⊕ Fin n, ‖(v ∘ ⇑finSumFinEquiv) (σ k)‖ := by
          rw [← Fintype.prod_sum_type (fun k => ‖(v ∘ ⇑finSumFinEquiv) (σ k)‖)]
      _ = ‖f‖ * ‖g‖ * ‖h‖ * ∏ k : Fin m ⊕ Fin n, ‖(v ∘ ⇑finSumFinEquiv) k‖ := by
          rw [Equiv.prod_comp σ (fun k => ‖(v ∘ ⇑finSumFinEquiv) k‖)]
      _ = ‖f‖ * ‖g‖ * ‖h‖ * ∏ i, ‖v i‖ := by
          simp only [Function.comp_apply]
          rw [Equiv.prod_comp finSumFinEquiv (fun i => ‖v i‖)]
  calc ‖∑ q, uncurrySum.summand (f.compContinuousAlternatingMap₂ g h) q
            (v ∘ ⇑finSumFinEquiv)‖
      ≤ ∑ q, ‖uncurrySum.summand (f.compContinuousAlternatingMap₂ g h) q
            (v ∘ ⇑finSumFinEquiv)‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
          (‖f‖ * ‖g‖ * ‖h‖) * ∏ i, ‖v i‖ := Finset.sum_le_sum fun q _ => key q
    _ = (Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℝ) *
          ((‖f‖ * ‖g‖ * ‖h‖) * ∏ i, ‖v i‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) * (‖f‖ * ‖g‖ * ‖h‖) *
          ∏ i, ‖v i‖ := by ring

theorem isBoundedBilinearMap_wedgeProduct (f : N →L[𝕜] N' →L[𝕜] N'') :
    IsBoundedBilinearMap 𝕜 (fun p : (M [⋀^Fin m]→L[𝕜] N) × (M [⋀^Fin n]→L[𝕜] N') =>
      wedgeProduct p.1 p.2 f) := by
  refine { add_left := ?_, smul_left := ?_, add_right := ?_, smul_right := ?_, bound := ?_ }
  · intro g₁ g₂ h
    exact add_wedge g₁ g₂ h f
  · intro c g h
    exact smul_wedge c g h f
  · intro g h₁ h₂
    exact wedge_add g h₁ h₂ f
  · intro c g h
    exact wedge_smul c g h f
  · refine ⟨(Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℝ) * ‖f‖ + 1,
      by positivity, ?_⟩
    intro g h
    calc
      ‖wedgeProduct g h f‖ ≤
          (Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℝ) *
            (‖f‖ * ‖g‖ * ‖h‖) := norm_wedge_product_le g h f
      _ ≤ ((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℝ) * ‖f‖ + 1) *
          ‖g‖ * ‖h‖ := by
        nlinarith [norm_nonneg g, norm_nonneg h]

noncomputable def wedgeProductL (f : N →L[𝕜] N' →L[𝕜] N'') :
    (M [⋀^Fin m]→L[𝕜] N) →L[𝕜] (M [⋀^Fin n]→L[𝕜] N') →L[𝕜]
        (M [⋀^Fin (m + n)]→L[𝕜] N'') :=
  LinearMap.mkContinuous₂
    { toFun := fun g =>
        { toFun := fun h => wedgeProduct g h f
          map_add' := fun h₁ h₂ => wedge_add g h₁ h₂ f
          map_smul' := fun c h => wedge_smul c g h f }
      map_add' := fun g₁ g₂ => by ext h : 1; exact add_wedge g₁ g₂ h f
      map_smul' := fun c g => by ext h : 1; exact smul_wedge c g h f }
    (Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) * ‖f‖ + 1) fun g h => by
      change ‖wedgeProduct g h f‖ ≤ _
      have hwedge := norm_wedge_product_le g h f
      nlinarith [hwedge, norm_nonneg g, norm_nonneg h, norm_nonneg f]

@[simp] theorem wedge_productL_apply (f : N →L[𝕜] N' →L[𝕜] N'')
    (g : M [⋀^Fin m]→L[𝕜] N) (h : M [⋀^Fin n]→L[𝕜] N') :
    wedgeProductL f g h = wedgeProduct g h f := rfl

theorem uncurryFin_wedge_productL_precompL_apply (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (v : Fin (m + n + 1) → M) :
    uncurryFin ((wedgeProductL f).precompL M g' h) v =
      ∑ k : Fin (m + n + 1), (-1 : ℤ) ^ k.val •
        wedgeProduct (g' (v k)) h f (k.removeNth v) := by
  rw [uncurryFin_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousLinearMap.precompL_apply, wedge_productL_apply]

theorem wedge_product_uncurryFin_apply (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (v : Fin (m + n + 1) → M) :
    domDomCongr Fin.finAddFlipAssoc (wedgeProduct (uncurryFin g') h f) v =
      (wedgeProduct (uncurryFin g') h f) (v ∘ ⇑Fin.finAddFlipAssoc) := by
  rw [ContinuousAlternatingMap.domDomCongr_apply]

private def uncurryFinLeftExpandedSummand
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (w : Fin (m + 1) ⊕ Fin n → M)
    (τ : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) (j : Fin (m + 1)) : N'' :=
  Equiv.Perm.sign τ •
    f (((-1 : ℤ) ^ j.val) •
        g' (w (τ (Sum.inl j)))
          (j.removeNth fun i : Fin (m + 1) => w (τ (Sum.inl i))))
      (h fun i : Fin n => w (τ (Sum.inr i)))

private theorem uncurrySum_summand_uncurryFin_left_expand_mk
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (w : Fin (m + 1) ⊕ Fin n → M)
    (τ : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) :
    uncurrySum.summand (f.compContinuousAlternatingMap₂ (uncurryFin g') h)
        (Quotient.mk'' τ) w =
      ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w τ j := by
  rw [uncurrySum_summand_eval]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [uncurryFin_apply]
  let L : N →L[𝕜] N'' :=
    (ContinuousLinearMap.apply 𝕜 N'' (h fun i : Fin n => w (τ (Sum.inr i)))).comp f
  change Equiv.Perm.sign τ •
      L (∑ k : Fin (m + 1),
        (-1 : ℤ) ^ k.val •
          g' (w (τ (Sum.inl k))) (k.removeNth fun i : Fin (m + 1) => w (τ (Sum.inl i)))) =
    ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w τ j
  rw [_root_.map_sum L]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [L, uncurryFinLeftExpandedSummand]

private theorem derivShuffleLeft_expanded_summand_eq
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (v : Fin (m + n + 1) → M)
    (k : Fin (m + n + 1)) (σ : Equiv.Perm (Fin m ⊕ Fin n)) :
    ((-1 : ℤ) ^ k.val) •
      (uncurrySum.summand (f.compContinuousAlternatingMap₂ (g' (v k)) h)
        (Quotient.mk'' σ) ((k.removeNth v) ∘ ⇑finSumFinEquiv)) =
      uncurryFinLeftExpandedSummand f g' h
        ((v ∘ ⇑Fin.finAddFlipAssoc) ∘ ⇑finSumFinEquiv)
        (derivShuffleLeftInsertRankedRepresentative k σ) (derivShuffleRank k σ) := by
  rw [uncurrySum_summand_eval]
  unfold uncurryFinLeftExpandedSummand
  rw [derivShuffleLeftInsertRankedRepresentative_sign]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [derivShuffleLeftInsertRankedRepresentative_inl_j]
  simp only [Function.comp_apply]
  have hleft :
      (fun i : Fin m =>
          ((v ∘ ⇑Fin.finAddFlipAssoc) ∘ ⇑finSumFinEquiv)
            (derivShuffleLeftInsertRankedRepresentative k σ (Sum.inl ((derivShuffleRank k σ).succAbove i)))) =
        fun i : Fin m => ((k.removeNth v) ∘ ⇑finSumFinEquiv) (σ (Sum.inl i)) := by
    funext i
    rw [derivShuffleLeftInsertRankedRepresentative_inl_succAbove]
    simp only [Equiv.symm_trans, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rw [Fin.removeNth_apply]
  have hright :
      (fun i : Fin n =>
          ((v ∘ ⇑Fin.finAddFlipAssoc) ∘ ⇑finSumFinEquiv)
            (derivShuffleLeftInsertRankedRepresentative k σ (Sum.inr i))) =
        fun i : Fin n => ((k.removeNth v) ∘ ⇑finSumFinEquiv) (σ (Sum.inr i)) := by
    funext i
    rw [derivShuffleLeftInsertRankedRepresentative_inr]
    simp only [Equiv.symm_trans, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rw [Fin.removeNth_apply]
  have hleft_remove :
      (derivShuffleRank k σ).removeNth
          (fun i : Fin (m + 1) =>
            v (Fin.finAddFlipAssoc (finSumFinEquiv (derivShuffleLeftInsertRankedRepresentative k σ (Sum.inl i))))) =
        fun i : Fin m => v (k.succAbove (finSumFinEquiv (σ (Sum.inl i)))) := by
    funext i
    simpa [Function.comp_apply, Fin.removeNth_apply] using congr_fun hleft i
  have hright_eval :
      (fun i : Fin n =>
          v (Fin.finAddFlipAssoc (finSumFinEquiv (derivShuffleLeftInsertRankedRepresentative k σ (Sum.inr i))))) =
        fun i : Fin n => v (k.succAbove (finSumFinEquiv (σ (Sum.inr i)))) := by
    funext i
    simpa [Function.comp_apply, Fin.removeNth_apply] using congr_fun hright i
  have hk_eval :
      v (Fin.finAddFlipAssoc (finSumFinEquiv (finSuccSumEquiv.symm k))) = v k := by
    change v (finSuccSumEquiv (finSuccSumEquiv.symm k)) = v k
    rw [Equiv.apply_symm_apply]
  rw [hleft_remove, hright_eval, hk_eval]
  simp only [Fin.removeNth_apply]
  simp only [Units.smul_def, smul_smul, mul_assoc]
  simp only [Int.reduceNeg, Units.val_mul, map_zsmul, FunLike.coe_smul,
    Pi.smul_apply, smul_smul, mul_assoc]
  congr 1
  rcases Nat.even_or_odd k.val with hq | hq <;>
    rcases Nat.even_or_odd (derivShuffleRank k σ).val with hj | hj
  · have hqu : ((-1 : ℤˣ) ^ k.val) = 1 := hq.neg_one_pow
    have hqz : (-1 : ℤ) ^ k.val = 1 := hq.neg_one_pow
    have hju : ((-1 : ℤˣ) ^ (derivShuffleRank k σ).val) = 1 := hj.neg_one_pow
    have hjz : (-1 : ℤ) ^ (derivShuffleRank k σ).val = 1 := hj.neg_one_pow
    simp [hqu, hqz, hju, hjz]
  · have hqu : ((-1 : ℤˣ) ^ k.val) = 1 := hq.neg_one_pow
    have hqz : (-1 : ℤ) ^ k.val = 1 := hq.neg_one_pow
    have hju : ((-1 : ℤˣ) ^ (derivShuffleRank k σ).val) = -1 := hj.neg_one_pow
    have hjz : (-1 : ℤ) ^ (derivShuffleRank k σ).val = -1 := hj.neg_one_pow
    simp [hqu, hqz, hju, hjz]
  · have hqu : ((-1 : ℤˣ) ^ k.val) = -1 := hq.neg_one_pow
    have hqz : (-1 : ℤ) ^ k.val = -1 := hq.neg_one_pow
    have hju : ((-1 : ℤˣ) ^ (derivShuffleRank k σ).val) = 1 := hj.neg_one_pow
    have hjz : (-1 : ℤ) ^ (derivShuffleRank k σ).val = 1 := hj.neg_one_pow
    simp [hqu, hqz, hju, hjz]
  · have hqu : ((-1 : ℤˣ) ^ k.val) = -1 := hq.neg_one_pow
    have hqz : (-1 : ℤ) ^ k.val = -1 := hq.neg_one_pow
    have hju : ((-1 : ℤˣ) ^ (derivShuffleRank k σ).val) = -1 := hj.neg_one_pow
    have hjz : (-1 : ℤ) ^ (derivShuffleRank k σ).val = -1 := hj.neg_one_pow
    simp [hqu, hqz, hju, hjz]

private lemma card_filter_comp_perm_local {n : ℕ} (e : Equiv.Perm (Fin n))
    (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter (P ∘ ⇑e)).card = (Finset.univ.filter P).card := by
  have : Finset.univ.filter (P ∘ ⇑e) = (Finset.univ.filter P).map e.symm.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Function.comp_apply]
    exact ⟨fun h => ⟨e i, h, by simp⟩, fun ⟨j, hj, hji⟩ => by simpa [← hji]⟩
  rw [this, Finset.card_map]

private lemma derivShuffleRank_of_coset
    (k : Fin (m + n + 1)) (σ₁ σ₂ : Equiv.Perm (Fin m ⊕ Fin n))
    (h : (Quotient.mk'' (derivShuffleLeftInsertRepresentative k σ₁) :
        Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) =
      Quotient.mk'' (derivShuffleLeftInsertRepresentative k σ₂)) :
    derivShuffleRank k σ₁ = derivShuffleRank k σ₂ := by
  have hrel : QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin n)).range
      (derivShuffleLeftInsertRepresentative k σ₁) (derivShuffleLeftInsertRepresentative k σ₂) := by
    rwa [← Quotient.eq]
  have hσrel : QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range σ₁ σ₂ :=
    derivShuffleLeftInsertRepresentative_leftRel_injective k σ₁ σ₂ hrel
  rw [QuotientGroup.leftRel_apply] at hσrel
  obtain ⟨⟨τl, τr⟩, hblock⟩ := hσrel
  have hσ₂ : σ₂ = σ₁ * Equiv.Perm.sumCongr τl τr := by
    have hmul := inv_mul_eq_iff_eq_mul.mp hblock.symm
    rw [Equiv.Perm.sumCongrHom_apply] at hmul
    exact hmul
  apply Fin.ext
  simp only [derivShuffleRank, permFinOfSum, Equiv.permCongr_apply,
    finSumFinEquiv_symm_apply_castAdd]
  have hmap : (fun i : Fin m => (finSumFinEquiv (σ₂ (Sum.inl i))).val < k.val) =
      (fun i : Fin m => (finSumFinEquiv (σ₁ (Sum.inl i))).val < k.val) ∘ τl := by
    funext i
    have hel : finSumFinEquiv (σ₂ (Sum.inl i)) = finSumFinEquiv (σ₁ (Sum.inl (τl i))) := by
      congr 1
      erw [hσ₂]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      congr 1
    rw [hel]
    rfl
  have hfilter : (Finset.univ.filter (fun i : Fin m =>
        (finSumFinEquiv (σ₂ (Sum.inl i))).val < k.val)) =
      Finset.univ.filter ((fun i : Fin m =>
        (finSumFinEquiv (σ₁ (Sum.inl i))).val < k.val) ∘ τl) := by
    ext i
    simp [hmap]
  rw [hfilter]
  exact (card_filter_comp_perm_local τl (fun i : Fin m =>
    (finSumFinEquiv (σ₁ (Sum.inl i))).val < k.val)).symm

private lemma preimage_k_injective (τ' : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n))
    (j₁ j₂ : Fin (m + 1))
    (h : (derivShuffleEquivLeft.symm (τ', j₁)).1 = (derivShuffleEquivLeft.symm (τ', j₂)).1) :
    j₁ = j₂ := by
  let k : Fin (m + n + 1) := (derivShuffleEquivLeft.symm (τ', j₁)).1
  let σ₁ : Equiv.Perm (Fin m ⊕ Fin n) := Quot.out (derivShuffleEquivLeft.symm (τ', j₁)).2
  let σ₂ : Equiv.Perm (Fin m ⊕ Fin n) := Quot.out (derivShuffleEquivLeft.symm (τ', j₂)).2
  have hk₂ : (derivShuffleEquivLeft.symm (τ', j₂)).1 = k := by
    simpa [k] using h.symm
  have hσ₁ : (derivShuffleEquivLeft.symm (τ', j₁)).2 = Quotient.mk'' σ₁ := by
    exact (Quot.out_eq (q := (derivShuffleEquivLeft.symm (τ', j₁)).2)).symm
  have hσ₂ : (derivShuffleEquivLeft.symm (τ', j₂)).2 = Quotient.mk'' σ₂ := by
    exact (Quot.out_eq (q := (derivShuffleEquivLeft.symm (τ', j₂)).2)).symm
  have hpre₁ : derivShuffleEquivLeft (k, Quotient.mk'' σ₁) = (τ', j₁) := by
    have hin : (k, Quotient.mk'' σ₁) = derivShuffleEquivLeft.symm (τ', j₁) :=
      Prod.ext rfl hσ₁.symm
    exact (congrArg derivShuffleEquivLeft hin).trans
      (derivShuffleEquivLeft.apply_symm_apply (τ', j₁))
  have hpre₂ : derivShuffleEquivLeft (k, Quotient.mk'' σ₂) = (τ', j₂) := by
    have hin : (k, Quotient.mk'' σ₂) = derivShuffleEquivLeft.symm (τ', j₂) :=
      Prod.ext hk₂.symm hσ₂.symm
    exact (congrArg derivShuffleEquivLeft hin).trans
      (derivShuffleEquivLeft.apply_symm_apply (τ', j₂))
  have hrank₁ : derivShuffleRank k σ₁ = j₁ := by
    have h₁ := congrArg Prod.snd hpre₁
    simpa using h₁
  have hrank₂ : derivShuffleRank k σ₂ = j₂ := by
    have h₂ := congrArg Prod.snd hpre₂
    simpa using h₂
  have hcoset₁ : (Quotient.mk'' (derivShuffleLeftInsertRepresentative k σ₁) :
      Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) = τ' := by
    have h₁ := congrArg Prod.fst hpre₁
    simpa using h₁
  have hcoset₂ : (Quotient.mk'' (derivShuffleLeftInsertRepresentative k σ₂) :
      Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) = τ' := by
    have h₂ := congrArg Prod.fst hpre₂
    simpa using h₂
  have hrank : derivShuffleRank k σ₁ = derivShuffleRank k σ₂ :=
    derivShuffleRank_of_coset k σ₁ σ₂ (hcoset₁.trans hcoset₂.symm)
  rw [← hrank₁, hrank, hrank₂]

private lemma coset_mul_sumCongr (τ₀ ρ : Equiv.Perm (Fin (m + 1) ⊕ Fin n))
    (h : (Quotient.mk'' ρ : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) =
      Quotient.mk'' τ₀) :
    ∃ τl : Equiv.Perm (Fin (m + 1)), ∃ τr : Equiv.Perm (Fin n),
      ρ = τ₀ * Equiv.Perm.sumCongr τl τr := by
  have hrel : QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin n)).range ρ τ₀ := by
    rwa [← Quotient.eq]
  rw [QuotientGroup.leftRel_apply] at hrel
  obtain ⟨⟨τl, τr⟩, hblock⟩ := hrel
  refine ⟨τl⁻¹, τr⁻¹, ?_⟩
  have h₁ : ρ * Equiv.Perm.sumCongr τl τr = τ₀ :=
    (inv_mul_eq_iff_eq_mul.mp hblock.symm).symm
  calc
    ρ = ρ * Equiv.Perm.sumCongr τl τr * Equiv.Perm.sumCongr τl⁻¹ τr⁻¹ := by
      have hprod : Equiv.Perm.sumCongr τl τr * Equiv.Perm.sumCongr τl⁻¹ τr⁻¹ = 1 := by
        ext x
        cases x <;> simp
      rw [mul_assoc, hprod, mul_one]
    _ = τ₀ * Equiv.Perm.sumCongr τl⁻¹ τr⁻¹ := by
      rw [h₁]

section Transport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {m n : ℕ}

omit [NormedAddCommGroup M] in
private theorem removeNth_comp_perm' (τl : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1))
    (a : Fin (m + 1) → M) :
    j.removeNth (a ∘ τl) = (τl j).removeNth a ∘ inducedPerm τl j := by
  ext i
  change a (τl (j.succAbove i)) = a ((τl j).succAbove (inducedPerm τl j i))
  rw [inducedPerm_succAbove]

private theorem uncurryFinLeftExpandedSummand_mul_sumCongr
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (w : Fin (m + 1) ⊕ Fin n → M)
    (τ₀ : Equiv.Perm (Fin (m + 1) ⊕ Fin n))
    (τl : Equiv.Perm (Fin (m + 1))) (τr : Equiv.Perm (Fin n)) (j : Fin (m + 1)) :
    uncurryFinLeftExpandedSummand f g' h w (τ₀ * Equiv.Perm.sumCongr τl τr) j =
      uncurryFinLeftExpandedSummand f g' h w τ₀ (τl j) := by
  unfold uncurryFinLeftExpandedSummand
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr]
  have hh : h (fun i : Fin n => w ((τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inr i))) =
      Equiv.Perm.sign τr • h (fun i : Fin n => w (τ₀ (Sum.inr i))) := by
    have hcomp : (fun i : Fin n => w ((τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inr i))) =
        (fun i : Fin n => w (τ₀ (Sum.inr i))) ∘ τr := by
      funext i
      simp [Function.comp_apply, Equiv.Perm.coe_mul]
    rw [hcomp]
    exact h.map_perm (fun i : Fin n => w (τ₀ (Sum.inr i))) τr
  have hg : g' (w ((τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inl j))) (j.removeNth (fun i : Fin
    (m + 1) => w ((τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inl i)))) =
      Equiv.Perm.sign (inducedPerm τl j) • g' (w (τ₀ (Sum.inl (τl j)))) ((τl j).removeNth
        (fun i : Fin (m + 1) => w (τ₀ (Sum.inl i)))) := by
    have hfirst : (τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inl j) = τ₀ (Sum.inl (τl j)) := by
      simp [Equiv.Perm.coe_mul]
    rw [hfirst]
    have hcomp : (fun i : Fin (m + 1) => w ((τ₀ * Equiv.Perm.sumCongr τl τr) (Sum.inl i))) =
        (fun i : Fin (m + 1) => w (τ₀ (Sum.inl i))) ∘ τl := by
      funext i
      simp [Function.comp_apply, Equiv.Perm.coe_mul]
    rw [hcomp]
    rw [removeNth_comp_perm' τl j (fun i : Fin (m + 1) => w (τ₀ (Sum.inl i)))]
    exact (g' (w (τ₀ (Sum.inl (τl j))))).map_perm
      ((τl j).removeNth (fun i : Fin (m + 1) => w (τ₀ (Sum.inl i)))) (inducedPerm τl j)
  rw [hh, hg]
  have hsig : Equiv.Perm.sign (inducedPerm τl j) = Equiv.Perm.sign τl * (-1 : ℤˣ) ^ (j.val +
    (τl j).val) :=
    sign_inducedPerm τl j
  have hsig : Equiv.Perm.sign (inducedPerm τl j) = Equiv.Perm.sign τl * (-1 : ℤˣ) ^ (j.val +
    (τl j).val) :=
    sign_inducedPerm τl j
  simp only [Units.smul_def, smul_smul]
  simp only [Int.reduceNeg, Units.val_mul, map_zsmul, FunLike.coe_smul,
    Pi.smul_apply, smul_smul, mul_assoc]
  rw [hsig]
  congr 1
  have hjj : Even (j.val + j.val) := by
    rw [Nat.even_iff]
    omega
  have hpow2 : (-1 : ℤ) ^ (j.val + j.val) = 1 := by
    rw [show j.val + j.val = 2 * j.val from by omega]
    rw [pow_mul]
    simp
  have hsgn (x : ℤˣ) : (x : ℤ) * (x : ℤ) = 1 := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp
  have hunitpow (k : ℕ) : (↑((-1 : ℤˣ) ^ k) : ℤ) = (-1 : ℤ) ^ k := by
    exact map_pow (Units.coeHom ℤ) (-1 : ℤˣ) k
  have hpowj : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ (j.val + (τl j).val) = (-1 : ℤ) ^ (τl j).val := by
    rw [← pow_add (a := (-1 : ℤ)) (m := j.val) (n := j.val + (τl j).val)]
    rw [show j.val + (j.val + (τl j).val) = (j.val + j.val) + (τl j).val from by omega]
    rw [pow_add (a := (-1 : ℤ)) (m := j.val + j.val) (n := (τl j).val)]
    rw [hpow2]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign τl) with hτl | hτl <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τr) with hτr | hτr <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with hτ₀ | hτ₀ <;>
        simp [hτl, hτr, hτ₀, hpowj, hunitpow]

end Transport

private theorem uncurryFin_wedge_productL_precompL_fiber
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N')
    (w : Fin (m + 1) ⊕ Fin n → M)
    (τ' : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) :
    (∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w
        (derivShuffleLeftInsertRankedRepresentative (derivShuffleEquivLeft.symm (τ', j)).1
          (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)) j) =
      ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w (Quot.out τ') j := by
  let τ₀ : Equiv.Perm (Fin (m + 1) ⊕ Fin n) := Quot.out τ'
  let ρ : Fin (m + 1) → Equiv.Perm (Fin (m + 1) ⊕ Fin n) := fun j =>
    derivShuffleLeftInsertRankedRepresentative (derivShuffleEquivLeft.symm (τ', j)).1
      (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)
  let k : Fin (m + 1) → Fin (m + n + 1) := fun j =>
    (derivShuffleEquivLeft.symm (τ', j)).1
  have hρ_coset : ∀ j : Fin (m + 1),
      (Quotient.mk'' (derivShuffleLeftInsertRankedRepresentative (derivShuffleEquivLeft.symm (τ', j)).1
        (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)) :
          Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) = τ' := by
    intro j
    have hpre : derivShuffleEquivLeft ((derivShuffleEquivLeft.symm (τ', j)).1,
        Quotient.mk'' (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)) = (τ', j) := by
      have h₁ := derivShuffleEquivLeft.apply_symm_apply (τ', j)
      convert h₁ using 1
      congr 1
      apply Prod.ext
      · rfl
      · exact Quot.out_eq (q := (derivShuffleEquivLeft.symm (τ', j)).2)
    have h₁ := congrArg Prod.fst (hpre.symm.trans (derivShuffleEquivLeft_apply_mk_ranked
      (derivShuffleEquivLeft.symm (τ', j)).1 (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)))
    simpa [ρ] using h₁.symm
  have hρ_inl : ∀ j : Fin (m + 1),
      ρ j (Sum.inl j) = finSuccSumEquiv.symm (k j) := by
    intro j
    have hrank : derivShuffleRank (k j) (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2) = j := by
      let σ : Equiv.Perm (Fin m ⊕ Fin n) := Quot.out (derivShuffleEquivLeft.symm (τ', j)).2
      have hσ : (derivShuffleEquivLeft.symm (τ', j)).2 = Quotient.mk'' σ := by
        exact (Quot.out_eq (q := (derivShuffleEquivLeft.symm (τ', j)).2)).symm
      have hpre : derivShuffleEquivLeft (k j, Quotient.mk'' σ) = (τ', j) := by
        have h₁ := derivShuffleEquivLeft.apply_symm_apply (τ', j)
        convert h₁ using 1
        congr 1
        apply Prod.ext
        · rfl
        · exact hσ.symm
      have h₁ := congrArg Prod.snd hpre
      simpa [k, σ] using h₁
    have h₁ : ρ j (Sum.inl (derivShuffleRank (k j) (Quot.out (derivShuffleEquivLeft.symm (τ',
      j)).2))) =
        finSuccSumEquiv.symm (k j) := by
      simp [ρ, k, derivShuffleLeftInsertRankedRepresentative_inl_j]
    have hslot : (Sum.inl j : Fin (m + 1) ⊕ Fin n) = Sum.inl (derivShuffleRank (k j) (Quot.out
      (derivShuffleEquivLeft.symm (τ', j)).2)) := by
      exact congrArg (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin n) hrank.symm
    rw [hslot]
    exact h₁
  let ψ : Fin (m + 1) → Fin (m + 1) := fun j =>
    match τ₀⁻¹ (finSuccSumEquiv.symm (k j)) with
    | Sum.inl ℓ => ℓ
    | Sum.inr _ => 0
  have hψ_val : ∀ j : Fin (m + 1),
      uncurryFinLeftExpandedSummand f g' h w (ρ j) j =
        uncurryFinLeftExpandedSummand f g' h w τ₀ (ψ j) := by
    intro j
    have hcoset : (Quotient.mk'' (ρ j) : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) =
        Quotient.mk'' τ₀ := by
      exact (hρ_coset j).trans (Quot.out_eq (q := τ')).symm
    obtain ⟨τl, τr, hdecomp⟩ := coset_mul_sumCongr τ₀ (ρ j) hcoset
    have htrans : uncurryFinLeftExpandedSummand f g' h w (ρ j) j =
        uncurryFinLeftExpandedSummand f g' h w τ₀ (τl j) := by
      rw [hdecomp]
      exact uncurryFinLeftExpandedSummand_mul_sumCongr f g' h w τ₀ τl τr j
    have hψj : Sum.inl (τl j) = τ₀⁻¹ (finSuccSumEquiv.symm (k j)) := by
      have h₂ : ρ j (Sum.inl j) = τ₀ (Sum.inl (τl j)) := by
        rw [hdecomp]
        simp [Equiv.Perm.coe_mul]
      rw [← hρ_inl j]
      simp [h₂]
    have hψj' : τl j = ψ j := by
      unfold ψ
      rw [← hψj]
    rw [htrans, hψj']
  have hψ_inl : ∀ j : Fin (m + 1), ∃ τl_j : Fin (m + 1),
      τ₀⁻¹ (finSuccSumEquiv.symm (k j)) = Sum.inl τl_j := by
    intro j
    have hcoset : (Quotient.mk'' (ρ j) : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) =
        Quotient.mk'' τ₀ := by
      exact (hρ_coset j).trans (Quot.out_eq (q := τ')).symm
    obtain ⟨τl, τr, hdecomp⟩ := coset_mul_sumCongr τ₀ (ρ j) hcoset
    have h₂ : ρ j (Sum.inl j) = τ₀ (Sum.inl (τl j)) := by
      rw [hdecomp]
      simp [Equiv.Perm.coe_mul]
    have h₃ : τ₀⁻¹ (finSuccSumEquiv.symm (k j)) = Sum.inl (τl j) := by
      rw [← hρ_inl j]
      rw [h₂]
      simp
    exact ⟨τl j, h₃⟩
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ h
    have hk : k j₁ = k j₂ := by
      obtain ⟨τl₁, h₁⟩ := hψ_inl j₁
      obtain ⟨τl₂, h₂⟩ := hψ_inl j₂
      have hψ₁ : ψ j₁ = τl₁ := by
        unfold ψ
        rw [h₁]
      have hψ₂ : ψ j₂ = τl₂ := by
        unfold ψ
        rw [h₂]
      have hτl : τl₁ = τl₂ := by
        rw [← hψ₁, ← hψ₂, h]
      have hpre : τ₀⁻¹ (finSuccSumEquiv.symm (k j₁)) = τ₀⁻¹ (finSuccSumEquiv.symm (k j₂)) := by
        rw [h₁, h₂, hτl]
      have hk' : finSuccSumEquiv.symm (k j₁) = finSuccSumEquiv.symm (k j₂) :=
        (Equiv.injective τ₀⁻¹) hpre
      exact Equiv.injective finSuccSumEquiv.symm hk'
    exact preimage_k_injective τ' j₁ j₂ hk
  have hψ_surj : Function.Surjective ψ := by
    intro ℓ
    exact (Fintype.bijective_iff_injective_and_card ψ).2 ⟨hψ_inj, by simp⟩ |>.2 ℓ
  calc
    (∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w (ρ j) j)
        = ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w τ₀ (ψ j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hψ_val j
    _ = ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w τ₀ j := by
          refine Finset.sum_bij (fun j _ => ψ j) ?_ ?_ ?_ ?_
          · intro j hj
            simp
          · intro j₁ hj₁ j₂ hj₂ h
            exact hψ_inj h
          · intro ℓ hℓ
            obtain ⟨j, hj⟩ := hψ_surj ℓ
            exact ⟨j, by simp, hj⟩
          · intro j hj
            rfl
    _ = ∑ j : Fin (m + 1), uncurryFinLeftExpandedSummand f g' h w (Quot.out τ') j := rfl

theorem uncurryFin_wedge_productL_precompL_eq_domDomCongr
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (g' : M →L[𝕜] (M [⋀^Fin m]→L[𝕜] N)) (h : M [⋀^Fin n]→L[𝕜] N') :
    uncurryFin ((wedgeProductL f).precompL M g' h) =
      domDomCongr Fin.finAddFlipAssoc (wedgeProduct (uncurryFin g') h f) := by
  ext v
  let w : Fin (m + 1) ⊕ Fin n → M := (v ∘ ⇑Fin.finAddFlipAssoc) ∘ ⇑finSumFinEquiv
  calc
    uncurryFin ((wedgeProductL f).precompL M g' h) v
        = ∑ k : Fin (m + n + 1), (-1 : ℤ) ^ k.val •
            wedgeProduct (g' (v k)) h f (k.removeNth v) := by
          exact uncurryFin_wedge_productL_precompL_apply f g' h v
    _ = ∑ k : Fin (m + n + 1), (-1 : ℤ) ^ k.val •
            uncurrySum (f.compContinuousAlternatingMap₂ (g' (v k)) h)
              ((k.removeNth v) ∘ ⇑finSumFinEquiv) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [wedge_product_def]
          simp [uncurryFinAdd, ContinuousAlternatingMap.domDomCongr_apply]
    _ = ∑ k : Fin (m + n + 1), ∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
            (-1 : ℤ) ^ k.val •
              uncurrySum.summand (f.compContinuousAlternatingMap₂ (g' (v k)) h) σ
                ((k.removeNth v) ∘ ⇑finSumFinEquiv) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [uncurrySum_apply]
          simp [Finset.smul_sum]
    _ = ∑ k : Fin (m + n + 1), ∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
            uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative k (Quot.out σ))
              (derivShuffleRank k (Quot.out σ)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          refine Finset.sum_congr rfl ?_
          intro σ hσ
          have hstep := derivShuffleLeft_expanded_summand_eq f g' h v k (Quot.out σ)
          have hcong :
              uncurrySum.summand (f.compContinuousAlternatingMap₂ (g' (v k)) h) σ
                  ((k.removeNth v) ∘ ⇑finSumFinEquiv) =
                uncurrySum.summand (f.compContinuousAlternatingMap₂ (g' (v k)) h)
                  (Quotient.mk'' (Quot.out σ)) ((k.removeNth v) ∘ ⇑finSumFinEquiv) :=
            congrArg (fun q : Equiv.Perm.ModSumCongr (Fin m) (Fin n) =>
              uncurrySum.summand (f.compContinuousAlternatingMap₂ (g' (v k)) h) q
                ((k.removeNth v) ∘ ⇑finSumFinEquiv)) (Quot.out_eq (q := σ)).symm
          rw [hcong]
          exact hstep
    _ = ∑ q : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n) × Fin (m + 1),
            uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative
              (derivShuffleEquivLeft.symm q).1
              (Quot.out (derivShuffleEquivLeft.symm q).2)) q.2 := by
          have hconv : (∑ k : Fin (m + n + 1), ∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
                uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative k (Quot.out σ))
                  (derivShuffleRank k (Quot.out σ))) =
              ∑ p : (Fin (m + n + 1) × Equiv.Perm.ModSumCongr (Fin m) (Fin n)),
                uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative p.1
                  (Quot.out p.2))
                  (derivShuffleRank p.1 (Quot.out p.2)) := by
            simpa [Finset.univ_product_univ] using
              (Finset.sum_product (s := (Finset.univ : Finset (Fin (m + n + 1))))
                (t := (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin m) (Fin n))))
                (f := fun p : (Fin (m + n + 1) × Equiv.Perm.ModSumCongr (Fin m) (Fin n)) =>
                  uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative p.1
                    (Quot.out p.2))
                    (derivShuffleRank p.1 (Quot.out p.2)))).symm
          rw [hconv]
          refine Finset.sum_bij (fun p _ => derivShuffleEquivLeft p) ?_ ?_ ?_ ?_
          · intro p hp
            simp
          · intro p₁ hp₁ p₂ hp₂ h
            exact Equiv.injective derivShuffleEquivLeft h
          · intro q hq
            exact ⟨derivShuffleEquivLeft.symm q, by simp, by simp⟩
          · intro p hp
            rw [show (derivShuffleEquivLeft.symm (derivShuffleEquivLeft p)).1 = p.1 from by simp,
              show (derivShuffleEquivLeft.symm (derivShuffleEquivLeft p)).2 = p.2 from by simp]
            have hpair : p = (p.1, Quotient.mk'' (Quot.out p.2)) := by
              apply Prod.ext
              · rfl
              · exact (Quot.out_eq (q := p.2)).symm
            have h2 : (derivShuffleEquivLeft p).2 = derivShuffleRank p.1 (Quot.out p.2) := by
              have h := derivShuffleEquivLeft_apply_mk_ranked p.1 (Quot.out p.2)
              conv_lhs =>
                rw [hpair]
              rw [h]
            rw [h2]
    _ = ∑ τ' : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n), ∑ j : Fin (m + 1),
            uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative
              (derivShuffleEquivLeft.symm (τ', j)).1
              (Quot.out (derivShuffleEquivLeft.symm (τ', j)).2)) j := by
          simpa [Finset.univ_product_univ] using
            (Finset.sum_product (s := (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin
              (m + 1)) (Fin n))))
              (t := (Finset.univ : Finset (Fin (m + 1))))
              (f := fun p : (Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n) × Fin (m + 1)) =>
                uncurryFinLeftExpandedSummand f g' h w (derivShuffleLeftInsertRankedRepresentative
                  (derivShuffleEquivLeft.symm p).1
                  (Quot.out (derivShuffleEquivLeft.symm p).2)) p.2))
    _ = ∑ τ' : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n), ∑ j : Fin (m + 1),
            uncurryFinLeftExpandedSummand f g' h w (Quot.out τ') j := by
          refine Finset.sum_congr rfl ?_
          intro τ' hτ'
          exact uncurryFin_wedge_productL_precompL_fiber f g' h w τ'
    _ = ∑ τ' : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n),
            uncurrySum.summand (f.compContinuousAlternatingMap₂ (uncurryFin g') h) τ' w := by
          refine Finset.sum_congr rfl ?_
          intro τ' hτ'
          exact (uncurrySum_summand_uncurryFin_left_expand_mk f g' h w (Quot.out τ')).symm.trans
            (congrArg (fun q : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n) =>
              uncurrySum.summand (f.compContinuousAlternatingMap₂ (uncurryFin g') h) q w)
              (Quot.out_eq (q := τ')))
    _ = uncurrySum (f.compContinuousAlternatingMap₂ (uncurryFin g') h) w := by
          rw [uncurrySum_apply, _root_.sum_apply]
    _ = (wedgeProduct (uncurryFin g') h f) (v ∘ ⇑Fin.finAddFlipAssoc) := by
          rw [wedge_product_def, uncurryFinAdd, ContinuousAlternatingMap.domDomCongr_apply]
    _ = domDomCongr Fin.finAddFlipAssoc (wedgeProduct (uncurryFin g') h f) v := by
          rw [wedge_product_uncurryFin_apply]


end wedge

end ContinuousAlternatingMap
