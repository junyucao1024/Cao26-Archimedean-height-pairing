module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section

/-!
# Normalized base coordinate and annular inverse
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

section HolomorphicProdC1

/-- A `ℂ`-linear map `ℂ × ℂ →L[ℂ] ℂ` is uniquely determined by its values on `(1, 0)` and `(0, 1)`. -/
private lemma clm_prod_eq_smul_fst_add_smul_snd (L : ℂ × ℂ →L[ℂ] ℂ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ + L (0, 1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
  ext <;> simp

/-- 1D Cauchy integral formula for the derivative of a holomorphic function on a closed ball. -/
private lemma deriv_eq_circleIntegral_of_diff {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hw : w ∈ Metric.ball c R) :
    deriv f w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) c R := by
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball c R) := by
    refine ⟨hf.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hf.continuousOn
  have hci : CircleIntegrable f c R :=
    (hf.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
  have hw_not_sph : w ∉ Metric.sphere c |R| := by
    rw [abs_of_pos hR, Metric.mem_sphere]
    exact ne_of_lt (Metric.mem_ball.mp hw)
  have hderiv_int :
      HasDerivAt (fun u : ℂ => circleIntegral (fun z : ℂ => (z - u)⁻¹ • f z) c R)
        (circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) c R) w :=
    Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hw_not_sph
  have hEq :
      (fun u : ℂ => circleIntegral (fun z : ℂ => (z - u)⁻¹ • f z) c R) =ᶠ[𝓝 w]
        (fun u : ℂ => (2 * (Real.pi : ℂ) * Complex.I) • f u) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
    exact hdiff_cl.circleIntegral_sub_inv_smul hu
  have hderiv_scaled :
      HasDerivAt (fun u : ℂ => (2 * (Real.pi : ℂ) * Complex.I) * f u)
        (circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) c R) w := by
    simpa [smul_eq_mul] using hderiv_int.congr_of_eventuallyEq hEq.symm
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv_f :
      HasDerivAt f ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) c R) w := by
    have hmul := hderiv_scaled.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    have hfun : (fun y : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((2 * (Real.pi : ℂ) * Complex.I) * f y)) = f := by
      funext y
      rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
    rwa [hfun] at hmul
  exact hderiv_f.deriv

/-- Every holomorphic function `f : ℂ × ℂ → ℂ` on an open set `V` has continuous Fréchet
derivative `fderiv ℂ f` on `V` (proved via 1D Cauchy integral formulas in each coordinate). -/
lemma continuousOn_fderiv_of_differentiableOn_prod {V : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) :
    ContinuousOn (fderiv ℂ f) V := by
  intro p₀ hp₀
  rcases Metric.isOpen_iff.mp hV p₀ hp₀ with ⟨R₀, hR₀_pos, hR₀_sub⟩
  set R : ℝ := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  have hprod_sub : Metric.closedBall p₀.1 R ×ˢ Metric.closedBall p₀.2 R ⊆ V := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    apply hR₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hR₀_pos),
      lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (half_lt_self hR₀_pos)⟩
  set U₀ : Set (ℂ × ℂ) := Metric.ball p₀.1 (R / 2) ×ˢ Metric.ball p₀.2 (R / 2)
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hp₀_U₀ : p₀ ∈ U₀ := ⟨Metric.mem_ball_self (half_pos hR_pos),
    Metric.mem_ball_self (half_pos hR_pos)⟩
  have hcont_fst : ContinuousAt (fun p : ℂ × ℂ => fderiv ℂ f p (1, 0)) p₀ := by
    let g₁ : U₀ → ℝ → ℂ := fun p θ =>
      deriv (circleMap p₀.1 R) θ •
        ((circleMap p₀.1 R θ - p.1.1) ^ (-2 : ℤ) • f (circleMap p₀.1 R θ, p.1.2))
    have hg₁_cont : Continuous (Function.uncurry g₁) := by
      have hcm_cont : Continuous (fun q : U₀ × ℝ => circleMap p₀.1 R q.2) :=
        (continuous_circleMap p₀.1 R).comp continuous_snd
      have hdcm_cont : Continuous (fun q : U₀ × ℝ => deriv (circleMap p₀.1 R) q.2) := by
        have hrew : (fun q : U₀ × ℝ => deriv (circleMap p₀.1 R) q.2) =
            (fun q : U₀ × ℝ => circleMap 0 R q.2 * Complex.I) := by
          funext q; exact deriv_circleMap p₀.1 R q.2
        rw [hrew]
        exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
      have hsub_ne : ∀ q : U₀ × ℝ, circleMap p₀.1 R q.2 - q.1.1.1 ≠ 0 := by
        intro q hzero
        have hEq : circleMap p₀.1 R q.2 = q.1.1.1 := sub_eq_zero.mp hzero
        have hdist1 : dist (circleMap p₀.1 R q.2) p₀.1 = R := by
          simpa [abs_of_pos hR_pos] using
            (Metric.mem_sphere.mp (circleMap_mem_sphere p₀.1 hR_pos.le q.2))
        have hdist2 : dist q.1.1.1 p₀.1 < R / 2 := Metric.mem_ball.mp q.1.2.1
        rw [hEq] at hdist1
        linarith
      have hpow_cont :
          Continuous (fun q : U₀ × ℝ => (circleMap p₀.1 R q.2 - q.1.1.1) ^ (-2 : ℤ)) :=
        (hcm_cont.sub (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).zpow₀
          (-2 : ℤ) (fun q => Or.inl (hsub_ne q))
      have hf_comp : Continuous (fun q : U₀ × ℝ => f (circleMap p₀.1 R q.2, q.1.1.2)) := by
        refine hf.continuousOn.comp_continuous
          (hcm_cont.prodMk (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))) ?_
        intro q
        apply hprod_sub
        refine ⟨Metric.sphere_subset_closedBall (circleMap_mem_sphere p₀.1 hR_pos.le q.2), ?_⟩
        exact Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (half_le_self hR_pos.le) q.1.2.2)
      exact hdcm_cont.smul (hpow_cont.smul hf_comp)
    have hint_cont : Continuous (fun p : U₀ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ p θ) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg₁_cont
          0 (2 * Real.pi))
    have hcont_at_sub :
        ContinuousAt (fun p : ℂ × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun z : ℂ => (z - p.1) ^ (-2 : ℤ) • f (z, p.2)) p₀.1 R) p₀ := by
      have hcongr : ContinuousOn (fun p : ℂ × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun z : ℂ => (z - p.1) ^ (-2 : ℤ) • f (z, p.2)) p₀.1 R) U₀ := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hint_cont
      exact hcongr.continuousAt (hU₀_open.mem_nhds hp₀_U₀)
    refine hcont_at_sub.congr ?_
    filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
    have hslice_diff :
        DifferentiableOn ℂ (fun z : ℂ => f (z, p.2)) (Metric.closedBall p₀.1 R) := by
      intro z hz
      have hmem : (z, p.2) ∈ V := hprod_sub ⟨hz,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR_pos.le) hp.2)⟩
      have hf_at := hf.differentiableAt (hV.mem_nhds hmem)
      exact (hf_at.comp z (differentiableAt_id.prodMk (differentiableAt_const p.2)))
        |>.differentiableWithinAt
    have hp1_ball : p.1 ∈ Metric.ball p₀.1 R :=
      Metric.ball_subset_ball (half_le_self hR_pos.le) hp.1
    have hderiv_eq := deriv_eq_circleIntegral_of_diff hR_pos hslice_diff hp1_ball
    rw [← hderiv_eq]
    have hp_V : p ∈ V := hprod_sub ⟨Metric.ball_subset_closedBall hp1_ball,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR_pos.le) hp.2)⟩
    have hf_at : HasFDerivAt f (fderiv ℂ f p) p :=
      (hf.differentiableAt (hV.mem_nhds hp_V)).hasFDerivAt
    have hline : HasDerivAt (fun z : ℂ => (z, p.2)) ((1 : ℂ), (0 : ℂ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf_at.comp_hasDerivAt p.1 hline).deriv
  have hcont_snd : ContinuousAt (fun p : ℂ × ℂ => fderiv ℂ f p (0, 1)) p₀ := by
    let g₂ : U₀ → ℝ → ℂ := fun p θ =>
      deriv (circleMap p₀.2 R) θ •
        ((circleMap p₀.2 R θ - p.1.2) ^ (-2 : ℤ) • f (p.1.1, circleMap p₀.2 R θ))
    have hg₂_cont : Continuous (Function.uncurry g₂) := by
      have hcm_cont : Continuous (fun q : U₀ × ℝ => circleMap p₀.2 R q.2) :=
        (continuous_circleMap p₀.2 R).comp continuous_snd
      have hdcm_cont : Continuous (fun q : U₀ × ℝ => deriv (circleMap p₀.2 R) q.2) := by
        have hrew : (fun q : U₀ × ℝ => deriv (circleMap p₀.2 R) q.2) =
            (fun q : U₀ × ℝ => circleMap 0 R q.2 * Complex.I) := by
          funext q; exact deriv_circleMap p₀.2 R q.2
        rw [hrew]
        exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
      have hsub_ne : ∀ q : U₀ × ℝ, circleMap p₀.2 R q.2 - q.1.1.2 ≠ 0 := by
        intro q hzero
        have hEq : circleMap p₀.2 R q.2 = q.1.1.2 := sub_eq_zero.mp hzero
        have hdist1 : dist (circleMap p₀.2 R q.2) p₀.2 = R := by
          simpa [abs_of_pos hR_pos] using
            (Metric.mem_sphere.mp (circleMap_mem_sphere p₀.2 hR_pos.le q.2))
        have hdist2 : dist q.1.1.2 p₀.2 < R / 2 := Metric.mem_ball.mp q.1.2.2
        rw [hEq] at hdist1
        linarith
      have hpow_cont :
          Continuous (fun q : U₀ × ℝ => (circleMap p₀.2 R q.2 - q.1.1.2) ^ (-2 : ℤ)) :=
        (hcm_cont.sub (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))).zpow₀
          (-2 : ℤ) (fun q => Or.inl (hsub_ne q))
      have hf_comp : Continuous (fun q : U₀ × ℝ => f (q.1.1.1, circleMap p₀.2 R q.2)) := by
        refine hf.continuousOn.comp_continuous
          ((continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk hcm_cont) ?_
        intro q
        apply hprod_sub
        refine ⟨Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (half_le_self hR_pos.le) q.1.2.1), ?_⟩
        exact Metric.sphere_subset_closedBall (circleMap_mem_sphere p₀.2 hR_pos.le q.2)
      exact hdcm_cont.smul (hpow_cont.smul hf_comp)
    have hint_cont : Continuous (fun p : U₀ =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ p θ) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg₂_cont
          0 (2 * Real.pi))
    have hcont_at_sub :
        ContinuousAt (fun p : ℂ × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun s : ℂ => (s - p.2) ^ (-2 : ℤ) • f (p.1, s)) p₀.2 R) p₀ := by
      have hcongr : ContinuousOn (fun p : ℂ × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun s : ℂ => (s - p.2) ^ (-2 : ℤ) • f (p.1, s)) p₀.2 R) U₀ := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hint_cont
      exact hcongr.continuousAt (hU₀_open.mem_nhds hp₀_U₀)
    refine hcont_at_sub.congr ?_
    filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
    have hslice_diff :
        DifferentiableOn ℂ (fun s : ℂ => f (p.1, s)) (Metric.closedBall p₀.2 R) := by
      intro s hs
      have hmem : (p.1, s) ∈ V := hprod_sub ⟨
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR_pos.le) hp.1), hs⟩
      have hf_at := hf.differentiableAt (hV.mem_nhds hmem)
      exact (hf_at.comp s ((differentiableAt_const p.1).prodMk differentiableAt_id))
        |>.differentiableWithinAt
    have hp2_ball : p.2 ∈ Metric.ball p₀.2 R :=
      Metric.ball_subset_ball (half_le_self hR_pos.le) hp.2
    have hderiv_eq := deriv_eq_circleIntegral_of_diff hR_pos hslice_diff hp2_ball
    rw [← hderiv_eq]
    have hp_V : p ∈ V := hprod_sub ⟨
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR_pos.le) hp.1),
      Metric.ball_subset_closedBall hp2_ball⟩
    have hf_at : HasFDerivAt f (fderiv ℂ f p) p :=
      (hf.differentiableAt (hV.mem_nhds hp_V)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℂ => (p.1, s)) ((0 : ℂ), (1 : ℂ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hf_at.comp_hasDerivAt p.2 hline).deriv
  have hsum : ContinuousAt (fun p : ℂ × ℂ =>
      fderiv ℂ f p (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        fderiv ℂ f p (0, 1) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ :=
    (hcont_fst.smul continuousAt_const).add (hcont_snd.smul continuousAt_const)
  have hfun_eq : fderiv ℂ f = fun p : ℂ × ℂ =>
      fderiv ℂ f p (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        fderiv ℂ f p (0, 1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    funext p
    exact clm_prod_eq_smul_fst_add_smul_snd (fderiv ℂ f p)
  rw [hfun_eq]
  exact hsum.continuousWithinAt

/-- Triangular invertible `ℂ`-linear equivalence `(u, v) ↦ (a u + b v, v)` for `a ≠ 0`. -/
private noncomputable def shearEquiv (a b : ℂ) (ha : a ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (a * p.1 + b * p.2, p.2)
  invFun q := (a⁻¹ * (q.1 - b * q.2), q.2)
  map_add' p q := by
    apply Prod.ext
    · simp; ring
    · simp
  map_smul' c p := by
    apply Prod.ext
    · simp; ring
    · simp
  left_inv p := by ext <;> simp [ha]
  right_inv q := by ext <;> simp [ha]
  continuous_toFun := ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_const.mul
    (continuous_fst.sub (continuous_const.mul continuous_snd))).prodMk continuous_snd

private lemma shearEquiv_eq_fderiv {V : Set (ℂ × ℂ)} {zetaFam : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hV : IsOpen V) (hzeta : DifferentiableOn ℂ zetaFam V) (hp : p ∈ V)
    (ha : fderiv ℂ zetaFam p (1, 0) ≠ 0) :
    HasFDerivAt (fun q : ℂ × ℂ => (zetaFam q, q.2))
      (shearEquiv (fderiv ℂ zetaFam p (1, 0)) (fderiv ℂ zetaFam p (0, 1)) ha :
        (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
  have hz : HasFDerivAt zetaFam (fderiv ℂ zetaFam p) p :=
    (hzeta.differentiableAt (hV.mem_nhds hp)).hasFDerivAt
  have hprod := hz.prodMk hasFDerivAt_snd
  convert hprod using 1
  ext <;> simp [shearEquiv]

private lemma hasStrictFDerivAt_fiberMap {V : Set (ℂ × ℂ)} {zetaFam : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hV : IsOpen V) (hzeta : DifferentiableOn ℂ zetaFam V) (hp : p ∈ V)
    (ha : fderiv ℂ zetaFam p (1, 0) ≠ 0) :
    HasStrictFDerivAt (fun q : ℂ × ℂ => (zetaFam q, q.2))
      (shearEquiv (fderiv ℂ zetaFam p (1, 0)) (fderiv ℂ zetaFam p (0, 1)) ha :
        (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
  have hzeta_c1 : ContDiffAt ℂ 1 zetaFam p := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℂ zetaFam, ⟨V, hV.mem_nhds hp, ?_⟩, ?_⟩
    · intro q hq
      exact (hzeta.differentiableAt (hV.mem_nhds hq)).hasFDerivAt
    · exact contDiffAt_zero.mpr
        ⟨V, hV.mem_nhds hp, continuousOn_fderiv_of_differentiableOn_prod hV hzeta⟩
  have hF_c1 : ContDiffAt ℂ 1 (fun q : ℂ × ℂ => (zetaFam q, q.2)) p :=
    hzeta_c1.prodMk contDiffAt_snd
  have hstrict := hF_c1.hasStrictFDerivAt_fderiv one_ne_zero
  have hfderiv_eq := (shearEquiv_eq_fderiv hV hzeta hp ha).fderiv
  rwa [hfderiv_eq] at hstrict

end HolomorphicProdC1

section BaseCoordinate

/-- Part (1) of `TubularInverseAndBaseCoordStepProp`: local biholomorphic base coordinate
`s̃(s) = s · ψ(s)^{1/n}` satisfying `s̃(s)^n = s^n ψ(s)`. -/
private lemma baseCoordStep_proof :
    ∀ (n : ℕ) (ε₀ : ℝ) (ψ : ℂ → ℂ),
      1 ≤ n → 0 < ε₀ → IsHolomorphicUnitOn (openDisk ε₀) ψ →
        ∃ (ε₁ : ℝ) (W : Set ℂ) (sTilde sTildeInv : ℂ → ℂ),
          0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ IsOpen W ∧ (0 : ℂ) ∈ W ∧
          DifferentiableOn ℂ sTilde (openDisk ε₁) ∧ DifferentiableOn ℂ sTildeInv W ∧
          sTilde 0 = 0 ∧ deriv sTilde 0 ≠ 0 ∧ Set.BijOn sTilde (openDisk ε₁) W ∧
          (∀ s ∈ openDisk ε₁, sTildeInv (sTilde s) = s) ∧
          (∀ w ∈ W, sTilde (sTildeInv w) = w) ∧
          (∀ s ∈ openDisk ε₁, (sTilde s) ^ n = s ^ n * ψ s) := by
  intro n ε₀ ψ hn hε₀ hψ
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hψ0_ne : ψ 0 ≠ 0 := hψ.2 0 (zero_mem_openDisk hε₀)
  set c₀ : ℂ := Complex.exp (Complex.log (ψ 0) / (n : ℂ))
  have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hc₀_pow : c₀ ^ n = ψ 0 := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn_ne, Complex.exp_log hψ0_ne]
  have hratio_cont : ContinuousAt (fun s : ℂ => ψ s / ψ 0) 0 :=
    (hψ.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε₀)).div_const (ψ 0)
  have hratio_slit : ∀ᶠ s in 𝓝 (0 : ℂ), ψ s / ψ 0 ∈ Complex.slitPlane :=
    hratio_cont.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      show ψ 0 / ψ 0 ∈ Complex.slitPlane
      rw [div_self hψ0_ne]; exact Complex.one_mem_slitPlane))
  rw [Metric.eventually_nhds_iff] at hratio_slit
  rcases hratio_slit with ⟨δ₀, hδ₀_pos, hδ₀_slit⟩
  set δ : ℝ := min ε₀ δ₀
  have hδ_pos : 0 < δ := lt_min hε₀ hδ₀_pos
  have hδ_le : δ ≤ ε₀ := min_le_left _ _
  have h_slit_on : ∀ s ∈ openDisk δ, ψ s / ψ 0 ∈ Complex.slitPlane := fun s hs =>
    hδ₀_slit (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))
  let h : ℂ → ℂ := fun s => c₀ * Complex.exp (Complex.log (ψ s / ψ 0) / (n : ℂ))
  have hh_diff : DifferentiableOn ℂ h (openDisk δ) := by
    intro s hs
    have hψ_at : DifferentiableAt ℂ ψ s :=
      hψ.1.differentiableAt (Metric.isOpen_ball.mem_nhds (openDisk_mono hδ_le hs))
    have hlog_at : DifferentiableAt ℂ (fun z => Complex.log (ψ z / ψ 0)) s :=
      DifferentiableAt.comp (g := Complex.log) s (Complex.differentiableAt_log (h_slit_on s hs))
        (hψ_at.div_const (ψ 0))
    have hexp_at : DifferentiableAt ℂ (fun z => Complex.exp (Complex.log (ψ z / ψ 0) / (n : ℂ))) s :=
      Complex.differentiable_exp.differentiableAt.comp s (hlog_at.div_const (n : ℂ))
    exact ((differentiableAt_const c₀).mul hexp_at).differentiableWithinAt
  have hh0 : h 0 = c₀ := by
    simp [h, div_self hψ0_ne]
  have hh_pow : ∀ s ∈ openDisk δ, (h s) ^ n = ψ s := by
    intro s hs
    have hslit := h_slit_on s hs
    have hne : ψ s / ψ 0 ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [mul_pow, hc₀_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn_ne,
      Complex.exp_log hne, mul_div_cancel₀ _ hψ0_ne]
  let sTilde : ℂ → ℂ := fun s => s * h s
  have hsTilde_diff : DifferentiableOn ℂ sTilde (openDisk δ) :=
    differentiableOn_id.mul hh_diff
  have hsTilde0 : sTilde 0 = 0 := by simp [sTilde]
  have hsTilde_deriv0 : HasDerivAt sTilde c₀ 0 := by
    have hh_at : HasDerivAt h (deriv h 0) 0 :=
      (hh_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ_pos)).hasDerivAt
    have hmul : HasDerivAt (fun s : ℂ => s * h s) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hh_at
    simpa [sTilde, hh0] using hmul
  have hsTilde_deriv0_eq : deriv sTilde 0 = c₀ := hsTilde_deriv0.deriv
  have hsTilde_strict : HasStrictDerivAt sTilde c₀ 0 := by
    have hc1 : ContDiffAt ℂ 1 sTilde 0 :=
      (hsTilde_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hδ_pos)
    have hstr := hc1.hasStrictDerivAt_deriv one_ne_zero
    rwa [hsTilde_deriv0_eq] at hstr
  let c0Equiv : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => c₀ * z
      invFun := fun z => c₀⁻¹ * z
      map_add' := fun x y => by ring
      map_smul' := fun r x => by simp; ring
      left_inv := fun x => by simp [hc₀_ne]
      right_inv := fun x => by simp [hc₀_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hsTilde_fstrict : HasStrictFDerivAt sTilde (c0Equiv : ℂ →L[ℂ] ℂ) 0 := by
    have hlin : (c0Equiv : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ c₀ := by
      ext
      simp [c0Equiv]
    rw [hlin]
    exact hsTilde_strict
  let φ := hsTilde_fstrict.toOpenPartialHomeomorph sTilde
  have hderiv_cont : ContinuousAt (deriv sTilde) 0 :=
    ((hsTilde_diff.deriv Metric.isOpen_ball).continuousOn).continuousAt
      (Metric.ball_mem_nhds 0 hδ_pos)
  have hderiv_ne_ev : ∀ᶠ s in 𝓝 (0 : ℂ), deriv sTilde s ≠ 0 :=
    hderiv_cont.eventually_ne (by rw [hsTilde_deriv0_eq]; exact hc₀_ne)
  have hopen_mem : openDisk δ ∩ φ.source ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 hδ_pos)
      (φ.open_source.mem_nhds hsTilde_fstrict.mem_toOpenPartialHomeomorph_source)
  have hall_ev : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ openDisk δ ∩ φ.source ∧ deriv sTilde s ≠ 0 :=
    Filter.eventually_and.mpr ⟨hopen_mem, hderiv_ne_ev⟩
  rw [Metric.eventually_nhds_iff] at hall_ev
  rcases hall_ev with ⟨ε₁, hε₁_pos, hε₁_prop⟩
  have hε₁_sub_δ : openDisk ε₁ ⊆ openDisk δ := fun s hs => (hε₁_prop (Metric.mem_ball.mp hs)).1.1
  have hε₁_sub_src : openDisk ε₁ ⊆ φ.source := fun s hs => (hε₁_prop (Metric.mem_ball.mp hs)).1.2
  have hε₁_deriv_ne : ∀ s ∈ openDisk ε₁, deriv sTilde s ≠ 0 :=
    fun s hs => (hε₁_prop (Metric.mem_ball.mp hs)).2
  have hε₁_le : ε₁ ≤ ε₀ := by
    by_contra hlt
    push Not at hlt
    have hmem : ((ε₀ : ℝ) : ℂ) ∈ openDisk ε₁ := by
      rw [mem_openDisk, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
      exact hlt
    have hmem_δ := hε₁_sub_δ hmem
    rw [mem_openDisk, Complex.norm_real, Real.norm_of_nonneg hε₀.le] at hmem_δ
    linarith
  let W : Set ℂ := sTilde '' openDisk ε₁
  let sTildeInv : ℂ → ℂ := φ.symm
  have hW_open : IsOpen W := by
    have hW_eq : W = φ '' openDisk ε₁ := rfl
    rw [hW_eq]
    exact φ.isOpen_image_of_subset_source Metric.isOpen_ball hε₁_sub_src
  have h0_W : (0 : ℂ) ∈ W := ⟨0, zero_mem_openDisk hε₁_pos, hsTilde0⟩
  have hBij : Set.BijOn sTilde (openDisk ε₁) W :=
    ⟨Set.mapsTo_image _ _, φ.injOn.mono hε₁_sub_src, Set.surjOn_image _ _⟩
  have hleft : ∀ s ∈ openDisk ε₁, sTildeInv (sTilde s) = s := fun s hs =>
    φ.left_inv (hε₁_sub_src hs)
  have hright : ∀ w ∈ W, sTilde (sTildeInv w) = w := by
    rintro w ⟨s, hs, rfl⟩
    change φ (φ.symm (φ s)) = φ s
    rw [φ.left_inv (hε₁_sub_src hs)]
  have hInv_diff : DifferentiableOn ℂ sTildeInv W := by
    intro w hw
    rcases hw with ⟨s, hs, rfl⟩
    have hcont_symm : ContinuousAt sTildeInv (sTilde s) :=
      φ.continuousAt_symm (φ.map_source (hε₁_sub_src hs))
    have hleft_s : sTildeInv (sTilde s) = s := hleft s hs
    have hderiv_s : HasDerivAt sTilde (deriv sTilde s) (sTildeInv (sTilde s)) := by
      rw [hleft_s]
      exact (hsTilde_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (hε₁_sub_δ hs))).hasDerivAt
    have hderiv_ne : deriv sTilde s ≠ 0 := hε₁_deriv_ne s hs
    have hfg : ∀ᶠ y in 𝓝 (sTilde s), sTilde (sTildeInv y) = y := by
      filter_upwards [hW_open.mem_nhds ⟨s, hs, rfl⟩] with y hy
      exact hright y hy
    exact (hderiv_s.of_local_left_inverse hcont_symm hderiv_ne hfg).differentiableAt
      |>.differentiableWithinAt
  refine ⟨ε₁, W, sTilde, sTildeInv, hε₁_pos, hε₁_le, hW_open, h0_W,
    hsTilde_diff.mono hε₁_sub_δ, hInv_diff, hsTilde0,
    by rw [hsTilde_deriv0_eq]; exact hc₀_ne, hBij, hleft, hright, ?_⟩
  intro s hs
  rw [mul_pow, hh_pow s (hε₁_sub_δ hs)]

end BaseCoordinate

section AnnularInverse

private lemma isCompact_closedAnnulus (a b : ℝ) : IsCompact (closedAnnulus a b) := by
  have hEq : closedAnnulus a b = Metric.closedBall (0 : ℂ) b ∩ { z : ℂ | a ≤ ‖z‖ } := by
    ext z
    simp [closedAnnulus, Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [hEq]
  exact (isCompact_closedBall (0 : ℂ) b).inter_right (isClosed_le continuous_const continuous_norm)

private lemma isOpen_annulus (a b : ℝ) : IsOpen (annulus a b) := by
  have hEq : annulus a b = { z : ℂ | a < ‖z‖ } ∩ { z : ℂ | ‖z‖ < b } := rfl
  rw [hEq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Part (2) of `TubularInverseAndBaseCoordStepProp`: compact-annulus gluing of local holomorphic
inverses of `(zetaFam, π)` and uniqueness of Tate orbits inside `annulus r₁ r₂`. -/
private lemma annularInverseStep_proof :
    ∀ (n : ℕ) (ε₀ rTilde₁ r₁ r₂ rTilde₂ : ℝ) (ψ : ℂ → ℂ)
        (V : Set (ℂ × ℂ)) (zetaFam : ℂ × ℂ → ℂ),
      1 ≤ n → 0 < ε₀ → 0 < rTilde₁ → rTilde₁ < r₁ → r₁ < r₂ → r₂ < rTilde₂ →
      rTilde₁ < 1 → 1 < rTilde₂ → IsHolomorphicUnitOn (openDisk ε₀) ψ → IsOpen V →
      closedAnnulus rTilde₁ rTilde₂ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ V →
      DifferentiableOn ℂ zetaFam V →
      (∀ w ∈ closedAnnulus rTilde₁ rTilde₂, zetaFam (w, 0) = w) →
        ∃ (ε : ℝ) (Φ₁ : ℂ × ℂ → ℂ),
          0 < ε ∧ ε < ε₀ ∧ DifferentiableOn ℂ Φ₁ (annulus r₁ r₂ ×ˢ openDisk ε) ∧
          (∀ s ∈ openDisk ε, ‖s ^ n * ψ s‖ < r₁ / r₂) ∧
          (∀ ζ ∈ annulus r₁ r₂, ∀ s ∈ openDisk ε,
            (Φ₁ (ζ, s), s) ∈ V ∧ zetaFam (Φ₁ (ζ, s), s) = ζ) ∧
          (∀ ζ ∈ annulus r₁ r₂, Φ₁ (ζ, 0) = ζ) ∧
          Set.InjOn (fun p : ℂ × ℂ => (Φ₁ p, p.2)) (annulus r₁ r₂ ×ˢ openDisk ε) ∧
          (∀ s ∈ puncturedDisk ε, 0 < ‖s ^ n * ψ s‖ → ‖s ^ n * ψ s‖ < 1 →
            ∀ ζ₁ ∈ annulus r₁ r₂, ∀ ζ₂ ∈ annulus r₁ r₂,
              TateOrbitRel (s ^ n * ψ s) ζ₁ ζ₂ ↔ ζ₁ = ζ₂) := by
  intro n ε₀ rTilde₁ r₁ r₂ rTilde₂ ψ V zetaFam hn hε₀ hrT1_pos hrT1_lt hr1_lt hr2_lt
    _ _ hψ hV_open hV_sub hzeta hzeta0
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (zetaFam p, p.2)
  set r₁' : ℝ := (rTilde₁ + r₁) / 2 with hr₁'_def
  set r₂' : ℝ := (r₂ + rTilde₂) / 2 with hr₂'_def
  have hrT1_lt' : rTilde₁ < r₁' := by rw [hr₁'_def]; linarith
  have hr1'_lt : r₁' < r₁ := by rw [hr₁'_def]; linarith
  have hr2_lt' : r₂ < r₂' := by rw [hr₂'_def]; linarith
  have hr2'_lt : r₂' < rTilde₂ := by rw [hr₂'_def]; linarith
  have hr1'_pos : 0 < r₁' := by linarith
  set K : Set ℂ := closedAnnulus r₁' r₂'
  have hK_compact : IsCompact K := isCompact_closedAnnulus r₁' r₂'
  have hK_sub_ann : K ⊆ annulus rTilde₁ rTilde₂ := fun w hw =>
    ⟨lt_of_lt_of_le hrT1_lt' hw.1, lt_of_le_of_lt hw.2 hr2'_lt⟩
  have hK_sub_closed : K ⊆ closedAnnulus rTilde₁ rTilde₂ := fun w hw =>
    ⟨(lt_of_lt_of_le hrT1_lt' hw.1).le, (lt_of_le_of_lt hw.2 hr2'_lt).le⟩
  have hcont_fderiv : ContinuousOn (fderiv ℂ zetaFam) V :=
    continuousOn_fderiv_of_differentiableOn_prod hV_open hzeta
  have hcont_dz : ContinuousOn (fun p : ℂ × ℂ => fderiv ℂ zetaFam p (1, 0)) V :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).continuous.comp_continuousOn hcont_fderiv
  -- Partial derivative in w along K × {0} equals 1
  have hdz_one : ∀ w ∈ K, fderiv ℂ zetaFam (w, 0) (1, 0) = 1 := by
    intro w hw
    have hw_V : (w, 0) ∈ V := hV_sub ⟨hK_sub_closed hw, rfl⟩
    have hf_at : HasFDerivAt zetaFam (fderiv ℂ zetaFam (w, 0)) (w, 0) :=
      (hzeta.differentiableAt (hV_open.mem_nhds hw_V)).hasFDerivAt
    have hline : HasDerivAt (fun z : ℂ => (z, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_const w (0 : ℂ))
    have hcomp := hf_at.comp_hasDerivAt w hline
    have hEq : (fun z : ℂ => zetaFam (z, 0)) =ᶠ[𝓝 w] id := by
      filter_upwards [(isOpen_annulus rTilde₁ rTilde₂).mem_nhds (hK_sub_ann hw)] with z hz
      exact hzeta0 z ⟨hz.1.le, hz.2.le⟩
    have hid : HasDerivAt (fun z : ℂ => zetaFam (z, 0)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq hEq
    exact hcomp.unique hid
  -- Local injectivity & nonvanishing partial derivative around each (w, 0) for w ∈ K
  have hloc : ∀ w ∈ K, ∃ δ > 0, ∃ η > 0,
      Metric.ball w δ ×ˢ openDisk η ⊆ V ∧
      Set.InjOn F (Metric.ball w δ ×ˢ openDisk η) ∧
      ∀ p ∈ Metric.ball w δ ×ˢ openDisk η, fderiv ℂ zetaFam p (1, 0) ≠ 0 := by
    intro w hw
    have hw_V : (w, 0) ∈ V := hV_sub ⟨hK_sub_closed hw, rfl⟩
    have ha : fderiv ℂ zetaFam (w, 0) (1, 0) ≠ 0 := by rw [hdz_one w hw]; exact one_ne_zero
    have hstrict := hasStrictFDerivAt_fiberMap hV_open hzeta hw_V ha
    let φ := hstrict.toOpenPartialHomeomorph F
    have hsrc_mem : (w, (0 : ℂ)) ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hdz_ev : ∀ᶠ p in 𝓝 (w, (0 : ℂ)), fderiv ℂ zetaFam p (1, 0) ≠ 0 :=
      (hcont_dz.continuousAt (hV_open.mem_nhds hw_V)).eventually_ne ha
    have hU_mem : V ∩ φ.source ∈ 𝓝 (w, (0 : ℂ)) :=
      Filter.inter_mem (hV_open.mem_nhds hw_V) (φ.open_source.mem_nhds hsrc_mem)
    have hboth : ∀ᶠ p in 𝓝 (w, (0 : ℂ)), p ∈ V ∩ φ.source ∧ fderiv ℂ zetaFam p (1, 0) ≠ 0 :=
      Filter.eventually_and.mpr ⟨hU_mem, hdz_ev⟩
    rw [Metric.eventually_nhds_iff] at hboth
    rcases hboth with ⟨ρ, hρ_pos, hρ_prop⟩
    refine ⟨ρ, hρ_pos, ρ, hρ_pos, ?_, ?_, ?_⟩
    · rintro ⟨z, s⟩ ⟨hz, hs⟩
      have hdist : dist (z, s) (w, (0 : ℂ)) < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hz, Metric.mem_ball.mp hs⟩
      exact (hρ_prop hdist).1.1
    · refine φ.injOn.mono ?_
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      have hdist : dist (z, s) (w, (0 : ℂ)) < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hz, Metric.mem_ball.mp hs⟩
      exact (hρ_prop hdist).1.2
    · rintro ⟨z, s⟩ ⟨hz, hs⟩
      have hdist : dist (z, s) (w, (0 : ℂ)) < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hz, Metric.mem_ball.mp hs⟩
      exact (hρ_prop hdist).2
  choose δ_of hδ_pos η_of hη_pos hbox_V hbox_inj hbox_dz using hloc
  -- Extract a finite cover of compact K by balls of half radius
  have hcover : K ⊆ ⋃ w : K, Metric.ball w.1 (δ_of w.1 w.2 / 2) := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (half_pos (hδ_pos w hw))⟩
  obtain ⟨T, hT_cov⟩ := hK_compact.elim_finite_subcover
    (fun w : K => Metric.ball w.1 (δ_of w.1 w.2 / 2))
    (fun _ => Metric.isOpen_ball) hcover
  have hK_nonempty : K.Nonempty := ⟨(r₁' : ℂ), by
    rw [mem_closedAnnulus, Complex.norm_real, Real.norm_of_nonneg hr1'_pos.le]
    exact ⟨le_rfl, by linarith⟩⟩
  have hT_nonempty : T.Nonempty := by
    rcases hK_nonempty with ⟨w₀, hw₀⟩
    have := hT_cov hw₀
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  set δ₀ : ℝ := T.inf' hT_nonempty (fun w => δ_of w.1 w.2 / 2)
  set η₀ : ℝ := T.inf' hT_nonempty (fun w => η_of w.1 w.2)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro w _
    exact half_pos (hδ_pos w.1 w.2)
  have hη₀_pos : 0 < η₀ := by
    rw [Finset.lt_inf'_iff]
    intro w _
    exact hη_pos w.1 w.2
  have hK_prod_V : K ×ˢ openDisk η₀ ⊆ V := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    have := hT_cov hw
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨i, hi, hwi⟩
    have hwi' : w ∈ Metric.ball i.1 (δ_of i.1 i.2) :=
      Metric.ball_subset_ball (half_le_self (hδ_pos i.1 i.2).le) hwi
    have hs' : s ∈ openDisk (η_of i.1 i.2) :=
      openDisk_mono (Finset.inf'_le (fun w : K => η_of w.1 w.2) hi) hs
    exact hbox_V i.1 i.2 ⟨hwi', hs'⟩
  have hK_prod_dz : ∀ p ∈ K ×ˢ openDisk η₀, fderiv ℂ zetaFam p (1, 0) ≠ 0 := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    have := hT_cov hw
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨i, hi, hwi⟩
    have hwi' : w ∈ Metric.ball i.1 (δ_of i.1 i.2) :=
      Metric.ball_subset_ball (half_le_self (hδ_pos i.1 i.2).le) hwi
    have hs' : s ∈ openDisk (η_of i.1 i.2) :=
      openDisk_mono (Finset.inf'_le (fun w : K => η_of w.1 w.2) hi) hs
    exact hbox_dz i.1 i.2 (w, s) ⟨hwi', hs'⟩
  -- Uniform continuity of zetaFam on compact K × closedBall 0 (η₀ / 2) controls far pairs
  have hcomp_prod : IsCompact (K ×ˢ Metric.closedBall (0 : ℂ) (η₀ / 2)) :=
    hK_compact.prod (isCompact_closedBall (0 : ℂ) (η₀ / 2))
  have hprod_sub_V : K ×ˢ Metric.closedBall (0 : ℂ) (η₀ / 2) ⊆ V := fun p hp =>
    hK_prod_V ⟨hp.1, Metric.closedBall_subset_ball (half_lt_self hη₀_pos) hp.2⟩
  have huc := hcomp_prod.uniformContinuousOn_of_continuous (hzeta.continuousOn.mono hprod_sub_V)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₁', hη₁'_pos, hη₁'_uc⟩ := huc (δ₀ / 2) (half_pos hδ₀_pos)
  set η₁ : ℝ := min (η₀ / 2) η₁'
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hη₀_pos) hη₁'_pos
  have hη₁_lt_η0 : η₁ < η₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀_pos)
  -- Global injectivity of F on U := annulus r₁' r₂' × openDisk η₁
  set U : Set (ℂ × ℂ) := annulus r₁' r₂' ×ˢ openDisk η₁
  have hU_open : IsOpen U := (isOpen_annulus r₁' r₂').prod Metric.isOpen_ball
  have hU_sub_K : U ⊆ K ×ˢ openDisk η₀ := fun p hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, openDisk_mono hη₁_lt_η0.le hp.2⟩
  have hU_sub_V : U ⊆ V := hU_sub_K.trans hK_prod_V
  have hF_inj : Set.InjOn F U := by
    rintro ⟨w₁, s₁⟩ hp₁ ⟨w₂, s₂⟩ hp₂ hEq
    have hs_eq : s₁ = s₂ := congrArg Prod.snd hEq
    subst hs_eq
    have hzeta_eq : zetaFam (w₁, s₁) = zetaFam (w₂, s₁) := congrArg Prod.fst hEq
    have hw₁K : w₁ ∈ K := ⟨hp₁.1.1.le, hp₁.1.2.le⟩
    have hw₂K : w₂ ∈ K := ⟨hp₂.1.1.le, hp₂.1.2.le⟩
    by_cases hclose : dist w₁ w₂ < δ₀
    · have hcov1 := hT_cov hw₁K
      simp only [Set.mem_iUnion] at hcov1
      rcases hcov1 with ⟨i, hi, hwi₁⟩
      have hδi : δ₀ ≤ δ_of i.1 i.2 / 2 := Finset.inf'_le (fun w : K => δ_of w.1 w.2 / 2) hi
      have hwi₁' : w₁ ∈ Metric.ball i.1 (δ_of i.1 i.2) :=
        Metric.ball_subset_ball (half_le_self (hδ_pos i.1 i.2).le) hwi₁
      have hwi₂' : w₂ ∈ Metric.ball i.1 (δ_of i.1 i.2) := by
        rw [Metric.mem_ball]
        have h1 : dist w₁ i.1 < δ_of i.1 i.2 / 2 := Metric.mem_ball.mp hwi₁
        have htri : dist w₂ i.1 ≤ dist w₂ w₁ + dist w₁ i.1 := dist_triangle w₂ w₁ i.1
        rw [dist_comm w₂ w₁] at htri
        linarith
      have hs' : s₁ ∈ openDisk (η_of i.1 i.2) :=
        openDisk_mono ((hη₁_lt_η0.le).trans (Finset.inf'_le (fun w : K => η_of w.1 w.2) hi)) hp₁.2
      exact hbox_inj i.1 i.2 ⟨hwi₁', hs'⟩ ⟨hwi₂', hs'⟩ hEq
    · push Not at hclose
      have hs_cl : s₁ ∈ Metric.closedBall (0 : ℂ) (η₀ / 2) :=
        Metric.ball_subset_closedBall (openDisk_mono (min_le_left _ _) hp₁.2)
      have hs_lt : dist s₁ (0 : ℂ) < η₁' :=
        lt_of_lt_of_le (Metric.mem_ball.mp hp₁.2) (min_le_right _ _)
      have hdist1 : dist (w₁, s₁) (w₁, (0 : ℂ)) < η₁' := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hs_lt
      have hdist2 : dist (w₂, s₁) (w₂, (0 : ℂ)) < η₁' := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hs_lt
      have h1 : dist (zetaFam (w₁, s₁)) w₁ < δ₀ / 2 := by
        have := hη₁'_uc (w₁, s₁) ⟨hw₁K, hs_cl⟩ (w₁, 0)
          ⟨hw₁K, Metric.mem_closedBall_self (half_pos hη₀_pos).le⟩ hdist1
        rwa [hzeta0 w₁ (hK_sub_closed hw₁K)] at this
      have h2 : dist (zetaFam (w₂, s₁)) w₂ < δ₀ / 2 := by
        have := hη₁'_uc (w₂, s₁) ⟨hw₂K, hs_cl⟩ (w₂, 0)
          ⟨hw₂K, Metric.mem_closedBall_self (half_pos hη₀_pos).le⟩ hdist2
        rwa [hzeta0 w₂ (hK_sub_closed hw₂K)] at this
      rw [hzeta_eq] at h1
      have htri : dist w₁ w₂ ≤ dist w₁ (zetaFam (w₂, s₁)) + dist (zetaFam (w₂, s₁)) w₂ :=
        dist_triangle _ _ _
      rw [dist_comm w₁ (zetaFam (w₂, s₁))] at htri
      linarith
  -- F '' U is open because F is a local homeomorphism at every point of U
  have hFU_open : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨p, hp, rfl⟩
    have ha : fderiv ℂ zetaFam p (1, 0) ≠ 0 := hK_prod_dz p (hU_sub_K hp)
    have hstrict := hasStrictFDerivAt_fiberMap hV_open hzeta (hU_sub_V hp) ha
    let φ := hstrict.toOpenPartialHomeomorph F
    have hp_src : p ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hW_open : IsOpen (φ '' (U ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source (hU_open.inter φ.open_source) Set.inter_subset_right
    have hFp_mem : F p ∈ φ '' (U ∩ φ.source) := ⟨p, ⟨hp, hp_src⟩, rfl⟩
    have hW_sub : φ '' (U ∩ φ.source) ⊆ F '' U := by
      rintro z ⟨x, ⟨hxU, _⟩, rfl⟩
      exact ⟨x, hxU, rfl⟩
    exact Filter.mem_of_superset (hW_open.mem_nhds hFp_mem) hW_sub
  -- Tube lemma: closedAnnulus r₁ r₂ × openDisk ε₂ ⊆ F '' U
  have hA_compact : IsCompact (closedAnnulus r₁ r₂) := isCompact_closedAnnulus r₁ r₂
  have hA_sub_FU : closedAnnulus r₁ r₂ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ F '' U := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨(w, 0), ⟨⟨lt_of_lt_of_le hr1'_lt hw.1, lt_of_le_of_lt hw.2 hr2_lt'⟩,
      zero_mem_openDisk hη₁_pos⟩, ?_⟩
    exact Prod.ext (hzeta0 w ⟨by linarith [hw.1], by linarith [hw.2]⟩) rfl
  have htube : ∀ w ∈ closedAnnulus r₁ r₂, ∃ ρ > 0, ∃ εw > 0,
      Metric.ball w ρ ×ˢ openDisk εw ⊆ F '' U := by
    intro w hw
    rcases Metric.isOpen_iff.mp hFU_open (w, 0) (hA_sub_FU ⟨hw, rfl⟩) with ⟨ρ, hρ_pos, hρ_sub⟩
    refine ⟨ρ, hρ_pos, ρ, hρ_pos, ?_⟩
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    apply hρ_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hz, Metric.mem_ball.mp hs⟩
  choose ρ_of hρ_pos εw_of hεw_pos htube_sub using htube
  obtain ⟨S, hS_cov⟩ := hA_compact.elim_finite_subcover
    (fun w : closedAnnulus r₁ r₂ => Metric.ball w.1 (ρ_of w.1 w.2))
    (fun _ => Metric.isOpen_ball)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hρ_pos w hw)⟩)
  have hA_nonempty : (closedAnnulus r₁ r₂).Nonempty := ⟨(r₁ : ℂ), by
    rw [mem_closedAnnulus, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨le_rfl, hr1_lt.le⟩⟩
  have hS_nonempty : S.Nonempty := by
    rcases hA_nonempty with ⟨w₀, hw₀⟩
    have := hS_cov hw₀
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  set ε₂ : ℝ := S.inf' hS_nonempty (fun w => εw_of w.1 w.2)
  have hε₂_pos : 0 < ε₂ := by
    rw [Finset.lt_inf'_iff]; intro w _; exact hεw_pos w.1 w.2
  have hAnn_sub_FU : annulus r₁ r₂ ×ˢ openDisk ε₂ ⊆ F '' U := by
    rintro ⟨ζ, s⟩ ⟨hζ, hs⟩
    have hζ_cl : ζ ∈ closedAnnulus r₁ r₂ := ⟨hζ.1.le, hζ.2.le⟩
    have := hS_cov hζ_cl
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨i, hi, hζi⟩
    have hs' : s ∈ openDisk (εw_of i.1 i.2) :=
      openDisk_mono (Finset.inf'_le (fun w : closedAnnulus r₁ r₂ => εw_of w.1 w.2) hi) hs
    exact htube_sub i.1 i.2 ⟨hζi, hs'⟩
  -- Shrink ε so ‖s^n * ψ s‖ < r₁ / r₂ on openDisk ε and ε < ε₀
  have hq_cont0 : ContinuousAt (fun s : ℂ => ‖s ^ n * ψ s‖) 0 :=
    ((continuousAt_id.pow n).mul
      (hψ.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε₀))).norm
  have hq_val0 : ‖(0 : ℂ) ^ n * ψ 0‖ < r₁ / r₂ := by
    have hn0 : n ≠ 0 := by omega
    rw [zero_pow hn0, zero_mul, norm_zero]
    exact div_pos (by linarith) (by linarith)
  have hq_ev : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s ^ n * ψ s‖ < r₁ / r₂ :=
    hq_cont0.eventually (Iio_mem_nhds hq_val0)
  rw [Metric.eventually_nhds_iff] at hq_ev
  rcases hq_ev with ⟨ε₃, hε₃_pos, hε₃_bound⟩
  set ε : ℝ := min (min ε₂ ε₃) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min hε₂_pos hε₃_pos) (half_pos hε₀)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  have hε_le_ε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_ε₃ : ε ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hdom_sub_FU : annulus r₁ r₂ ×ˢ openDisk ε ⊆ F '' U := fun p hp =>
    hAnn_sub_FU ⟨hp.1, openDisk_mono hε_le_ε₂ hp.2⟩
  -- Define global inverse Φ₁ via Function.invFunOn F U
  let Φ : ℂ × ℂ → ℂ × ℂ := Function.invFunOn F U
  let Φ₁ : ℂ × ℂ → ℂ := fun p => (Φ p).1
  have hΦ_mem : ∀ p ∈ annulus r₁ r₂ ×ˢ openDisk ε, Φ p ∈ U ∧ F (Φ p) = p := by
    intro p hp
    have hp_im : p ∈ F '' U := hdom_sub_FU hp
    exact ⟨Function.invFunOn_mem hp_im, Function.invFunOn_eq hp_im⟩
  have hΦ_snd : ∀ p ∈ annulus r₁ r₂ ×ˢ openDisk ε, (Φ p).2 = p.2 := fun p hp => by
    have h := congrArg Prod.snd (hΦ_mem p hp).2
    exact h
  have hΦ_pair : ∀ ζ ∈ annulus r₁ r₂, ∀ s ∈ openDisk ε,
      (Φ₁ (ζ, s), s) = Φ (ζ, s) := by
    intro ζ hζ s hs
    have h2 := hΦ_snd (ζ, s) ⟨hζ, hs⟩
    exact Prod.ext rfl h2.symm
  -- Differentiability of Φ₁ on annulus r₁ r₂ × openDisk ε
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ (annulus r₁ r₂ ×ˢ openDisk ε) := by
    intro p hp
    obtain ⟨hqU, hFq⟩ := hΦ_mem p hp
    set q := Φ p
    have ha : fderiv ℂ zetaFam q (1, 0) ≠ 0 := hK_prod_dz q (hU_sub_K hqU)
    have hstrict := hasStrictFDerivAt_fiberMap hV_open hzeta (hU_sub_V hqU) ha
    let φ := hstrict.toOpenPartialHomeomorph F
    have hq_src : q ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hWq_open : IsOpen (φ '' (U ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source (hU_open.inter φ.open_source) Set.inter_subset_right
    have hp_Wq : p ∈ φ '' (U ∩ φ.source) := ⟨q, ⟨hqU, hq_src⟩, hFq⟩
    have hΦ_eq_symm : Φ =ᶠ[𝓝 p] φ.symm := by
      filter_upwards [hWq_open.mem_nhds hp_Wq] with y hy
      rcases hy with ⟨x, ⟨hxU, hx_src⟩, rfl⟩
      have hx_im : F x ∈ F '' U := ⟨x, hxU, rfl⟩
      have hinv_eq : F (Φ (F x)) = F x := Function.invFunOn_eq hx_im
      have hΦ_eq_x : Φ (F x) = x := hF_inj (Function.invFunOn_mem hx_im) hxU hinv_eq
      exact hΦ_eq_x.trans (φ.left_inv hx_src).symm
    have hsymm_cont : ContinuousAt φ.symm p := by
      rw [← hFq]
      exact φ.continuousAt_symm (φ.map_source hq_src)
    have hsymm_val : φ.symm p = q := by
      rw [← hFq]
      exact φ.left_inv hq_src
    have hF_deriv_q : HasFDerivAt F
        (shearEquiv (fderiv ℂ zetaFam q (1, 0)) (fderiv ℂ zetaFam q (0, 1)) ha :
          (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (φ.symm p) := by
      rw [hsymm_val]
      exact shearEquiv_eq_fderiv hV_open hzeta (hU_sub_V hqU) ha
    have hfg : ∀ᶠ y in 𝓝 p, F (φ.symm y) = y := by
      filter_upwards [hWq_open.mem_nhds hp_Wq] with y hy
      rcases hy with ⟨x, ⟨_, hx_src⟩, rfl⟩
      change φ (φ.symm (φ x)) = φ x
      rw [φ.left_inv hx_src]
    have hsymm_diff : DifferentiableAt ℂ φ.symm p :=
      (hF_deriv_q.of_local_left_inverse hsymm_cont hfg).differentiableAt
    have hΦ_diff : DifferentiableAt ℂ Φ p := hsymm_diff.congr_of_eventuallyEq hΦ_eq_symm
    exact (differentiableAt_fst.comp p hΦ_diff).differentiableWithinAt
  -- Assemble all conclusions
  refine ⟨ε, Φ₁, hε_pos, hε_lt_ε₀, hΦ₁_diff, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hε₃_bound (lt_of_lt_of_le (Metric.mem_ball.mp hs) hε_le_ε₃)
  · intro ζ hζ s hs
    have hpair := hΦ_pair ζ hζ s hs
    obtain ⟨hqU, hFq⟩ := hΦ_mem (ζ, s) ⟨hζ, hs⟩
    rw [← hpair] at hqU hFq
    exact ⟨hU_sub_V hqU, congrArg Prod.fst hFq⟩
  · intro ζ hζ
    have hpair := hΦ_pair ζ hζ 0 (zero_mem_openDisk hε_pos)
    obtain ⟨hqU, hFq⟩ := hΦ_mem (ζ, 0) ⟨hζ, zero_mem_openDisk hε_pos⟩
    have hζ0_U : (ζ, (0 : ℂ)) ∈ U :=
      ⟨⟨lt_trans hr1'_lt hζ.1, lt_trans hζ.2 hr2_lt'⟩, zero_mem_openDisk hη₁_pos⟩
    have hFζ0 : F (ζ, 0) = (ζ, 0) :=
      Prod.ext (hzeta0 ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩) rfl
    have hEq : Φ (ζ, 0) = (ζ, 0) := hF_inj hqU hζ0_U (hFq.trans hFζ0.symm)
    rw [← hpair] at hEq
    exact congrArg Prod.fst hEq
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := hΦ_pair p₁.1 hp₁.1 p₁.2 hp₁.2
    have h2 := hΦ_pair p₂.1 hp₂.1 p₂.2 hp₂.2
    have hF1 := (hΦ_mem p₁ hp₁).2
    have hF2 := (hΦ_mem p₂ hp₂).2
    rw [← hF1, ← hF2, ← h1, ← h2]
    exact congrArg F hEq
  · intro s hs hq_pos hq_lt1 ζ₁ hζ₁ ζ₂ hζ₂
    set q := s ^ n * ψ s
    have hq_lt : ‖q‖ < r₁ / r₂ :=
      hε₃_bound (lt_of_lt_of_le (Metric.mem_ball.mp hs.1) hε_le_ε₃)
    constructor
    · rintro ⟨_, _, k, hrel⟩
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hk_neg | hk_pos
        · have hk_ge1 : (1 : ℤ) ≤ -k := by omega
          have hnorm : ‖ζ₂‖ = ‖q‖ ^ (-k) * ‖ζ₁‖ := by
            have hinv : ζ₂ = q ^ (-k) * ζ₁ := by
              rw [hrel, ← mul_assoc, ← zpow_add₀ (norm_pos_iff.mp hq_pos), neg_add_cancel,
                zpow_zero, one_mul]
            rw [hinv, norm_mul, norm_zpow]
          have hpow_le : ‖q‖ ^ (-k) ≤ ‖q‖ := by
            have hnat : (-k).toNat ≥ 1 := by omega
            have hcast : (-k : ℤ) = ((-k).toNat : ℤ) := by omega
            rw [hcast, zpow_natCast]
            calc
              ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hnat
              _ = ‖q‖ := pow_one _
          have hlt_r1 : ‖ζ₂‖ < r₁ := by
            calc
              ‖ζ₂‖ = ‖q‖ ^ (-k) * ‖ζ₁‖ := hnorm
              _ ≤ ‖q‖ * ‖ζ₁‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
              _ < (r₁ / r₂) * r₂ := by
                have hr2_pos : 0 < r₂ := by linarith
                have h1 : ‖q‖ * ‖ζ₁‖ < ‖q‖ * r₂ := mul_lt_mul_of_pos_left hζ₁.2 hq_pos
                have h2 : ‖q‖ * r₂ < (r₁ / r₂) * r₂ := mul_lt_mul_of_pos_right hq_lt hr2_pos
                linarith
              _ = r₁ := div_mul_cancel₀ r₁ (by linarith)
          linarith [hζ₂.1]
        · have hnorm : ‖ζ₁‖ = ‖q‖ ^ k * ‖ζ₂‖ := by rw [hrel, norm_mul, norm_zpow]
          have hpow_le : ‖q‖ ^ k ≤ ‖q‖ := by
            have hnat : k.toNat ≥ 1 := by omega
            have hcast : (k : ℤ) = (k.toNat : ℤ) := by omega
            rw [hcast, zpow_natCast]
            calc
              ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hnat
              _ = ‖q‖ := pow_one _
          have hlt_r1 : ‖ζ₁‖ < r₁ := by
            calc
              ‖ζ₁‖ = ‖q‖ ^ k * ‖ζ₂‖ := hnorm
              _ ≤ ‖q‖ * ‖ζ₂‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
              _ < (r₁ / r₂) * r₂ := by
                have hr2_pos : 0 < r₂ := by linarith
                have h1 : ‖q‖ * ‖ζ₂‖ < ‖q‖ * r₂ := mul_lt_mul_of_pos_left hζ₂.2 hq_pos
                have h2 : ‖q‖ * r₂ < (r₁ / r₂) * r₂ := mul_lt_mul_of_pos_right hq_lt hr2_pos
                linarith
              _ = r₁ := div_mul_cancel₀ r₁ (by linarith)
          linarith [hζ₁.1]
      rw [hk0, zpow_zero, one_mul] at hrel
      exact hrel
    · rintro rfl
      have hne : ζ₁ ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith) hζ₁.1)
      exact ⟨hne, hne, 0, by simp⟩

end AnnularInverse

/-- **Lemma B.1 Proof Step (c)**: base coordinate `s̃ = s ψ(s)^{1/n}` and annular inverse `Φ₁`. -/
theorem tubularInverseAndBaseCoordStep_proof : TubularInverseAndBaseCoordStepProp :=
  ⟨baseCoordStep_proof, annularInverseStep_proof⟩

/-- Explicit non-vacuous model of `CoreGermData n` for every `n ≥ 1`. -/
theorem nonempty_coreGermData (n : ℕ) (hn : 1 ≤ n) : Nonempty (CoreGermData n) := by
  refine ⟨{
    ε₀ := (1 / 2 : ℝ)
    hε₀ := by norm_num
    r₀ := 2
    rNode := 1
    hrNode_pos := by norm_num
    hrNode_lt := by norm_num
    hVolume := fun _ => 1
    hVolume_holo := differentiableOn_const 1
    hVolume_zero_ne := one_ne_zero
    C₀Open := cStar
    w₀ := Equiv.refl cStar
    σ₀Zero := ⟨1, one_ne_zero⟩
    hw₀_sigma := rfl
    residueSign := 1
    hResidueSign := Or.inl rfl
    monodromyM := (n : ℤ)
    hMonodromyAbs := abs_of_nonneg (Int.natCast_nonneg n)
    tauLift := fun w => (n : ℂ) * w
    hTauHolo := (differentiableOn_const (n : ℂ)).mul differentiableOn_id
    hTauImPos := by
      intro w hw
      rw [mem_upperHalfPlaneAbove] at hw
      have hlog : 0 < -Real.log (1 / 2 : ℝ) := by
        rw [neg_pos]
        exact Real.log_neg (by norm_num) (by norm_num)
      have hpi : 0 < 2 * Real.pi := by positivity
      have hw_pos : 0 < w.im := lt_trans (div_pos hlog hpi) hw
      have him : ((n : ℂ) * w).im = (n : ℝ) * w.im := by simp
      rw [him]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos hn_pos hw_pos
    hTauMonodromy := by
      intro w _
      push_cast
      ring
    V_ann := Set.univ
    hV_open := isOpen_univ
    hV_contains_C0 := Set.subset_univ _
    zetaMap := Prod.fst
    hZetaHolo := differentiableOn_fst
    hZetaOnC0 := fun _ _ => rfl
  }⟩

end ArchimedeanHeightPairing.NonHolder.AppendixB
