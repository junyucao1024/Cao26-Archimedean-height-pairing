module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

/-!
# Semi-flat potential and current estimates in local coordinates
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core MeasureTheory Set Filter Metric
open scoped ContDiff Real Topology

section WirtingerHelpers

/-- Directional evaluation of `fderiv ℝ (fderiv ℝ F)` at `(u, v)` agrees with the `u`-derivative
of `q ↦ fderiv ℝ F q v` when `fderiv ℝ F` is differentiable at `p`. -/
private lemma sndFDeriv_apply_eq {F : ℂ × ℂ → ℝ} {p : ℂ × ℂ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) p) (u v : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ F) p u v = fderiv ℝ (fun q => fderiv ℝ F q v) p u := by
  have h1 : HasFDerivAt (fun q => (fderiv ℝ F q) v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hF.hasFDerivAt
  rw [h1.fderiv]
  rfl

/-- `fderiv ℝ` of a function along the second factor `(0, w)`. -/
private lemma fderiv_inr_apply {G : ℂ × ℂ → ℝ} {s z w : ℂ}
    (hG : DifferentiableAt ℝ G (s, z)) :
    fderiv ℝ G (s, z) (0, w) = fderiv ℝ (fun z' => G (s, z')) z w := by
  have hmap : HasFDerivAt (fun z' : ℂ => (s, z')) (ContinuousLinearMap.inr ℝ ℂ ℂ) z :=
    (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hcomp : HasFDerivAt (fun z' : ℂ => G (s, z'))
      ((fderiv ℝ G (s, z)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) z :=
    hG.hasFDerivAt.comp z hmap
  rw [hcomp.fderiv]
  simp

/-- `fderiv ℝ` of `fun p => c * p.2.im ^ 2` along `(0, w)` when `c` is differentiable at `s`. -/
private lemma fderiv_semiFlat_inr {c : ℂ → ℝ} {s z w : ℂ}
    (hc : DifferentiableAt ℝ c s) :
    fderiv ℝ (fun p : ℂ × ℂ => c p.1 * p.2.im ^ 2) (s, z) (0, w) =
      2 * c s * z.im * w.im := by
  have hG : DifferentiableAt ℝ (fun p : ℂ × ℂ => c p.1 * p.2.im ^ 2) (s, z) := by
    have h1 : DifferentiableAt ℝ (fun p : ℂ × ℂ => c p.1) (s, z) :=
      hc.comp (s, z) differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.2.im ^ 2) (s, z) :=
      ((Complex.imCLM.differentiableAt.comp (s, z) differentiableAt_snd).pow 2)
    exact h1.mul h2
  rw [fderiv_inr_apply hG]
  have hz : HasFDerivAt (fun z' : ℂ => c s * z'.im ^ 2)
      ((2 * c s * z.im) • Complex.imCLM) z := by
    have hsq : HasFDerivAt (fun z' : ℂ => z'.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
      have him := Complex.imCLM.hasFDerivAt (x := z)
      have hmul := him.mul him
      convert hmul using 1
      · funext z'; simp [Pi.mul_apply]; ring
      · ext x; simp; ring
    convert hsq.const_mul (c s) using 1
    ext x; simp; ring
  rw [hz.fderiv]
  simp [mul_assoc]

/-- The `zz` component of `ddcForm11 (semiFlatPotential τ)` equals `1 / (τ s).im`. -/
lemma ddcForm11_semiFlatPotential_zz {U : Set ℂ} {τ : ℂ → ℂ}
    (hU : IsOpen U) (hτ : DifferentiableOn ℂ τ U) (hτ_im : ∀ s ∈ U, 0 < (τ s).im)
    {s : ℂ} (hs : s ∈ U) (z : ℂ) :
    (ddcForm11 (semiFlatPotential τ)).zz (s, z) = ((1 / (τ s).im : ℝ) : ℂ) := by
  let c : ℂ → ℝ := fun s' => 2 * Real.pi / (τ s').im
  have hτ_c : ContDiffOn ℂ ∞ τ U := hτ.contDiffOn hU
  have hτ_r : ContDiffOn ℝ ∞ τ U := hτ_c.restrict_scalars ℝ
  have him_r : ContDiffOn ℝ ∞ (fun s' => (τ s').im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hτ_r
  have hc_smooth : ContDiffOn ℝ ∞ c U :=
    contDiffOn_const.div him_r (fun s' hs' => ne_of_gt (hτ_im s' hs'))
  have hF_eq : semiFlatPotential τ = fun p : ℂ × ℂ => c p.1 * p.2.im ^ 2 := by
    funext p
    simp only [semiFlatPotential, c]
    ring
  have hF_smooth : ContDiffOn ℝ ∞ (semiFlatPotential τ) (U ×ˢ Set.univ) := by
    rw [hF_eq]
    have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1) (U ×ˢ Set.univ) :=
      hc_smooth.comp contDiffOn_fst (fun p hp => hp.1)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => p.2.im ^ 2) (U ×ˢ Set.univ) :=
      (Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_snd).pow 2
    exact h1.mul h2
  have hF_at : ContDiffAt ℝ ∞ (semiFlatPotential τ) (s, z) :=
    hF_smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (semiFlatPotential τ)) (s, z) :=
    (hF_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hH_inr : ∀ w₁ w₂ : ℂ,
      fderiv ℝ (fderiv ℝ (semiFlatPotential τ)) (s, z) (0, w₁) (0, w₂) =
        2 * c s * w₁.im * w₂.im := by
    intro w₁ w₂
    rw [sndFDeriv_apply_eq hdf_diff (0, w₁) (0, w₂)]
    have hev : (fun q => fderiv ℝ (semiFlatPotential τ) q (0, w₂)) =ᶠ[𝓝 (s, z)]
        (fun q => 2 * c q.1 * q.2.im * w₂.im) := by
      filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩] with q hq
      rw [hF_eq]
      exact fderiv_semiFlat_inr ((hc_smooth.contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by simp))
    rw [hev.fderiv_eq]
    have hdiff_rhs : DifferentiableAt ℝ (fun q : ℂ × ℂ => 2 * c q.1 * q.2.im * w₂.im) (s, z) := by
      have h1 : DifferentiableAt ℝ (fun q : ℂ × ℂ => c q.1) (s, z) :=
        DifferentiableAt.comp (g := c) (f := Prod.fst) (s, z)
          ((hc_smooth.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp))
          differentiableAt_fst
      have h2 : DifferentiableAt ℝ (fun q : ℂ × ℂ => q.2.im) (s, z) :=
        Complex.imCLM.differentiableAt.comp (s, z) differentiableAt_snd
      exact ((h1.const_mul 2).mul h2).mul_const w₂.im
    rw [fderiv_inr_apply hdiff_rhs]
    have hlin : HasFDerivAt (fun z' : ℂ => 2 * c s * z'.im * w₂.im)
        ((2 * c s * w₂.im) • Complex.imCLM) z := by
      convert Complex.imCLM.hasFDerivAt.const_mul (2 * c s * w₂.im) using 1
      · funext z'; simp [Complex.imCLM_apply]; ring
    rw [hlin.fderiv]
    simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have h10 : Complex.I • ((0 : ℂ), (1 : ℂ)) = (0, Complex.I) := by simp
  simp only [ddcForm11, wirtingerLevi2D, h10]
  rw [hH_inr 1 1, hH_inr Complex.I Complex.I, hH_inr 1 Complex.I, hH_inr Complex.I 1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him_ne : ((τ s).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hτ_im s hs))
  simp only [Complex.one_im, Complex.I_im, mul_zero, mul_one, zero_add, sub_self,
    Complex.ofReal_zero, add_zero, c]
  push_cast
  field_simp [hpi, him_ne]
  ring

/-- Lattice shift identity for `semiFlatPotential τ`. -/
lemma semiFlatPotential_lattice_shift {τ : ℂ → ℂ} {s : ℂ} (hτ_im : 0 < (τ s).im)
    (k₁ k₂ : ℤ) (z : ℂ) :
    semiFlatPotential τ (s, z + (k₁ : ℂ) + (k₂ : ℂ) * τ s) - semiFlatPotential τ (s, z) =
      4 * Real.pi * (k₂ : ℝ) * z.im + 2 * Real.pi * (k₂ : ℝ) ^ 2 * (τ s).im := by
  have him_ne : (τ s).im ≠ 0 := ne_of_gt hτ_im
  simp only [semiFlatPotential, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im,
    Complex.intCast_re, zero_mul]
  field_simp [him_ne]
  ring

/-- Second real derivative of `p ↦ (f p.1).im` for holomorphic `f : ℂ → ℂ`. -/
private lemma sndFDeriv_holo_im_fst {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {s : ℂ} (hs : s ∈ U) (z : ℂ) (u v : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ => (f p.1).im)) (s, z) u v =
      (deriv (deriv f) s * u.1 * v.1).im := by
  have hf_c : ContDiffOn ℂ ∞ f U := hf.contDiffOn hU
  have hf_r : ContDiffOn ℝ ∞ f U := hf_c.restrict_scalars ℝ
  have hG_smooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (f p.1).im) (U ×ˢ Set.univ) :=
    Complex.imCLM.contDiff.comp_contDiffOn (hf_r.comp contDiffOn_fst (fun p hp => hp.1))
  have hG_at : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (f p.1).im) (s, z) :=
    hG_smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (fun p : ℂ × ℂ => (f p.1).im)) (s, z) :=
    (hG_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [sndFDeriv_apply_eq hdf_diff u v]
  have hfirst : ∀ q : ℂ × ℂ, q.1 ∈ U →
      fderiv ℝ (fun p : ℂ × ℂ => (f p.1).im) q v = (deriv f q.1 * v.1).im := by
    intro q hq
    have hfq : HasDerivAt f (deriv f q.1) q.1 := (hf.differentiableAt (hU.mem_nhds hq)).hasDerivAt
    have hfq_r : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv f q.1)).restrictScalars ℝ) q.1 :=
      hfq.hasFDerivAt.restrictScalars ℝ
    have hcomp : HasFDerivAt (fun p : ℂ × ℂ => (f p.1).im)
        (Complex.imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv f q.1)).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q :=
      Complex.imCLM.hasFDerivAt.comp q (hfq_r.comp q hasFDerivAt_fst)
    rw [hcomp.fderiv]
    simp [mul_comm]
  have hev : (fun q : ℂ × ℂ => fderiv ℝ (fun p : ℂ × ℂ => (f p.1).im) q v) =ᶠ[𝓝 (s, z)]
      (fun q : ℂ × ℂ => (deriv f q.1 * v.1).im) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩] with q hq
    exact hfirst q hq.1
  rw [hev.fderiv_eq]
  have hdf_holo : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hds : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    (hdf_holo.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have hds_r : HasFDerivAt (fun q : ℂ × ℂ => deriv f q.1 * v.1)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv f) s * v.1)).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)) (s, z) := by
    have hm : HasDerivAt (fun s' : ℂ => deriv f s' * v.1) (deriv (deriv f) s * v.1) s :=
      hds.mul_const v.1
    exact HasFDerivAt.comp (g := fun s' : ℂ => deriv f s' * v.1) (f := Prod.fst)
      (s, z) (hm.hasFDerivAt.restrictScalars ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
  have hcomp2 : HasFDerivAt (fun q : ℂ × ℂ => (deriv f q.1 * v.1).im)
      (Complex.imCLM.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv f) s * v.1)).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ))) (s, z) :=
    Complex.imCLM.hasFDerivAt.comp (s, z) hds_r
  rw [hcomp2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, Complex.imCLM_apply]
  congr 1
  ring

/-- `wirtingerLevi2D` of the pluriharmonic shift `4π k₂ Im z + 2π k₂² Im τ(s)` vanishes. -/
lemma wirtingerLevi2D_lattice_shift_zero {U : Set ℂ} {τ : ℂ → ℂ}
    (hU : IsOpen U) (hτ : DifferentiableOn ℂ τ U) (hτ_im : ∀ s ∈ U, 0 < (τ s).im)
    (k₁ k₂ : ℤ) {s : ℂ} (hs : s ∈ U) (z : ℂ) (u v : ℂ × ℂ) :
    wirtingerLevi2D
      (fun p : ℂ × ℂ =>
        semiFlatPotential τ (p.1, p.2 + (k₁ : ℂ) + (k₂ : ℂ) * τ p.1) - semiFlatPotential τ p)
      (s, z) u v = 0 := by
  let a : ℝ := 4 * Real.pi * (k₂ : ℝ)
  let b : ℝ := 2 * Real.pi * (k₂ : ℝ) ^ 2
  let G : ℂ × ℂ → ℝ := fun p => a * p.2.im + b * (τ p.1).im
  have hev : (fun p : ℂ × ℂ =>
      semiFlatPotential τ (p.1, p.2 + (k₁ : ℂ) + (k₂ : ℂ) * τ p.1) - semiFlatPotential τ p)
      =ᶠ[𝓝 (s, z)] G := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩] with p hp
    exact semiFlatPotential_lattice_shift (hτ_im p.1 hp.1) k₁ k₂ p.2
  have hH_eq : fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ =>
      semiFlatPotential τ (p.1, p.2 + (k₁ : ℂ) + (k₂ : ℂ) * τ p.1) - semiFlatPotential τ p)) (s, z) =
      fderiv ℝ (fderiv ℝ G) (s, z) :=
    (hev.fderiv).fderiv_eq
  have hτ_c : ContDiffOn ℂ ∞ τ U := hτ.contDiffOn hU
  have hτ_r : ContDiffOn ℝ ∞ τ U := hτ_c.restrict_scalars ℝ
  have h2_smooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (τ p.1).im) (U ×ˢ Set.univ) :=
    Complex.imCLM.contDiff.comp_contDiffOn (hτ_r.comp contDiffOn_fst (fun p hp => hp.1))
  have h2_at : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (τ p.1).im) (s, z) :=
    h2_smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩)
  have hlin : ∀ p : ℂ × ℂ, p.1 ∈ U →
      fderiv ℝ G p =
        (a • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) +
        b • fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im) p := by
    intro p hp
    have hL : HasFDerivAt (fun q : ℂ × ℂ => a * q.2.im)
        (a • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.const_mul a
    have hR : HasFDerivAt (fun q : ℂ × ℂ => b * (τ q.1).im)
        (b • fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im) p) p := by
      have hd := (h2_smooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ p.2⟩)).differentiableAt
        (by simp)
      exact hd.hasFDerivAt.const_mul b
    exact (hL.add hR).fderiv
  have hev_df : fderiv ℝ G =ᶠ[𝓝 (s, z)]
      (fun p => (a • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) +
        b • fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im) p) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩] with p hp
    exact hlin p hp.1
  have hG_snd : fderiv ℝ (fderiv ℝ G) (s, z) =
      b • fderiv ℝ (fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im)) (s, z) := by
    rw [hev_df.fderiv_eq]
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im)) (s, z) :=
      (h2_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h : HasFDerivAt
        (fun p : ℂ × ℂ => (a • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) +
          b • fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im) p)
        (0 + b • fderiv ℝ (fderiv ℝ (fun q : ℂ × ℂ => (τ q.1).im)) (s, z)) (s, z) :=
      (hasFDerivAt_const (a • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (s, z)).add
        (hdiff2.hasFDerivAt.const_smul b)
    rw [h.fderiv, zero_add]
  have hH_val : ∀ w₁ w₂ : ℂ × ℂ,
      fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ =>
        semiFlatPotential τ (p.1, p.2 + (k₁ : ℂ) + (k₂ : ℂ) * τ p.1) - semiFlatPotential τ p))
        (s, z) w₁ w₂ = b * (deriv (deriv τ) s * w₁.1 * w₂.1).im := by
    intro w₁ w₂
    rw [hH_eq, hG_snd]
    simp only [smul_apply, smul_eq_mul]
    rw [sndFDeriv_holo_im_fst hU hτ hs z w₁ w₂]
  simp only [wirtingerLevi2D]
  rw [hH_val u v, hH_val (Complex.I • u) (Complex.I • v),
    hH_val u (Complex.I • v), hH_val (Complex.I • u) v]
  have h1 : (deriv (deriv τ) s * (Complex.I • u).1 * (Complex.I • v).1).im =
      -(deriv (deriv τ) s * u.1 * v.1).im := by
    have heq : deriv (deriv τ) s * (Complex.I • u).1 * (Complex.I • v).1 =
        -(deriv (deriv τ) s * u.1 * v.1) := by
      simp only [Prod.smul_fst, smul_eq_mul]
      calc deriv (deriv τ) s * (Complex.I * u.1) * (Complex.I * v.1)
          = (Complex.I * Complex.I) * (deriv (deriv τ) s * u.1 * v.1) := by ring
        _ = -(deriv (deriv τ) s * u.1 * v.1) := by rw [Complex.I_mul_I]; ring
    rw [heq, Complex.neg_im]
  have h2 : deriv (deriv τ) s * u.1 * (Complex.I • v).1 =
      deriv (deriv τ) s * (Complex.I • u).1 * v.1 := by
    simp only [Prod.smul_fst, smul_eq_mul]
    ring
  rw [h1, h2]
  simp only [mul_neg, add_neg_cancel, sub_self, Complex.ofReal_zero, mul_zero, add_zero]

end WirtingerHelpers

section PotentialAndCurrent

/-- Identification of `2π m² (Im t(s))² / Im τ(s)` with `dynamicalPotentialV m μ q s`. -/
lemma semiFlat_limit_eq_dynamicalPotentialV {m : ℕ} {τ t μ q : ℂ → ℂ} {s : ℂ}
    (hs_ne : s ≠ 0) (hτ_im : 0 < (τ s).im)
    (hq : q s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ s))
    (hμ : μ s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t s)) :
    2 * Real.pi * (m : ℝ) ^ 2 * (t s).im ^ 2 / (τ s).im = dynamicalPotentialV m μ q s := by
  rw [dynamicalPotentialV_ne_zero m μ q hs_ne]
  have hq_norm : ‖q s‖ = Real.exp (-2 * Real.pi * (τ s).im) := by
    rw [hq, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hμ_norm : ‖μ s‖ = Real.exp (-2 * Real.pi * (t s).im) := by
    rw [hμ, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hlog_q : Real.log (‖q s‖⁻¹) = 2 * Real.pi * (τ s).im := by
    rw [hq_norm, ← Real.exp_neg, Real.log_exp]
    ring
  have hlog_μ : Real.log ‖μ s‖ = -2 * Real.pi * (t s).im := by
    rw [hμ_norm, Real.log_exp]
  rw [hlog_q, hlog_μ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have him : (τ s).im ≠ 0 := ne_of_gt hτ_im
  field_simp [hpi, him]

/-- Local uniform convergence `(n + 1)⁻² Ψ(s, z - (n + 1) m t(s)) → v(s)` on compact `K ⊆ U × ℂ`. -/
lemma tendstoUniformlyOn_semiFlatPotential {U : Set ℂ} {m : ℕ} {τ t μ q : ℂ → ℂ}
    (hτ : DifferentiableOn ℂ τ U) (ht : DifferentiableOn ℂ t U)
    (hdata : ∀ s ∈ U, s ≠ 0 ∧ 0 < (τ s).im ∧
      q s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ s) ∧
      μ s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t s))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKU : K ⊆ U ×ˢ Set.univ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) =>
        (1 / ((n + 1 : ℝ) ^ 2)) *
          semiFlatPotential τ (p.1, p.2 - ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t p.1))
      (fun p : ℂ × ℂ => dynamicalPotentialV m μ q p.1) atTop K := by
  let A : ℂ × ℂ → ℝ := fun p => -4 * Real.pi * (m : ℝ) * p.2.im * (t p.1).im / (τ p.1).im
  let B : ℂ × ℂ → ℝ := fun p => 2 * Real.pi * p.2.im ^ 2 / (τ p.1).im
  have hτ_cont : ContinuousOn (fun p : ℂ × ℂ => (τ p.1).im) K :=
    (Complex.continuous_im.comp_continuousOn (hτ.continuousOn.comp continuousOn_fst (fun p hp => (hKU hp).1)))
  have ht_cont : ContinuousOn (fun p : ℂ × ℂ => (t p.1).im) K :=
    (Complex.continuous_im.comp_continuousOn (ht.continuousOn.comp continuousOn_fst (fun p hp => (hKU hp).1)))
  have hz_cont : ContinuousOn (fun p : ℂ × ℂ => p.2.im) K :=
    Complex.continuous_im.comp_continuousOn continuousOn_snd
  have hτ_ne : ∀ p ∈ K, (τ p.1).im ≠ 0 := fun p hp => ne_of_gt (hdata p.1 (hKU hp).1).2.1
  have hA_cont : ContinuousOn (fun p => |A p|) K := by
    refine ContinuousOn.abs ?_
    exact (((continuousOn_const.mul hz_cont).mul ht_cont).div hτ_cont hτ_ne)
  have hB_cont : ContinuousOn (fun p => |B p|) K := by
    refine ContinuousOn.abs ?_
    exact ((continuousOn_const.mul (hz_cont.pow 2)).div hτ_cont hτ_ne)
  obtain ⟨M_A, hM_A⟩ := hK.exists_bound_of_continuousOn hA_cont
  obtain ⟨M_B, hM_B⟩ := hK.exists_bound_of_continuousOn hB_cont
  let M : ℝ := max M_A 0 + max M_B 0
  have hM_nonneg : 0 ≤ M := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp => ?_⟩
  have hdata_p := hdata p.1 (hKU hp).1
  have hv_eq := semiFlat_limit_eq_dynamicalPotentialV (m := m) hdata_p.1 hdata_p.2.1
    hdata_p.2.2.1 hdata_p.2.2.2
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiff :
      (1 / ((n + 1 : ℝ) ^ 2)) *
        semiFlatPotential τ (p.1, p.2 - ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t p.1) -
        dynamicalPotentialV m μ q p.1 =
      A p / (n + 1 : ℝ) + B p / ((n + 1 : ℝ) ^ 2) := by
    rw [← hv_eq]
    have him_shift : (p.2 - ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t p.1).im =
        p.2.im - (n + 1 : ℝ) * (m : ℝ) * (t p.1).im := by
      have hprod : ((n + 1 : ℕ) : ℂ) * (m : ℂ) = (((n + 1 : ℝ) * (m : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hprod, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [semiFlatPotential, A, B, him_shift]
    have him_ne : (τ p.1).im ≠ 0 := ne_of_gt hdata_p.2.1
    have hn_ne : (n + 1 : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [him_ne, hn_ne]
    ring
  rw [Real.dist_eq, abs_sub_comm, hdiff]
  have hA_le : |A p| ≤ max M_A 0 := le_trans (by simpa using hM_A p hp) (le_max_left _ _)
  have hB_le : |B p| ≤ max M_B 0 := le_trans (by simpa using hM_B p hp) (le_max_left _ _)
  have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have hsq_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  calc |A p / (n + 1 : ℝ) + B p / ((n + 1 : ℝ) ^ 2)|
      ≤ |A p / (n + 1 : ℝ)| + |B p / ((n + 1 : ℝ) ^ 2)| := abs_add_le _ _
    _ = |A p| / (n + 1 : ℝ) + |B p| / ((n + 1 : ℝ) ^ 2) := by
        rw [abs_div (A p), abs_div (B p), abs_of_pos hn_pos, abs_of_pos (sq_pos_of_pos hn_pos)]
    _ ≤ max M_A 0 / (n + 1 : ℝ) + max M_B 0 / (n + 1 : ℝ) := by
        gcongr
    _ = M / (n + 1 : ℝ) := by simp only [M, add_div]
    _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hN_lt : M / ε < (n + 1 : ℝ) := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have := (div_lt_iff₀ hε).mp hN_lt
        linarith

/-- Uniform boundedness of a continuous function on `ℂ × ℂ` supported in `‖p.2‖ ≤ R`
over any vertical strip `K ×ˢ Set.univ` with compact `K`. -/
private lemma exists_bound_on_strip {f : ℂ × ℂ → ℂ} {K : Set ℂ} {R : ℝ}
    (hf : Continuous f) (hK : IsCompact K) (hsupp : ∀ p : ℂ × ℂ, ‖p.2‖ > R → f p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K ×ˢ (Set.univ : Set ℂ), ‖f p‖ ≤ M := by
  have hcomp : IsCompact (K ×ˢ Metric.closedBall (0 : ℂ) (max R 0)) :=
    hK.prod (isCompact_closedBall 0 (max R 0))
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun p hp => ?_⟩
  by_cases hR : ‖p.2‖ > R
  · rw [hsupp p hR, norm_zero]
    exact le_max_right _ _
  · push Not at hR
    have hmem : p ∈ K ×ˢ Metric.closedBall (0 : ℂ) (max R 0) :=
      ⟨hp.1, by simp [Metric.mem_closedBall, dist_zero_right, le_trans hR (le_max_left R 0)]⟩
    exact le_trans (hM₀ p hmem) (le_max_left _ _)

/-- Current convergence `(n + 1)⁻² ∫_{K × D} wedgeDensity22 η (pullbackShear11 g_n Θ) → 0`. -/
lemma tendsto_current_shear_zero {U : Set ℂ} {m : ℕ} {τ t : ℂ → ℂ}
    (hU : IsOpen U) (hτ : DifferentiableOn ℂ τ U) (ht : DifferentiableOn ℂ t U)
    {η Θ : CoreForm11} {K D : Set ℂ} {k₁ k₂ : ℕ → ℤ} {C_lat : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hD : IsCompact D) (hC_lat : 0 ≤ C_lat)
    (hη_zz : ∀ p ∈ K ×ˢ Set.univ, η.zz p = 0)
    (hη_ss : ContinuousOn η.ss (U ×ˢ Set.univ))
    (hη_sz : ContinuousOn η.sz (U ×ˢ Set.univ))
    (hη_zs : ContinuousOn η.zs (U ×ˢ Set.univ))
    (hΘ_sz : Continuous Θ.sz) (hΘ_zs : Continuous Θ.zs) (hΘ_zz : Continuous Θ.zz)
    (hΘ_supp : ∃ R : ℝ, ∀ p : ℂ × ℂ, ‖p.2‖ > R →
      Θ.ss p = 0 ∧ Θ.sz p = 0 ∧ Θ.zs p = 0 ∧ Θ.zz p = 0)
    (hk : ∀ n : ℕ, (|(k₁ n : ℝ)| ≤ C_lat * (n + 1 : ℝ)) ∧ (|(k₂ n : ℝ)| ≤ C_lat * (n + 1 : ℝ))) :
    Tendsto (fun n : ℕ =>
      let g_n : ℂ → ℂ := fun s =>
        ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s
      ((1 / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) *
        ∫ p in K ×ˢ D, wedgeDensity22 η (pullbackShear11 g_n Θ) p) atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨R, hR⟩ := hΘ_supp
  -- Bounds for η on K ×ˢ D
  have hKD : IsCompact (K ×ˢ D) := hK.prod hD
  have hKD_sub : K ×ˢ D ⊆ U ×ˢ Set.univ := fun p hp => ⟨hKU hp.1, mem_univ p.2⟩
  obtain ⟨M_ηss, hM_ηss⟩ := hKD.exists_bound_of_continuousOn (hη_ss.mono hKD_sub)
  obtain ⟨M_ηsz, hM_ηsz⟩ := hKD.exists_bound_of_continuousOn (hη_sz.mono hKD_sub)
  obtain ⟨M_ηzs, hM_ηzs⟩ := hKD.exists_bound_of_continuousOn (hη_zs.mono hKD_sub)
  let M_η : ℝ := max (max M_ηss M_ηsz) (max M_ηzs 0)
  have hM_η_nonneg : 0 ≤ M_η := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Bounds for Θ on K ×ˢ Set.univ
  obtain ⟨M_Θsz, hM_Θsz0, hM_Θsz⟩ :=
    exists_bound_on_strip hΘ_sz hK (fun p hp => (hR p hp).2.1)
  obtain ⟨M_Θzs, hM_Θzs0, hM_Θzs⟩ :=
    exists_bound_on_strip hΘ_zs hK (fun p hp => (hR p hp).2.2.1)
  obtain ⟨M_Θzz, hM_Θzz0, hM_Θzz⟩ :=
    exists_bound_on_strip hΘ_zz hK (fun p hp => (hR p hp).2.2.2)
  let M_Θ : ℝ := max (max M_Θsz M_Θzs) M_Θzz
  have hM_Θ_nonneg : 0 ≤ M_Θ := le_trans hM_Θzz0 (le_max_right _ _)
  -- Bounds for deriv t and deriv τ on K
  have hdt_cont : ContinuousOn (deriv t) K := ((ht.deriv hU).continuousOn).mono hKU
  have hdτ_cont : ContinuousOn (deriv τ) K := ((hτ.deriv hU).continuousOn).mono hKU
  obtain ⟨M_dt, hM_dt⟩ := hK.exists_bound_of_continuousOn hdt_cont
  obtain ⟨M_dτ, hM_dτ⟩ := hK.exists_bound_of_continuousOn hdτ_cont
  let M_d : ℝ := max (max M_dt M_dτ) 0
  have hM_d_nonneg : 0 ≤ M_d := le_max_right _ _
  -- Linear bound on ‖deriv g_n s‖ for s ∈ K
  have hdg_bound : ∀ (n : ℕ) (s : ℂ), s ∈ K →
      ‖deriv (fun s' => ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s' - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s') s‖ ≤
        ((m : ℝ) + C_lat) * M_d * (n + 1 : ℝ) := by
    intro n s hs
    have hts : DifferentiableAt ℂ t s := ht.differentiableAt (hU.mem_nhds (hKU hs))
    have hτs : DifferentiableAt ℂ τ s := hτ.differentiableAt (hU.mem_nhds (hKU hs))
    have hd : HasDerivAt
        (fun s' => ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s' - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s')
        (((n + 1 : ℕ) : ℂ) * (m : ℂ) * deriv t s - (k₂ n : ℂ) * deriv τ s) s := by
      have h1 := (hts.hasDerivAt.const_mul (((n + 1 : ℕ) : ℂ) * (m : ℂ))).sub_const (k₁ n : ℂ)
      have h2 := hτs.hasDerivAt.const_mul (k₂ n : ℂ)
      convert h1.sub h2 using 1
    rw [hd.deriv]
    have hk2 : ‖(k₂ n : ℂ)‖ ≤ C_lat * (n + 1 : ℝ) := by
      simpa [Complex.norm_intCast] using (hk n).2
    have hdt_le : ‖deriv t s‖ ≤ M_d :=
      le_trans (le_trans (hM_dt s hs) (le_max_left _ _)) (le_max_left _ _)
    have hdτ_le : ‖deriv τ s‖ ≤ M_d :=
      le_trans (le_trans (hM_dτ s hs) (le_max_right _ _)) (le_max_left _ _)
    calc ‖((n + 1 : ℕ) : ℂ) * (m : ℂ) * deriv t s - (k₂ n : ℂ) * deriv τ s‖
        ≤ ‖((n + 1 : ℕ) : ℂ) * (m : ℂ) * deriv t s‖ + ‖(k₂ n : ℂ) * deriv τ s‖ := norm_sub_le _ _
      _ = (n + 1 : ℝ) * (m : ℝ) * ‖deriv t s‖ + ‖(k₂ n : ℂ)‖ * ‖deriv τ s‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          push_cast
          ring
      _ ≤ (n + 1 : ℝ) * (m : ℝ) * M_d + (C_lat * (n + 1 : ℝ)) * M_d := by
          gcongr
      _ = ((m : ℝ) + C_lat) * M_d * (n + 1 : ℝ) := by ring
  -- Pointwise bound on wedgeDensity22 η (pullbackShear11 g_n Θ) p for p ∈ K ×ˢ D
  let C₀ : ℝ := M_η * M_Θ * (3 + 2 * ((m : ℝ) + C_lat) * M_d)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hpt_bound : ∀ (n : ℕ) (p : ℂ × ℂ), p ∈ K ×ˢ D →
      let g_n : ℂ → ℂ := fun s =>
        ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s
      ‖wedgeDensity22 η (pullbackShear11 g_n Θ) p‖ ≤ C₀ * (n + 1 : ℝ) := by
    intro n p hp
    dsimp only
    let g_n : ℂ → ℂ := fun s =>
      ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s
    have hzz : η.zz p = 0 := hη_zz p ⟨hp.1, mem_univ p.2⟩
    have hq_mem : (p.1, p.2 + g_n p.1) ∈ K ×ˢ (Set.univ : Set ℂ) := ⟨hp.1, mem_univ _⟩
    have hηss_le : ‖η.ss p‖ ≤ M_η :=
      le_trans (le_trans (hM_ηss p hp) (le_max_left _ _)) (le_max_left _ _)
    have hηsz_le : ‖η.sz p‖ ≤ M_η :=
      le_trans (le_trans (hM_ηsz p hp) (le_max_right _ _)) (le_max_left _ _)
    have hηzs_le : ‖η.zs p‖ ≤ M_η :=
      le_trans (hM_ηzs p hp) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hΘsz_le : ‖Θ.sz (p.1, p.2 + g_n p.1)‖ ≤ M_Θ :=
      le_trans (le_trans (hM_Θsz _ hq_mem) (le_max_left _ _)) (le_max_left _ _)
    have hΘzs_le : ‖Θ.zs (p.1, p.2 + g_n p.1)‖ ≤ M_Θ :=
      le_trans (le_trans (hM_Θzs _ hq_mem) (le_max_right _ _)) (le_max_left _ _)
    have hΘzz_le : ‖Θ.zz (p.1, p.2 + g_n p.1)‖ ≤ M_Θ :=
      le_trans (hM_Θzz _ hq_mem) (le_max_right _ _)
    have hlam_le : ‖deriv g_n p.1‖ ≤ ((m : ℝ) + C_lat) * M_d * (n + 1 : ℝ) :=
      hdg_bound n p.1 hp.1
    have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
    simp only [wedgeDensity22, pullbackShear11, hzz, zero_mul, add_zero]
    have hstep1 :
        ‖η.ss p * Θ.zz (p.1, p.2 + g_n p.1) -
          η.sz p * (Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)) -
          η.zs p * (Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1))‖ ≤
        ‖η.ss p * Θ.zz (p.1, p.2 + g_n p.1)‖ +
          ‖η.sz p * (Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1))‖ +
          ‖η.zs p * (Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1))‖ := by
      linarith [norm_sub_le (η.ss p * Θ.zz (p.1, p.2 + g_n p.1) -
          η.sz p * (Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)))
          (η.zs p * (Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1))),
        norm_sub_le (η.ss p * Θ.zz (p.1, p.2 + g_n p.1))
          (η.sz p * (Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)))]
    have ht1 : ‖η.ss p * Θ.zz (p.1, p.2 + g_n p.1)‖ ≤ M_η * M_Θ * (n + 1 : ℝ) := by
      rw [norm_mul]
      calc ‖η.ss p‖ * ‖Θ.zz (p.1, p.2 + g_n p.1)‖
          ≤ M_η * M_Θ := by gcongr
        _ ≤ M_η * M_Θ * (n + 1 : ℝ) := le_mul_of_one_le_right (mul_nonneg hM_η_nonneg hM_Θ_nonneg) h1_le
    have ht2 :
        ‖η.sz p * (Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1))‖ ≤
          M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by
      rw [norm_mul]
      have hinner :
          ‖Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)‖ ≤
            M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by
        calc ‖Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)‖
            ≤ ‖Θ.zs (p.1, p.2 + g_n p.1)‖ + ‖starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)‖ :=
              norm_add_le _ _
          _ = ‖Θ.zs (p.1, p.2 + g_n p.1)‖ + ‖deriv g_n p.1‖ * ‖Θ.zz (p.1, p.2 + g_n p.1)‖ := by
              rw [norm_mul, Complex.norm_conj]
          _ ≤ M_Θ * (n + 1 : ℝ) + (((m : ℝ) + C_lat) * M_d * (n + 1 : ℝ)) * M_Θ := by
              gcongr
              exact le_trans hΘzs_le (le_mul_of_one_le_right hM_Θ_nonneg h1_le)
          _ = M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by ring
      calc ‖η.sz p‖ * ‖Θ.zs (p.1, p.2 + g_n p.1) + starRingEnd ℂ (deriv g_n p.1) * Θ.zz (p.1, p.2 + g_n p.1)‖
          ≤ M_η * (M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ)) := by gcongr
        _ = M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by ring
    have ht3 :
        ‖η.zs p * (Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1))‖ ≤
          M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by
      rw [norm_mul]
      have hinner :
          ‖Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1)‖ ≤
            M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by
        calc ‖Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1)‖
            ≤ ‖Θ.sz (p.1, p.2 + g_n p.1)‖ + ‖deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1)‖ :=
              norm_add_le _ _
          _ = ‖Θ.sz (p.1, p.2 + g_n p.1)‖ + ‖deriv g_n p.1‖ * ‖Θ.zz (p.1, p.2 + g_n p.1)‖ := by
              rw [norm_mul]
          _ ≤ M_Θ * (n + 1 : ℝ) + (((m : ℝ) + C_lat) * M_d * (n + 1 : ℝ)) * M_Θ := by
              gcongr
              exact le_trans hΘsz_le (le_mul_of_one_le_right hM_Θ_nonneg h1_le)
          _ = M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by ring
      calc ‖η.zs p‖ * ‖Θ.sz (p.1, p.2 + g_n p.1) + deriv g_n p.1 * Θ.zz (p.1, p.2 + g_n p.1)‖
          ≤ M_η * (M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ)) := by gcongr
        _ = M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by ring
    calc _ ≤ M_η * M_Θ * (n + 1 : ℝ) +
              M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) +
              M_η * M_Θ * (1 + ((m : ℝ) + C_lat) * M_d) * (n + 1 : ℝ) := by linarith
      _ = C₀ * (n + 1 : ℝ) := by simp only [C₀]; ring
  -- Integral bound and squeeze to 0
  have hvol_lt : volume (K ×ˢ D) < ⊤ := hKD.measure_lt_top
  let C_tot : ℝ := C₀ * volume.real (K ×ˢ D)
  have hC_tot_nonneg : 0 ≤ C_tot := mul_nonneg hC₀_nonneg ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C_tot / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let g_n : ℂ → ℂ := fun s =>
    ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s
  have hint_le :
      ‖∫ p in K ×ˢ D, wedgeDensity22 η (pullbackShear11 g_n Θ) p‖ ≤
        (C₀ * (n + 1 : ℝ)) * volume.real (K ×ˢ D) :=
    norm_setIntegral_le_of_norm_le_const hvol_lt (fun p hp => hpt_bound n p hp)
  have hnorm_le :
      ‖((1 / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) *
        ∫ p in K ×ˢ D, wedgeDensity22 η (pullbackShear11 g_n Θ) p‖ ≤
      C_tot / (n + 1 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / (n + 1 : ℝ) ^ 2) * ‖∫ p in K ×ˢ D, wedgeDensity22 η (pullbackShear11 g_n Θ) p‖
        ≤ (1 / (n + 1 : ℝ) ^ 2) * ((C₀ * (n + 1 : ℝ)) * volume.real (K ×ˢ D)) := by gcongr
      _ = C_tot / (n + 1 : ℝ) := by
          have hn_ne : (n + 1 : ℝ) ≠ 0 := ne_of_gt hn_pos
          simp only [C_tot]
          field_simp [hn_ne]
  have hlt : C_tot / (n + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hN_lt : C_tot / ε < (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have := (div_lt_iff₀ hε).mp hN_lt
    linarith
  exact lt_of_le_of_lt hnorm_le hlt

end PotentialAndCurrent

/-- Main theorem of `SemiFlatCurrent.lean`: proof of `SemiFlatCurrentConvergenceStepProp`. -/
theorem semiFlatCurrentConvergenceStep_proof : SemiFlatCurrentConvergenceStepProp := by
  intro U m τ t μ q hU hτ ht hdata
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs z
    exact ddcForm11_semiFlatPotential_zz hU hτ (fun s' hs' => (hdata s' hs').2.1) hs z
  · intro k₁ k₂ s hs z
    exact semiFlatPotential_lattice_shift (hdata s hs).2.1 k₁ k₂ z
  · intro k₁ k₂ s hs z
    have hτ_im : ∀ s' ∈ U, 0 < (τ s').im := fun s' hs' => (hdata s' hs').2.1
    exact ⟨wirtingerLevi2D_lattice_shift_zero hU hτ hτ_im k₁ k₂ hs z (1, 0) (1, 0),
      wirtingerLevi2D_lattice_shift_zero hU hτ hτ_im k₁ k₂ hs z (1, 0) (0, 1),
      wirtingerLevi2D_lattice_shift_zero hU hτ hτ_im k₁ k₂ hs z (0, 1) (1, 0),
      wirtingerLevi2D_lattice_shift_zero hU hτ hτ_im k₁ k₂ hs z (0, 1) (0, 1)⟩
  · intro s hs
    have hd := hdata s hs
    exact semiFlat_limit_eq_dynamicalPotentialV hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  · intro K hK hKU
    exact tendstoUniformlyOn_semiFlatPotential hτ ht hdata hK hKU
  · intro η Θ K D k₁ k₂ C_lat hK hKU hD hC_lat hη_zz hη_ss hη_sz hη_zs _ hΘ_sz hΘ_zs hΘ_zz
      hΘ_supp hk
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [wedgeDensity22_ss_basis]
      exact hη_zz p hp
    · exact tendsto_current_shear_zero hU hτ ht hK hKU hD hC_lat hη_zz hη_ss hη_sz hη_zs
        hΘ_sz hΘ_zs hΘ_zz hΘ_supp hk

end ArchimedeanHeightPairing.NonHolder.AppendixC
