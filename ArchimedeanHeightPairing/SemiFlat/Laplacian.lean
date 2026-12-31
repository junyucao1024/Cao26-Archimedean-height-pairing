module

public import ArchimedeanHeightPairing.SemiFlat.Second
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-!
# The Laplacian of the semi-flat potential
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat


open InnerProductSpace Lelong ArchimedeanHeightPairing.LocalGeometry.TestFunction Betti

variable {s : ℂ} {f g : ℂ → ℝ} {τ t : ℂ → ℂ}

theorem dd_eq_zero : dd f s = 0 ↔ Laplacian.laplacian f s = 0 := by
  rw [dd,minusDDC,levi,laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply,second,Real.pi_ne_zero]
  constructor <;> intro h <;> linarith

theorem harmonic {S : Set ℂ} (hS : IsOpen S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ f z ∧ dd f z = 0) : HarmonicOnNhd f S := by
  intro z hz
  refine ⟨(hf _ hz).1.of_le (by simp),?_⟩
  filter_upwards [hS.eventually_mem hz] with w hw
  exact dd_eq_zero.mp (hf _ hw).2

theorem im_smooth (ht : AnalyticAt ℂ t s) :
    ContDiffAt ℝ ∞ (fun w => (t w).im) s :=
  Complex.imCLM.contDiff.contDiffAt.comp s
    ((ht.contDiffAt (n := ∞)).restrict_scalars ℝ)

theorem im_dd (ht : AnalyticAt ℂ t s) : dd (fun w => (t w).im) s = 0 :=
  dd_eq_zero.mpr ht.harmonicAt_im.2.eq_of_nhds

theorem im_dir (ht : AnalyticAt ℂ t s) (v : ℂ) :
    dir v (fun w => (t w).im) s = (v * deriv t s).im := by
  have h := Complex.imCLM.hasFDerivAt.comp s
    (ht.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (Complex.imCLM ∘ t) s v = _
  rw [h.fderiv]
  rfl

theorem critical (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) (hz : f s = 0)
    (v : ℂ) : second (fun w => f w * f w * g w) s v = 2 * dir v f s ^ 2 * g s := by
  let F := fun w => f w * f w * g w
  have smooth : ContDiffAt ℝ ∞ F s := (hf.mul hf).mul hg
  have hder {u : ℂ → ℝ} (h : ContDiffAt ℝ ∞ u s) :
      DifferentiableAt ℝ (dir v u) s :=
    ((h.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hF := ((smooth.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : second F s v = dir v (dir v F) s := by
    have he := hF.clm_apply (hasFDerivAt_const v s)
    rw [dir,show fderiv ℝ (dir v F) s = _ from he.fderiv]
    simp [second]
  have he : dir v F =ᶠ[𝓝 s] fun w =>
      f w * f w * dir v g w + g w * (f w * dir v f w + f w * dir v f w) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with z hf' hg'
    have h1 := hf'.differentiableAt one_ne_zero
    have h2 := hg'.differentiableAt one_ne_zero
    change fderiv ℝ ((f * f) * g) z v = _
    rw [((h1.hasFDerivAt.mul h1.hasFDerivAt).mul h2.hasFDerivAt).fderiv]
    rfl
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have e := (hg.differentiableAt (by simp)).hasFDerivAt
  have k := d.mul (hder hf).hasFDerivAt
  have H := ((d.mul d).mul (hder hg).hasFDerivAt).add (e.mul (k.add k))
  change second F s v = _
  rw [hd,dir,he.fderiv_eq,show fderiv ℝ (fun w =>
      f w * f w * dir v g w + g w * (f w * dir v f w + f w * dir v f w)) s =
      _ from H.fderiv]
  simp [hz,dir]
  ring

theorem critical_im (ht : AnalyticAt ℂ t s) (hg : ContDiffAt ℝ ∞ g s) (hz : (t s).im = 0) :
    dd (fun w => (t w).im * (t w).im * g w) s =
      -(2 * ‖deriv t s‖^2 * g s) / (4 * Real.pi) := by
  rw [dd,minusDDC,levi,critical (im_smooth ht) hg hz,critical (im_smooth ht) hg hz,
    smul_eq_mul,mul_one,im_dir ht,im_dir ht,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

@[expose] def energy (τ t : ℂ → ℂ) (s : ℂ) :=
  2 * Real.pi * (t s).im ^ 2 / (τ s).im

theorem smooth_energy (hτ : AnalyticAt ℂ τ s) (ht : AnalyticAt ℂ t s)
    (hp : 0 < (τ s).im) : ContDiffAt ℝ ∞ (energy τ t) s :=
  (contDiffAt_const.mul ((im_smooth ht).pow 2)).div (im_smooth hτ) hp.ne'

/-- Subtracting a fixed real multiple of the period makes the imaginary
part vanish at the point. This leaves just a square to second order. -/
theorem energy_dd (hτ : AnalyticAt ℂ τ s) (ht : AnalyticAt ℂ t s) (hp : 0 < (τ s).im) :
    dd (energy τ t) s = -(‖shear τ t s‖^2 / (τ s).im) := by
  let c := y τ t s
  let u := fun z => t z - (c : ℂ) * τ z
  let v := fun z => (2 * c : ℝ) * (t z).im - c^2 * (τ z).im
  let g := fun z => (τ z).im⁻¹
  have hu : AnalyticAt ℂ u s := ht.sub (analyticAt_const.mul hτ)
  have hz : (u s).im = 0 := by
    simp [u,c,y,div_mul_cancel₀ _ hp.ne']
  have hd : deriv u s = shear τ t s :=
    (ht.differentiableAt.hasDerivAt.sub
      (hτ.differentiableAt.hasDerivAt.const_mul (c : ℂ))).deriv
  have hv : ContDiffAt ℝ ∞ v s := (contDiffAt_const.mul (im_smooth ht)).sub
    (contDiffAt_const.mul (im_smooth hτ))
  have hg : ContDiffAt ℝ ∞ g s := (im_smooth hτ).inv hp.ne'
  have he : energy τ t =ᶠ[𝓝 s] fun z =>
      2 * Real.pi * (v z + (u z).im * (u z).im * g z) := by
    filter_upwards [(im_smooth hτ).continuousAt.eventually
      (isOpen_ne.eventually_mem hp.ne')] with z hn
    simp only [energy,v,u,g,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero]
    field_simp
    ring
  have h0 : minusDDC v s 1 = 0 := by
    have e := Branches.dd_sub (contDiffAt_const (c := 2*c) |>.mul (im_smooth ht))
      (contDiffAt_const (c := c^2) |>.mul (im_smooth hτ))
    exact e.trans (by rw [minusDDC_mul (im_smooth ht),minusDDC_mul (im_smooth hτ)]
                      rw [← dd,← dd,im_dd ht,im_dd hτ]; ring)
  have hs := ((im_smooth hu).mul (im_smooth hu)).mul hg
  rw [dd,minusDDC_congr he,minusDDC_mul (hv.add hs),minusDDC_add hv hs,h0,zero_add,
    ← dd,critical_im hu hg hz,hd]
  dsimp only [g]
  field_simp
  ring

end ArchimedeanHeightPairing.SemiFlat
