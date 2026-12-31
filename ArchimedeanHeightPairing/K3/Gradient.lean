module

public import ArchimedeanHeightPairing.K3.Correction
import Mathlib.Tactic

/-!
# The holomorphic gradient of a pluriharmonic function
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex ContinuousAlternatingMap Elliptic.Two
open ArchimedeanHeightPairing.FibreAnalysis.Fibre


variable {z : V} {f : V → ℂ} {g : V → ℝ}

theorem gradient (hg : ContDiffAt ℝ ∞ g z) (he : ddbar g z = 0) (v : V) :
    DifferentiableAt ℂ (fun w => linear (fderiv ℝ g w) v) z := by
  have hd := (hg.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have h (u : V) : HasFDerivAt (fun w => (fderiv ℝ g w u:ℂ))
      (ofRealCLM.comp ((fderiv ℝ (fderiv ℝ g) z).flip u)) z := by
    have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
    have h' := ofRealCLM.hasFDerivAt.comp z hh
    simp at h'
    exact h'
  simp_rw [linear_apply]
  have h₁ := (h v).sub ((h (I • v)).const_smul I)
  refine complex_of_CR h₁.differentiableAt ?_
  intro u
  have ht := ddbar_apply (hg.of_le (by simp)) u v
  rw [he] at ht
  change (0:ℝ) = _ at ht
  rw [eq_comm,div_eq_zero_iff] at ht
  have ht' := sub_eq_zero.mp (ht.resolve_right (by norm_num))
  erw [defect_apply,h₁.fderiv]
  simp [ht']

theorem linear_parts (hf : DifferentiableAt ℝ f z) (v : V) :
    linear (defect f z) v = linear (fderiv ℝ (re ∘ f) z) (I • v) +
      linear (fderiv ℝ (im ∘ f) z) v := by
  have hr : fderiv ℝ (re ∘ f) z = reCLM.comp (fderiv ℝ f z) :=
    (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hi : fderiv ℝ (im ∘ f) z = imCLM.comp (fderiv ℝ f z) :=
    (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hr,hi]
  simp only [linear_apply,defect_apply,ContinuousLinearMap.comp_apply,reCLM_apply,imCLM_apply,
    ofReal_add]
  ring

theorem gradient_local (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (hr : ∀ᶠ w in 𝓝 z, ddbar (re ∘ f) w = 0) (hi : ∀ᶠ w in 𝓝 z, ddbar (im ∘ f) w = 0)
    (v : V) : AnalyticAt ℂ (fun w => linear (defect f w) v) z := by
  obtain ⟨U,hU,ho,hz⟩ := _root_.eventually_nhds_iff.mp (h.and (hr.and hi))
  have hh : DifferentiableOn ℂ (fun w => linear (defect f w) v) U := by
    intro w hw
    obtain ⟨ha,hb,hc⟩ := hU w hw
    have hd := (gradient (reCLM.contDiff.contDiffAt.comp w ha) hb (I • v)).add
      (gradient (imCLM.contDiff.contDiffAt.comp w ha) hc v)
    apply DifferentiableAt.differentiableWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hw] with a hy
    exact linear_parts ((hU a hy).1.differentiableAt (by simp)) v
  exact hh.analyticAt_of_finiteDimensional (ho.mem_nhds hz)

theorem moving {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {a : B}
    {L : B → V →L[ℂ] ℂ} {u : B → V} (hu : AnalyticAt ℂ u a)
    (h : ∀ v, AnalyticAt ℂ (fun w => L w v) a) :
    AnalyticAt ℂ (fun w => L w (u w)) a := by
  have ha := basis.symm.contDiff.contDiffAt.analyticAt.comp hu
  have h₁ : AnalyticAt ℂ (fun w => (basis.symm (u w)).1) a :=
    (contDiffAt_fst.comp a ha.contDiffAt).analyticAt
  have h₂ : AnalyticAt ℂ (fun w => (basis.symm (u w)).2) a :=
    (contDiffAt_snd.comp a ha.contDiffAt).analyticAt
  apply ((h₁.mul (h (basis horiz))).add (h₂.mul (h (basis vert)))).congr
  filter_upwards with w
  simpa only [Pi.add_apply,Pi.mul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    basis.apply_symm_apply] using
    (Elliptic.Two.eval ((L w).comp basis.toContinuousLinearMap) (basis.symm (u w))).symm

end ArchimedeanHeightPairing.K3
