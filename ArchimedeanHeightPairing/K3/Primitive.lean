module

public import ArchimedeanHeightPairing.K3.CauchyRiemann
import Mathlib.Tactic

/-!
# A real primitive that is unchanged by holomorphic summands
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex ContinuousAlternatingMap Elliptic.Two
open ArchimedeanHeightPairing.FibreAnalysis.Fibre


variable {z : V} {f : V → ℂ} {u : V → ℝ}

/-- Half the negative of the Cauchy–Riemann defect, as an alternating form. -/
@[expose] def primitive (f : V → ℂ) (z : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  -(1/2:ℝ) • ofSubsingleton ℝ V ℝ (0 : Fin 1) (defect f z)

theorem primitive_smooth (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (primitive f) z := by
  have h := hf.fderiv_right (m := ∞) le_rfl
  let L : (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (defect f) z := by unfold defect; fun_prop
  exact ((L.contDiff.contDiffAt).comp z hd).const_smul (-(1/2:ℝ))

@[expose] def differential (g : V → ℝ) (J : V →L[ℝ] V) (z : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ V ℝ (0 : Fin 1) ((fderiv ℝ g z).comp J)

theorem differential_smooth (h : ContDiffAt ℝ ∞ u z) (J : V →L[ℝ] V) :
    ContDiffAt ℝ ∞ (differential u J) z := by
  have hd := h.fderiv_right (m := ∞) le_rfl
  let L : (V →L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp (f := fun a => (fderiv ℝ u a).comp J) z (by fun_prop)

theorem exact_differential (h : ContDiffAt ℝ ∞ u z) :
    extDeriv (differential u (ContinuousLinearMap.id ℝ V)) z = 0 := by
  let g := fun a => constOfIsEmpty ℝ V (Fin 0) (u a)
  have hg : ContDiffAt ℝ ∞ g z :=
    (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toContinuousLinearMap.contDiff.contDiffAt.comp z h
  have he : differential u (ContinuousLinearMap.id ℝ V) = extDeriv g :=
    funext fun a => (extDeriv_constOfIsEmpty u a).symm
  rw [he]
  exact extDeriv_extDeriv_apply hg (by simp)

theorem exterior (hf : ∀ᶠ a in 𝓝 z, ContDiffAt ℝ ∞ f a) :
    extDeriv (primitive f) z = ddbar (re ∘ f) z := by
  let J := EuclideanSpace.complexStructure 2
  let K := ContinuousLinearMap.id ℝ V
  have hr : ContDiffAt ℝ ∞ (re ∘ f) z := reCLM.contDiff.contDiffAt.comp z hf.self_of_nhds
  have hi : ContDiffAt ℝ ∞ (im ∘ f) z := imCLM.contDiff.contDiffAt.comp z hf.self_of_nhds
  have he : primitive f =ᶠ[𝓝 z] -(1/2:ℝ) • (differential (re ∘ f) J +
      differential (im ∘ f) K) := by
    filter_upwards [hf] with w hw
    have hd := (hw.differentiableAt (by simp)).hasFDerivAt
    have h₁ : fderiv ℝ (re ∘ f) w = reCLM.comp (fderiv ℝ f w) :=
      (reCLM.hasFDerivAt.comp w hd).fderiv
    have h₂ : fderiv ℝ (im ∘ f) w = imCLM.comp (fderiv ℝ f w) :=
      (imCLM.hasFDerivAt.comp w hd).fderiv
    simp only [Pi.smul_apply,Pi.add_apply,primitive,differential,h₁,h₂]
    ext v
    rfl
  rw [he.extDeriv_eq,extDeriv_smul,extDeriv_add
    ((differential_smooth hr J).differentiableAt (by simp))
    ((differential_smooth hi K).differentiableAt (by simp)),exact_differential hi,add_zero]
  rfl

end ArchimedeanHeightPairing.K3
