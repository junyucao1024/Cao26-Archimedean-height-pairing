module

public import ArchimedeanHeightPairing.Interior.Estimate
public import ArchimedeanHeightPairing.Lelong.Parts
import Mathlib.Tactic

/-!
# Planar second derivatives for the complex fibre coordinate

All norms and derivatives are taken on the real plane. The conversion
preserves Lebesgue measure and sends the two axes to 1 and i.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

open Lelong

variable {f g : ℂ → ℝ} {p : ℝ}

@[expose] def axis (i : Fin 2) : ℂ := ![1,Complex.I] i
@[expose] def D (i : Fin 2) (f : ℂ → ℝ) := dir (axis i) f
@[expose] def lap (f : ℂ → ℝ) (z : ℂ) := D 0 (D 0 f) z + D 1 (D 1 f) z

theorem smooth (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (D i f) :=
  dir_smooth hf _

theorem compact (hc : HasCompactSupport f) (i : Fin 2) : HasCompactSupport (D i f) :=
  dir_support hc _

theorem support (f : ℂ → ℝ) (i : Fin 2) : tsupport (D i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

theorem lap_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (smooth (smooth hf _) _).add (smooth (smooth hf _) _)

theorem lap_dd (hf : ContDiff ℝ ∞ f) (z : ℂ) : lap f z = -(4 * Real.pi) * dd f z := by
  simp only [lap,D,axis,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,twice hf,
    dd,minusDDC,ArchimedeanHeightPairing.LocalGeometry.TestFunction.levi,smul_eq_mul,mul_one]
  field_simp

namespace Cube

open Homogenization

@[expose] def coordMap : P ≃L[ℝ] ℂ :=
  Complex.basisOneI.equivFun.toContinuousLinearEquiv.symm

theorem axes (i : Fin 2) : coordMap (basisVec i) = axis i := by
  change Complex.measurableEquivPi.symm (basisVec i) = _
  fin_cases i <;> simp [axis]

theorem norm_map (hf : Continuous f) (a : ENNReal) :
    eLpNorm (f ∘ coordMap) a = eLpNorm f a :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable Complex.volume_preserving_equiv_pi.symm

theorem part_map (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    part i (f ∘ coordMap) = (D i f) ∘ coordMap := by
  funext z
  have he := (hf.differentiable (by simp) (coordMap z)).hasFDerivAt.comp z coordMap.hasFDerivAt
  rw [part,he.fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (coordMap z)) (axes i)

theorem source_map (hf : ContDiff ℝ ∞ f) :
    source (f ∘ coordMap) = -(lap f ∘ coordMap) := by
  funext z
  simp only [source,Fin.sum_univ_two,part_map hf,part_map (Interior.smooth hf _)]
  rfl

end Cube

theorem estimate (hp : 2 ≤ p) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ i j, eLpNorm (D j (D i f)) (ENNReal.ofReal p) ≤
        C * eLpNorm (lap f) (ENNReal.ofReal p) := by
  obtain ⟨C,hC,h⟩ := Cube.estimate hp
  refine ⟨C,hC,fun f hf hc i j => ?_⟩
  have hh := h _ (hf.comp Cube.coordMap.contDiff) (hc.comp_homeomorph Cube.coordMap.toHomeomorph)
    i j
  rwa [Cube.source_map hf,Cube.part_map hf,Cube.part_map (smooth hf _),eLpNorm_neg,
    Cube.norm_map (lap_smooth hf).continuous,Cube.norm_map (smooth (smooth hf _) _).continuous] at hh

end ArchimedeanHeightPairing.Interior
