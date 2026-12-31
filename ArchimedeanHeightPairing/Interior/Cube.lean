module

public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.ScalarPoissonHessianAboveTwo
import Mathlib.Tactic

/-!
# Dirichlet tests for a smooth function supported in an open square

The cube estimates are stated for weak solutions. Test the weak
gradient of the arbitrary Sobolev function against the compactly
supported classical derivatives. Uniqueness of weak derivatives then
identifies each entry of the Hessian.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

namespace Cube

open Homogenization

abbrev P := Vec 2

variable {f : P → ℝ} {Q : TriadicCube 2}

@[expose] def part (i : Fin 2) (f : P → ℝ) (z : P) := fderiv ℝ f z (basisVec i)
@[expose] def source (f : P → ℝ) (z : P) := -(∑ i, part i (part i f) z)

theorem smooth (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact (hc : HasCompactSupport f) (i : Fin 2) : HasCompactSupport (part i f) :=
  hc.fderiv_apply ℝ (basisVec i)

theorem support (f : P → ℝ) (i : Fin 2) : tsupport (part i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (basisVec i)

theorem mem (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (U : Set P) : MemLp f 2 (volume.restrict U) :=
  (hf.continuous.memLp_of_hasCompactSupport hc).restrict _

theorem weak (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCubeSet Q) :
    CubeDirichletWeakPoissonProblem Q (H10Function.ofContDiff
      (isOpen_openCubeSet Q) hf hc hs) (source f) := by
  intro φ
  let U := openCubeSet Q
  let v := φ.toH1Function
  have hg (i : Fin 2) : MemLp (fun x => v.grad x i) 2 (volume.restrict U) :=
    v.gradMemL2 i
  have hv : MemLp v.toFun 2 (volume.restrict U) := v.memL2
  have hi (i : Fin 2) : Integrable (fun x => part i f x * v.grad x i) (volume.restrict U) :=
    (mem (smooth hf i) (compact hc i) _).integrable_mul (hg i)
  have hj (i : Fin 2) : Integrable (fun x => part i (part i f) x * v x) (volume.restrict U) :=
    (mem (smooth (smooth hf i) i) (compact (compact hc i) i) _).integrable_mul hv
  change (∫ x in U, ∑ i, part i f x * v.grad x i) =
    ∫ x in U, -(∑ i, part i (part i f) x) * v x
  simp only [neg_mul,Finset.sum_mul,integral_neg,integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hj i)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := v.hasWeakGradient i (part i f) (smooth hf i) (compact hc i)
    ((support _ _).trans hs)
  have hm (x : P) : v.grad x i * part i f x = part i f x * v.grad x i := mul_comm _ _
  have hh (x : P) : v x * fderiv ℝ (part i f) x (basisVec i) =
      part i (part i f) x * v x := mul_comm _ _
  simp only [hm,hh] at he
  rw [he,neg_neg]

theorem coord (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ openCubeSet Q)
    (H : HasWeakHessianOn _ (H10Function.ofContDiff
      (isOpen_openCubeSet Q) hf hc hs).toH1Function) (i j : Fin 2) :
    part j (part i f) =ᵐ[volume.restrict (openCubeSet Q)] H.hess i j := by
  have h1 := (smooth (smooth hf i) j).continuous.locallyIntegrable (μ := volume)
  have h2 : MemLp (H.hess i j) 2 (volume.restrict (openCubeSet Q)) := H.hess_memL2 i j
  exact HasWeakPartialDerivOn.ae_eq (isOpen_openCubeSet Q) (h1.locallyIntegrableOn _)
    (locallyIntegrableOn_of_locallyIntegrable_restrict (h2.locallyIntegrable (by norm_num)))
    (HasWeakPartialDerivOn.of_contDiff ((smooth hf i).of_le (by simp))) (H.coord i j)

end Cube

end ArchimedeanHeightPairing.Interior
