module

public import ArchimedeanHeightPairing.Correlation.Neutral
import Mathlib.Tactic

/-!
# Two estimates for the rescaled remainder

The L² and energy estimates apply on the entire fibre. The trace
estimate is needed only where all the model functions are locally
constant. The same constants work for every ordered eigenbasis.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Correlation

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {W : Eigenbasis g} [Fintype ι] {f : ι → M → ℝ}
    {K : Constants} {H L : ℝ} {j : ℕ}

omit [BorelSpace M] in
theorem residual_laplacian (ha : Approximation W f L H)
    (x : M) (hx : ∀ k, ∀ᶠ y in 𝓝 x, f k y = f k x) (j : ℕ) :
    g.laplacian (Real.sqrt L • residual W f j) x =
      Real.sqrt L * (-(W.value j) * W.vec j x) := by
  have he : residual W f j =ᶠ[𝓝 x] fun y => W.vec j y + -combine f (column W f j) x := by
    filter_upwards [eventually_all.mpr hx] with y hy
    simp only [residual,Pi.sub_apply,sub_eq_add_neg,combine_apply,hy]
  have hl : g.laplacian (residual W f j) x =
      g.laplacian (fun y => W.vec j y + -combine f (column W f j) x) x :=
    congrArg (ContinuousAlternatingMap.relTrace (g x)) (ArchimedeanHeightPairing.FibreAnalysis.Fibre.mddbar_congr he)
  rw [g.laplacian_smul (ha.smooth _),Pi.smul_apply,smul_eq_mul,hl,
    KahlerForm.laplacian_add_const,W.equation,Pi.smul_apply,smul_eq_mul]

omit [BorelSpace M] in
theorem residual_trace (ha : Approximation W f L H) (h : Estimates W L K)
    (hj : 0 < j) (hj' : j < K.N) (x : M) (hx : ∀ k, ∀ᶠ y in 𝓝 x, f k y = f k x) :
    |curvature g (Real.sqrt L • residual W f j) x| ≤
      (K.C * K.U / (2 * Real.pi)) / Real.sqrt L := by
  have hl := h.pos
  have hp := K.upper
  have he := (h.bounds j hj).2 hj'
  rw [curvature,residual_laplacian ha x hx,abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi),abs_mul,abs_mul,abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg L),abs_of_nonneg (W.nonneg j)]
  calc
    _ ≤ Real.sqrt L * (K.C / L * K.U) / (2 * Real.pi) := by
      gcongr
      exact h.modes j hj' x
    _ = _ := by field_simp; rw [Real.sq_sqrt hl.le]

theorem residual_bounds (ha : Approximation W f L H) (hl : 0 < L)
    (hj : j < Fintype.card ι) :
    let u := Real.sqrt L • residual W f j
    pair g u u ≤ H ∧ 4 * Real.pi * pair g u (curvature g u) ≤ 2 * H := by
  have hu := potential_curvature g ((ha.smooth j).smul (Real.sqrt L))
  constructor
  · rw [pair_smul_left,pair_smul_right,← mul_assoc,Real.mul_self_sqrt hl.le]
    exact (le_div_iff₀' hl).mp (ha.l2 j hj)
  have he : dirichlet g (Real.sqrt L • residual W f j) ≤ H := by
    rw [Dirichlet.scale g (ha.smooth _),Real.sq_sqrt hl.le]
    exact (le_div_iff₀' hl).mp (ha.energy j hj)
  rw [dirichlet,← hu.energy] at he
  linarith

end ArchimedeanHeightPairing.Correlation
