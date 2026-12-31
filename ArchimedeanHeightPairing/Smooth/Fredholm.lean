module

public import ArchimedeanHeightPairing.Smooth.Parameters
public import CalabiYau.Mathlib.Topology.ContinuousMap.Compactness.PointwiseCompact
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-!
# Inverting the averaging equation

An operator with a norm-continuous family of evaluation functionals
maps the unit ball into an equicontinuous bounded family. After
Arzelà–Ascoli, the Fredholm alternative reduces invertibility to
the absence of fixed vectors.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

namespace Sections

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem compact (g : C(K,C(K,ℝ) →L[ℝ] ℝ)) :
    IsCompactOperator (assemble g) := by
  let U := closedBall (0 : C(K,ℝ)) 1
  let f (u : U) := assemble g u.val
  have hu (u : U) : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.property
  have he : Equicontinuous (fun u => (f u : K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [g.continuous.continuousAt.eventually (ball_mem_nhds (g x) hε)] with y hy u
    rw [dist_eq_norm]
    change ‖(g x - g y) u.val‖ < ε
    refine lt_of_le_of_lt (((g x - g y).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hu u))) ?_
    rw [← dist_eq_norm,dist_comm]
    exact mem_ball.mp hy
  have hb (x : K) : ∃ A : Set ℝ, IsCompact A ∧ ∀ u : U, f u x ∈ A := by
    refine ⟨_,isCompact_closedBall 0 ‖g x‖,fun u => mem_closedBall_zero_iff.mpr ?_⟩
    exact ((g x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu u))
  refine ⟨_,CalabiYau.arzela_ascoli_isCompact_closure_of_pointwise_compact f he hb,?_⟩
  exact mem_of_superset (closedBall_mem_nhds _ one_pos) fun u hu =>
    subset_closure (mem_range.mpr ⟨⟨u,hu⟩,rfl⟩)

theorem invertible {T : C(K,ℝ) →L[ℝ] C(K,ℝ)} (hc : IsCompactOperator T)
    (h : ∀ u, T u = u → u = 0) : IsUnit (1-T) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with he|he
  · obtain ⟨u,hu⟩ := he.exists_hasEigenvector
    exact (hu.2 (h u (hu.apply_eq_smul.trans (one_smul _ _)))).elim
  rw [spectrum.mem_resolventSet_iff] at he
  simpa using he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → C(K,ℝ) →L[ℝ] C(K,ℝ)} {f u : E → C(K,ℝ)} {s : E}

theorem smooth_solution (hT : ContDiffAt ℝ ∞ T s) (hf : ContDiffAt ℝ ∞ f s)
    (hi : IsUnit (1-T s)) (he : ∀ᶠ t in 𝓝 s, u t - T t (u t) = f t) :
    ContDiffAt ℝ ∞ u s := by
  nontriviality C(K,ℝ)
  let g := fun t => 1 - T t
  have hg : ContDiffAt ℝ ∞ g s := contDiffAt_const.sub hT
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (g s) := by
    exact contDiffAt_ringInverse ℝ (R := C(K,ℝ) →L[ℝ] C(K,ℝ)) hi.unit
  refine ((hinv.comp s hg).clm_apply hf).congr_of_eventuallyEq ?_
  have ho : IsOpen {x : C(K,ℝ) →L[ℝ] C(K,ℝ) | IsUnit x} :=
    Units.isOpen (R := C(K,ℝ) →L[ℝ] C(K,ℝ))
  filter_upwards [he,hg.continuousAt.eventually (ho.eventually_mem hi)] with t ht hv
  have hh : g t (u t) = f t := ht
  rw [← hh]
  change _ = (Ring.inverse (g t) * g t) (u t)
  rw [Ring.inverse_mul_cancel _ hv]
  rfl

end Sections

end ArchimedeanHeightPairing.Regular
