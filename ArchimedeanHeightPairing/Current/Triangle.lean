module

public import ArchimedeanHeightPairing.Dynamics.Sums
import Mathlib.Tactic

/-!
# The triangular array of Birkhoff errors

The crude bound is quadratic everywhere. Stability only improves this
to a linear bound point by point, with no uniformity near the bad locus.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {π : X → B} {f g : X → ℝ}

namespace Over

variable (P : Over E π)

@[expose] def partialSum (f g : X → ℝ) (n : ℕ) (x : X) :=
  P.remainder f (g x) n x

@[expose] def triangle (f g : X → ℝ) (n : ℕ) (x : X) :=
  ∑ k ∈ Finset.range n, P.partialSum f g k x

theorem partial_succ (n : ℕ) :
    P.partialSum f g (n+1) = P.partialSum f g n + (f ∘ P.e^[n] - g) := by
  funext x
  simp only [partialSum, remainder, Finset.sum_range_succ, Pi.add_apply, Pi.sub_apply,
    Function.comp_apply]

theorem triangle_succ (n : ℕ) :
    P.triangle f g (n+1) = P.triangle f g n + P.partialSum f g n := by
  funext x
  simp [triangle, Finset.sum_range_succ]

theorem partial_cont (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    Continuous (P.partialSum f g n) := by
  induction n with
  | zero => unfold partialSum remainder; simpa using (continuous_const (X := X) (y := (0 : ℝ)))
  | succ n ih =>
    rw [P.partial_succ]
    exact ih.add ((hf.comp (P.e.continuous.iterate n)).sub hg)

theorem triangle_cont (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    Continuous (P.triangle f g n) :=
  continuous_finsetSum _ fun k _ => P.partial_cont hf hg k

theorem crude [CompactSpace X] (hf : Continuous f) (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) x, |P.triangle f g n x| ≤ (n:ℝ)^2 * M := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let M := |K|+|L|
  have hp : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hp,fun n x => ?_⟩
  have h (k : ℕ) : |P.partialSum f g k x| ≤ k * M := by
    refine (Finset.abs_sum_le_sum_abs (fun i => f (P.e^[i] x) - g x) (Finset.range k)).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range k, M :=
        Finset.sum_le_sum fun i _ => (abs_sub _ _).trans
          (add_le_add ((hK _ trivial).trans (le_abs_self _))
            ((hL _ trivial).trans (le_abs_self _)))
      _ = _ := by simp
  refine (Finset.abs_sum_le_sum_abs (fun k => P.partialSum f g k x) (Finset.range n)).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (n : ℝ) * M :=
      Finset.sum_le_sum fun k hk => (h k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hp)
    _ = _ := by simp [sq, mul_assoc]

theorem vanish {x : X} {K : ℝ} (h : ∀ k, |P.partialSum f g k x| ≤ K) :
    Tendsto (fun n : ℕ => P.triangle f g n x / (n:ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => K / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  calc
    _ ≤ (n * K) / (n:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa [triangle] using (Finset.abs_sum_le_sum_abs (fun k => P.partialSum f g k x)
        (Finset.range n)).trans (Finset.sum_le_sum fun i _ => h i)
    _ = _ := by field_simp

end Over
end ArchimedeanHeightPairing
