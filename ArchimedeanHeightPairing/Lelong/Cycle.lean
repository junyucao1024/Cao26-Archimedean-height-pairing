module

public import ArchimedeanHeightPairing.Lelong.Log
public import ArchimedeanHeightPairing.Fibre.Integral
public import ArchimedeanHeightPairing.Surface.Partition
import ArchimedeanHeightPairing.FibreAnalysis.Spectral.Combination
import Mathlib.Tactic

/-!
# Cycles of points and their action on functions
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

abbrev Cycle (M : Type*) := M →₀ ℤ

namespace Cycle

variable {M ι : Type*}

@[expose] def eval (Z : Cycle M) (f : M → ℝ) :=
  ∑ x ∈ Z.support, (Z x : ℝ) * f x

@[expose] def degree (Z : Cycle M) := eval Z (fun _ => 1)

theorem sum_eq (Z : Cycle M) (f : M → ℝ) {s : Finset M} (h : Z.support ⊆ s) :
    Z.eval f = ∑ x ∈ s, (Z x : ℝ) * f x :=
  Finset.sum_subset h fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]

theorem sub (Z W : Cycle M) (f : M → ℝ) :
    (Z - W).eval f = Z.eval f - W.eval f := by
  let S := Z.support ∪ W.support
  have h : (Z - W).support ⊆ S := by
    intro x hx
    by_contra hn
    simp [S] at hn
    simp [hn.1, hn.2] at hx
  rw [sum_eq _ _ h, sum_eq Z f (show Z.support ⊆ S from Finset.subset_union_left),
    sum_eq W f (show W.support ⊆ S from Finset.subset_union_right), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [sub_mul]

theorem eval_sub (Z : Cycle M) (f g : M → ℝ) :
    Z.eval (f - g) = Z.eval f - Z.eval g := by
  simp [eval, mul_sub, Finset.sum_sub_distrib]

theorem eval_smul (Z : Cycle M) (r : ℝ) (f : M → ℝ) :
    Z.eval (r • f) = r * Z.eval f := by
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_const (Z : Cycle M) (r : ℝ) : Z.eval (fun _ => r) = Z.degree * r := by
  simp [degree, eval, Finset.sum_mul]

theorem congr (Z : Cycle M) {f g : M → ℝ} (he : ∀ x ∈ Z.support, f x = g x) :
    Z.eval f = Z.eval g := Finset.sum_congr rfl fun x hx => by rw [he x hx]

theorem sum [Fintype ι] (Z : Cycle M) (f : ι → M → ℝ) :
    ∑ i, Z.eval (f i) = Z.eval (fun x => ∑ i, f i x) := by
  simp only [eval, Finset.mul_sum]
  exact Finset.sum_comm

theorem single (Z : Cycle M) (f : M → ℝ) (x : M)
    (h : ∀ y ∈ Z.support, y ≠ x → f y = 0) : Z.eval f = (Z x : ℝ) * f x := by
  unfold eval
  exact Finset.sum_eq_single x (fun y hy hn => by rw [h y hy hn, mul_zero])
    (fun hx => by simp [Finsupp.notMem_support_iff.mp hx])

end Cycle
end ArchimedeanHeightPairing
