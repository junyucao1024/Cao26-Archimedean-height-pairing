module

public import ArchimedeanHeightPairing.Asymptotic.Error
import Mathlib.Tactic

/-!
# Reassembling the finite sheets

The multiplicity in the specialization is the number of roots. The
two angular cuts reassemble a single disc with the ordinary area measure.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}
variable {r : ℝ} {j : Bool} {P : Profile} {g : ℂ → ℝ}

@[expose] def labels := (Finset.univ : Finset Bool) ×ˢ c.roots

theorem label_mem {i : Bool × ℂ} : i ∈ c.labels ↔ i.2 ∈ c.roots := by
  simp [labels]

@[expose] def sectorSum (r : ℝ) (j : Bool) (P : Profile) (g : ℂ → ℝ) (s : ℂ) :=
  ∑ i ∈ c.labels, ∫ y in c.domain r j s i.1, P (c.sample s i.1 i.2 y) * g y

@[expose] def limitSum (r : ℝ) (P : Profile) (g : ℂ → ℝ) :=
  (c.m : ℝ) * ∫ y in ball (0 : ℂ) r, P (axisPoint y) * g y

theorem axes_sum {f : ℂ → ℝ} (hf : IntegrableOn f (ball 0 r)) :
    ∑ i ∈ c.labels, (∫ y in base r i.1, f y) = (c.m : ℝ) * ∫ y in ball 0 r, f y := by
  have h : base r true ∪ base r false = ball (0 : ℂ) r := by
    ext y
    simp only [base, mem_union, mem_inter_iff, side, ↓reduceIte, Bool.false_eq_true, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun hy =>
      (le_or_gt 0 y.re).imp (And.intro hy) (And.intro hy)⟩
  have hd : Disjoint (base r true) (base r false) :=
    disjoint_left.mpr fun _ hy hz => (by decide : true ≠ false) (side_unique hy.2 hz.2)
  rw [labels, Finset.sum_product, Fintype.sum_bool]
  simp only [Finset.sum_const, c.card_roots, nsmul_eq_mul]
  rw [← mul_add, ← setIntegral_union hd (base_measurable _ _)
      (hf.mono_set inter_subset_left) (hf.mono_set inter_subset_left), h]

variable {c}

theorem Controlled.expansion (h : c.Controlled r P) (hp : 0 < r) (hr : r ≤ 1)
    (hg : LogWeight g) (j : Bool) :
    Rapid (fun s => c.sectorSum r j P g s - c.limitSum r P g) := by
  have H := Rapid.sum c.labels (fun i s =>
    (∫ y in c.domain r j s i.1, P (c.sample s i.1 i.2 y) * g y) -
      ∫ y in base r i.1, P (axisPoint y) * g y)
    (fun i hi => h.sheet_error hp hr hg j i.1 (c.label_mem.mp hi))
  exact H.congr <| Eventually.of_forall fun _ => by
    dsimp only
    rw [Finset.sum_sub_distrib, c.axes_sum (h.axis hr hg)]; rfl

end Cross
end ArchimedeanHeightPairing
