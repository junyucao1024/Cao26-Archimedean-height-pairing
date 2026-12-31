module

public import ArchimedeanHeightPairing.Intrinsic.Cutoffs
import Mathlib.Tactic

/-!
# Computing degrees by successive limits on the original space

The first limit is on smooth fibres. The second removes the cutoff
on the selected irreducible component and divides out its multiplicity.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

open scoped Classical Matrix

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]

variable [SecondCountableTopology X]
variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X]

@[expose] def IsDegree (D : Degeneration E X 1) (α : Form E X) (C : Irreducible D) (r : ℝ) : Prop :=
  ∃ χ : ℕ → X → ℝ, Irreducible.Separates C χ ∧ ∃ l : ℕ → ℝ,
    (∀ n, Tendsto (Fibre.integral D α (χ n)) (𝓝[≠] (0 : ℂ)) (𝓝 (l n))) ∧
    Tendsto l atTop (𝓝 (orders D C * r))

namespace Branches

variable (A) (α : Form E X) (C : Irreducible D) {χ : ℕ → X → ℝ}

section
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, B) ω Y]
  [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem degree_weight {f : X → ℝ} (h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    A.degree (α.weight h) C =
      ∫ z, f (A.curve (A.strictTransform C) z) * A.density (R.ambient α) (A.strictTransform C) z
        ∂(A.metric (A.strictTransform C)).volume := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Curve.coefficient, DiscForm.pull, DiscForm.ofForm, Form.pull, Form.weight,
    density, Resolution.ambient, Function.comp_apply, (Curve.chart z).left_inv (Curve.source z),
    mul_div_assoc, curve]

theorem degree_other (h : Irreducible.Separates C χ) (n : ℕ) (T : Irreducible D) (ht : T ≠ C) :
    A.degree (α.weight (h.1 n)) T = 0 := by
  rw [A.degree_weight]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  have hz : A.curve (A.strictTransform T) z ∈ T.val := by
    rw [← A.strictTransform_image T]
    exact mem_range_self _
  dsimp only [Pi.zero_apply]
  rw [h.2.2.1 n _ (mem_iUnion.mpr ⟨⟨T,ht⟩, hz⟩), zero_mul]

theorem degree_limit (h : Irreducible.Separates C χ) :
    Tendsto (fun n => A.degree (α.weight (h.1 n)) C) atTop (𝓝 (A.degree α C)) := by
  let i := A.strictTransform C
  let d := A.density (R.ambient α) i
  have hc : Continuous d :=
    (A.regular_density (fun y _ => (R.ambient_smooth α y).toRegularAt) i).continuous
  simp_rw [A.degree_weight]
  change Tendsto _ _ (𝓝 (∫ z, d z ∂(A.metric i).volume))
  refine tendsto_integral_of_dominated_convergence (fun z => |d z|)
    (fun n => (((h.1 n).continuous.comp (A.curve_hol i).continuous).mul hc).aestronglyMeasurable)
    (Poisson.integrable _ hc.abs) (fun n => Eventually.of_forall fun z => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.2.1 n _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (h.2.1 n _).2
  filter_upwards [A.eventually_one C h] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz] with n hn
  rw [hn, one_mul]

end

theorem integral_specializes (h : Irreducible.Separates C χ) (n : ℕ) :
    Tendsto (Fibre.integral D α (χ n)) (𝓝[≠] (0 : ℂ))
      (𝓝 (orders D C * A.degree (α.weight (h.1 n)) C)) := by
  have he := (A.signed (R.ambient_smooth (α.weight (h.1 n)))).tendsto
  rw [A.total_dot, (A.supported _).dot, A.strictTransform_mult] at he
  change Tendsto _ _ (𝓝 (orders D ⬝ᵥ A.degree (α.weight (h.1 n)))) at he
  rw [dotProduct, Fintype.sum_eq_single C (fun T ht => by
    rw [A.degree_other α C h n T ht, mul_zero])] at he
  refine he.congr' ?_
  filter_upwards [admissible_near R.inside] with s hs
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  conv_rhs => rw [← add_zero s, Fibre.equiv D α G hs.2.1 _ (R.ambient_density hs α)]
  rw [Resolution.total, Resolution.vol_eq hs G,
    (R.ambient_density hs (α.weight (h.1 n))).unique G
      (Form.weight_density (h.1 n) (R.ambient_density hs α))]

theorem degree_iff {r : ℝ} : IsDegree D α C r ↔ r = A.degree α C := by
  constructor
  · rintro ⟨χ,h,l,hl,ht⟩
    have he (n) := tendsto_nhds_unique (hl n) (A.integral_specializes α C h n)
    have hu := (A.degree_limit α C h).const_mul (orders D C)
    have hm : 0 < orders D C := by
      rw [← A.strictTransform_mult]
      exact Nat.cast_pos.mpr (A.mult_pos _)
    exact mul_left_cancel₀ hm.ne' (tendsto_nhds_unique ht
      (hu.congr' (Eventually.of_forall fun n => (he n).symm)))
  rintro rfl
  obtain ⟨χ,h⟩ := Irreducible.separates C
  exact ⟨χ,h,_,A.integral_specializes α C h,(A.degree_limit α C h).const_mul _⟩

end Branches
end ArchimedeanHeightPairing
