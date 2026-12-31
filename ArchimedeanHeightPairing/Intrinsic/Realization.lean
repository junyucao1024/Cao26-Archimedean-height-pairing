module

public import ArchimedeanHeightPairing.Intrinsic.Integrals
public import ArchimedeanHeightPairing.Dynamics.Normalized
public import ArchimedeanHeightPairing.Correlation.Component
import Mathlib.Tactic

/-!
# Prescribing arbitrary component integrals

There is no closedness requirement. Multiply a positive form by
a cutoff and rescale on each component.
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

namespace Branches

variable (A)

section
omit [SecondCountableTopology X]

theorem degree_scale (α : Form E X) (r : ℝ) (C : Irreducible D) :
    A.degree (r • α) C = r * A.degree α C :=
  A.deg_scale (R.ambient α) r (A.strictTransform C)

theorem degree_sub (α β : Form E X) (C : Irreducible D) :
    A.degree (α - β) C = A.degree α C - A.degree β C := by
  have he : R.ambient (α - β) = R.ambient α - R.ambient β := by
    funext q z
    exact Form.sub_eval _ _ _
  rw [degree, restrict, he, A.deg_sub (fun y _ => (R.ambient_smooth α y).toRegularAt)
    (fun y _ => (R.ambient_smooth β y).toRegularAt)]
  rfl

theorem metric_degree (C : Irreducible D) :
    0 < A.degree (MetricForm.ambient D.kahler.toLocalPotentials) C := by
  let i := A.strictTransform C
  let b := D.kahler.toLocalPotentials
  have he : A.density (R.ambient (MetricForm.ambient b)) i = A.density R.area i := by
    funext z
    let q := A.curve i ∘ (Curve.chart z).symm
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω q (Curve.chart z z) :=
      ((A.curve_hol i) _).comp _ (Curve.backward (Curve.target z))
    obtain ⟨V,hv,hx⟩ := b.cover (q (Curve.chart z z))
    change (MetricForm.ambient b).pull q (Curve.chart z z) 1 / _ =
      MetricForm.form b q (Curve.chart z z) / _
    rw [MetricForm.on_frame _ h hv hx, Form.pull]
    exact congrArg (· / _) (MetricForm.param b h hv hx 1)
  change 0 < ∫ z, A.density (R.ambient (MetricForm.ambient b)) i z ∂(A.metric i).volume
  rw [he]
  exact (A.strictTransform_strict C).positive

end

theorem localized_degree (C : Irreducible D) :
    ∃ α : Form E X, 0 < A.degree α C ∧ ∀ T, T ≠ C → A.degree α T = 0 := by
  obtain ⟨χ,h⟩ := Irreducible.separates C
  let Ω := MetricForm.ambient D.kahler.toLocalPotentials
  obtain ⟨n,hn⟩ := ((A.degree_limit Ω C h).eventually (lt_mem_nhds (A.metric_degree C))).exists
  exact ⟨_, hn, A.degree_other Ω C h n⟩

theorem realize (b : Irreducible D → ℝ) : ∃ α : Form E X, A.degree α = b := by
  suffices ∀ S : Finset (Irreducible D), ∃ α : Form E X, ∀ C ∈ S, A.degree α C = b C by
    obtain ⟨α,h⟩ := this Finset.univ
    exact ⟨α, funext fun C => h C (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨MetricForm.ambient D.kahler.toLocalPotentials, by simp⟩
  | @insert C S hcs ih =>
    obtain ⟨α,ha⟩ := ih
    obtain ⟨β,hb,hz⟩ := A.localized_degree C
    refine ⟨α - ((A.degree α C - b C) / A.degree β C) • β, fun T ht => ?_⟩
    rw [A.degree_sub, A.degree_scale]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [div_mul_cancel₀ _ hb.ne', sub_sub_cancel]
    rw [hz T (fun h => hcs (h ▸ ht)), mul_zero, sub_zero, ha T ht]

end Branches
end ArchimedeanHeightPairing
