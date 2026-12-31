module

public import ArchimedeanHeightPairing.Horizontal.Integrand
import Mathlib.Tactic

/-!
# No logarithmic leading term from a horizontal divisor

Separate the smooth weight and the two coordinate logarithms.
A nonzero coefficient on the first logarithm forces the ambient
form on the axis to vanish.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}
variable {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc
variable [IsManifold 𝓘(ℂ, E) ω X]
namespace Model

variable (R : Model Q t Y) {α : Form E X} {r : ℝ} {V : Frame X}

variable (c : Cross E R.π) {j d : Bool} {i k : Bool × ℂ} {y z : ℂ}

variable [Nonempty Y] [T2Space X] [MeasurableSpace X] [BorelSpace X] {w : Y → ℝ}

variable {R c}

namespace Panel

variable (P : R.Panel c r α)

theorem integral (hs : Admissible t s) (he : c.scale s < r)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (j : Bool) :
    MeasurableSet (R.zone c r j s) ∧
      IntegrableOn (R.part α w s) (R.zone c r j s) (Fibre.μ D (s+t)) ∧
    (∫ x in R.zone c r j s, R.part α w s x ∂Fibre.μ D (s+t)) =
      P.order * (ell s * c.sectorSum r j (c.jetWeight w P.J.coeff) (fun _ => 1) s) +
        c.sectorSum r j (c.jetWeight (fun x => w x * P.regular x) P.J.coeff) (fun _ => 1) s +
        P.transverse * c.sectorSum r j (c.jetWeight w P.J.coeff) ell s := by
  let U := c.jetWeight w P.J.coeff
  let W := c.jetWeight (fun x => w x * P.regular x) P.J.coeff
  let I (i : Bool × ℂ) (y : ℂ) :=
    P.order * (ell s * (U (c.sample s i.1 i.2 y) * 1)) + W (c.sample s i.1 i.2 y) * 1 +
      P.transverse * (U (c.sample s i.1 i.2 y) * ell y)
  have hu := P.J.controlled (P.weight hw)
  have hh := P.J.controlled ((P.weight hw).mul P.regular_weight)
  have h₁ (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    hu.moving P.small plain hs.1 he (c.label_mem.mp hi) j i.1
  have h₂ (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    hh.moving P.small plain hs.1 he (c.label_mem.mp hi) j i.1
  have h₃ (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    hu.moving P.small logarithm hs.1 he (c.label_mem.mp hi) j i.1
  have h₄ (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    (((h₁ i hi).const_mul (ell s)).const_mul P.order).add (h₂ i hi)
  have hint (i) (hi : i ∈ c.labels) : IntegrableOn (I i) (c.domain r j s i.1) :=
    (h₄ i hi).add ((h₃ i hi).const_mul _)
  have eq (i) (hi : i ∈ c.labels) (y) (hy : y ∈ P.domain s j i.1) :
      areaFactor P.V (R.sheet c hs i) y * R.part α w s (R.sheet c hs i y) = I i y := by
    have ha := R.chart_base c hi (P.mem hs he hi hy) (c.valid hy.1)
    have hz := (c.graph_mem hs.1 he (c.label_mem.mp hi) hy.1).1
    have hl := P.log_eq (ball_subset_closedBall hz) (ha.trans_ne hs.1)
      (P.good hs he hi hy).2.2
    change R.π (c.e.symm (c.graph s i.1 i.2 y)) = s at ha
    rw [ha] at hl
    rw [P.trace hs he hi hy, chartPoint, Function.comp_apply, hl]
    dsimp only [I, W, U, jetWeight, sample, graph]
    ring
  obtain ⟨hm, hI, hE⟩ := P.area hs he (R.part_measurable α hw.continuous hs) j I hint eq
  refine ⟨hm, hI, hE.trans ?_⟩
  unfold sectorSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only [I, U, W]
  erw [integral_add (h₄ i hi) ((h₃ i hi).const_mul P.transverse)]
  simp only [Pi.add_apply]
  rw [integral_add (((h₁ i hi).const_mul _).const_mul _) (h₂ i hi),
    integral_const_mul, integral_const_mul, integral_const_mul]

include P in
theorem holder (ht : ‖t‖ < 1) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (j : Bool) :
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), MeasurableSet (R.zone c r j s) ∧
      IntegrableOn (R.part α w s) (R.zone c r j s) (Fibre.μ D (s+t))) ∧
    Holder.Expansion
      (fun s => ∫ x in R.zone c r j s, R.part α w s x ∂Fibre.μ D (s+t)) 0 := by
  have h := (admissible_near ht).and (c.scale_rapid.tendsto.eventually (gt_mem_nhds P.pos))
  have hu := P.J.controlled (P.weight hw)
  have hh := P.J.controlled ((P.weight hw).mul P.regular_weight)
  have h₁ := (hu.holder P.pos P.small plain j).log.mul P.order
  have h₂ := (hh.holder P.pos P.small plain j).finite
  have h₃ := (hu.holder P.pos P.small logarithm j).finite.mul P.transverse
  refine ⟨h.mono fun s hs => ⟨(P.integral hs.1 hs.2 hw j).1, (P.integral hs.1 hs.2 hw j).2.1⟩,
    ((h₁.add h₂).add h₃).congr (h.mono fun s hs => (P.integral hs.1 hs.2 hw j).2.2.symm) ?_⟩
  rw [add_zero, mul_zero, add_zero]
  by_cases ha : P.a = 0
  · simp [order, ha]
  have he : c.limitSum r (c.jetWeight w P.J.coeff) (fun _ => 1) = 0 := by
    rw [limitSum]
    suffices (∫ y in ball (0 : ℂ) r, c.jetWeight w P.J.coeff (axisPoint y) * 1) = 0 by
      rw [this, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp only [jetWeight, ← P.J.axis hy, P.vanishes ha hy, mul_zero, zero_mul]
  rw [he, mul_zero]

end Panel
end Model
end ArchimedeanHeightPairing.Horizontal
