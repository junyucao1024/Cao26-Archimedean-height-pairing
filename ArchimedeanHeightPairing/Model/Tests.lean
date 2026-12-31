module

public import ArchimedeanHeightPairing.Model.Labels
public import ArchimedeanHeightPairing.Model.Separation
import Mathlib.Tactic

/-!
# The family Υ of normalized model functions

The resolution is used to construct a test, but the function and
its norms live on the original fibre. Labels on the exceptional curves
can be chosen to agree with the component through a regular point.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches.Labels

variable {R : Resolution B Y D 0} {A : Branches B R.π}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    (L : A.Labels)

@[expose] def profile (C : Irreducible D) : Vertical (L.value C) := vertical _

/-- The ratio is formed before the smooth cutoff. -/
@[expose] def ratio (C : Irreducible D) (s : ℂ) (x : level D.π (s+0)) :=
  R.lifted (L.profile C).L.H s x / ell s

@[expose] def upsilon (C : Irreducible D) (s : ℂ) (x : level D.π (s+0)) :=
  A.weight C * Model.step (L.ratio C s x)

@[expose] def ambientTest (C : Irreducible D) (x : X) :=
  A.weight C * Model.step ((L.profile C).L.H (R.inv x) / ell (D.π x - 0))

theorem size (C : Irreducible D) (s : ℂ) (x : level D.π (s+0)) :
    0 ≤ L.upsilon C s x ∧ L.upsilon C s x ≤ A.weight C :=
  ⟨mul_nonneg (A.weight_pos C).le (Model.nonneg _),
    mul_le_of_le_one_right (A.weight_pos C).le (Model.le_one _)⟩

theorem ambient_eq (C : Irreducible D) (s : ℂ) (x : level D.π (s+0)) :
    L.ambientTest C x.val = L.upsilon C s x := by
  rw [ambientTest, show D.π x.val = s + 0 from x.property, add_sub_cancel_right]
  rfl

theorem joint_continuity (C : Irreducible D) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, D.π x = s + 0 → ContinuousAt (L.ambientTest C) x := by
  filter_upwards [(L.profile C).L.joint] with s hs x hx
  exact continuousAt_const.mul (Model.smooth.continuous.continuousAt.comp (hs _ hx))

theorem away (C : Irreducible D) (i : level R.π 0) (hn : (A.atCentre i).n = 0) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
      L.ambientTest C (R.f y) = A.weight C * L.value C (A.label (A.primary i)) := by
  filter_upwards [(L.profile C).L.constant_away (L.binary C) i hn] with y hy he
  rw [ambientTest, R.inv_apply he, ← hy he]
  rfl

theorem disjoint {C T : Irreducible D} (h : C ≠ T) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Disjoint (tsupport (L.upsilon C s)) (tsupport (L.upsilon T s)) := by
  have hc (P : Irreducible D) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (L.ratio P s) := by
    filter_upwards [lift_continuous (L.profile P).L (A.constants_smooth _)] with s hs
    exact hs.div_const _
  filter_upwards [(L.profile C).L.separation (L.profile T).L (L.separated h), hc C, hc T]
    with s hs hC hT
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ : 2 / 3 ≤ L.ratio C s x := step_support hC _ hx
  have h₂ : 2 / 3 ≤ L.ratio T s x := step_support hT _ hy
  have h₃ : L.ratio C s x + L.ratio T s x < 4 / 3 := hs x
  linarith

variable [MeasurableSpace X] [BorelSpace X]

theorem moment (C : Irreducible D) {F : DiscForm Y} (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hf : A.Supported (A.deg F)) {d : ℕ} (hd : d ≠ 0) :
    Specializes (fun s => ∫ x, L.upsilon C s x ^ d * R.den s F x ∂vol (D := D) (t := 0) s)
      (A.weight C ^ d * ((A.mult (A.strictTransform C) : ℝ) * A.deg F (A.strictTransform C))) := by
  refine ((clipping (L.profile C).L hF (L.binary C) hd).mul (A.weight C ^ d)).congr ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Resolution.integral, ← integral_const_mul]
    refine integral_congr_ae <| Eventually.of_forall fun x => ?_
    dsimp only [clipped, upsilon, ratio, lifted, Function.comp_apply]
    rw [R.up_base hs, mul_pow, mul_assoc]
  · rw [L.total hf C]

theorem norm (C : Irreducible D) :
    Specializes (fun s => ∫ x, L.upsilon C s x ^ 2 ∂vol (D := D) (t := 0) s) 1 := by
  refine (L.moment C R.area_smooth A.area_supported (d := 2) (by decide)).congr ?_ ?_
  · filter_upwards [admissible_near R.inside] with s hs
    simp only [R.density_area hs, Pi.one_apply, mul_one]
  · change (Real.sqrt (A.componentArea C))⁻¹ ^ 2 * A.componentArea C = 1
    rw [inv_pow, Real.sq_sqrt (A.area_pos C).le, inv_mul_cancel₀ (A.area_pos C).ne']

end Branches.Labels
end ArchimedeanHeightPairing
