module

public import ArchimedeanHeightPairing.Bridge.Logarithm
import Mathlib.Tactic

/-!
# An interpolating function on one chart

Write c and d for the limiting values on the two branches. In the
node chart the interpolation, before division by ℓ = log |π|², is

  ℓ (v₁(y) + v₂(x) - d) + (d - c) n log |y|².

The normalized limit on x = 0 is v₁ and on y = 0 it is v₂. The second
summand is harmonic along every punctured fibre.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches

variable (A : Branches B π) (v : A.Point → ℝ) (i : level π 0)

@[expose] def atCentre : Cross B π := A.chart i.val i.property

@[expose] def primary : A.Point := A.first i.val i.property

@[expose] def alternate : A.Point :=
  if hn : (A.atCentre i).n ≠ 0 then A.second i.val i.property hn else A.primary i

@[simp] theorem primary_val : (A.primary i).val = i.val := rfl

@[simp] theorem primary_cross : (A.primary i).cross = A.atCentre i := rfl

@[simp] theorem centre_at : (A.atCentre i).centre = i.val := A.centre _ _

@[simp] theorem coord_at : (A.atCentre i).e i.val = 0 := A.chart_zero _

@[simp] theorem alternate_val : (A.alternate i).val = i.val := by
  rw [alternate]
  split <;> rfl

theorem alternate_cross (hn : (A.atCentre i).n ≠ 0) :
    (A.alternate i).cross = (A.atCentre i).flip hn := by
  rw [alternate, dite_eq_left hn]
  exact Point.second_cross _ _ hn

@[expose] def jump : ℝ := v (A.alternate i) - v (A.primary i)

theorem jump_zero (hn : (A.atCentre i).n = 0) : A.jump v i = 0 := by
  simp [jump, alternate, hn]

@[expose] def factor : ℝ := A.jump v i * (A.atCentre i).n

@[expose] def piece (y : Y) : ℝ :=
  v ((A.primary i).param ((A.atCentre i).e y).2) +
    if (A.atCentre i).n = 0 then 0 else
      v ((A.alternate i).param ((A.atCentre i).e y).1) - v (A.alternate i)

@[expose] def model (y : Y) : ℝ :=
  A.piece v i y * ell (π y) + A.factor v i * ell ((A.atCentre i).e y).2

@[simp] theorem piece_at : A.piece v i i.val = v (A.primary i) := by
  simp [piece]

theorem piece_left {w : ℂ} (hw : (0, w) ∈ (A.atCentre i).e.target) :
    A.piece v i ((A.atCentre i).left w) = v ((A.primary i).param w) := by
  simp [piece, (A.atCentre i).left_chart hw]

theorem piece_right {w : ℂ} (hn : (A.atCentre i).n ≠ 0)
    (hw : (w, 0) ∈ (A.atCentre i).e.target) :
    A.piece v i ((A.atCentre i).right w) + A.jump v i =
      v ((A.alternate i).param w) := by
  simp only [piece, (A.atCentre i).right_chart hw, Point.param_zero, ite_eq_right hn, jump]
  ring

theorem piece_smooth (hv : Smooth 1 v) : SmoothNear B (A.piece v i) i.val := by
  let c := A.atCentre i
  have h₂ (z : A.Point) : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (v ∘ z.param) w := by
    filter_upwards [z.domain_open.eventually_mem z.zero] with w hw
    have h := (hv _).comp w (Curve.smooth_backward (x := z)
      (w := w) (by
        change toLine w ∈ (chartAt Line z).target
        change toLine.symm (toLine w) ∈ z.domain
        rwa [toLine.symm_apply_apply]))
    rw [param_eq] at h
    exact h.contDiffAt
  have h := c.chart (A.chart_source i.property)
  have hc : Tendsto c.e (𝓝 i.val) (𝓝 0) := by
    simpa only [show c.e i.val = 0 from A.coord_at i] using h.continuousAt.tendsto
  unfold SmoothNear
  filter_upwards [hc.snd_nhds.eventually (h₂ (A.primary i)),
    hc.fst_nhds.eventually (h₂ (A.alternate i)),
    c.e.open_source.eventually_mem (A.chart_source i.property)] with y hy hy' hm
  have hs := hol_smooth (c.chart hm)
  have h₃ := hy.contMDiffAt.comp (f := Prod.snd ∘ c.e) y (contDiffAt_snd.contMDiffAt.comp y hs)
  have h₄ := hy'.contMDiffAt.comp (f := Prod.fst ∘ c.e) y (contDiffAt_fst.contMDiffAt.comp y hs)
  unfold piece
  by_cases hn : c.n = 0
  · simp only [show (A.atCentre i).n = 0 from hn, ite_true, add_zero]
    exact h₃
  · simp only [ite_eq_right (show (A.atCentre i).n ≠ 0 from hn)]
    exact h₃.add (h₄.sub contMDiffAt_const)

theorem piece_constant : ∀ᶠ y in 𝓝 i.val, ∀ a : A.Index → ℝ, v = a ∘ A.label →
    A.piece v i y = v (A.primary i) := by
  let c := A.atCentre i
  have hc : Tendsto c.e (𝓝 i.val) (𝓝 0) := by
    simpa only [show c.e i.val = 0 from A.coord_at i] using
      (c.e.continuousAt (A.chart_source i.property)).tendsto
  filter_upwards [hc.snd_nhds.eventually (A.label_param (A.primary i)),
    hc.fst_nhds.eventually (A.label_param (A.alternate i))] with y h h' a he
  subst v
  simp only [piece, Function.comp_apply, show (A.atCentre i).e = c.e from rfl, h, h',
    sub_self, ite_self, add_zero]

/-- The good neighbourhood is chosen before the partition. -/
@[expose] def good : Set Y :=
  interior {y | y ∈ (A.atCentre i).e.source ∧
    ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ (A.piece v i) y ∧
    ∀ a : A.Index → ℝ, v = a ∘ A.label → A.piece v i y = v (A.primary i)}

theorem good_mem (hv : Smooth 1 v) : A.good v i ∈ 𝓝 i.val := by
  apply interior_mem_nhds.mpr
  exact Filter.Eventually.and ((A.atCentre i).e.open_source.eventually_mem
    (A.chart_source i.property)) (Filter.Eventually.and (A.piece_smooth v i hv)
      (A.piece_constant v i))

theorem good_source : A.good v i ⊆ (A.atCentre i).e.source :=
  fun _ h => (interior_subset h).1

theorem good_smooth (hx : x ∈ A.good v i) : SmoothNear B (A.piece v i) x :=
  (isOpen_interior.eventually_mem hx).mono fun _ h => (interior_subset h).2.1

theorem good_constant (hx : x ∈ A.good v i) {a : A.Index → ℝ} (ha : v = a ∘ A.label) :
    ∀ᶠ y in 𝓝 x, A.piece v i y = v (A.primary i) :=
  (isOpen_interior.eventually_mem hx).mono fun _ h => (interior_subset h).2.2 a ha

end Branches
end ArchimedeanHeightPairing
