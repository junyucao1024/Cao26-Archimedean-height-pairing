module

public import ArchimedeanHeightPairing.Bridge.Pieces
import Mathlib.Tactic

/-!
# Regular points in a crossing chart

On the second branch one exchanges n log |y|² for
ℓ - log |a|² - m log |x|². After this exchange the coefficient of ℓ
restricts to the prescribed value on that branch, even on overlaps.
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

structure RegularPiece (j : level π 0) (H p q : Y → ℝ) : Prop where
  first : SmoothNear B p j.val
  second : SmoothNear B q j.val
  eq : ∀ᶠ y in 𝓝 j.val, π y ≠ 0 → H y = p y * ell (π y) + q y
  value : ∀ᶠ y in 𝓝 j.val, ∀ z : A.Point, z.val = y → p y = v z
  constant : ∀ a : A.Index → ℝ, v = a ∘ A.label →
    ∀ᶠ y in 𝓝 j.val, p y = v (A.primary j)

theorem piece_value_left {z : A.Point} (hx : z.val ∈ (A.atCentre i).e.source)
    (hs : ((A.atCentre i).e z.val).2 ≠ 0 ∨ (A.atCentre i).n = 0) :
    A.piece v i z.val = v z := by
  let c := A.atCentre i
  have he := ((c.central hx).mp z.central).resolve_right fun h =>
    hs.elim (fun h' => h' h.1) fun h' => h.2 h'
  have hw := (A.primary i).coord_mem hx he
  have h := A.piece_left v i hw
  have h' := (A.primary i).recover hx he (c.simple_left hx hs)
  exact (congrArg (A.piece v i) (c.left_rep hx he).symm).trans (h.trans (congrArg v h'))

theorem piece_value_right {z : A.Point} (hx : z.val ∈ (A.atCentre i).e.source)
    (hn : (A.atCentre i).n ≠ 0) (hs : ((A.atCentre i).e z.val).1 ≠ 0) :
    A.piece v i z.val + A.jump v i = v z := by
  let c := A.atCentre i
  have he := (((c.central hx).mp z.central).resolve_left hs).1
  have hw : ((c.e z.val).1, 0) ∈ c.e.target := by
    rw [← he, Prod.mk.eta]
    exact c.e.map_source hx
  have h' : (A.alternate i).param (c.e z.val).1 = z := by
    have hu : (c.e z.val).1 ∈ (A.alternate i).domain := by
      change (0, (c.e z.val).1) ∈ (A.alternate i).cross.e.target
      rw [A.alternate_cross i hn]
      exact hw
    apply Eq.symm
    apply Point.unique _ ((c.flip hn).simple_left hx (Or.inl hs))
    rw [Point.param_val _ hu, A.alternate_cross i hn]
    exact (c.right_rep hx he).symm
  have hh := A.piece_right v i hn hw
  rw [show (A.atCentre i).right (c.e z.val).1 = z.val from c.right_rep hx he, h'] at hh
  exact hh

theorem model_regular (j : level π 0) (hj : ¬Node B π j.val) (hm : j.val ∈ A.good v i) :
    ∃ p q : Y → ℝ, A.RegularPiece v j (A.model v i) p q := by
  let c := A.atCentre i
  have hx := A.good_source v i hm
  have hp := A.good_smooth v i hm
  have hc := c.e.open_source.eventually_mem hx
  by_cases hs : (c.e j.val).2 ≠ 0 ∨ c.n = 0
  · have he : ∀ᶠ y in 𝓝 j.val, (c.e y).2 ≠ 0 ∨ c.n = 0 := by
      rcases hs with hs | hs
      · exact ((c.e.continuousAt hx).snd.eventually (isOpen_ne.eventually_mem hs)).mono
          fun _ h => Or.inl h
      · exact Eventually.of_forall fun _ => Or.inr hs
    have hu : ∀ᶠ y in 𝓝 j.val, ∀ z : A.Point, z.val = y → A.piece v i y = v z := by
      filter_upwards [hc, he] with y hy hy' z hz
      subst y
      exact A.piece_value_left v i hy hy'
    refine ⟨A.piece v i, fun y => A.factor v i * ell (c.e y).2,
      hp, ?_, Eventually.of_forall fun _ _ => rfl, hu, ?_⟩
    · rcases hs with hs | hs
      · exact (SmoothNear.const _).mul (c.smooth_snd hx hs)
      · have hz : A.factor v i = 0 := by simp [factor, show (A.atCentre i).n = 0 from hs]
        simp only [hz, zero_mul]
        exact SmoothNear.const _
    · intro a ha
      have h := A.good_constant v i hm ha
      have hz := hu.self_of_nhds (A.primary j) rfl
      exact h.mono fun _ he => he.trans (h.self_of_nhds.symm.trans hz)
  · push Not at hs
    obtain ⟨hs, hn⟩ := hs
    have h₁ : (c.e j.val).1 ≠ 0 := by
      intro h
      have he : c.e j.val = 0 := Prod.ext h hs
      have h' := c.e.injOn hx c.mem (he.trans c.at_centre.symm)
      exact hj ((c.node_iff hx).mpr ⟨h', hn⟩)
    have hu : ∀ᶠ y in 𝓝 j.val, ∀ z : A.Point, z.val = y → A.piece v i y + A.jump v i = v z := by
      filter_upwards [hc, (c.e.continuousAt hx).fst.eventually (isOpen_ne.eventually_mem h₁)]
        with y hy hy' z hz
      subst y
      exact A.piece_value_right v i hy hn hy'
    refine ⟨fun y => A.piece v i y + A.jump v i,
      fun y => -(A.jump v i) * (ell c.a + c.m * ell (c.e y).1),
      hp.add (SmoothNear.const _), (SmoothNear.const _).mul
        ((SmoothNear.const _).add ((SmoothNear.const _).mul (c.smooth_fst hx h₁))), ?_, hu, ?_⟩
    · filter_upwards [hc] with y hy hπ
      rw [model, factor, c.log_eq hy hπ]
      change _ * _ + A.jump v i * c.n * ell (c.e y).2 = _
      ring
    · intro a ha
      have h := A.good_constant v i hm ha
      have hz := hu.self_of_nhds (A.primary j) rfl
      filter_upwards [h] with y he
      rw [he, ← h.self_of_nhds]
      exact hz

end Branches
end ArchimedeanHeightPairing
