module

public import ArchimedeanHeightPairing.Bridge.Regular
import Mathlib.Tactic

/-!
# Joining potentials across the nodes

The partition is chosen on the smooth total space. At a node only
the patch centred at that node contributes. At every other point we
use the regular expressions of all the patches meeting the point.
In particular a locally constant input has a constant leading
coefficient on a full neighbourhood of each ordinary point.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Partition

variable {K : Set Y} {U : K → Set Y} (P : Partition B K U)

theorem weighted {y : Y} {a : P.centres → ℝ} {b : ℝ}
    (hs : ∑ i, P.χ i y = 1)
    (h : ∀ i, P.χ i y ≠ 0 → a i = b) :
    ∑ i, P.χ i y * a i = b := by
  calc
    _ = ∑ i, P.χ i y * b := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P.χ i y = 0
      · simp [hi]
      · rw [h i hi]
    _ = b := by rw [← Finset.sum_mul, hs, one_mul]

theorem active {y : Y} {i : P.centres} (h : P.χ i y ≠ 0) : y ∈ U i.val :=
  P.support i (subset_tsupport (P.χ i) h)

theorem localize {x : Y} {Q : P.centres → Y → Prop} (h : ∀ i : P.centres, x ∈ U i.val → ∀ᶠ y in 𝓝 x, Q i y) :
    ∀ᶠ y in 𝓝 x, ∀ i, P.χ i y ≠ 0 → Q i y := by
  apply eventually_all.mpr
  intro i
  by_cases hi : x ∈ U i.val
  · exact (h i hi).mono fun _ h' _ => h'
  exact (P.off i (fun h => hi (P.support i h))).mono fun _ h' hn => (hn h').elim

end Partition

namespace Branches

variable (A : Branches B π) (v : A.Point → ℝ)

@[expose] def glue (P : Partition B (level π 0) (A.good v)) (y : Y) :=
  ∑ i, P.χ i y * A.model v i.val y

theorem glue_at_node (P : Partition B (level π 0) (A.good v)) (j : level π 0)
    (hj : Node B π j.val) : A.glue v P =ᶠ[𝓝 j.val] A.model v j := by
  have h : ∀ᶠ y in 𝓝 j.val, ∀ i, P.χ i y ≠ 0 → i.val = j := by
    refine P.localize fun i hi => Eventually.of_forall fun _ => ?_
    have he := (((A.atCentre i.val).node_iff (A.good_source v i.val hi)).mp hj).1
    exact Subtype.ext ((A.centre_at i.val).symm.trans he.symm)
  filter_upwards [h, P.sum j.val j.property] with y hy hs
  exact P.weighted hs fun i hi => congrArg (fun k => A.model v k y) (hy i hi)

theorem glue_regular (P : Partition B (level π 0) (A.good v)) (j : level π 0)
    (hj : ¬Node B π j.val) : ∃ p q, A.RegularPiece v j (A.glue v P) p q := by
  classical
  have h (i : P.centres) : ∃ p q, j.val ∈ A.good v i.val →
      A.RegularPiece v j (A.model v i.val) p q := by
    by_cases hi : j.val ∈ A.good v i.val
    · obtain ⟨p, q, h⟩ := A.model_regular v i.val j hj hi
      exact ⟨p, q, fun _ => h⟩
    exact ⟨0, 0, fun h => (hi h).elim⟩
  choose p q hp using h
  let f := fun y => ∑ i, P.χ i y * p i y
  let g := fun y => ∑ i, P.χ i y * q i y
  refine ⟨f, g, SmoothNear.sum (u := fun i y => P.χ i y * p i y)
    (fun i => P.product i fun h => (hp i (P.support i h)).first),
    SmoothNear.sum (u := fun i y => P.χ i y * q i y)
    (fun i => P.product i fun h => (hp i (P.support i h)).second), ?_, ?_, ?_⟩
  · have he := P.localize (x := j.val) (Q := fun i y =>
        π y ≠ 0 → A.model v i.val y = p i y * ell (π y) + q i y)
      (fun i h => (hp i h).eq)
    filter_upwards [he] with y hy hπ
    unfold glue f g
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : P.χ i y = 0
    · simp [h]
    rw [hy i h hπ]
    ring
  · have he := P.localize (x := j.val) (Q := fun i y =>
        ∀ z : A.Point, z.val = y → p i y = v z)
      (fun i h => (hp i h).value)
    filter_upwards [he, P.sum j.val j.property] with y hy hs z hz
    exact P.weighted hs fun i h => hy i h z hz
  · intro a ha
    have he := P.localize (x := j.val) (Q := fun i y => p i y = v (A.primary j))
      (fun i h => (hp i h).constant a ha)
    filter_upwards [he, P.sum j.val j.property] with y hy hs
    exact P.weighted hs hy

/-- A bridge is multiplied by the base logarithm. Its two smooth
coefficients are recorded locally on the modified surface. -/
structure Presentation (i : level π 0) (H p q : Y → ℝ) : Prop where
  first : SmoothNear B p i.val
  second : SmoothNear B q i.val
  eq : ∀ᶠ y in 𝓝 i.val, π y ≠ 0 →
    H y = p y * ell (π y) + q y + A.factor v i * ell ((A.atCentre i).e y).2
  left : ∀ᶠ w in 𝓝 (0 : ℂ), p ((A.atCentre i).left w) = v ((A.primary i).param w)
  right : (A.atCentre i).n ≠ 0 → ∀ᶠ w in 𝓝 (0 : ℂ),
    p ((A.atCentre i).right w) + A.jump v i = v ((A.alternate i).param w)
  constant : ∀ a : A.Index → ℝ, v = a ∘ A.label →
    ∀ᶠ y in 𝓝 i.val, p y = v (A.primary i)
  node : (A.atCentre i).n ≠ 0 → ∀ᶠ y in 𝓝 i.val, q y = 0

structure Bridge where
  H : Y → ℝ
  p : level π 0 → Y → ℝ
  q : level π 0 → Y → ℝ
  data : ∀ i, A.Presentation v i H (p i) (q i)

theorem present (P : Partition B (level π 0) (A.good v)) (hv : Smooth 1 v) (i : level π 0) :
    ∃ p q, A.Presentation v i (A.glue v P) p q := by
  let c := A.atCentre i
  by_cases hn : Node B π i.val
  · refine ⟨A.piece v i, fun _ => 0, A.piece_smooth v i hv, SmoothNear.const _, ?_,
      c.left_near.mono fun _ h => A.piece_left v i h,
      fun h => c.right_near.mono fun _ hw => A.piece_right v i h hw,
      fun a ha => (A.piece_constant v i).mono fun _ h => h a ha,
      fun _ => Eventually.of_forall fun _ => rfl⟩
    filter_upwards [A.glue_at_node v P i hn] with y hy _
    rw [hy, model, add_zero]
  obtain ⟨p, q, h⟩ := A.glue_regular v P i hn
  have hz : c.n = 0 := not_not.mp fun h => hn ⟨c, A.centre_at i, h⟩
  refine ⟨p, q, h.first, h.second, ?_, ?_, fun he => (he hz).elim, h.constant,
    fun he => (he hz).elim⟩
  · filter_upwards [h.eq] with y hy he
    rw [hy he, factor, show (A.atCentre i).n = 0 from hz]
    simp
  · have ht : Tendsto c.left (𝓝 0) (𝓝 i.val) := by
      simpa only [Cross.left_zero, show c.centre = i.val from A.centre_at i] using
        (c.left_hol c.zero).continuousAt.tendsto
    filter_upwards [ht.eventually h.value, c.left_near] with w hw hw'
    exact hw _ ((A.primary i).param_val hw')

theorem bridge_exists [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [T2Space Y] [SecondCountableTopology Y] (hv : Smooth 1 v) : Nonempty (A.Bridge v) := by
  obtain ⟨P⟩ := Partition.exists_near B A.compact (fun i => A.good_mem v i hv)
  choose p q h using A.present v P hv
  exact ⟨A.glue v P, p, q, h⟩

end Branches
end ArchimedeanHeightPairing
