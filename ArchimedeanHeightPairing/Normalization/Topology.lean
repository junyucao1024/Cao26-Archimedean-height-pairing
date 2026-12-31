module

public import ArchimedeanHeightPairing.Normalization.Point
import Mathlib.Tactic

/-!
# Topology of the separated branches

A subset is open when its pullback to every parametrizing disc is open.
The key verification is that the image of each such disc is itself open.
Over the regular part the ambient coordinates recover the point. Over
a node only the chart of the branch in question can meet its centre.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches.Point

variable {A : Branches B π}

instance topology : TopologicalSpace A.Point where
  IsOpen U := ∀ (z : A.Point) (w : ℂ), w ∈ z.domain → z.param w ∈ U →
    ∀ᶠ u in 𝓝 w, z.param u ∈ U
  isOpen_univ _ _ _ _ := Eventually.of_forall fun _ => mem_univ _
  isOpen_inter _ _ h h' z w hw hu := (h z w hw hu.1).and (h' z w hw hu.2)
  isOpen_sUnion _ h z w hw hu := by
    obtain ⟨V, hv, hm⟩ := mem_sUnion.mp hu
    exact (h V hv z w hw hm).mono fun _ hy => mem_sUnion_of_mem hy hv

theorem open_iff {U : Set A.Point} : IsOpen U ↔
    ∀ (z : A.Point) (w : ℂ), w ∈ z.domain → z.param w ∈ U → ∀ᶠ u in 𝓝 w, z.param u ∈ U := Iff.rfl

theorem continuous_val : Continuous (val : A.Point → Y) := by
  refine continuous_def.mpr fun U ho => open_iff.mpr fun z w hw hu => ?_
  exact (z.val_hol hw).continuousAt.eventually (ho.eventually_mem hu)

variable (z : A.Point) {w : ℂ}

theorem param_cont (hw : w ∈ z.domain) : ContinuousAt z.param w :=
  tendsto_nhds.mpr fun _ ho hu => open_iff.mp ho z w hw hu

theorem param_continuous : ContinuousOn z.param z.domain :=
  fun _ hw => (z.param_cont hw).continuousWithinAt

@[expose] def patch := z.param '' z.domain

theorem patch_mem : z ∈ z.patch := ⟨0, z.zero, z.param_zero⟩

theorem patch_source {p : A.Point} (hp : p ∈ z.patch) : p.val ∈ z.cross.e.source := by
  obtain ⟨w, hw, rfl⟩ := hp
  exact z.param_mem hw

theorem patch_coord {p : A.Point} (hp : p ∈ z.patch) :
    z.coord p ∈ z.domain ∧ z.param (z.coord p) = p := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [z.coord_param hw]
  exact ⟨hw, rfl⟩

theorem patch_node {p : A.Point} (hp : p ∈ z.patch) (hn : Node B π p.val) : p = z := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [z.node_param hw hn, z.param_zero]

theorem coord_cont {p : A.Point} (hp : p ∈ z.patch) : ContinuousAt z.coord p :=
  ((z.cross.e.continuousAt (z.patch_source hp)).comp continuous_val.continuousAt).snd

theorem patch_simple {p : A.Point} (hp : p ∈ z.patch) (hn : ¬Node B π p.val) :
    (z.cross.e p.val).2 ≠ 0 ∨ z.cross.n = 0 := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [z.chart_param hw]
  by_cases h : w = 0
  · rw [h, z.param_zero, z.is_node] at hn
    exact Or.inr (not_not.mp hn)
  exact Or.inl h

theorem patch_near {p : A.Point} (hp : p ∈ z.patch) (hn : ¬Node B π p.val) :
    ∀ᶠ y in 𝓝 p, y ∈ z.patch := by
  have hu := z.patch_source hp
  have he : ∀ᶠ y in 𝓝 p, (z.cross.e y.val).2 ≠ 0 ∨ z.cross.n = 0 := by
    rcases z.patch_simple hp hn with h | h
    · exact ((z.coord_cont hp).eventually (isOpen_ne.eventually_mem h)).mono fun _ hh => Or.inl hh
    · exact Eventually.of_forall fun _ => Or.inr h
  filter_upwards [he, continuous_val.continuousAt.eventually
    (z.cross.e.open_source.eventually_mem hu)] with y hy hy'
  have h₁ := ((z.cross.central hy').mp y.central).resolve_right fun h =>
    hy.elim (fun h' => h' h.1) fun h' => h.2 h'
  exact ⟨_, z.coord_mem hy' h₁, z.recover hy' h₁ (z.cross.simple_left hy' hy)⟩

theorem patch_open : IsOpen z.patch := by
  refine open_iff.mpr fun p w hw hp => ?_
  by_cases h : Node B π (p.param w).val
  · have e := z.patch_node hp h
    have e' := p.node_param hw h
    rw [e', p.param_zero] at e
    subst z
    exact (p.domain_open.eventually_mem hw).mono fun u hu => ⟨u, hu, rfl⟩
  exact (p.param_cont hw).eventually (z.patch_near hp h)

@[expose] def localChart : OpenPartialHomeomorph A.Point ℂ where
  toFun := z.coord
  invFun := z.param
  source := z.patch
  target := z.domain
  map_source' := fun _ h => (z.patch_coord h).1
  map_target' := fun w h => ⟨w, h, rfl⟩
  left_inv' := fun _ h => (z.patch_coord h).2
  right_inv' := fun _ h => z.coord_param h
  open_source := z.patch_open
  open_target := z.domain_open
  continuousOn_toFun := fun _ h => (z.coord_cont h).continuousWithinAt
  continuousOn_invFun := z.param_continuous

theorem transition {p : A.Point} (hw : w ∈ z.domain) (hp : z.param w ∈ p.patch) :
    ContDiffAt ℂ ω (p.coord ∘ z.param) w :=
  (((p.cross.chart (p.patch_source hp)).comp w (z.val_hol hw)).contDiffAt).snd

theorem transition_inverse {p : A.Point} (hw : w ∈ z.domain) (hp : z.param w ∈ p.patch) :
    p.param ∘ p.coord ∘ z.param =ᶠ[𝓝 w] z.param :=
  ((z.param_cont hw).eventually (p.patch_open.eventually_mem hp)).mono
    fun _ hu => (p.patch_coord hu).2

theorem disjoint (A : Branches B π) (hx : π x = 0) (hn : (A.chart x hx).n ≠ 0) :
    Disjoint (A.first x hx).patch (A.second x hx hn).patch := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨u, hu, h⟩ := hq
  have he : (A.chart x hx).e ((A.first x hx).param w).val = (0, w) := by
    rw [← first_cross]
    exact (A.first x hx).chart_param hw
  have he' : (A.chart x hx).e ((A.second x hx hn).param u).val = (u, 0) := by
    have hh := (A.second x hx hn).chart_param hu
    rw [second_cross] at hh
    exact congrArg Prod.swap hh
  rw [h, he] at he'
  have hw0 : w = 0 := congrArg Prod.snd he'
  have hu0 : u = 0 := congrArg Prod.fst he'.symm
  rw [hw0, hu0, param_zero, param_zero] at h
  exact Bool.noConfusion (congrArg Point.other h)

theorem disjoint_of_val {z p : A.Point} (h : z.val = p.val) (hne : z ≠ p) :
    Disjoint z.patch p.patch := by
  rcases z with ⟨y, hy, b, hb⟩
  rcases p with ⟨x, hx, d, hd⟩
  change y = x at h
  subst x
  cases b <;> cases d
  · exact (hne rfl).elim
  · exact disjoint A hy (hd rfl)
  · exact (disjoint A hy (hb rfl)).symm
  · exact (hne rfl).elim

instance [T2Space Y] : T2Space A.Point := by
  constructor
  intro z p hne
  by_cases he : z.val = p.val
  · exact ⟨z.patch, p.patch, z.patch_open, p.patch_open, z.patch_mem, p.patch_mem,
      disjoint_of_val he hne⟩
  obtain ⟨U, V, hu, hv, hz, hp, h⟩ := t2_separation he
  exact ⟨val ⁻¹' U, val ⁻¹' V, hu.preimage continuous_val, hv.preimage continuous_val,
    hz, hp, h.preimage _⟩

end Branches.Point
end ArchimedeanHeightPairing
