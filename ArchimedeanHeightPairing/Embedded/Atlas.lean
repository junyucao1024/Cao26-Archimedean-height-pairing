module

public import ArchimedeanHeightPairing.Embedded.Germ
import Mathlib.Tactic

/-!
# The intrinsic analytic structure of an embedded manifold
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Embedded

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace Y] [ChartedSpace B Y] [TopologicalSpace Z] [ChartedSpace C Z]
    {S : Set X} {T : Set Y} {U : Set Z} {x : X} {f : X → Y} {g : Y → X}



/-- Totalize a parametrization using a fixed point outside its domain. -/
@[expose] def into (S : Set X) (a : S) (y : X) : S := if h : y ∈ S then ⟨y,h⟩ else a

omit [TopologicalSpace X] in
theorem into_val {a : S} (h : x ∈ S) : (into S a x).val = x := by
  simp only [into,dite_eq_left h]

/-- In either direction the maps of a chart extend holomorphically. -/
structure Adapted (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace A X]
    (S : Set X) (e : OpenPartialHomeomorph S B) : Prop where
  forward : ∀ a ∈ e.source, ∃ f : X → B, ⇑e = f ∘ (Subtype.val : S → X) ∧
    ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,B) ω f a.val
  inverse : ∀ b ∈ e.target, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,A) ω
    ((Subtype.val : S → X) ∘ e.symm) b

theorem Regular.chart [IsManifold 𝓘(ℂ,A) ω X] {a : S} (h : Regular 𝓘(ℂ,A) B S a.val) :
    ∃ e : OpenPartialHomeomorph S B, a ∈ e.source ∧ Adapted A B S e := by
  obtain ⟨u,v,H⟩ := h
  let f := u ∘ (Subtype.val : S → X)
  let g := into S a ∘ v
  obtain ⟨U,hU,oU,aU⟩ := _root_.mem_nhds_iff.mp
    ((continuous_subtypeVal.continuousAt (x := a)).eventually
      ((holomorphic_near H.hol).and H.left))
  obtain ⟨V,hV,oV,bV⟩ := _root_.mem_nhds_iff.mp ((holomorphic_near H.inv).and H.right)
  have hl : ∀ y ∈ U, g (f y) = y := by
    intro y hy
    apply Subtype.ext
    have hv : v (u y.val) = y.val := ((hU hy).2 y.property).2
    exact (into_val (hv.symm ▸ y.property : v (u y.val) ∈ S)).trans hv
  have he : ∀ z ∈ V, (g z).val = v z := fun _ hz => into_val ((hV hz).2 trivial).1
  have hr : ∀ z ∈ V, f (g z) = z := by
    intro z hz
    exact (congrArg u (he z hz)).trans ((hV hz).2 trivial).2
  have hh : ∀ z ∈ V, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,A) ω (Subtype.val ∘ g) z :=
    fun _ hz => (hV hz).1.congr_of_eventuallyEq
      ((oV.eventually_mem hz).mono fun z h => he z h)
  have hc : ContinuousOn f U := fun _ hy =>
    ((hU hy).1.continuousAt.comp (f := Subtype.val)
      continuous_subtypeVal.continuousAt).continuousWithinAt
  have hd : ContinuousOn g V := fun _ hz =>
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hh _ hz).continuousAt).continuousWithinAt
  let e : OpenPartialHomeomorph S B := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun y hy => ⟨hy.2,show g (f y) ∈ U by rw [hl y hy.1]; exact hy.1⟩
    map_target' := fun z hz => ⟨hz.2,show f (g z) ∈ V by rw [hr z hz.1]; exact hz.1⟩
    left_inv' := fun y hy => hl y hy.1
    right_inv' := fun z hz => hr z hz.1
    continuousOn_toFun := hc.mono inter_subset_left
    continuousOn_invFun := hd.mono inter_subset_left
    open_source := hc.isOpen_inter_preimage oU oV
    open_target := hd.isOpen_inter_preimage oV oU }
  exact ⟨e,⟨aU,bV⟩,fun _ hy => ⟨u,rfl,(hU hy.1).1⟩,fun _ hz => hh _ hz.1⟩

/-- Characterization of the induced complex manifold structure by its charts. -/
@[expose] def Induced (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace A X]
    (S : Set X) [ChartedSpace B S] : Prop :=
  ∀ a : S, Adapted A B S (chartAt B a)

theorem atlas [IsManifold 𝓘(ℂ,A) ω X] (h : ∀ x ∈ S, Regular 𝓘(ℂ,A) B S x) :
    ∃ _c : ChartedSpace B S, IsManifold 𝓘(ℂ,B) ω S ∧ Induced A B S := by
  choose e he ha using fun a : S => (h a a.property).chart (a := a)
  let c : ChartedSpace B S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas _ := mem_range_self _ }
  refine ⟨c,?_,ha⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  have hi := (ha p).inverse z hz.1.1
  obtain ⟨u,hu,hd⟩ := (ha q).forward _ hz.1.2
  have hc : ContDiffAt ℂ ω (e q ∘ (e p).symm) z := by
    rw [hu]
    exact (hd.comp z hi).contDiffAt
  exact hc.contDiffWithinAt

end ArchimedeanHeightPairing.Embedded
