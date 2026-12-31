module

public import ArchimedeanHeightPairing.Normalization.Compact
public import ArchimedeanHeightPairing.Curve.Coefficient
import Mathlib.Tactic

/-!
# The individual components of the normalization

The connected components are compact open complex curves. Their
preferred coordinates agree as germs with the chosen branch parameters.
Consequently the central integrals can be read in the very same planar
coordinates as the nearby fibre integrals.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches

variable (A : Branches B π)

abbrev Index := ConnectedComponents A.Point

instance index_fintype : Fintype A.Index := Fintype.ofFinite _

instance measurable : MeasurableSpace A.Point := borel A.Point

instance borel_space : BorelSpace A.Point := ⟨rfl⟩

@[expose] def label (z : A.Point) : A.Index := ↑z

theorem label_continuous : Continuous A.label := ConnectedComponents.continuous_coe

theorem label_surjective : Function.Surjective A.label := ConnectedComponents.surjective_coe

theorem label_near (z : A.Point) : ∀ᶠ p in 𝓝 z, A.label p = A.label z :=
  A.label_continuous.continuousAt.eventually ((isOpen_discrete {A.label z}).eventually_mem rfl)

@[expose] def part (i : A.Index) : TopologicalSpace.Opens A.Point :=
  ⟨A.label ⁻¹' {i}, (isOpen_discrete _).preimage A.label_continuous⟩

theorem mem_part {z : A.Point} {i : A.Index} : z ∈ A.part i ↔ A.label z = i := Iff.rfl

theorem part_eq (z : A.Point) : (A.part (A.label z) : Set A.Point) = connectedComponent z :=
  connectedComponents_preimage_singleton

instance compact_part (i : A.Index) : CompactSpace (A.part i) := by
  obtain ⟨z, rfl⟩ := A.label_surjective i
  exact isCompact_iff_compactSpace.mp (by rw [A.part_eq]; exact isClosed_connectedComponent.isCompact)

instance connected_part (i : A.Index) : ConnectedSpace (A.part i) := by
  obtain ⟨z, rfl⟩ := A.label_surjective i
  exact isConnected_iff_connectedSpace.mp (by rw [A.part_eq]; exact isConnected_connectedComponent)

@[expose] def onPart (z : A.Point) : A.part (A.label z) := ⟨z, rfl⟩

@[expose] def loc (i : A.Index) (z : A.part i) : Y := z.val.val

variable {A} {i : A.Index}

theorem point_chart (z : A.Point) : Curve.chart z z = 0 := z.coord_self

theorem param_eq (z : A.Point) : (Curve.chart z).symm = z.param := by
  funext w
  change z.param (toLine.symm (toLine w)) = _
  rw [toLine.symm_apply_apply]

theorem centre_zero (z : A.part i) : Curve.chart z z = 0 := point_chart z.val

theorem part_chart (z : A.part i) :
    Subtype.val ∘ (Curve.chart z).symm =ᶠ[𝓝 (0 : ℂ)] z.val.param := by
  have h := (A.part i).chartAt_subtypeVal_symm_eventuallyEq (H := Line) (x := z)
  have hc : chartAt Line z.val z.val = 0 := by
    change toLine (z.val.coord z.val) = 0
    rw [z.val.coord_self, _root_.map_zero]
  rw [hc] at h
  have ht : Tendsto toLine (𝓝 0) (𝓝 0) := by simpa using toLine.continuous.tendsto 0
  filter_upwards [ht.eventually h] with w hw
  exact hw.symm.trans (congrFun (param_eq z.val) w)

theorem loc_chart (z : A.part i) :
    A.loc i ∘ (Curve.chart z).symm =ᶠ[𝓝 (0 : ℂ)] z.val.cross.left := by
  filter_upwards [part_chart z, z.val.domain_open.eventually_mem z.val.zero] with w hw hw'
  exact (congrArg Point.val hw).trans (z.val.param_val hw')

theorem loc_hol (i : A.Index) :
    ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, B) ω (A.loc i) := by
  intro x
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω (A.loc i ∘ (Curve.chart x).symm) (Curve.chart x x) := by
    rw [centre_zero]
    exact (x.val.cross.left_hol x.val.cross.zero).congr_of_eventuallyEq (loc_chart x)
  refine (h.comp x (Curve.forward (Curve.source x))).congr_of_eventuallyEq ?_
  filter_upwards [(Curve.chart x).open_source.eventually_mem (Curve.source x)] with y hy
  exact congrArg (A.loc i) ((Curve.chart x).left_inv hy).symm

theorem loc_central (z : A.part i) : π (A.loc i z) = 0 := z.val.central

theorem part_regular {F : DiscForm Y} (h : ∀ y, π y = 0 → DiscForm.RegularAt B F y)
    (i : A.Index) (x : A.part i) :
    DiscForm.RegularAt Line (DiscForm.pull (A.loc i) F) x :=
  (h _ (loc_central x)).pull (loc_hol i x)

variable (A) [T2Space Y]

/-- No positivity on the exceptional locus is required of the pullback. -/
@[expose] def metric (i : A.Index) : KahlerForm 1 (A.part i) :=
  Classical.choice (Curve.metric _)

@[expose] def deg (F : DiscForm Y) (i : A.Index) :=
  Curve.degree (A.metric i) (DiscForm.pull (A.loc i) F)

@[expose] def density (F : DiscForm Y) (i : A.Index) :=
  Curve.coefficient (A.metric i) (DiscForm.pull (A.loc i) F)

theorem regular_density {F : DiscForm Y} (h : ∀ y, π y = 0 → DiscForm.RegularAt B F y)
    (i : A.Index) : Smooth 1 (A.density F i) :=
  Curve.coefficient_smooth _ (part_regular h _)

theorem deg_sub {F G : DiscForm Y} (h : ∀ y, π y = 0 → DiscForm.RegularAt B F y)
    (h' : ∀ y, π y = 0 → DiscForm.RegularAt B G y) :
    A.deg (F - G) = A.deg F - A.deg G :=
  funext fun i => Curve.degree_sub (A.metric i) (part_regular h i) (part_regular h' i)

end Branches
end ArchimedeanHeightPairing
