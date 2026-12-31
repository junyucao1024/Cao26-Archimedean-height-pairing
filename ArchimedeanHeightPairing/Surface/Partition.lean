module

public import ArchimedeanHeightPairing.Normalization.Poisson
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# A finite smooth partition near the central level

The finite index set consists of actual centres, without repetitions.
This matters at a crossing, which meets only its own chart after
shrinking. The sum is one on a full neighbourhood of the central level.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

theorem hol_smooth {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace X] [ChartedSpace A X] {f : Y → X}
    (hf : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, A) ω f x) :
    ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, A) ∞ f x :=
  by
    have h := hf.restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
    exact h.of_le (by simp)

@[expose] def SmoothNear (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (f : Y → ℝ) (x : Y) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f y

namespace SmoothNear

variable {f g : Y → ℝ}

theorem const (c : ℝ) : SmoothNear B (fun _ => c) x := Eventually.of_forall fun _ => contMDiffAt_const

theorem self (hf : SmoothNear B f x) : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f x :=
  Filter.Eventually.self_of_nhds hf

theorem nearby (hf : SmoothNear B f x) : ∀ᶠ y in 𝓝 x, SmoothNear B f y :=
  eventually_eventually_nhds.mpr hf

theorem congr (hf : SmoothNear B f x) (he : f =ᶠ[𝓝 x] g) : SmoothNear B g x := by
  unfold SmoothNear at *
  filter_upwards [hf, he.eventuallyEq_nhds] with y hy he'
  exact hy.congr_of_eventuallyEq he'.symm

theorem add (hf : SmoothNear B f x) (hg : SmoothNear B g x) :
    SmoothNear B (fun y => f y + g y) x := by
  unfold SmoothNear at *
  filter_upwards [hf, hg] with y hf hg
  exact hf.add hg

theorem sub (hf : SmoothNear B f x) (hg : SmoothNear B g x) :
    SmoothNear B (fun y => f y - g y) x := by
  unfold SmoothNear at *
  filter_upwards [hf, hg] with y hf hg
  exact hf.sub hg

theorem mul (hf : SmoothNear B f x) (hg : SmoothNear B g x) :
    SmoothNear B (fun y => f y * g y) x := by
  unfold SmoothNear at *
  filter_upwards [hf, hg] with y hf hg
  exact hf.mul hg

theorem sum {ι : Type*} [Fintype ι] {u : ι → Y → ℝ}
    (h : ∀ i, SmoothNear B (u i) x) : SmoothNear B (fun y => ∑ i, u i y) x := by
  classical
  suffices ∀ s : Finset ι, SmoothNear B (fun y => ∑ i ∈ s, u i y) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (B := B) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem compose {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℂ, A) ω X]
    [IsManifold 𝓘(ℂ, B) ω Y] {p : X → Y} {z : X}
    (hf : SmoothNear B f (p z)) (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, B) ω p z) :
    SmoothNear A (f ∘ p) z := by
  unfold SmoothNear at *
  filter_upwards [hp.continuousAt.eventually hf, holomorphic_near hp] with y hy hy'
  exact hy.comp y (hol_smooth hy')

end SmoothNear

/-- A partition with controlled supports, indexed by points of a compact set. -/
structure Partition (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (K : Set Y) (U : K → Set Y) where
  centres : Finset K
  χ : centres → Y → ℝ
  smooth : ∀ i, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ (χ i)
  nonneg : ∀ i y, 0 ≤ χ i y
  support : ∀ i, tsupport (χ i) ⊆ U i.val
  sum : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i, χ i y = 1

namespace Partition

variable {K : Set Y} {U : K → Set Y} (P : Partition B K U)

theorem off (i : P.centres) (h : x ∉ tsupport (P.χ i)) : ∀ᶠ y in 𝓝 x, P.χ i y = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp h

theorem product (i : P.centres) {f : Y → ℝ}
    (h : x ∈ tsupport (P.χ i) → SmoothNear B f x) :
    SmoothNear B (fun y => P.χ i y * f y) x := by
  by_cases hx : x ∈ tsupport (P.χ i)
  · have hh : SmoothNear B (P.χ i) x := Eventually.of_forall (P.smooth i)
    exact hh.mul (h hx)
  · apply (SmoothNear.const (B := B) (x := x) 0).congr
    filter_upwards [P.off i hx] with y hy
    rw [hy, zero_mul]

theorem exists_near (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [T2Space Y] [SecondCountableTopology Y]
    (hk : IsCompact K) (hu : ∀ i, U i ∈ 𝓝 i.val) : Nonempty (Partition B K U) := by
  classical
  let : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace B Y
  let : SigmaCompactSpace Y := inferInstance
  let : IsManifold 𝓘(ℝ, B) ∞ Y :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, B) ω Y)).of_le (by simp)
  let V := fun i => interior (U i)
  have hc : K ⊆ ⋃ i, V i := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover V (fun _ => isOpen_interior) hc
  let W := fun i : s => V i.val
  have hw : K ⊆ ⋃ i, W i := by
    intro y hy
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hm⟩
  obtain ⟨O, ho, h₁, h₂⟩ := hk.exists_isOpen_closure_subset
    ((isOpen_iUnion fun i => (show IsOpen (W i) from isOpen_interior)).mem_nhdsSet.mpr hw)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, B)
    isClosed_closure W (fun _ => isOpen_interior) h₂
  refine ⟨s, fun i => ρ i, fun i => (ρ i).contMDiff.of_le (by simp),
    fun i y => ρ.nonneg i y, fun i => (hρ i).trans interior_subset, ?_⟩
  intro y hy
  filter_upwards [ho.eventually_mem (h₁ hy)] with z hz
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hz)

end Partition
end ArchimedeanHeightPairing
