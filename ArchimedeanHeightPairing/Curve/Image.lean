module

public import ArchimedeanHeightPairing.Curve.Branch
public import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic

/-!
# Images of compact connected curves in surfaces

This is the dimension-one case of the proper mapping theorem needed
here. Each branch has its own local equation. Compactness excludes all
other points above a sufficiently small neighbourhood. Multiplying the
equations gives the image as a hypersurface. The identity theorem on
the source gives irreducibility.
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]
    {f : M → X} {π : X → ℂ} {S : Set X}


open ArchimedeanHeightPairing.FibreAnalysis.Analytic

theorem over_compact {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [CompactSpace P] [T2Space Z] {g : P → Z} (hg : Continuous g) {x : Z} {p : P → Prop}
    (h : ∀ z, g z = x → ∀ᶠ w in 𝓝 z, p w) :
    ∀ᶠ y in 𝓝 x, ∀ w, g w = y → p w := by
  let U := interior {w | p w}
  have hc : IsClosed (g '' Uᶜ) := (isOpen_interior.isClosed_compl.isCompact.image hg).isClosed
  have hx : x ∈ (g '' Uᶜ)ᶜ := by
    rintro ⟨w, hw, he⟩
    exact hw (mem_interior_iff_mem_nhds.mpr (h w he))
  filter_upwards [hc.isOpen_compl.eventually_mem hx] with y hy w hw
  exact interior_subset (s := {w | p w}) (not_not.mp fun hn => hy ⟨w, hn, hw⟩)

variable [T2Space X] [CompactSpace M] [ConnectedSpace M]
    (e : E ≃L[ℂ] Plane) (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial)

include e hf hn in
theorem image_locus (x : X) : (ambient E X).Locus (range f) x := by
  obtain ⟨c⟩ := Target.exists_of_equiv e x
  let Z := f ⁻¹' {x}
  let := (finite_fibre hf hn x c).fintype
  have ht (z : Z) : ∃ G : X → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω G y) ∧
      (∀ᶠ w in 𝓝 z.val, G (f w) = 0) ∧ (∀ᶠ y in 𝓝 x, G y = 0 → y ∈ range f) := by
    have hz : f z.val = x := z.property
    rw [← hz]
    exact branch_equation hf hn z.val (hz.symm ▸ c)
  choose G ha hz hr using ht
  let P := fun y => ∏ z : Z, G z y
  have hv : ∀ᶠ y in 𝓝 x, ∀ w, f w = y → P (f w) = 0 := by
    apply over_compact hf.continuous
    intro w hw
    filter_upwards [hz ⟨w, hw⟩] with u hu
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨w, hw⟩ : Z)) hu
  refine ⟨1, fun _ => P, ?_⟩
  filter_upwards [hv, eventually_all.mpr ha, eventually_all.mpr hr] with y hy hy' hy''
  refine ⟨fun _ => ContMDiffAt.prod fun i _ => hy' i, ?_⟩
  change y ∈ range f ↔ ∀ _ : Fin 1, P y = 0
  constructor
  · rintro ⟨w, rfl⟩ _
    exact hy w rfl
  intro h
  obtain ⟨z, _, he⟩ := Finset.prod_eq_zero_iff.mp (h 0)
  exact hy'' z he

include e hf in
theorem analytic_range (hπ : ∀ z, π (f z) = 0) : analytic E π (range f) := by
  rcases (range f).subsingleton_or_nontrivial with hs|hs
  · obtain ⟨z⟩ := ‹ConnectedSpace M›.toNonempty
    obtain ⟨c⟩ := Target.exists_of_equiv e (f z)
    rw [hs.eq_singleton_of_mem (mem_range_self z)]
    exact c.singleton (hπ z)
  exact analytic_iff.mpr ⟨range_subset_iff.mpr hπ, (isCompact_range hf.continuous).isClosed,
    image_locus e hf hs⟩

include e hf hn in
theorem irred_range (hπ : ∀ z, π (f z) = 0) : Irred (analytic E π) (range f) := by
  refine ⟨analytic_range e hf hπ, hn.nonempty, fun A B hA hB h => ?_⟩
  rcases preimage_or_all hf hA with ha|ha
  · rcases preimage_or_all hf hB with hb|hb
    · exfalso
      apply (isPreconnected_range hf.continuous).infinite_of_nontrivial hn
      apply ((ha.union hb).image f).subset
      rintro _ ⟨z, rfl⟩
      refine ⟨z, ?_, rfl⟩
      exact (show f z ∈ A ∪ B from h ▸ mem_range_self z)
    exact Or.inr (Subset.antisymm hb (h.symm ▸ subset_union_right))
  exact Or.inl (Subset.antisymm ha (h.symm ▸ subset_union_left))

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
include hf in
theorem subset_of_infinite (hs : analytic E π S) (hi : (range f ∩ S).Infinite) :
    range f ⊆ S := by
  refine (preimage_or_all hf hs).resolve_left fun he => hi ((he.image f).subset ?_)
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  exact ⟨w, hw, rfl⟩

end ArchimedeanHeightPairing.Curve
