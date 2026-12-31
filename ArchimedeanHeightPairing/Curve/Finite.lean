module

public import ArchimedeanHeightPairing.Curve.Coordinate
public import ArchimedeanHeightPairing.FibreAnalysis.Central.Decomposition
import Mathlib.Tactic

/-!
# Analytic sets on a compact connected curve

An analytic inverse image on such a curve is either finite or the
whole curve. The coordinate argument uses the isolated zero theorem.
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

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem chart_transfer {x : M} {P : M → Prop}
    (h : ∀ᶠ z in 𝓝 (chart x x), P ((chart x).symm z)) : ∀ᶠ y in 𝓝 x, P y := by
  filter_upwards [((chart x).continuousAt (source x)).eventually h,
    (chart x).open_source.eventually_mem (source x)] with y hy hy'
  rwa [(chart x).left_inv hy'] at hy

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem chart_transfer_symm {x : M} {P : M → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (chart x x), P ((chart x).symm z) := by
  have ht := ((chart x).continuousAt_symm (target x)).tendsto
  rw [(chart x).left_inv (source x)] at ht
  exact ht.eventually h

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem discrete_outside {T : Set M} {x : M} (h : Equations ((chart x).symm ⁻¹' T) (chart x x))
    (hn : T ∉ 𝓝 x) : ∀ᶠ y in 𝓝 x, y ∈ T → y = x := by
  obtain ⟨g, hg, hg', he⟩ := h.proper fun hh => hn (chart_transfer (P := (· ∈ T)) hh)
  have hne := hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg'
  apply chart_transfer
  filter_upwards [he, eventually_nhdsWithin_iff.mp hne] with z hz hz' hm
  have hc : z = chart x x := Classical.byContradiction fun hzw : z ≠ chart x x => hz' hzw (hz hm)
  rw [hc, (chart x).left_inv (source x)]

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem clopen_interior {T : Set M} (h : ∀ x, Equations ((chart x).symm ⁻¹' T) (chart x x)) :
    IsClopen (interior T) := by
  refine ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_interior⟩
  by_contra hn
  have hh := discrete_outside (h x) (mt mem_interior_iff_mem_nhds.mpr hn)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _ hh
  exact hn ((show y = x from hy (interior_subset hy')) ▸ hy')

theorem finite_of_isolated {P : Type*} [TopologicalSpace P] {T : Set P} (hc : IsCompact T)
    (he : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ T → y = x) : T.Finite := by
  apply hc.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, hU, ho, hu⟩ := eventually_nhds_iff.mp (he x hx)
  refine ⟨U, ho, ?_⟩
  apply Subset.antisymm
  · intro y hy
    exact hU y hy.1 hy.2
  · exact singleton_subset_iff.mpr ⟨hu, hx⟩

variable [CompactSpace M] [ConnectedSpace M]

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem finite_or_all {T : Set M} (hc : IsClosed T)
    (h : ∀ x, Equations ((chart x).symm ⁻¹' T) (chart x x)) :
    T.Finite ∨ T = univ := by
  by_cases he : (interior T).Nonempty
  · have ht := interior_subset (s := T)
    rw [(clopen_interior h).eq_univ he] at ht
    exact Or.inr (eq_univ_of_univ_subset ht)
  refine Or.inl (finite_of_isolated hc.isCompact fun x _ => discrete_outside (h x) fun ht => ?_)
  exact he ⟨x, mem_interior_iff_mem_nhds.mpr ht⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem preimage_or_all (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hs : analytic E π S) : (f ⁻¹' S).Finite ∨ range f ⊆ S := by
  have h := finite_or_all (hs.2.1.preimage hf.continuous) fun x =>
    hs.equations ((hf _).comp _ (backward (target x)))
  exact h.imp_right fun he _ ⟨x, hx⟩ => hx ▸ (show x ∈ f ⁻¹' S by rw [he]; trivial)

end ArchimedeanHeightPairing.Curve
