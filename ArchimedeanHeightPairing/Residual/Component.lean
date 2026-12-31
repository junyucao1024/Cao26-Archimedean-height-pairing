module

public import ArchimedeanHeightPairing.Central.Parametrize
public import ArchimedeanHeightPairing.Central.Branches
public import ArchimedeanHeightPairing.Model.Tests
import Mathlib.Tactic

/-!
# Uniqueness of the central component through a regular point

A strict transform maps nonconstantly into the corresponding component.
On a regular disc its image cannot be contained in a discrete analytic set.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Branches

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

open Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable (A) {J T₁ : Irreducible D}

include A

theorem component_near (hx : x ∈ reg D) (hJ : x ∈ J.val) :
    ∀ᶠ y in 𝓝 x, D.π y = 0 → y ∈ J.val := by
  obtain ⟨hπ,C,hc⟩ := hx
  suffices hh : p C 0 ⁻¹' J.val ∈ 𝓝 (coord C x) by
    filter_upwards [(coord_hol hc).continuousAt.preimage_mem_nhds hh,
      C.chart.open_source.eventually_mem hc] with y hy hy' he
    exact recover hy' he ▸ (show p C 0 (coord C y) ∈ J.val from hy)
  by_contra hn
  have he := (mem_components_iff.mp J.property).1.1.equations (p_hol (mem_coord hc hπ))
  obtain ⟨g,hg,hg',he⟩ := he.proper hn
  have hne := hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg'
  have hm : ∀ᶠ y in 𝓝 x, D.π y = 0 → y ∈ J.val → y = x := by
    have ht := (coord_hol hc).continuousAt
    filter_upwards [ht.eventually he,ht.eventually (eventually_nhdsWithin_iff.mp hne),
      C.chart.open_source.eventually_mem hc] with y hy hz hy' hπ' hj
    have hw : coord C y = coord C x := by
      by_contra h
      exact hz h (hy (by rw [mem_preimage,recover hy' hπ']; exact hj))
    rw [← recover hy' hπ',hw,recover hc hπ]
  rw [← A.strictTransform_image J] at hJ
  obtain ⟨z,hz⟩ := hJ
  obtain ⟨c⟩ := Curve.Target.exists_of_equiv
    (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)) (A.curve _ z)
  obtain ⟨Q,hq⟩ := Curve.nonconstant_coordinate (A.curve_hol _) (A.strictTransform_strict J) z c
  apply hq
  rw [← hz] at hm
  filter_upwards [Curve.chart_transfer_symm ((A.curve_hol _ z).continuousAt.eventually hm)]
    with w hw
  have h := hw (A.curve_base _ _) (by rw [← A.strictTransform_image J];exact mem_range_self _)
  rw [h,Q.zero]
  rfl

theorem component_unique (hx : x ∈ reg D) (hJ : x ∈ J.val) (hT : x ∈ T₁.val) : J = T₁ := by
  by_contra hn
  have hm := A.component_near hx hJ
  rw [← A.strictTransform_image T₁] at hT
  obtain ⟨z,hz⟩ := hT
  rw [← hz] at hm
  have hi : (Curve.chart z) '' (A.curve (A.strictTransform T₁) ⁻¹' T₁.others) ∈
      𝓝 (Curve.chart z z) := by
    filter_upwards [Curve.chart_transfer_symm ((A.curve_hol _ z).continuousAt.eventually hm),
      (Curve.chart z).open_target.eventually_mem (Curve.target z)] with w hw ht
    refine ⟨(Curve.chart z).symm w,?_,(Curve.chart z).right_inv ht⟩
    exact mem_iUnion.mpr ⟨⟨J,hn⟩,hw (A.curve_base _ _)⟩
  exact infinite_of_mem_nhds _ hi ((A.other_preimage T₁).image _)

end ArchimedeanHeightPairing.Branches
