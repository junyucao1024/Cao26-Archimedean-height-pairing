module

public import ArchimedeanHeightPairing.Normalization.Multiplicity
import Mathlib.Tactic

/-!
# Componentwise Poisson solutions

The potentials on distinct components need not agree over a node. The
equation is stated in each branch parameter. The values over a node
will later be joined by a harmonic function on the annulus.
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

@[expose] def assemble (v : ∀ i, A.part i → ℝ) (z : A.Point) := v _ (A.onPart z)

theorem assemble_part (v : ∀ i, A.part i → ℝ) (i : A.Index) (z : A.part i) :
    A.assemble v z.val = v i z := by
  obtain ⟨p, hp⟩ := z
  change A.label p = i at hp
  subst i
  rfl

theorem assemble_param (v : ∀ i, A.part i → ℝ) (z : A.Point) :
    A.assemble v ∘ z.param =ᶠ[𝓝 0]
      v _ ∘ (Curve.chart (A.onPart z)).symm := by
  have h := part_chart (A.onPart z)
  filter_upwards [h] with w hw
  have he : ((Curve.chart (A.onPart z)).symm w).val = z.param w := hw
  exact (congrArg (A.assemble v) he.symm).trans (A.assemble_part v _ _)

theorem smooth_iff {v : A.Point → ℝ} :
    Smooth 1 v ↔ ∀ z : A.Point, ContDiffAt ℝ ∞ (v ∘ z.param) 0 := by
  rw [Curve.smooth_iff]
  simp only [point_chart, param_eq]

theorem assemble_smooth {v : ∀ i, A.part i → ℝ} (hv : ∀ i, Smooth 1 (v i)) :
    Smooth 1 (A.assemble v) := by
  refine A.smooth_iff.mpr fun z => ?_
  have h := Curve.smooth_iff.mp (hv _) (A.onPart z)
  rw [centre_zero] at h
  exact h.congr_of_eventuallyEq (A.assemble_param v z)

theorem constants_smooth (a : A.Index → ℝ) : Smooth 1 (a ∘ A.label) := by
  intro z
  exact (contMDiffAt_const (c := a (A.label z))).congr_of_eventuallyEq
    ((A.label_near z).mono fun _ h => congrArg a h)

/-- Vanishing along the tangent to each branch, including the two
one-sided restrictions over crossings. -/
@[expose] def TangentialZero (F : DiscForm Y) := ∀ z : A.Point, F z.cross.left 0 = 0

variable {A} {F : DiscForm Y}

theorem TangentialZero.on_chart (h : A.TangentialZero F)
    (hf : ∀ y, π y = 0 → DiscForm.RegularAt B F y)
    (z : A.Point) {w : ℂ} (hw : w ∈ z.domain) :
    F z.cross.left w = 0 := by
  let p := z.param w
  let u := p.coord ∘ z.param
  have hp : u w = 0 := p.coord_self
  have hu : ContDiffAt ℂ ω u w := z.transition hw p.patch_mem
  have he : z.cross.left =ᶠ[𝓝 w] p.cross.left ∘ u := by
    have hm : u w ∈ p.domain := hp.symm ▸ p.zero
    filter_upwards [z.domain_open.eventually_mem hw, z.transition_inverse hw p.patch_mem,
      hu.continuousAt.eventually (p.domain_open.eventually_mem hm)] with v hv he' hm'
    exact (z.param_val hv).symm.trans
      ((congrArg Point.val he'.symm).trans (p.param_val hm'))
  have hr := hf _ (z.cross.left_base hw)
  rw [hr.congr rfl he]
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p.cross.left (u w) := by
    rw [hp]
    exact p.cross.left_hol p.cross.zero
  rw [hr.comp he.eq_of_nhds.symm ha hu, hp, h p, mul_zero]

variable [T2Space Y]

theorem density_at_centre (hf : ∀ y, π y = 0 → DiscForm.RegularAt B F y)
    {i : A.Index} (z : A.part i) :
    Curve.area (A.metric i) z 0 * A.density F i z = F z.val.cross.left 0 := by
  have h := Curve.coefficient_self (A.metric i) (DiscForm.pull (A.loc i) F) z
  rw [centre_zero] at h
  have hπ : π ((A.loc i ∘ (Curve.chart z).symm) 0) = 0 := loc_central _
  exact h.trans ((hf _ hπ).congr rfl (loc_chart z))

theorem TangentialZero.deg (h : A.TangentialZero F)
    (hf : ∀ y, π y = 0 → DiscForm.RegularAt B F y) : A.deg F = 0 := by
  funext i
  have hz : A.density F i = 0 := by
    funext z
    have hp := Curve.area_pos (A.metric i) (Curve.target z)
    rw [centre_zero] at hp
    exact (mul_eq_zero.mp ((density_at_centre hf z).trans (h _))).resolve_left hp.ne'
  change (∫ z, A.density F i z ∂(A.metric i).volume) = 0
  rw [hz]
  exact integral_zero _ _

theorem solve (hf : ∀ y, π y = 0 → DiscForm.RegularAt B F y) (h0 : A.deg F = 0) :
    ∃ v : A.Point → ℝ, Smooth 1 v ∧
      ∀ z : A.Point, minusDDC (v ∘ z.param) 0 1 = F z.cross.left 0 := by
  have h (i : A.Index) := Curve.solve (A.metric i) (part_regular hf i) (congrFun h0 i)
  choose u hu he using h
  refine ⟨_, A.assemble_smooth hu, fun z => ?_⟩
  let x := A.onPart z
  have ht := Curve.target x
  rw [centre_zero] at ht
  have h₁ := he _ x 0 ht
  have h₂ := loc_chart x
  exact (minusDDC_congr (A.assemble_param u z) 1).trans
    (h₁.trans ((hf _ (loc_central _)).congr rfl h₂))

end Branches
end ArchimedeanHeightPairing
