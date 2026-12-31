module

public import ArchimedeanHeightPairing.Surface.Partition
import Mathlib.Tactic

/-!
# Smooth combinations of local form coefficients

Only the indices with the point in the closed support of the cutoff
need smooth coefficients. This permits local primitives to be used
without extending them across the boundary of their charts.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace DiscForm

variable {F G : DiscForm Y}

theorem SmoothAt.zero : SmoothAt B (0 : DiscForm Y) x where
  smooth _ _ := contDiffAt_const
  congr _ _ := rfl
  comp _ _ _ := (mul_zero _).symm
  plane _ _ := ⟨fun _ => 0, fun _ => contDiffAt_const, Eventually.of_forall fun _ _ _ _ _ => rfl⟩

theorem SmoothAt.add (h : SmoothAt B F x) (h' : SmoothAt B G x) :
    SmoothAt B (F + G) x where
  smooth e hp := (h.smooth e hp).add (h'.smooth e hp)
  congr e he := congrArg₂ (· + ·) (h.congr e he) (h'.congr e he)
  comp e hp hu := by simp only [Pi.add_apply, h.comp e hp hu, h'.comp e hp hu, mul_add]
  plane e hp := by
    obtain ⟨f, hf, hh⟩ := h.plane e hp
    obtain ⟨g, hg, hi⟩ := h'.plane e hp
    refine ⟨f + g, fun v => (hf v).add (hg v), ?_⟩
    filter_upwards [hh, hi] with w hw hw' u a he hu
    exact congrArg₂ (· + ·) (hw u a he hu) (hw' u a he hu)

theorem SmoothAt.sum {ι : Type*} [Fintype ι] {f : ι → DiscForm Y}
    (h : ∀ i, SmoothAt B (f i) x) : SmoothAt B (∑ i, f i) x := by
  classical
  suffices ∀ s : Finset ι, SmoothAt B (∑ i ∈ s, f i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

@[expose] def scale (f : Y → ℝ) (F : DiscForm Y) : DiscForm Y :=
  fun p z => f (p z) * F p z

theorem SmoothAt.scale {f : Y → ℝ} (hf : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f x)
    (h : SmoothAt B F x) : SmoothAt B (DiscForm.scale f F) x where
  smooth e hp := ((hf.comp_of_eq (hol_smooth hp) e).contDiffAt).mul (h.smooth e hp)
  congr e he := congrArg₂ (· * ·) (congrArg f he.eq_of_nhds) (h.congr e he)
  comp e hp hu := by
    simp only [DiscForm.scale, Function.comp_apply, h.comp e hp hu]
    ring
  plane := by
    intro p z e hp
    obtain ⟨g, hg, hi⟩ := h.plane e hp
    have hd := (hf.comp_of_eq (hol_smooth hp) e).contDiffAt
    refine ⟨fun v => f (p v.1) * g v, fun v =>
      (hd.comp (f := Prod.fst) (z, v) contDiffAt_fst).mul (hg v), ?_⟩
    filter_upwards [hi] with w hw u a he hu
    subst w
    exact congrArg (_ * ·) (hw u a rfl hu)

theorem SmoothAt.scale_off {f : Y → ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = 0) :
    SmoothAt B (DiscForm.scale f F) x := by
  have hh {p : ℂ → Y} {z : ℂ} (e : p z = x) : DiscForm.scale f F p z = 0 := by
    rw [DiscForm.scale, e, hf.self_of_nhds, zero_mul]
  constructor
  · constructor
    · intro p z e hp
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hp.continuousAt.eventually (e.symm ▸ hf)] with w hw
      rw [DiscForm.scale, hw, zero_mul]
    · intro p q z e he
      exact (hh e).trans (hh (he.eq_of_nhds.symm.trans e)).symm
    · intro p u z e _ _
      rw [hh (p := p ∘ u) (z := z) e, hh e, mul_zero]
  · intro p z e hp
    refine ⟨fun _ => 0, fun _ => contDiffAt_const, ?_⟩
    filter_upwards [hp.continuousAt.eventually (e.symm ▸ hf)] with w hw u a he _
    rw [DiscForm.scale, Function.comp_apply, he, hw, zero_mul]

end DiscForm

namespace Partition

variable {K : Set Y} {U : K → Set Y} (P : Partition B K U)

@[expose] def combine (F : K → DiscForm Y) : DiscForm Y :=
  ∑ i, DiscForm.scale (P.χ i) (F i.val)

theorem combine_smooth {F : K → DiscForm Y} (h : ∀ i, x ∈ U i → DiscForm.SmoothAt B (F i) x) :
    DiscForm.SmoothAt B (P.combine F) x := by
  apply DiscForm.SmoothAt.sum
  intro i
  by_cases hi : x ∈ tsupport (P.χ i)
  · exact (h i.val (P.support i hi)).scale (P.smooth i x)
  exact .scale_off (P.off i hi)

theorem combine_eq {F : K → DiscForm Y} {p : ℂ → Y} {z : ℂ} {a : ℝ}
    (hs : ∑ i, P.χ i (p z) = 1) (h : ∀ i, p z ∈ U i → F i p z = a) :
    P.combine F p z = a := by
  simp only [combine, Finset.sum_apply, DiscForm.scale]
  calc
    _ = ∑ i, P.χ i (p z) * a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : P.χ i (p z) = 0
      · simp [he]
      rw [h i.val (P.support i (subset_tsupport (P.χ i) he))]
    _ = a := by rw [← Finset.sum_mul, hs, one_mul]

end Partition
end ArchimedeanHeightPairing
