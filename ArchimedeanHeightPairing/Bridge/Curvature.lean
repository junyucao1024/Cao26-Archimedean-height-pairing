module

public import ArchimedeanHeightPairing.Bridge.Branch
public import ArchimedeanHeightPairing.Surface.Combination
import Mathlib.Tactic

/-!
# The two smooth terms in the curvature of a bridge

The identity is only needed along the nearby smooth fibres, so the
base logarithm is a constant in the calculation. After division by
that logarithm the second term has size O(1 / |log |s||) in mass.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

/-- All derivatives in this identity are taken along a single fibre. -/
@[expose] def SplitAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (π : Y → ℂ) (H : Y → ℝ) (F G : DiscForm Y) (x : Y) : Prop :=
  ∀ (p : ℂ → Y) (z : ℂ), p z = x → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p z →
    (∀ᶠ w in 𝓝 z, π (p w) = π x) →
      ContDiffAt ℝ ∞ (H ∘ p) z ∧
      DiscForm.dd H p z = ell (π x) * F p z + G p z

namespace Branches

variable {A : Branches B π} {v : A.Point → ℝ} {i : level π 0} {H p q : Y → ℝ}

theorem Presentation.split (h : A.Presentation v i H p q) :
    ∀ᶠ y in 𝓝 i.val, π y ≠ 0 → SplitAt B π H (DiscForm.dd p) (DiscForm.dd q) y := by
  let c := A.atCentre i
  filter_upwards [h.first.nearby, h.second.nearby, eventually_eventually_nhds.mpr h.eq,
    c.e.open_source.eventually_mem (A.chart_source i.property)] with y hp hq he hm hn u z e hu hf
  subst y
  have hp' := (hp.self.comp z (hol_smooth hu)).contDiffAt
  have hq' := (hq.self.comp z (hol_smooth hu)).contDiffAt
  let r := fun w => ell (π (u z)) * p (u w) + q (u w)
  have hr : ContDiffAt ℝ ∞ r z := (contDiffAt_const.mul hp').add hq'
  let f := fun w => (c.e (u w)).2
  let g := fun w => A.factor v i * ell (f w)
  have hg : ContDiffAt ℝ ∞ g z ∧ minusDDC g z 1 = 0 := by
    by_cases h0 : c.n = 0
    · have hz : A.factor v i = 0 := by simp [factor, show (A.atCentre i).n = 0 from h0]
      have he' : g = fun _ => 0 := by funext w; simp [g, hz]
      rw [he']
      exact ⟨contDiffAt_const, minusDDC_const _ _⟩
    have hn' : f z ≠ 0 := c.snd_ne hm h0 hn
    have ha : ContDiffAt ℂ ω f z := ((c.chart hm).comp z hu).contDiffAt.snd
    have hd : ContDiffAt ℝ ∞ (ell ∘ f) z :=
      (ell_smooth hn').comp z ((ha.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
    refine ⟨contDiffAt_const.mul hd, ?_⟩
    exact (minusDDC_mul hd (A.factor v i)).trans (by rw [minusDDC_ell ha hn', mul_zero])
  have he' : H ∘ u =ᶠ[𝓝 z] fun w => r w + g w := by
    filter_upwards [hf, hu.continuousAt.eventually he] with w hw hw'
    rw [Function.comp_apply, hw' (hw.trans_ne hn), hw, mul_comm (p _)]
  refine ⟨(hr.add hg.1).congr_of_eventuallyEq he', ?_⟩
  change minusDDC (H ∘ u) z 1 = _
  rw [minusDDC_congr he', minusDDC_add hr hg.1, hg.2, add_zero]
  exact (minusDDC_add (contDiffAt_const.mul hp') hq').trans
    (congrArg (· + _) (minusDDC_mul hp' (ell (π (u z)))))

namespace Bridge

variable (L : A.Bridge v)

/-- The support restrictions needed to assemble the local curvature
formulas. These are consequences of the presentation at the centre. -/
@[expose] def valid (i : level π 0) : Set Y :=
  {y | SmoothNear B (L.p i) y ∧ SmoothNear B (L.q i) y ∧
    (π y ≠ 0 → SplitAt B π L.H (DiscForm.dd (L.p i)) (DiscForm.dd (L.q i)) y) ∧
    (∀ z : A.Point, z.val = y →
      DiscForm.dd (L.p i) z.cross.left 0 = minusDDC (v ∘ z.param) 0 1) ∧
    ∀ a : A.Index → ℝ, v = a ∘ A.label → ∀ᶠ w in 𝓝 y, L.p i w = v (A.primary i)}

theorem valid_mem (hv : Smooth 1 v) (i : level π 0) : L.valid i ∈ 𝓝 i.val :=
  (L.data i).first.nearby.and ((L.data i).second.nearby.and ((L.data i).split.and
    (((L.data i).equation_near hv).and (L.data i).constant_near)))

variable [IsManifold 𝓘(ℂ, B) ω Y]

theorem combine (P : Partition B (level π 0) L.valid) :
    let F := P.combine (fun i => DiscForm.dd (L.p i))
    let G := P.combine (fun i => DiscForm.dd (L.q i))
    (∀ y, DiscForm.SmoothAt B F y) ∧ (∀ y, DiscForm.SmoothAt B G y) ∧
    (∀ z : A.Point, F z.cross.left 0 = minusDDC (v ∘ z.param) 0 1) ∧
    (∀ x, π x = 0 → ∀ᶠ y in 𝓝 x, π y ≠ 0 → SplitAt B π L.H F G y) ∧
    (∀ a : A.Index → ℝ, v = a ∘ A.label → ∀ (u : ℂ → Y) (z : ℂ),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z → F u z = 0) := by
  intro F G
  refine ⟨fun _ => P.combine_smooth fun _ h => DiscForm.dd_smooth h.1,
    fun _ => P.combine_smooth fun _ h => DiscForm.dd_smooth h.2.1, ?_, ?_, ?_⟩
  · intro z
    have hz : z.cross.left 0 = z.val := z.centre
    exact P.combine_eq (by rw [hz]; exact (P.sum _ z.central).self_of_nhds)
      fun _ h => h.2.2.2.1 z hz.symm
  · intro x hx
    filter_upwards [P.sum x hx] with y hy hn u z e hu he
    subst y
    have hi : ∃ i, P.χ i (u z) ≠ 0 := by
      by_contra! h
      simp [h] at hy
    obtain ⟨i, hi⟩ := hi
    have hh (i : P.centres) (hi : P.χ i (u z) ≠ 0) :=
      (P.active hi).2.2.1 hn u z rfl hu he
    refine ⟨(hh i hi).1, ?_⟩
    unfold F G
    simp only [Partition.combine, Finset.sum_apply, DiscForm.scale, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ j, P.χ j (u z) * DiscForm.dd L.H u z := by rw [← Finset.sum_mul, hy, one_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : P.χ j (u z) = 0
        · simp [hj]
        rw [(hh j hj).2]
        ring
  · intro a ha u z hu
    unfold F
    simp only [Partition.combine, Finset.sum_apply, DiscForm.scale]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P.χ j (u z) = 0
    · rw [hj, zero_mul]
    have he : L.p j.val ∘ u =ᶠ[𝓝 z] fun _ => v (A.primary j.val) :=
      hu.continuousAt.eventually ((P.active hj).2.2.2.2 a ha)
    rw [DiscForm.dd, minusDDC_congr he, minusDDC_const, mul_zero]

theorem decompose [FiniteDimensional ℂ B] [T2Space Y] [SecondCountableTopology Y]
    (hv : Smooth 1 v) :
    ∃ F G : DiscForm Y, (∀ y, DiscForm.SmoothAt B F y) ∧ (∀ y, DiscForm.SmoothAt B G y) ∧
      (∀ z : A.Point, F z.cross.left 0 = minusDDC (v ∘ z.param) 0 1) ∧
      (∀ x, π x = 0 → ∀ᶠ y in 𝓝 x, π y ≠ 0 → SplitAt B π L.H F G y) ∧
      (∀ a : A.Index → ℝ, v = a ∘ A.label → ∀ (u : ℂ → Y) (z : ℂ),
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z → F u z = 0) := by
  obtain ⟨P⟩ := Partition.exists_near B A.compact (L.valid_mem hv)
  exact ⟨_, _, L.combine P⟩

end Bridge
end Branches
end ArchimedeanHeightPairing
