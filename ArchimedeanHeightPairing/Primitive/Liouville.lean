module

public import ArchimedeanHeightPairing.Primitive.Bound
import Mathlib.Tactic

/-!
# A finite exceptional set on the sphere

Sending each finite comparison point to infinity avoids any regularity
assumption on the continuous extension across the exceptional set.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]


namespace SphereMaximum

open Lelong

@[expose] def center (y : ℂ) (w : ℂ) : Base :=
  OnePoint.map (fun t => y + t) (Sphere.invChart.symm w)

theorem center_apply {w : ℂ} (y : ℂ) (hw : w ≠ 0) :
    center y w = ((y + w⁻¹ : ℂ) : Base) := by
  rw [center,Sphere.invChart_symm_of_ne_zero hw,OnePoint.map_some]

theorem continuous_center (y : ℂ) : Continuous (center y) := by
  have hh : Tendsto (fun t => y + t) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact]
    exact (Homeomorph.addLeft y).isClosedEmbedding.tendsto_cocompact
  apply (OnePoint.continuous_map (continuous_const.add continuous_id) hh).comp
  exact continuousOn_univ.mp Sphere.invChart.continuousOn_symm

theorem tendsto_center (y : ℂ) : Tendsto (center y) (cocompact ℂ) (𝓝 (y : Base)) := by
  rw [← Metric.cobounded_eq_cocompact]
  have h : Tendsto (fun w : ℂ => y + w⁻¹) (Bornology.cobounded ℂ) (𝓝 y) := by
    simpa only [add_zero] using tendsto_const_nhds (x := y) |>.add tendsto_inv₀_cobounded
  refine (OnePoint.continuous_coe.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with w hw
  exact (center_apply _ (fun hn => hw (by simp [hn]))).symm

theorem change {G : ℂ → ℝ} {p : ℂ → ℂ} {w : ℂ} (hp : ContDiffAt ℂ ω p w)
    (h : ContDiffAt ℝ ∞ G (p w) ∧ dd G (p w) ≤ 0) :
    ContDiffAt ℝ ∞ (G ∘ p) w ∧ dd (G ∘ p) w ≤ 0 := by
  refine ⟨h.1.comp _ (hol_smooth hp.contMDiffAt).contDiffAt,?_⟩
  have hm := Form.dd_smul G (p w) 1 (fderiv ℂ p w 1)
  rw [smul_eq_mul,mul_one] at hm
  rw [dd,minusDDC_comp h.1 hp,hm]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.2

variable {F : Surface E X} {k : Base → ℝ}

theorem comparison (hc : Continuous k) (hg : ∀ s ∈ locus F,
    ContDiffAt ℝ ∞ (fun s : ℂ => k s) s ∧ dd (fun s : ℂ => k s) s ≤ 0)
    {u : ℂ} (hu : u ∈ locus F) (y : ℂ) : k u ≤ k y := by
  by_cases h : u = y
  · exact le_of_eq (by rw [h])
  let p (w : ℂ) := y + w⁻¹
  let T := insert (0 : ℂ) (p ⁻¹' punctures F)
  have ht : T.Finite := ((finite_punctures F).preimage
    (show Function.Injective p from fun _ _ he => inv_injective (add_left_cancel he)).injOn).insert _
  have hg' (w : ℂ) (hw : w ∉ T) :
      ContDiffAt ℝ ∞ (k ∘ center y) w ∧ dd (k ∘ center y) w ≤ 0 := by
    have hn : w ≠ 0 := fun e => hw (Or.inl e)
    have hi : p w ∈ locus F := fun he => hw (Or.inr he)
    have hp : ContDiffAt ℂ ω p w := contDiffAt_const.add (contDiffAt_id.inv hn)
    have he : k ∘ center y =ᶠ[𝓝 w] (fun s : ℂ => k s) ∘ p := by
      filter_upwards [isOpen_ne.eventually_mem hn] with a ha
      exact congrArg k (center_apply y ha)
    obtain ⟨h1,h2⟩ := change hp (hg _ hi)
    refine ⟨h1.congr_of_eventuallyEq he,?_⟩
    rwa [dd,minusDDC_congr he]
  have hn : (u-y)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr h)
  have hp : p (u-y)⁻¹ = u := by simp [p]
  have hi : (u-y)⁻¹ ∉ T := fun hx => hx.elim hn (fun he => hu (hp ▸
    (show p (u-y)⁻¹ ∈ punctures F from he)))
  have hb := bound ht (hc.comp (continuous_center y))
    (hc.continuousAt.tendsto.comp (tendsto_center y)) hg' hi
  rw [Function.comp_apply,center_apply y hn] at hb
  simpa only [inv_inv,add_sub_cancel] using hb

theorem zero (hc : Continuous k) (hg : ∀ s ∈ locus F,
    ContDiffAt ℝ ∞ (fun s : ℂ => k s) s ∧ dd (fun s : ℂ => k s) s ≤ 0)
    {s : ℂ} (hs : s ∈ locus F) : dd (fun s : ℂ => k s) s = 0 := by
  refine le_antisymm (hg s hs).2 (local_max (hg s hs).1 ?_)
  filter_upwards [(open_locus F).eventually_mem hs] with w hw
  exact comparison hc hg hw s

end SphereMaximum

end ArchimedeanHeightPairing.Elliptic
