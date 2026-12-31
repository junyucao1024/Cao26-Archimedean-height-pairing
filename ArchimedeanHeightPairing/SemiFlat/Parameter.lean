module

public import ArchimedeanHeightPairing.SemiFlat.Divergence
public import ArchimedeanHeightPairing.Smooth.Integral
import Mathlib.Tactic

/-!
# Differentiating twice over a fixed compact disc
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Curvature

open Lelong

variable {p : Plane} {f g : Plane → ℝ} {C : Plane → Plane → ℝ}


open ArchimedeanHeightPairing.Regular Sections

variable {K : Set ℂ} {s z : ℂ}

/-- The ordinary derivative of a horizontal slice in the direction `u`. -/
theorem slice_h (hf : Reg f (s,z)) (u : ℂ) :
    dir u (fun t => f (t,z)) s = dir (u,0) f (s,z) := by
  have ha := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const z s)
  rw [dir,show fderiv ℝ (fun t => f (t,z)) s = _ from (hf.diff.comp s ha).fderiv]
  simp [dir]

theorem slice_v (hf : Reg f (s,z)) (u : ℂ) :
    dir u (fun t => f (s,t)) z = dir (0,u) f (s,z) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id z)
  rw [dir,show fderiv ℝ (fun t => f (s,t)) z = _ from (hf.diff.comp z ha).fderiv]
  simp [dir]

@[expose] def avg (K : Set ℂ) (f : Plane → ℝ) (t : ℂ) := ∫ w in K, f (t,w)

theorem avg_smooth (hc : IsCompact K) (hf : ∀ z ∈ K, Reg f (s,z)) :
    ContDiffAt ℝ ∞ (avg K f) s := by
  have hi : IntegrableOn (fun _ : ℂ => (1 : ℝ)) K :=
    integrableOn_const hc.measure_lt_top.ne
  have h := under_integral (g := fun t w => f (t,w)) hc hc.measurableSet hi
    (fun w hw => (hf _ hw).here)
  simp only [mul_one] at h
  exact h

theorem avg_der (hc : IsCompact K) (hf : ∀ z ∈ K, Reg f (s,z)) (v : ℂ) :
    dir v (avg K f) =ᶠ[𝓝 s] avg K (dir (v,0) f) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let g := fun t (z : K) => f (t,z.val)
  have h : Sections.Local Subtype.val g s :=
    ⟨continuous_subtypeVal,fun z => ⟨_,(hf z z.property).here,Eventually.of_forall fun _ => rfl⟩⟩
  have hi : IntegrableOn (fun _ : ℂ => (1 : ℝ)) K :=
    integrableOn_const hc.measure_lt_top.ne
  have hw := (integrableOn_iff_comap_subtypeVal hc.measurableSet).mp hi
  have he : avg K f =ᶠ[𝓝 s] integrate hw ∘ pack g := by
    filter_upwards [h.packed] with t ht
    rw [avg,Function.comp_apply,integrate_apply,← integral_subtype_comap hc.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ht,g,Function.comp_apply,mul_one])
  have hn : ∀ᶠ t in 𝓝 s, ∀ z : K, Reg f (t,z.val) :=
    tube (P := fun t (z : K) => Reg f (t,z.val)) fun z =>
      (continuousAt_fst.prodMk_nhds (continuous_subtypeVal.comp continuous_snd).continuousAt).eventually
        (hf z z.property).near
  filter_upwards [eventually_eventually_nhds.mpr he,h.eventually_derivative,
    h.derivative.packed,hn] with t ht hd hp hr
  have hd' := ((integrate hw).hasFDerivAt.comp t hd).congr_of_eventuallyEq ht
  rw [dir,hd'.fderiv,ContinuousLinearMap.comp_apply,integrate_apply,avg,
    ← integral_subtype_comap hc.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  simp only [assemble_apply,hp,Function.comp_apply,mul_one]
  exact slice_h (hr z) v

theorem avg_second (hc : IsCompact K) (hf : ∀ z ∈ K, Reg f (s,z)) (v : ℂ) :
    second (avg K f) s v = avg K (dir (v,0) (dir (v,0) f)) s := by
  have hd := ((avg_smooth hc hf).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v s)
  have h : second (avg K f) s v = dir v (dir v (avg K f)) s := by
    rw [dir,show fderiv ℝ (dir v (avg K f)) s = _ from he.fderiv]
    simp [second]
  rw [h,dir,(avg_der hc hf v).fderiv_eq]
  exact (avg_der hc (fun z hz => (hf z hz).der (v,0)) v).self_of_nhds

theorem reg_integrable (hc : IsCompact K) (hf : ∀ z ∈ K, Reg f (s,z)) :
    IntegrableOn (fun w => f (s,w)) K := by
  refine ContinuousOn.integrableOn_compact hc fun w hw => ?_
  exact ((hf w hw).here.continuousAt.comp (continuousAt_const.prodMk_nhds
    continuousAt_id)).continuousWithinAt

theorem avg_dd (hc : IsCompact K) (hf : ∀ z ∈ K, Reg f (s,z)) :
    dd (avg K f) s = avg K (H (minusDDC f)) s := by
  have hi (v : Plane) := reg_integrable hc (s := s) (f := dir v (dir v f))
    (fun w hw => ((hf w hw).der v).der v)
  have he : ih = (Complex.I,0) := by simp [ih,horiz]
  rw [dd,minusDDC,levi,smul_eq_mul,mul_one,avg_second hc hf,avg_second hc hf,
    ← show horiz = (1,0) from rfl,← he,avg,avg,avg,← integral_add (hi horiz) (hi ih),
    ← integral_neg,← integral_div]
  apply setIntegral_congr_fun hc.measurableSet
  intro w hw
  dsimp only
  rw [horizontal (hf w hw),κ]
  ring

end Curvature

end ArchimedeanHeightPairing.Elliptic
