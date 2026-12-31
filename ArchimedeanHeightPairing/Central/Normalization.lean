module

public import ArchimedeanHeightPairing.Central.Puncture
public import ArchimedeanHeightPairing.Central.Removable
import Mathlib.Tactic

/-!
# Constancy on the normalization

Define the missing values by punctured limits in the centred charts.
This agrees with the old difference at every regular point. In each
chart it agrees on a whole neighbourhood with the harmonic extension.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

open InnerProductSpace

theorem harmonic_zero {f : ℂ → ℝ} {c : ℂ} (hf : HarmonicAt f c) :
    minusDDC f c 1 = 0 := by
  have hl := hf.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hl
  have he : levi f c 1 = 0 := by
    simpa [levi,second,iteratedFDeriv_two_apply] using hl
  rw [minusDDC,he,neg_zero,zero_div]

theorem branch_constant {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ,Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (g : KahlerForm 1 M) {f : M → ℝ}
    (hf : ∀ y, HarmonicAt (f ∘ (Curve.chart y).symm) (Curve.chart y y)) :
    ∃ k : ℝ, ∀ y, f y = k := by
  have hs := Curve.smooth_iff.mpr fun y =>
    (_root_.HarmonicAt.analyticAt (hf y)).contDiffAt (n := ∞)
  have hp := potential_curvature g hs
  apply g.eq_const_of_laplacian_eq_zero hs
  funext y
  have he := (Curve.trace_centre hp y).symm.trans (harmonic_zero (hf y))
  rw [hp.2,(mul_eq_zero.mp he).resolve_left (Curve.area_pos g (Curve.target y)).ne',mul_zero]
  rfl

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U U' T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]
    [MeasurableSpace X] [BorelSpace X]

variable {v : X → ℝ} {b' : ℕ → ℂ}
    (h : Limit D (measure A) b U T u) (h' : Limit D (measure A) b' U' T v)
include h h'

theorem constant (hr : Reduced D) (hi : A.Strict i) :
    ∃ k : ℝ, ∀ y : A.part i, A.curve i y ∈ reg D →
      u (A.curve i y) - v (A.curve i y) = k := by
  let f := (u-v) ∘ A.curve i
  let F := fun y => limUnder (𝓝[≠] (Curve.chart y y)) (f ∘ (Curve.chart y).symm)
  have he (y : A.part i) (hy : A.curve i y ∈ reg D) : F y = f y := by
    have hm : param A i y (Curve.chart y y) = A.curve i y := by
      rw [param,Function.comp_apply,(Curve.chart y).left_inv (Curve.source y)]
    have hf := (along_curve A i (Curve.target y) (by rwa [hm])).harmonic h.charts h'.charts
    have hc : ContinuousAt (f ∘ (Curve.chart y).symm) (Curve.chart y y) := hf.1.continuousAt
    exact (hc.continuousWithinAt (s := {Curve.chart y y}ᶜ)).tendsto.limUnder_eq.trans
      (congrArg f ((Curve.chart y).left_inv (Curve.source y)))
  have hh (y : A.part i) : HarmonicAt (F ∘ (Curve.chart y).symm) (Curve.chart y y) := by
    obtain ⟨r,hp,ha,hi'⟩ := punctured_difference hr hi h h' y
    obtain ⟨g,hg,hg'⟩ := harmonic_extension hp ha hi'
    have hy : F y = g (Curve.chart y y) :=
      ((hg.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hg').limUnder_eq
    apply (harmonicAt_congr_nhds _).mpr hg
    obtain ⟨s,hs,ht⟩ := puncture hr hi y
    have hS : ∀ᶠ w in 𝓝[≠] (Curve.chart y y), w ∈ ball (Curve.chart y y) s \ {Curve.chart y y} :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hs)) self_mem_nhdsWithin
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hS,hg'] with w hw hw'
      exact (he _ (ht w hw).2).trans hw'.symm
    · rw [Function.comp_apply,(Curve.chart y).left_inv (Curve.source y),hy]
  obtain ⟨k,hk⟩ := branch_constant (A.metric i) hh
  exact ⟨k,fun y hy => (he y hy).symm.trans (hk y)⟩

end ArchimedeanHeightPairing.Central
