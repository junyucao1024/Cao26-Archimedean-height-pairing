module

public import ArchimedeanHeightPairing.Central.BranchChart
public import ArchimedeanHeightPairing.Curve.Integral
import Mathlib.Tactic

/-!
# The Dirichlet integral at a missing point

On a punctured coordinate disc of the normalization, changing variables
in each finite energy integral controls the Dirichlet integral of the
harmonic difference. The radius may depend on the centre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U U' T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

open InnerProductSpace

variable {v : X → ℝ} {b' : ℕ → ℂ}

theorem puncture (hr : Reduced D) (hi : A.Strict i) (y : A.part i) :
    ∃ r > 0, ∀ w ∈ ball (Curve.chart y y) r \ {Curve.chart y y},
      w ∈ (Curve.chart y).target ∧ param A i y w ∈ reg D := by
  let F := {z : A.part i | A.curve i z ∉ reg D} \ {y}
  have hf : IsClosed F := (missing_finite hr hi).sdiff.isClosed
  have hy : y ∈ Fᶜ := fun h => h.2 rfl
  have hc := (Curve.chart y).continuousAt_symm (Curve.target y)
  have hm : (Curve.chart y).symm (Curve.chart y y) ∈ Fᶜ := by
    rwa [(Curve.chart y).left_inv (Curve.source y)]
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem
    ((Curve.chart y).open_target.mem_nhds (Curve.target y))
    (hc.preimage_mem_nhds (hf.isOpen_compl.mem_nhds hm)))
  refine ⟨r,hp,fun w hw => ⟨(hs hw.1).1,?_⟩⟩
  by_contra hn
  refine (hs hw.1).2 ⟨hn,fun he => hw.2 ?_⟩
  exact ((Curve.chart y).right_inv (hs hw.1).1).symm.trans (congrArg (Curve.chart y) he)

variable [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
theorem integrable_chart (h : Limit D (measure A) b U T u) (y : A.part i)
    {S : Set ℂ} (ho : IsOpen S) (hs : ∀ w ∈ S,
      w ∈ (Curve.chart y).target ∧ param A i y w ∈ reg D) :
    IntegrableOn (grad (u ∘ param A i y)) S := by
  obtain ⟨e,hd,he⟩ := h.energy.2
  have ht : S ⊆ (Curve.chart y).target := fun w hw => (hs w hw).1
  apply (Curve.chart_change _ y ho ht (weight_integrable A i he)).1.congr_fun _ ho.measurableSet
  exact fun w hw => (energy_chart A i h.charts hd (hs w hw).1 (hs w hw).2).symm

theorem punctured_difference (hr : Reduced D) (hi : A.Strict i)
    (h : Limit D (measure A) b U T u) (h' : Limit D (measure A) b' U' T v)
    (y : A.part i) :
    ∃ r > 0, let S := ball (Curve.chart y y) r \ {Curve.chart y y}
             let f := (u-v) ∘ param A i y
             HarmonicOnNhd f S ∧ IntegrableOn (grad f) S := by
  obtain ⟨r,hp,hs⟩ := puncture hr hi y
  let S := ball (Curve.chart y y) r \ {Curve.chart y y}
  let f := (u-v) ∘ param A i y
  have ho : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have ha (w) (hw : w ∈ S) := along_curve A i (hs w hw).1 (hs w hw).2
  have hh : HarmonicOnNhd f S := fun w hw => (ha w hw).harmonic h.charts h'.charts
  refine ⟨r,hp,hh,?_⟩
  have hc : ContinuousOn (grad f) S := by
    intro w hw
    have hg : AnalyticAt ℂ (complexGradient f) w := _root_.HarmonicAt.analyticAt_complex_partial (hh w hw)
    rw [show grad f = fun z => ‖complexGradient f z‖^2 from funext fun z => (gradient_norm f z).symm]
    exact (hg.continuousAt.norm.pow 2).continuousWithinAt
  have h₁ := integrable_chart h y ho hs
  have h₂ := integrable_chart h' y ho hs
  apply ((Integrable.add h₁ h₂).const_mul 2).mono' (hc.aestronglyMeasurable ho.measurableSet)
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (grad_nonneg _ _)]
  exact grad_sub ((ha w hw).differentiable h.charts) ((ha w hw).differentiable h'.charts)

end ArchimedeanHeightPairing.Central
