module

public import ArchimedeanHeightPairing.Fibre.Line
public import ArchimedeanHeightPairing.FibreAnalysis.Applications.Dominance
import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.Tactic

/-!
# Smooth real (1,1)-forms

A real form is recorded by α(v,iv) on the complex tangent bundle.
The parallelogram law and complex homogeneity specify a Hermitian
quadratic form. Smoothness is required on the preferred charts, in
both the point and tangent variables. There is no closedness condition.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

structure Form (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] where
  eval : TangentBundle 𝓘(ℂ, E) X → ℝ
  continuous : Continuous eval
  homogeneous : ∀ x (v : TangentSpace 𝓘(ℂ, E) x) (c : ℂ),
    eval ⟨x, c • v⟩ = ‖c‖ ^ 2 * eval ⟨x, v⟩
  quadratic : ∀ x (u v : TangentSpace 𝓘(ℂ, E) x),
    eval ⟨x, u + v⟩ + eval ⟨x, u - v⟩ = 2 * eval ⟨x, u⟩ + 2 * eval ⟨x, v⟩
  smooth : ∀ x : X, ∀ v : E, ContDiffAt ℝ ∞
    (fun p : E × E => eval ⟨(chartAt E x).symm p.1,
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm p.1 p.2⟩) (chartAt E x x, v)

namespace Form

variable (α : Form E X) {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {f g : A → X} {z : A}

@[expose] def pull (f : A → X) (z v : A) : ℝ :=
  α.eval ⟨f z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) f z v⟩

theorem pull_congr (h : f =ᶠ[𝓝 z] g) (v : A) :
    α.pull f z v = α.pull g z v := by
  symm
  apply TauCeti.apply_eq_of_tangentSpaceCast (fun x u => α.eval ⟨x, u⟩) h.eq_of_nhds.symm
  rw [h.mfderiv_eq]
  rfl

theorem pull_comp {q : A → B} {p : B → X} (hq : ContDiffAt ℂ ω q z)
    (hp : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω p (q z)) (v : A) :
    α.pull (p ∘ q) z v = α.pull p (q z) (fderiv ℂ q z v) := by
  rw [pull, mfderiv_comp _ (hp.mdifferentiableAt (by simp))
    (hq.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem pull_smul (f : A → X) (z v : A) (c : ℂ) :
    α.pull f z (c • v) = ‖c‖ ^ 2 * α.pull f z v := by
  exact (congrArg (fun w => α.eval ⟨f z, w⟩)
    ((mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) f z).map_smul c (v : TangentSpace 𝓘(ℂ, A) z))).trans
    (α.homogeneous _ _ _)

theorem pull_smooth (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z) (v : A) :
    ContDiffAt ℝ ∞ (fun p : A × A => α.pull f p.1 p.2) (z, v) := by
  let e := chartAt E (f z)
  let q := e ∘ f
  have hq : ContDiffAt ℂ ω q z := Background.analytic_coord hf
  have h₁ : ContDiffAt ℝ ∞ (fun p : A × A => q p.1) (z, v) :=
    ((hq.of_le (m := ∞) (by simp)).restrict_scalars ℝ).comp (f := Prod.fst) (z, v) contDiffAt_fst
  have h₂ : ContDiffAt ℝ ∞ (fun p : A × A => fderiv ℂ q p.1 p.2) (z, v) :=
    (((hq.fderiv_right (m := ∞) (by simp)).comp (z, v) contDiffAt_fst).clm_apply
      contDiffAt_snd).restrict_scalars ℝ
  apply ((α.smooth (f z) (fderiv ℂ q z v)).comp (z, v) (h₁.prodMk h₂)).congr_of_eventuallyEq
  have he : f =ᶠ[𝓝 z] e.symm ∘ q := by
    filter_upwards [hf.continuousAt.eventually
      (e.open_source.eventually_mem (mem_chart_source E (f z)))] with w hw
    exact (e.left_inv hw).symm
  have ht := hq.continuousAt.eventually (e.open_target.eventually_mem
    (e.map_source (mem_chart_source E (f z))))
  have hv : Tendsto (Prod.fst : A × A → A) (𝓝 (z, v)) (𝓝 z) := continuousAt_fst
  filter_upwards [hv.eventually he.eventuallyEq_nhds, hv.eventually ht,
    hv.eventually (hq.eventually (by simp))] with p hp ht' ha
  rw [α.pull_congr hp, α.pull_comp ha
    (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds ht'))]
  rfl

theorem pull_fixed (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z) (v : A) :
    ContDiffAt ℝ ∞ (fun w => α.pull f w v) z :=
  (α.pull_smooth hf v).comp (f := fun w => (w,v)) z (contDiffAt_id.prodMk contDiffAt_const)

@[expose] def bound : LeviBound E X where
  eval v := |α.eval v|
  continuous := α.continuous.abs
  homogeneous x v c := by
    rw [α.homogeneous, abs_mul, abs_of_nonneg (sq_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, sq_abs]

end Form
end ArchimedeanHeightPairing
