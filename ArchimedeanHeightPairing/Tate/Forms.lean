module

public import ArchimedeanHeightPairing.Tate.Tube
import Mathlib.Tactic

/-!
# Realizing a bump on a complex surface
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {r R : ℝ} {a b : ℝ → ℝ} {z s q : ℂ}
    {α β : Form E X}

namespace Tube
variable (A : Tube D r R) {x : X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem on_chart (ha : IsZeroMeanBumpOn r R a) (hx : x ∈ A.U) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (primitive a ∘ A.Z) x :=
  (smooth ha (nz A.inner (A.ann x hx))).contMDiffAt.comp x (hol_smooth (A.hol x hx))

theorem zero_eval (ha : IsZeroMeanBumpOn r R a) (hx : x ∈ A.U)
    (hz : kernel a (A.Z x) = 0) (v : TangentSpace 𝓘(ℂ,E) x) :
    Form.ddEval E (primitive a ∘ A.Z) ⟨x,v⟩ = 0 := by
  let e := chartAt E x
  have he : e.symm (e x) = x := e.left_inv (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
  have hf : ContDiffAt ℂ ω (A.Z ∘ e.symm) (e x) :=
    ((A.hol x hx).comp_of_eq hc he).contDiffAt
  have hp : ContDiffAt ℝ ∞ (primitive a) ((A.Z ∘ e.symm) (e x)) := by
    rw [Function.comp_apply,he]
    exact smooth ha (nz A.inner (A.ann x hx))
  let u : E := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) e x v
  change minusDDC (primitive a ∘ (A.Z ∘ e.symm)) (e x) (u : E) = 0
  rw [minusDDC_comp hp hf,Function.comp_apply,he]
  have h (w : ℂ) := Form.dd_smul (primitive a) (A.Z x) 1 w
  simp only [smul_eq_mul,mul_one,radial ha (nz A.inner (A.ann x hx)),hz,mul_zero] at h
  exact h _

/-- The local primitive is used only on the open annulus. -/
@[expose] def evaluation (a : ℝ → ℝ) (w : TangentBundle 𝓘(ℂ,E) X) : ℝ :=
  if w.proj ∈ A.U then Form.ddEval E (primitive a ∘ A.Z) w else 0

variable [T2Space X]

theorem realize (ha : IsZeroMeanBumpOn r R a) :
    ∃ α : Form E X, α.eval = A.evaluation a ∧ α.Closed := by
  apply of_local_potentials
  intro x
  by_cases hx : x ∈ A.U
  · refine ⟨primitive a ∘ A.Z,?_⟩
    filter_upwards [A.opened.eventually_mem hx] with y hy
    exact ⟨A.on_chart ha hy,fun v => ite_eq_left hy⟩
  refine ⟨fun _ => 0,?_⟩
  filter_upwards [A.away ha hx] with y hy
  refine ⟨contMDiffAt_const,fun v => ?_⟩
  have hz : Form.ddEval E (fun _ : X => 0) ⟨y,v⟩ = 0 := by
    simp [Form.ddEval,Function.comp_def,minusDDC,levi,second]
    rfl
  rw [hz]
  by_cases h : y ∈ A.U
  · exact (ite_eq_left h).trans (A.zero_eval ha h (hy h) v)
  exact ite_eq_right h

@[expose] def form (ha : IsZeroMeanBumpOn r R a) := (A.realize ha).choose

theorem closed (ha : IsZeroMeanBumpOn r R a) : (A.form ha).Closed :=
  (A.realize ha).choose_spec.2

theorem eval (ha : IsZeroMeanBumpOn r R a) : (A.form ha).eval = A.evaluation a :=
  (A.realize ha).choose_spec.1

theorem pull (ha : IsZeroMeanBumpOn r R a) {f : ℂ → X}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω f z) (hx : f z ∈ A.U)
    (he : A.Z ∘ f =ᶠ[𝓝 z] id) :
    (A.form ha).pull f z 1 = kernel a z := by
  have hz : z ≠ 0 := by
    have ht : A.Z (f z) = z := he.eq_of_nhds
    exact ht ▸ nz A.inner (A.ann _ hx)
  rw [Form.pull,A.eval ha,evaluation,ite_eq_left (show f z ∈ A.U from hx),Form.eval_pull_at
    (A.on_chart ha hx) hf]
  exact (minusDDC_congr (he.fun_comp (primitive a)) 1).trans (radial ha hz)

end Tube
end ArchimedeanHeightPairing.Tate
