module

public import ArchimedeanHeightPairing.Fibre.Curvature
public import ArchimedeanHeightPairing.Surface.Partition
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Tactic

/-!
# Smooth tangent evaluations in local coordinates
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing
namespace Form

variable {E X A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : X → ℝ} {p : A → X} {z : A}

@[expose] def SmoothEval (u : TangentBundle 𝓘(ℂ, E) X → ℝ) : Prop :=
  ∀ x : X, ∀ v : E, ContDiffAt ℝ ∞
    (fun p : E × E => u ⟨(chartAt E x).symm p.1,
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm p.1 p.2⟩) (chartAt E x x, v)

theorem SmoothEval.continuous {u : TangentBundle 𝓘(ℂ, E) X → ℝ} (hu : SmoothEval u) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro w
  let e := chartAt E w.proj
  let d := chartAt (ModelProd E E) w
  have hx : w.proj ∈ e.source := mem_chart_source _ _
  have hw : w ∈ d.source := mem_chart_source _ _
  have he : (d w).1 = e w.proj := rfl
  have h : ContinuousAt (fun q : E × E => u ⟨e.symm q.1,
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q.1 q.2⟩) (d w) := by
    change ContinuousAt _ ((d w).1, (d w).2)
    rw [he]
    exact (hu _ _).continuousAt
  have h' : ∀ᶠ y in 𝓝 w, (d y).1 ∈ e.target :=
    (continuousAt_fst.comp (d.continuousAt hw)).eventually
      (e.open_target.eventually_mem (e.map_source hx))
  refine (h.comp (d.continuousAt hw)).congr ?_
  filter_upwards [h', d.open_source.eventually_mem hw] with y hy hy'
  have he' := tangentMap_chart_symm (p := w)
    (q := (⟨(d y).1, (d y).2⟩ : TangentBundle 𝓘(ℂ, E) E)) hy
  exact congrArg u (he'.trans (d.left_inv hy'))

theorem levi_joint {g : A → ℝ} (hg : ContDiffAt ℝ ∞ g z) (v : A) :
    ContDiffAt ℝ ∞ (fun r : A × A => levi g r.1 r.2) (z, v) := by
  have h := ((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).comp (z,v) contDiffAt_fst
  have h' : ContDiffAt ℝ ∞ (fun r : A × A => Complex.I • r.2) (z,v) :=
    contDiffAt_const.smul contDiffAt_snd
  exact ((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).add
    ((h.clm_apply h').clm_apply h')

theorem levi_quad (g : A → ℝ) (z u v : A) :
    levi g z (u + v) + levi g z (u - v) = 2 * levi g z u + 2 * levi g z v := by
  simp only [levi, second, smul_add, smul_sub, map_add, map_sub, add_apply, sub_apply]
  ring

end Form
end ArchimedeanHeightPairing
