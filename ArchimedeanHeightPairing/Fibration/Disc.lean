module

public import ArchimedeanHeightPairing.Dynamics.Action
import Mathlib.Tactic

/-!
# Unit-disc coordinates on the base

The centre may be a regular value. A finite set of exceptional values
can be avoided away from the centre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

structure BaseDisc (b : B) where
  U : Opens B
  here : b ∈ U
  z : B → ℂ
  x : ℂ → B
  center : z b = 0
  bound : ∀ y ∈ U, ‖z y‖ < 1
  mem : ∀ w : ℂ, ‖w‖ < 1 → x w ∈ U
  left : ∀ y ∈ U, x (z y) = y
  right : ∀ w : ℂ, ‖w‖ < 1 → z (x w) = w
  forward : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω z y
  backward : ∀ w : ℂ, ‖w‖ < 1 → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω x w

namespace BaseDisc

variable (c : BaseDisc b)

omit [IsManifold 𝓘(ℂ) ω B] in
theorem zero : c.x 0 = b := by rw [← c.center, c.left b c.here]

omit [IsManifold 𝓘(ℂ) ω B] in
theorem eq_zero {y : B} (hy : y ∈ c.U) : c.z y = 0 ↔ y = b :=
  ⟨fun h => (c.left y hy).symm.trans ((congrArg c.x h).trans c.zero), fun h => h ▸ c.center⟩

theorem exists_subset (b : B) {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ c : BaseDisc b, (c.U : Set B) ⊆ V := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hb
  have h : ∀ᶠ w in 𝓝 (e b), w ∈ e.target ∧ e.symm w ∈ V :=
    inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht)
      (show V ∈ 𝓝 (e.symm (e b)) by rwa [e.left_inv hb]))
  obtain ⟨r,hr,h₁⟩ := Metric.mem_nhds_iff.mp h
  let U : Opens B := ⟨e.source ∩ e ⁻¹' ball (e b) r,
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball⟩
  let z := fun y => (e y - e b) / (r : ℂ)
  let t := fun w : ℂ => w * (r : ℂ) + e b
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h₂ (w : ℂ) (hw : ‖w‖ < 1) : t w ∈ ball (e b) r := by
    rw [mem_ball, dist_eq_norm, show t w - e b = _ from add_sub_cancel_right _ _,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_right hw hr
  refine ⟨⟨U, ⟨hb, mem_ball_self hr⟩, z, e.symm ∘ t, by simp [z], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    simp only [z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    exact dist_eq_norm (e y) (e b) ▸ (mem_ball.mp hy.2)
  · intro w hw
    have ha := (h₁ (h₂ w hw)).1
    exact ⟨e.map_target ha, show e (e.symm (t w)) ∈ _ by rw [e.right_inv ha]; exact h₂ w hw⟩
  · intro y hy
    simp only [Function.comp_apply, t, z, div_mul_cancel₀ _ hr', sub_add_cancel, e.left_inv hy.1]
  · intro w hw
    have ha := (h₁ (h₂ w hw)).1
    simp only [Function.comp_apply,z,e.right_inv ha,t,add_sub_cancel_right,mul_div_cancel_right₀ _ hr']
  · intro y hy
    have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e y :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy.1)
    exact (he.sub contMDiffAt_const).mul contMDiffAt_const |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  · intro w hw
    have ht' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω t w :=
      (contMDiffAt_id.mul contMDiffAt_const).add contMDiffAt_const
    exact (contMDiffOn_chart_symm.contMDiffAt
      (e.open_target.mem_nhds (h₁ (h₂ w hw)).1)).comp _ ht'
  · intro y hy
    simpa only [e.left_inv hy.1] using (h₁ (show e y ∈ ball (e b) r from hy.2)).2

end BaseDisc
end ArchimedeanHeightPairing
