module

public import ArchimedeanHeightPairing.Fibration.Classes
import Mathlib.Tactic

/-!
# Charts covering regular values by punctured discs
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

namespace BaseDisc

omit [IsManifold 𝓘(ℂ) ω B] in
theorem shift (c : BaseDisc b) : ∃ y, ∃ d : BaseDisc y,
    b ∈ d.U ∧ b ≠ y ∧ (d.U : Set B) ⊆ c.U := by
  let S (z : ℂ) := (z - 1/4)*2
  let R (w : ℂ) := w/2 + 1/4
  have hS : ContDiff ℂ ω S := by unfold S; fun_prop
  have hR : ContDiff ℂ ω R := by unfold R; fun_prop
  have h (w : ℂ) (hw : ‖w‖ < 1) : ‖R w‖ < 1 := by
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_div, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  have e (z : ℂ) : S (R z) = z := by unfold S R; ring
  have e' (z : ℂ) : R (S z) = z := by unfold R S; ring
  have hc : ContinuousOn c.z c.U := fun _ hy => (c.forward _ hy).continuousAt.continuousWithinAt
  let U : Opens B := ⟨(c.U : Set B) ∩ (S ∘ c.z) ⁻¹' ball 0 1,
    (hS.continuous.comp_continuousOn hc).isOpen_inter_preimage c.U.isOpen isOpen_ball⟩
  have hm (z : ℂ) (hz : ‖z‖ < 1) : c.x (R z) ∈ U := by
    refine ⟨c.mem _ (h z hz), mem_ball_zero_iff.mpr ?_⟩
    rwa [Function.comp_apply, c.right _ (h z hz), e]
  refine ⟨c.x (R 0), ⟨U, hm 0 (by simp), S ∘ c.z, c.x ∘ R, ?_,
    fun _ hy => mem_ball_zero_iff.mp hy.2, hm, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun _ hy => hy.1⟩
  · rw [Function.comp_apply, c.right _ (h 0 (by simp)), e]
  · intro y hy
    simp only [Function.comp_apply, e', c.left _ hy.1]
  · intro w hw
    simp only [Function.comp_apply, c.right _ (h _ hw), e]
  · exact fun y hy => hS.contDiffAt.contMDiffAt.comp y (c.forward y hy.1)
  · exact fun w hw => (c.backward _ (h w hw)).comp w hR.contDiffAt.contMDiffAt
  · refine ⟨c.here, mem_ball_zero_iff.mpr ?_⟩
    norm_num [S, c.center, norm_mul, norm_div]
  · intro he
    have ha := c.right _ (h 0 (by simp))
    rw [← he, c.center] at ha
    norm_num [R] at ha

omit [IsManifold 𝓘(ℂ) ω B] in
theorem punctured (c : BaseDisc b) : Tendsto c.x (𝓝[≠] (0 : ℂ)) (𝓝[≠] b) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [c.zero] using ((c.backward 0 (by simp)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) one_pos)] with s hs ht
  intro h
  exact hs ((c.right s (mem_ball_zero_iff.mp ht)).symm.trans ((congrArg c.z h).trans c.center))

end BaseDisc

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Fibration.cover [T2Space B] (F : Fibration E X B) (hb : b ∉ F.bad) :
    ∃ y, ∃ d : F.Chart y, b ∈ d.U ∧ b ≠ y := by
  obtain ⟨c,hc⟩ := BaseDisc.exists_subset b (F.finite.isClosed.isOpen_compl.mem_nhds hb)
  obtain ⟨y,d,hd,hn,hs⟩ := c.shift
  exact ⟨y,⟨d,fun _ hy _ => hc (hs hy)⟩,hd,hn⟩

end ArchimedeanHeightPairing
