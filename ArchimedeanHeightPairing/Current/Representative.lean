module

public import ArchimedeanHeightPairing.Current.Pluriharmonic
public import ArchimedeanHeightPairing.Hodge.Marking
import Mathlib.Tactic

/-!
# Change of representative in the current-valued pairing

A change by a global curvature changes the smooth potential by a
coboundary and a constant. Only the constant can survive the Birkhoff
averages. Thus the potential modulo constants is a class invariant.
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

namespace Fibration

variable {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B} {u v : B → ℝ}
    {g a : X → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}
    {hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g} {ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ a}

theorem Split.pluri (he : F.Split P α γ hf) (he' : F.Split P β γ hg)
    (h : α - β = Form.dd ha) : Pluri.Zero E ((f-g) - (a - a ∘ P.e)) := by
  intro q z hq
  have hp := (P.hol _).comp z hq
  have h₁ := congrArg (fun θ : Form E X => θ.pull q z 1) he
  have h₂ := congrArg (fun θ : Form E X => θ.pull q z 1) he'
  have h₃ := congrArg (fun θ : Form E X => θ.pull q z 1) h
  have h₄ := congrArg (fun θ : Form E X => θ.pull (P.e ∘ q) z 1) h
  have sub (θ η : Form E X) (r : ℂ → X) :
      (θ - η).pull r z 1 = θ.pull r z 1 - η.pull r z 1 := Form.sub_eval _ _ _
  rw [sub,sub,Over.push, Form.pullback_apply _ _ hq,Form.dd_pull _ hq] at h₁ h₂
  rw [sub,Form.dd_pull _ hq] at h₃
  rw [sub,Form.dd_pull _ hp] at h₄
  have hh {w : X → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) :=
    ((hw _).comp z (hol_smooth hq)).contDiffAt
  have hh' := ((ha _).comp z (hol_smooth hp)).contDiffAt
  change minusDDC ((f ∘ q - g ∘ q) - (a ∘ q - a ∘ P.e ∘ q)) z 1 = 0
  rw [Branches.dd_sub (f := f ∘ q - g ∘ q) (g := a ∘ q - a ∘ P.e ∘ q) ((hh hf).sub (hh hg)) ((hh ha).sub hh'),
    Branches.dd_sub (hh hf) (hh hg),Branches.dd_sub (hh ha) hh']
  linarith

variable [CompactSpace X]

theorem Split.coho [PreconnectedSpace X] [Nonempty X] (he : F.Split P α γ hf)
    (he' : F.Split P β γ hg) (h : α - β = Form.dd ha) :
    ∃ c, ∀ x, f x - g x = a x - a (P.e x) + c := by
  obtain ⟨c,hc⟩ := (he.pluri he' h).constant
    ((hf.sub hg).sub (ha.sub (ha.comp (fun x => hol_smooth (P.hol x)))))
  exact ⟨c,fun x => sub_eq_iff_eq_add'.mp (hc x)⟩

omit [IsManifold 𝓘(ℂ) ω B] [IsManifold 𝓘(ℂ, E) ω X] in
theorem Stable.coboundary {b : B} {c d : ℝ} (h : F.Stable P g b d) (hc : Continuous a)
    (he : ∀ x, f x - g x = a x - a (P.e x) + c) : F.Stable P f b (d+c) := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb (x : X) : |a x| ≤ |M| := (hM x (mem_univ x)).trans (le_abs_self _)
  refine ⟨K+(|M|+|M|),by positivity,fun x hx n => ?_⟩
  have ee : P.remainder f (d+c) n x =
      P.remainder g d n x + (a x - a (P.e^[n] x)) := by
    induction n with
    | zero => simp [Over.remainder]
    | succ n ih =>
      simp only [Over.remainder,Finset.sum_range_succ, Function.iterate_succ_apply'] at ih ⊢
      linarith [he (P.e^[n] x)]
  rw [ee]
  exact (abs_add_le _ _).trans (add_le_add (hk x hx n)
    ((abs_sub _ _).trans (add_le_add (hb _) (hb _))))

variable [T2Space B] [PreconnectedSpace X] [Nonempty X]

theorem Split.independent (he : F.Split P α γ hf) (he' : F.Split P β γ hg)
    (h : α - β = Form.dd ha) (hu : F.BasePotential P f u) (hv : F.BasePotential P g v) :
    ∃ c, ∀ b, u b = v b + c := by
  obtain ⟨c,hc⟩ := he.coho he' h
  have h' : F.BasePotential P f (fun b => v b + c) :=
    ⟨hv.1.add continuous_const,fun b hb => (hv.2 _ hb).coboundary ha.continuous hc⟩
  exact ⟨c,congrFun (hu.unique h')⟩

end Fibration
end ArchimedeanHeightPairing
