module

public import ArchimedeanHeightPairing.Ricci.Volume
public import CalabiYau.MongeAmpere.Operator
import Mathlib.Tactic

/-!
# Kähler potentials and the volume equation

With the paper's convention, the solution of the Calabi problem
represents Ω − 2π (−ddᶜ φ). This identity is valid for every smooth
potential before any positivity or field equation is imposed.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}

namespace Symplectic

@[expose] def deform (Ω : Form E X) {φ : X → ℝ}
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) : Form E X :=
  Ω - (2 * Real.pi) • Form.dd hφ

theorem value (Ω : Form E X) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f)
    (w : TangentBundle 𝓘(ℂ,E) X) :
    (deform Ω hf).eval w = Ω.eval w - 2 * Real.pi * Form.ddEval E f w :=
  Form.sub_eval _ _ _

theorem deform_closed (hΩ : Ω.Closed) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    (deform Ω hf).Closed :=
  hΩ.sub ((Form.closed_dd hf).scale _)

namespace Adapted

variable [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X] (h : S.Adapted)
include h

omit [IsManifold 𝓘(ℂ,V) ω X] in
theorem potential (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    S.Presents ((-(2 * Real.pi)) • Form.dd hf) (mddbar 2 f) := by
  intro x
  apply h.levi_chart (hf x)
  intro p z _ hp
  simp only [Form.pull,Form.smul_eval]
  rw [← mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne'),one_mul]
  exact Form.dd_pull hf hp 1

omit [IsManifold 𝓘(ℂ,V) ω X] in
theorem deform_rep (hΩ : S.Presents Ω A) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    S.Presents (deform Ω hf) (A + mddbar 2 f) := by
  intro x
  have hd := h.potential hf x
  refine ⟨(hΩ x).1.add hd.1,fun v => ?_⟩
  have he := hd.2 v
  change _ = quadratic (A x) v + quadratic (mddbar 2 f x) v
  rw [← (hΩ x).2,← he]
  simp only [deform,Form.pull,Form.sub_eval,Form.smul_eval]
  ring

variable {G : KahlerForm 2 X}

theorem kahler (hh : S.Presents Ω G.toFormField) (hΩ : Ω.Closed)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    (deform Ω hf).Kahler ↔ G.IsPotential f :=
  ⟨fun hp => ⟨fun x => h.to_solver (hf x),(h.deform_rep hh hf).positive.mp hp.2⟩,
   fun hp => ⟨deform_closed hΩ hf,(h.deform_rep hh hf).positive.mpr hp.2⟩⟩

theorem ratio (hh : S.Presents Ω G.toFormField)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (x : X) :
    G.mongeAmpere f x = S.density (deform Ω hf) x / S.density Ω x := by
  rw [(h.deform_rep hh hf).determinant,hh.determinant]
  rfl

end Adapted
end Symplectic

end ArchimedeanHeightPairing.Elliptic
