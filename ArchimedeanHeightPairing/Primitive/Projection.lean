module

public import ArchimedeanHeightPairing.Primitive.Trace
import Mathlib.Tactic

/-!
# Projection to a primitive representative

Subtract the unique multiple of a semipositive nonzero class making
the integral of the trace zero. The scalar Poisson equation then
makes the trace zero pointwise.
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

theorem Presents.add (ha : S.Presents α A) (hb : S.Presents β B) :
    S.Presents (α + β) (A + B) := by
  intro x
  refine ⟨(ha x).1.add (hb x).1,fun v => ?_⟩
  exact congrArg₂ (· + ·) ((ha x).2 v) ((hb x).2 v)

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

section Adapted

variable [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X]

omit [IsManifold 𝓘(ℂ,V) ω X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] in
theorem Adapted.presents_dd (hs : S.Adapted) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    S.Presents (Form.dd hf) ((-(2*Real.pi))⁻¹ • mddbar 2 f) := by
  have he : (-(2*Real.pi))⁻¹ • ((-(2*Real.pi)) • Form.dd hf) = Form.dd hf := by
    apply Form.ext_eval
    funext w
    rw [Form.smul_eval, Form.smul_eval, inv_mul_cancel_left₀ (by have := Real.pi_pos; linarith)]
  exact he ▸ (hs.potential hf).scale (-(2*Real.pi))⁻¹

theorem project (G : KahlerForm 2 X) (hA : LocallyPotential A) (hB : LocallyPotential B)
    (h : 0 < ∫ x, trace G B x ∂G.volume) :
    ∃ (c : ℝ) (f : X → ℝ), Smooth 2 f ∧
      ∀ x, relTrace (G x) (A x - c • B x + (-(2*Real.pi))⁻¹ • mddbar 2 f x) = 0 := by
  let c := (∫ x, trace G A x ∂G.volume) / (∫ x, trace G B x ∂G.volume)
  let R := trace G A - c • trace G B
  have h₁ := trace_smooth G hA
  have h₂ := trace_smooth G hB
  have hR : Smooth 2 R := h₁.sub (h₂.smul c)
  have hz : (∫ x, R x ∂G.volume) = 0 := by
    unfold R
    rw [integral_sub' (Poisson.integrable G h₁.continuous)
      (Poisson.integrable G (h₂.smul c).continuous)]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ h.ne').symm
  obtain ⟨f,hf⟩ := Poisson.solve G (hR.smul (-(2*Real.pi)))
  refine ⟨c,f,hf.smooth,fun x => ?_⟩
  have he := hf.equation x
  simp only [average_eq,Pi.smul_apply,smul_eq_mul,integral_const_mul,hz,mul_zero,zero_sub] at he
  rw [relTrace_add,relTrace_sub,relTrace_smul,relTrace_smul]
  change R x + (-(2*Real.pi))⁻¹ * G.laplacian f x = 0
  rw [he, mul_neg, inv_mul_cancel_left₀ (by have := Real.pi_pos; linarith),add_neg_cancel]

end Adapted

theorem primitive (S : Symplectic E X) (hΩ : Ω.Kahler) (ha : α.Closed)
    (hb : β.Closed) (hp : ∀ w, 0 ≤ β.eval w) (hn : ∃ w, β.eval w ≠ 0) :
    ∃ (c : ℝ) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f),
      S.Negative (α - c • β + Form.dd hf) := by
  obtain ⟨_,_,h⟩ := S.atlas
  obtain ⟨G,_⟩ := h.metric hΩ
  obtain ⟨A,a,hA⟩ := h.closed ha
  obtain ⟨B,b,hB⟩ := h.closed hb
  obtain ⟨c,u,hu,he⟩ := project G hA hB (trace_mass G b hB hp hn)
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u := fun x => h.from_solver (hu x)
  exact ⟨c,u,hf,fun x => ((a.sub (b.scale c)).add (h.presents_dd hf)).index
    (G.isPositive' x) x (he x)⟩

end Symplectic

end ArchimedeanHeightPairing.Elliptic
