module

public import ArchimedeanHeightPairing.Ricci.Perturb
public import Comparator.Assembly
import Mathlib.Tactic

/-!
# Solving for the prescribed holomorphic volume

The right hand side is a constant divided by the determinant of
the initial metric in a Darboux chart. Volume invariance forces
the constant. The global analytic inputs of the Calabi–Yau theorem
are provided by the assembled library.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two

namespace Symplectic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem prescribed (G : KahlerForm 2 X) {D : X → ℝ}
    (hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ D) (hp : ∀ x, 0 < D x) :
    ∃ c : ℝ, 0 < c ∧ ∃ φ : X → ℝ, G.IsPotential φ ∧
      (∀ x, G.mongeAmpere φ x = c / D x) ∧
      ∀ (d : ℝ) (ψ : X → ℝ), G.IsPotential ψ → (∀ x, G.mongeAmpere ψ x = d / D x) →
        d = c ∧ ∃ a : ℝ, ∀ x, ψ x = φ x + a := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let m := ∫ x, (D x)⁻¹ ∂G.volume
  let c := G.volume.real univ / m
  have hr : Continuous (fun x => (D x)⁻¹) := hs.continuous.inv₀ fun x => (hp x).ne'
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have hm : 0 < m := integral_pos_of_integrable_nonneg_ne_zero hr
    (Poisson.integrable G hr) (fun x => (inv_pos.mpr (hp x)).le) (inv_pos.mpr (hp p)).ne'
  have hV : 0 < G.volume.real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos G.volume univ_nonempty).ne' (measure_ne_top _ _)
  have hc := div_pos hV hm
  let F := fun x => Real.log (c / D x)
  have hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ F := by
    intro x
    have h : ContDiffAt ℝ ∞ (fun t => Real.log (c / t)) (D x) :=
      (contDiffAt_const.div contDiffAt_id (hp x).ne').log (div_pos hc (hp x)).ne'
    exact h.comp_contMDiffAt (hs x)
  have he (x : X) : Real.exp (F x) = c / D x := Real.exp_log (div_pos hc (hp x))
  have hi (d : ℝ) : (∫ x, d / D x ∂G.volume) = d * m := by
    simp_rw [div_eq_mul_inv, integral_const_mul]
    rfl
  have hn : (∫ x, Real.exp (F x) ∂G.volume) = G.volume.real univ := by
    simp_rw [he]
    exact (hi _).trans (div_mul_cancel₀ _ hm.ne')
  obtain ⟨φ,hφ,h,hu⟩ := CalabiYau.complexMongeAmpere_assembled G F hf hn
  refine ⟨c,hc,φ,hφ,fun x => (h x).trans (he x),fun d ψ hψ eq => ?_⟩
  have h' := KahlerForm.integral_mongeAmpere hψ
  simp_rw [eq,hi] at h'
  have hd : d = c := (eq_div_iff hm.ne').mpr h'
  exact ⟨hd,hu ψ hψ (fun x => by rw [eq,he,hd])⟩

end Symplectic

end ArchimedeanHeightPairing.Elliptic
