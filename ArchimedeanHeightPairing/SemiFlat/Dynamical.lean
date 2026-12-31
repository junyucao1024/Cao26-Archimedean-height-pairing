module

public import ArchimedeanHeightPairing.SemiFlat.Power
import Mathlib.Tactic

/-!
# The dynamical example from an elliptic translation on a compact surface
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixC InnerProductSpace

variable {n m : ℕ} {ε δ : ℝ} {μ ψ : ℂ → ℂ}
    {γ : Form ℂ Base} {k g : Base → ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {d : F.Chart (↑(0 : ℂ))}


/-- Squaring the logarithm makes the model independent of the direction
in which the Tate coordinate winds. -/
theorem inverse_profile (n m : ℕ) (μ ψ : ℂ → ℂ) :
    profile n m (fun z => (μ z)⁻¹) ψ = profile n m μ ψ := by
  funext s
  simp [profile,dynamicalPotentialV,norm_inv,Real.log_inv]

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

/-- The background of the fibration is global. Normalizing its restriction
gives a witness among the global Kähler forms in the proposition. -/
theorem normalized (c : F.Chart b) :
    ∃ Ω : Form E X, Ω.Kahler ∧ UnitMass c.family (c.restrict Ω) := by
  let Ω := MetricForm.ambient F.kahler.toLocalPotentials
  have hd (s : ℂ) : IsDensity (c.restrict Ω) c.family s 1 := by
    intro q z hq W hw hx v
    obtain ⟨V,hV,rfl⟩ := hw
    rw [Pi.one_apply,one_mul,Fibration.Chart.restrict,Form.pullback_apply _ _ hq.1]
    exact MetricForm.param F.kahler.toLocalPotentials
      ((contMDiff_subtypeVal _).comp _ hq.1) hV hx v
  obtain ⟨a,ha,h⟩ := FibreVolume.constant (c.family.kahler.relative 1 c.family.π)
  refine ⟨a⁻¹ • Ω,(MetricForm.kahler F.kahler).scale (inv_pos.mpr ha),?_⟩
  intro s hs ht G
  have he : c.restrict (a⁻¹ • Ω) = a⁻¹ • c.restrict Ω := Form.ext_eval rfl
  rw [he,(Fibre.represents _ _ G).unique G ((hd s).smul a⁻¹)]
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,integral_const,
    Measure.real,h _ hs ht G,ENNReal.toReal_ofReal ha.le,mul_inv_cancel₀ ha.ne']

variable [PreconnectedSpace X]

/-- Once the component action has been killed, neither a marking nor a
second-difference potential is required as input. -/
theorem Motion.dynamical (M : Motion P n m ε μ ψ) (S : Symplectic E X)
    (hu : Uniformized F) (hp : ∀ b ∈ F.bad, ∃ c : F.Chart b, action c P = 1)
    (hd : action d P = 1) (hΩ : Ω.Kahler) (hm : UnitMass d.family (d.restrict Ω)) :
    Conclusion P Ω d n m ε μ ψ := by
  have hs : ((ε/2:ℝ):ℂ) ∈ puncturedDisk ε := by
    rw [mem_puncturedDisk,Complex.norm_real,Real.norm_of_nonneg (half_pos M.pos).le]
    exact ⟨half_lt_self M.pos,Complex.ofReal_ne_zero.mpr (half_pos M.pos).ne'⟩
  obtain ⟨C,t,hsC,ht,_⟩ := M.localModel _ hs
  obtain ⟨_,_,_,hγ,he⟩ := split S hu (S.translation P ht hsC) hp
    ((hΩ.1.push P).sub hΩ.1) (F.difference _ _)
  exact M.of_split hd hΩ hm hγ he

/-- The pushforward convention in Appendix C uses the inverse of the section
translation. The order and the even power are proved, as is non-vacuity of the
normalization hypothesis. -/
theorem Motion.example (M : Motion P n 1 ε μ ψ) (hn : n = 1 ∨ n = 2)
    (S : Symplectic E X) (hu : Uniformized F) (d : F.Chart (↑(0 : ℂ))) :
    ¬ IsOfFinOrder P ∧
    (∃ Ω, Form.Kahler Ω ∧ UnitMass d.family (d.restrict Ω)) ∧
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ action d (P^m) = 1 ∧
      ∀ Ω, Form.Kahler Ω → UnitMass d.family (d.restrict Ω) →
        Conclusion (P^m)⁻¹ Ω d n m ε μ ψ := by
  obtain ⟨m,hm,he,hd,_,hp⟩ := even_power S hu P d
  refine ⟨M.infinite hn,normalized d,m,hm,he,hd,fun Ω hΩ ha => ?_⟩
  have hp' (b : Base) (hb : b ∈ F.bad) : ∃ c : F.Chart b, action c (P^m)⁻¹ = 1 := by
    obtain ⟨c,hc⟩ := hp b hb
    exact ⟨c,by rw [map_inv,hc,inv_one]⟩
  have hd' : action d (P^m)⁻¹ = 1 := by rw [map_inv,hd,inv_one]
  have h := (M.iterate (show 1 ≤ m by omega)).inverse.dynamical S hu hp' hd' hΩ ha
  unfold Conclusion at h ⊢
  rwa [inverse_profile] at h

end ArchimedeanHeightPairing.SemiFlat
