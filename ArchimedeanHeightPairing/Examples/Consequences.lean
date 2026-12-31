module

public import ArchimedeanHeightPairing.Examples.Statements
import Mathlib.Tactic

/-!
# Passing to the independent statements in homogeneous coordinates
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Appendices
open Elliptic Hodge.Coordinates

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℂ,Plane) ω X]

open ArchimedeanHeightPairing.NonHolder.Core Polarization

theorem obstruction {h : ℂ → ℝ} {r : ℝ}
    (hc : ContinuousOn h (openDisk r)) (hl : IsLogHolderNearZero h) (hn : ¬ IsHolderAtZero h) :
    Obstruction h r := by
  obtain ⟨δ,hδ,hd,C,hC,h⟩ := hl
  refine ⟨hc,⟨δ,C,hδ,hd,hC,fun s hs t ht => h s t hs ht⟩,?_⟩
  rintro ⟨r,B,γ,hr,hB,hγ,h⟩
  exact hn ⟨r,hr,B,γ,hB,hγ,h⟩

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem projective {f : X → CP 35} (hi : Function.Injective f)
    (hf : ContMDiff 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 35 → ℂ) ω f)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 35 → ℂ) f x)) :
    Projective X := by
  refine ⟨f,hi,?_⟩
  intro x
  obtain ⟨u,hu,he⟩ := Projectivization.exists_contMDiffAt_eventually_eq_mk (hf x)
  refine ⟨u,hu,he,?_⟩
  rintro v ⟨a,ha⟩
  apply hd x
  rw [map_zero]
  change v ∈ (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 35 → ℂ) f x).ker
  rw [Projectivization.ker_mfderiv_of_eventually_eq_mk (hu.mdifferentiableAt (by simp)) he]
  exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompactSpace X] {F : Surface Plane X} {Ω : Form Plane X}
  {n m : ℕ} {μ ψ : ℂ → ℂ} {T : Over Plane F.π} {ε : ℝ}
  (c : F.Chart (↑(0:ℂ)))

omit [SecondCountableTopology X] in
theorem normalized :
    Normalized c.family Ω ↔ Ω.Kahler ∧ UnitMass c.family (c.restrict Ω) := by
  constructor
  · rintro ⟨hΩ,ω',he,h⟩
    have heq : ω' = c.restrict Ω := Form.ext_eval he
    subst ω'
    refine ⟨hΩ,fun s hs ht G => ?_⟩
    rw [←Fibre.μ_eq c.family G hs]
    exact h s hs ht
  rintro ⟨hΩ,h⟩
  refine ⟨hΩ,c.restrict Ω,rfl,?_⟩
  intro s hs ht
  obtain ⟨G⟩ := c.family.metric hs ht
  rw [Fibre.μ_eq c.family G hs]
  exact h s hs ht G

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem dynamics (h : SemiFlat.Conclusion (T^m)⁻¹ Ω c n m ε μ ψ) :
    Dynamics (F := F) c.family T m μ (fun s => s^n * ψ s) Ω := by
  obtain ⟨ha,hb,hα,hβ,hdeg,r,g,f,hr,_,hg,⟨hlim,hvc,hvl,hvn⟩,hf,hfc,hfl,hfn⟩ := h
  refine ⟨⟨_,_,f,⟨_,ha,rfl,fun _ => Form.sub_eval _ _ _⟩,
    ⟨_,hb,rfl,fun _ => Form.sub_eval _ _ _⟩,
    ⟨hα _ c,fun C => (hdeg C).1⟩,⟨hβ _ c,fun C => (hdeg C).2⟩,
    hf,obstruction hfc hfl hfn⟩,r,g,hr,hg,obstruction hvc hvl hvn,?_⟩
  exact hlim

end ArchimedeanHeightPairing.Appendices
