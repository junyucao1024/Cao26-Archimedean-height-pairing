module

public import ArchimedeanHeightPairing.Statements.Current
import Mathlib.Tactic

/-!
# The finite index theorem and the normalized iterates

Writing currents in coordinates keeps every limiting integral visible.
The group element P stores the inverse of the automorphism T.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [MeasurableSpace X] [BorelSpace X] {F : Fibration E X B}

namespace Hodge

open Current

namespace Coordinates

variable (M : Coordinates F) (P : Over E F.π)

@[expose] def difference (Ω : Form E X) := M.action.R P (M.cl Ω) - M.cl Ω

@[expose] def mass (Ω : Form E X) := M.coefficient P (M.difference P Ω) / (↑(2 : ℕ) : ℝ)

@[expose] def cone := {x : Space | ∃ Ω, Form.Kahler Ω ∧ M.cl Ω = x}

@[expose] def transport (n : ℕ) (Ω : Form E X) (w : TangentBundle 𝓘(ℂ,E) X) :=
  Ω.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e^[n] w)

@[expose] def value (Q : Test E X) (a : TangentBundle 𝓘(ℂ,E) X → ℝ) :=
  ∫ z, Q.χ z * a ⟨Q.p z,mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) Q.p z Q.v⟩

@[expose] def pullCurrent (x : Space) (u : B → ℝ) (Q : Test E X) :=
  value Q (fun w => M.coefficient P x * M.base.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π w)) -
    ∫ z, minusDDC Q.χ z Q.v * u (F.π (Q.p z))

@[expose] def converges (Ω : Form E X) : Prop :=
  let x := M.difference P Ω
  ∃ u : B → ℝ, Continuous u ∧ M.represents P x u ∧
    (∀ Q : Test E X, Tendsto (fun n => value Q (transport P n Ω) / (n:ℝ)^2)
      atTop (𝓝 (M.pullCurrent P x u Q / (↑(2 : ℕ) : ℝ)))) ∧
    (∀ Q : Test E X, 0 ≤ Q.χ → 0 ≤ M.pullCurrent P x u Q / (↑(2 : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹ • M.action.R (P^n) (M.cl Ω)) atTop
      (𝓝 (M.mass P Ω • fibre)) ∧ M.mass P Ω • fibre ∈ frontier M.cone

@[expose] def admissible (H : Subgroup (Over E F.π)) : Prop :=
  H.FiniteIndex ∧ (∀ P, P ^ H.index.factorial ∈ H) ∧ ∀ P ∈ H,
    (∀ x, type11 x → degree x = 0 →
      M.action.R P x - x = M.coefficient P x • fibre ∧ ∃! η, M.hasCurrent P x η) ∧
    ∀ Ω, Form.Kahler Ω → M.converges P Ω

variable [CompactSpace X] [T2Space X] [T2Space B] [PreconnectedSpace X]
    [SecondCountableTopology X] [Nonempty B]

omit [PreconnectedSpace X] in
theorem convergence (hp : P ∈ M.action.subgroup) {Ω : Form E X} (hΩ : Ω.Kahler) :
    M.converges P Ω := by
  obtain ⟨f,hf,he,u,⟨hu,hw⟩,_⟩ := M.marking.dynamics hp hΩ.1
  have hh : M.difference P Ω = M.cl (P.push Ω - Ω) := (M.marking.class_change P hΩ.1).symm
  have ht := M.action.limit hp (M.marking.hodge hΩ.1)
  refine ⟨u,hu.1,hh.symm ▸ M.represents_of_split ((hΩ.1.push _).sub hΩ.1) he hu,?_,?_,
    ht,M.marking.boundary hp hΩ⟩
  · rw [hh]
    exact hw
  rw [hh]
  exact Elliptic.positive_current hΩ hw

theorem finite_index : M.admissible M.action.subgroup :=
  ⟨M.action.finite_index,M.action.factorial,fun P h =>
    ⟨fun _ ht hd => ⟨M.action.formula h ht hd,M.current h ht hd⟩,
    fun _ hΩ => M.convergence P h hΩ⟩⟩

theorem dynamics : ∃ H, M.admissible H := ⟨_,M.finite_index⟩

end Coordinates
end Hodge
end ArchimedeanHeightPairing
