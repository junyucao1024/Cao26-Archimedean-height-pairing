module

public import ArchimedeanHeightPairing.Statements.Cohomology
import Mathlib.Tactic

/-!
# Public coordinate description of the current-valued pairing

The equation for f is pointwise in every tangent direction. The
bounded remainders specify the potential u uniquely once f is fixed.
All smooth representatives of the class give the same current.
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

@[expose] def coefficient (x : Space) := (M.action.R P x).1 - x.1

@[expose] def represents (x : Space) (u : B → ℝ) : Prop :=
  ∃ (α : Form E X) (f : X → ℝ), α.Closed ∧ M.cl α = x ∧
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f ∧ F.BasePotential P f u ∧
    ∀ w, α.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e w) - α.eval w =
      M.coefficient P x * M.base.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π w) - Form.ddEval E f w

@[expose] def pairing (x : Space) (u : B → ℝ) (T : BaseTest B) :=
  (∫ z, T.χ z * (M.coefficient P x * M.base.pull T.q z 1)) -
    ∫ z, minusDDC T.χ z 1 * u (T.q z)

@[expose] def hasCurrent (x : Space) (η : BaseTest B → ℝ) : Prop :=
  ∃ u, Continuous u ∧ M.represents P x u ∧ M.pairing P x u = η

variable [CompactSpace X] [T2Space X] [T2Space B] {P} {x : Space} {u : B → ℝ}

theorem represents_of_split {α : Form E X} {f : X → ℝ}
    {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f} (ha : α.Closed)
    (he : F.Split P α (M.marking.γ P α) hf) (hu : F.BasePotential P f u) :
    M.represents P (M.cl α) u := by
  refine ⟨α,f,ha,rfl,hf,hu,fun w => ?_⟩
  have h := congrArg (fun β : Form E X => β.eval w) he
  rw [Form.sub_eval,Form.sub_eval] at h
  exact h

theorem current_iff {η : BaseTest B → ℝ} :
    M.hasCurrent P x η ↔ M.marking.Pairing P x η := by
  constructor
  · rintro ⟨u,_,⟨α,f,ha,rfl,hf,hu,he⟩,rfl⟩
    refine ⟨α,ha,rfl,f,hf,u,Form.ext_eval ?_,hu,rfl⟩
    funext w
    rw [Form.sub_eval,Form.sub_eval]
    exact he w
  · rintro ⟨α,ha,rfl,f,hf,u,he,hu,rfl⟩
    exact ⟨u,hu.1,M.represents_of_split ha he hu,rfl⟩

variable [PreconnectedSpace X] [SecondCountableTopology X] [Nonempty B]

theorem current (hp : P ∈ M.action.subgroup) (ht : type11 x) (hd : degree x = 0) :
    ∃! η, M.hasCurrent P x η := by
  obtain ⟨η,hη,h⟩ := M.marking.current hp ht hd
  exact ⟨η,M.current_iff.mpr hη, fun _ he => h _ (M.current_iff.mp he)⟩

end Coordinates
end Hodge
end ArchimedeanHeightPairing
