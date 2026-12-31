module

public import ArchimedeanHeightPairing.Ricci.Class
import Mathlib.Tactic

/-!
# Normalized Ricci-flat iterates with the initial metric constructed

Only the infinite order element and the marked surface data are
required. The initial class is the class of the fibration's background
metric. The period and shear argument applies to the resulting metric.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Hodge Hodge.Coordinates

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ω X]
    {F : Surface E X} {P : Over E F.π} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    (S : Symplectic E X) (hu : Uniformized F) (hd : Discriminant F) (hn : NoMultiple F)
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (M : Coordinates F)

include hu hd hn

theorem calabi_sequence (hp : ¬ IsOfFinOrder P) :
    ∃ (Ω : Form E X) (c : ℝ) (m : ℕ), S.RicciFlat Ω c ∧ 0 < m ∧
      M.converges (P^m) Ω ∧ 0 < M.mass (P^m) Ω ∧
      (∀ n : ℕ, 0 < n → ∃ θ : Form E X,
        (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport (P^m) n Ω w) ∧
        S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) ∧
      ∀ V : Set X, IsOpen V → Dense V →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit (P^m) Ω k V := by
  obtain ⟨Ω,c,_,hΩ,_⟩ := ricci_in_class S M (MetricForm.kahler F.kahler)
  obtain ⟨m,hm,he⟩ := ricci_sequence S hu hd hn M hp hΩ
  exact ⟨Ω,c,m,hΩ,hm,he⟩

end ArchimedeanHeightPairing.Elliptic
