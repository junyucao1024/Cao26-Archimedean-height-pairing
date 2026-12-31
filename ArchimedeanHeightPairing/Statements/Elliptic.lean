module

public import ArchimedeanHeightPairing.Statements.Iteration
import Mathlib.Tactic

/-!
# Infinite twists of elliptic K3 surfaces

The positive boundary ray, the precise weak limit and the obstruction
to locally uniform convergence apply to the same iterates. For
Ricci-flat initial data the normalized metrics have the prescribed
volume ratio c/n⁴.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Hodge Hodge.Coordinates

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {F : Surface E X} {P : Over E F.π} {Ω : Form E X}

@[expose] def uniformLimit (P : Over E F.π) (Ω : Form E X) (k : ℕ → ℕ) (V : Set X) : Prop :=
  let U := {w : TangentBundle 𝓘(ℂ,E) X | w.proj ∈ V}
  ∃ l, ContinuousOn l U ∧ TendstoLocallyUniformlyOn
    (fun i w => transport P (k i) Ω w / (k i:ℝ)^2) l atTop U

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X] (S : Symplectic E X)
    (hu : Uniformized F) (hd : Discriminant F) (hn : NoMultiple F)
include S hu hd hn

theorem local_obstruction (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Positive) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ (∀ x ∈ W, F.π x ∉ F.bad) ∧
      ∀ V : Set X, IsOpen V → (V ∩ W).Nonempty →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit P Ω k V :=
  obstruction S hu hd hn hp hΩ

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (M : Coordinates F)

theorem twists :
    ∃ H : Subgroup (Over E F.π), M.admissible H ∧
      ∀ P ∈ H, ¬ IsOfFinOrder P → ∀ Ω, Form.Kahler Ω →
        0 < M.mass P Ω ∧
        (∀ V : Set X, IsOpen V → Dense V →
          ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit P Ω k V) ∧
        (∀ c, S.RicciFlat Ω c → ∀ n : ℕ, 0 < n → ∃ θ : Form E X,
          (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport P n Ω w) ∧
          S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) := by
  refine ⟨M.action.subgroup,M.finite_index,fun P hP hp Ω hΩ => ?_⟩
  obtain ⟨hm,_,he⟩ := infinite M.marking S hu hd hn hP hp hΩ
  refine ⟨hm,he,fun _ h n h' => ?_⟩
  obtain ⟨_,hr,hc⟩ := ricci M.marking S hu P h n h'
  exact ⟨_,fun _ => rfl,hr,hc⟩

theorem ricci_sequence (hp : ¬ IsOfFinOrder P) {c : ℝ} (hΩ : S.RicciFlat Ω c) :
    ∃ m : ℕ, 0 < m ∧ M.converges (P^m) Ω ∧ 0 < M.mass (P^m) Ω ∧
      (∀ n : ℕ, 0 < n → ∃ θ : Form E X,
        (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport (P^m) n Ω w) ∧
        S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) ∧
      ∀ V : Set X, IsOpen V → Dense V →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit (P^m) Ω k V := by
  obtain ⟨H,hH,hh⟩ := twists S hu hd hn M
  let m := H.index.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hi : ¬ IsOfFinOrder (P ^ m) := by
    rw [isOfFinOrder_pow]
    exact not_or_intro hp hm.ne'
  have hP : P ^ m ∈ H := hH.2.1 P
  obtain ⟨h₁,h₂,h₃⟩ := hh _ hP hi Ω hΩ.1
  exact ⟨m,hm,(hH.2.2 _ hP).2 _ hΩ.1,h₁,h₃ c hΩ,h₂⟩

end ArchimedeanHeightPairing.Elliptic
