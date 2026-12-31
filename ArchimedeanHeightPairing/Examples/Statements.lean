module

public import ArchimedeanHeightPairing.Examples.Projective
public import ArchimedeanHeightPairing.Statements.Iteration
import Mathlib.Tactic

/-!
# Independent statements for the two counterexamples
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Appendices
open Elliptic Hodge.Coordinates

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℂ,Plane) ω X]

/-- A projective embedding in local homogeneous coordinates. -/
@[expose] def Projective (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  ∃ f : X → Projectivization ℂ (Fin 36 → ℂ), Function.Injective f ∧ ∀ x, ∃ u : X → Fin 36 → ℂ,
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 36 → ℂ) ω u x ∧
    (∀ᶠ y in 𝓝 x, ∃ h : u y ≠ 0, f y = Projectivization.mk ℂ (u y) h) ∧
    ∀ v, (∃ a : ℂ, mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 36 → ℂ) u x v = a • u x) → v = 0
/-- A continuous logarithmic modulus and failure of every positive Hölder exponent. -/
@[expose] def Obstruction (h : ℂ → ℝ) (r : ℝ) : Prop :=
  ContinuousOn h (ball 0 r) ∧ (∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
    ∀ s ∈ ball (0:ℂ) δ, ∀ t ∈ ball (0:ℂ) δ, |h s - h t| ≤ C *
      (if 0 < ‖s-t‖ ∧ ‖s-t‖ < 1 then 1 / Real.log ‖s-t‖⁻¹ else 0)) ∧
  ¬ ∃ δ C γ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < γ ∧ ∀ s ∈ ball (0:ℂ) δ, |h s - h 0| ≤ C * ‖s‖ ^ γ
variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
@[expose] def Neutral (D : Degeneration Plane X 1) (α : Form Plane X) : Prop :=
  FibreTrivial D α ∧ ∀ C, IsDegree D α C 0
@[expose] def Normalized {U : Opens X} (D : Degeneration Plane U 1) (Ω : Form Plane X) : Prop :=
  Ω.Kahler ∧ ∃ ω' : Form Plane U, ω'.eval = Ω.eval ∘ tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) Subtype.val ∧
    ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → (∫ x, Fibre.density D ω' s x ∂Fibre.μ D s) = 1
@[expose] def Difference {F : Surface Plane X} {U : Opens X} (P : Over Plane F.π)
    (Ω : Form Plane X) (α : Form Plane U) : Prop :=
  ∃ A : Form Plane X, A.Closed ∧ α.eval = A.eval ∘ tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) Subtype.val ∧
    ∀ w, A.eval w = Ω.eval (tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) P.e w) - Ω.eval w
/-- The pair and the test-current limit come from the same global form. -/
@[expose] def Dynamics {F : Surface Plane X} {U : Opens X} (D : Degeneration Plane U 1)
    (T : Over Plane F.π) (m : ℕ) (μ q : ℂ → ℂ) (Ω : Form Plane X) : Prop :=
  let P := (T ^ m)⁻¹
  (∃ (α β : Form Plane U) (h : ℂ → ℝ), Difference (F := F) P Ω α ∧ Difference (F := F) (P.flip) Ω β ∧
    Neutral D α ∧ Neutral D β ∧ Height D α β h ∧ Obstruction h 1) ∧
  ∃ (r : ℝ) (g : ℂ → ℝ), 0 < r ∧ InnerProductSpace.HarmonicOnNhd g (ball 0 r) ∧
    (let v := fun s => g s + if s = 0 then 0 else (m:ℝ)^2 * Real.log ‖μ s‖ ^ 2 / Real.log ‖q s‖⁻¹
     Obstruction v r ∧ ∀ Q : Current.Test Plane X,
       (∀ z ∈ tsupport Q.χ, F.π (Q.p z) ∈ ((↑) : ℂ → Base) '' ball 0 r) →
       Tendsto (fun k => value Q (transport P k Ω) / (k:ℝ)^2) atTop
         (𝓝 (-(∫ z, minusDDC Q.χ z Q.v * v (Sphere.affineChart (F.π (Q.p z)))))))
@[expose] def TateChart {F : Surface Plane X} (T : Over Plane F.π) (μ q : ℂ → ℂ) : Prop :=
  ∃ p : Plane → X, ∀ᶠ s in 𝓝 (0:ℂ),
    (∀ z : ℂ, z ≠ 0 → ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p (s,z) ∧ F.π (p (s,z)) = ↑s ∧
      T.e (p (s,z)) = p (s,μ s*z)) ∧
    (s ≠ 0 → 0 < ‖q s‖ ∧ ‖q s‖ < 1 ∧
      (∀ x, F.π x = ↑s → ∃ z : ℂ, z ≠ 0 ∧ p (s,z) = x) ∧
      ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (p (s,z) = p (s,w) ↔ ∃ k : ℤ, q s ^ k * z = w))
/-- Both constructions use one surface, one local family and one Tate parameter. -/
@[expose] def Examples (n : ℕ) : Prop :=
  ∃ (X : Type) (_t : TopologicalSpace X) (_c : ChartedSpace Plane X)
    (_m : IsManifold 𝓘(ℂ,Plane) ω X) (_k : CompactSpace X) (_h : T2Space X)
    (_s : SecondCountableTopology X) (_b : MeasurableSpace X) (_a : BorelSpace X)
    (F : Surface Plane X) (T : Over Plane F.π) (U : Opens X) (D : Degeneration Plane U 1)
    (δ : ℝ) (μ ψ : ℂ → ℂ),
    ConnectedSpace X ∧ Projective X ∧ Nonempty (Symplectic Plane X) ∧ K3.Cousin Plane X ∧
    Uniformized F ∧ ¬IsOfFinOrder T ∧ 0 < δ ∧ Reduced D ∧ Nat.card (Irreducible D) = n ∧
    Nat.card ↥(⋃ B : Box Plane D.π 1, B.chart.source)ᶜ = n ∧
    (∀ s : ℂ, ‖s‖ < 1 → Subtype.val '' level D.π s = F.π ⁻¹' {↑((δ:ℂ)*s)}) ∧
    AnalyticAt ℂ μ 0 ∧ μ 0 = ((2:ℕ):ℂ) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = -((2:ℕ):ℂ) ∧
    (let q := fun s => s^n * ψ s
     TateChart (F := F) T μ q ∧ (∃ (η : Form Plane U) (h : ℂ → ℝ) (a b : ℝ), 0 < a ∧ η.Closed ∧
       Neutral D η ∧
       Height D η η h ∧ (∀ s, h s = b - a / Real.log ‖q ((δ:ℂ)*s)‖⁻¹) ∧ Obstruction h 1) ∧
     (∃ Ω, Normalized D Ω) ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
       ∀ Ω, Normalized D Ω → Dynamics (F := F) D T m μ q Ω)

end ArchimedeanHeightPairing.Appendices
