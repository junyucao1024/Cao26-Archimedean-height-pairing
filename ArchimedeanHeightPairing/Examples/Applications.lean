module

public import ArchimedeanHeightPairing.Residue.Volume
public import ArchimedeanHeightPairing.Tate.Global
public import ArchimedeanHeightPairing.SemiFlat.Dynamical
import Mathlib.Tactic

/-!
# The two obstructions on the explicit projective surfaces
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))

open Elliptic.Components

variable [MeasurableSpace (Surface hn)] [BorelSpace (Surface hn)]
    [CompactSpace (Surface hn)]


/-- The closed local form and the height formula use the original base parameter
up to a constant dilation. The cut-off is equal to one near the special fibre. -/
@[expose] def LocalExample (d : (fibration H).Chart (↑(0:ℂ))) (Q : ℂ → ℂ) : Prop :=
  (∃ (η : Form Plane d.region) (h : ℂ → ℝ) (c a : ℝ),
    0 < a ∧ η.Closed ∧ FibreTrivial d.family η ∧ (∀ C, IsDegree d.family η C 0) ∧
    Height d.family η η h ∧ (∀ s, h s = c - a / Tate.width (Q s)) ∧
    ContinuousOn h (ball 0 1) ∧ IsLogHolderNearZero h ∧ ¬ IsHolderAtZero h) ∧
  ∃ (η : Form Plane d.region) (α : Form Plane (Surface hn))
      (χ : Elliptic.Base → ℝ) (h : ℂ → ℝ),
    η.Closed ∧ (∀ᶠ y in 𝓝 (↑(0:ℂ) : Elliptic.Base), χ y = 1) ∧
    (∀ w, (d.restrict α).eval w = χ ((fibration H).π w.proj.val) * η.eval w) ∧
    (∀ x ∉ d.region, ∀ v, α.eval ⟨x,v⟩ = 0) ∧ (fibration H).Trivial α ∧
    (∀ C, IsDegree d.family (d.restrict α) C 0) ∧
    Height d.family (d.restrict α) (d.restrict α) h ∧
    ContinuousOn h (ball 0 1) ∧ IsLogHolderNearZero h ∧ ¬ IsHolderAtZero h

/-- Both forms in the dynamical pairing are globally closed. The quantifier
over normalized Kähler forms is nonempty. -/
@[expose] def GlobalExample (d : (fibration H).Chart (↑(0:ℂ)))
    (P : Over Plane (fibration H).π) (ε : ℝ) (μ ψ : ℂ → ℂ) : Prop :=
  ¬ IsOfFinOrder P ∧
  (∃ Ω, Form.Kahler Ω ∧ UnitMass d.family (d.restrict Ω)) ∧
  ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ action d (P^m) = 1 ∧
    ∀ Ω, Form.Kahler Ω → UnitMass d.family (d.restrict Ω) →
      SemiFlat.Conclusion (P^m)⁻¹ Ω d n m ε μ ψ

/-- A single disc, Tate parameter and section work for both examples. -/
@[expose] def Examples : Prop :=
  ∃ (T : Marked n) (P : Over Plane (fibration H).π) (δ ε : ℝ)
    (d : (fibration H).Chart (↑(0:ℂ))),
    (lifting H).Translation P ∧ 0 < δ ∧ (∀ u, d.x u = ↑((δ:ℂ)*u)) ∧
    0 < ε ∧ ε ≤ T.ε ∧ SemiFlat.Motion P n 1 ε T.μ T.ψ ∧
    LocalExample H d (fun u => ((δ:ℂ)*u)^n * T.ψ ((δ:ℂ)*u)) ∧
    GlobalExample H d P ε T.μ T.ψ

theorem applications : Examples H := by
  let : ConnectedSpace (Surface hn) := total_connected H
  obtain ⟨S⟩ := volume H
  obtain ⟨T⟩ := Marked.exists_marked hn
  obtain ⟨P,hP⟩ := Shift.automorphism H
  obtain ⟨ε,hε,M⟩ := (lifting H).motion T hP
  obtain ⟨δ,d,A,hδ,hd,hq,_⟩ := ((lifting H).cusp T).family
    (r := 2) (R := 3) (by norm_num) (by norm_num)
  refine ⟨T,P,δ,ε,d,hP,hδ,hd,M.pos,hε,M,?_,M.example hn S (uniformized H) d⟩
  rw [← hq]
  exact ⟨A.obstruction,A.global_obstruction (center_bad hn)⟩

end ArchimedeanHeightPairing.Weierstrass
