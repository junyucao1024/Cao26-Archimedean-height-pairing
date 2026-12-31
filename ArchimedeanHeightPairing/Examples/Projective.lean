module

public import ArchimedeanHeightPairing.Kodaira.Marks
import Mathlib.Tactic

/-!
# Explicit projective elliptic K3 examples for both height constructions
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

open Kodaira Elliptic.Components
variable [MeasurableSpace (Surface hn)] [BorelSpace (Surface hn)] [CompactSpace (Surface hn)]


/-- The discriminant and the two smooth fibres can be read directly in the
finite and the infinite charts. -/
@[expose] def Nonconstant (n : ℕ) : Prop :=
  ∃ (s : ℂ) (_h : (model n s).IsElliptic) (_k : (opposite n 0).IsElliptic),
    (model n s).j ≠ (opposite n 0).j

theorem nonconstant (hn : n = 1 ∨ n = 2) : Nonconstant n := by
  have he : (model n 1).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    norm_num [model,ArchimedeanHeightPairing.Cubic.normal,Δ,b₂,b₄,b₆,b₈]
  have hi : (opposite n 0).IsElliptic := infinity_elliptic hn
  refine ⟨1,he,hi,?_⟩
  have hz : (opposite n 0).c₄ = 0 := by
    rw [opposite_zero hn]
    norm_num [infinityFiberCurve,c₄,b₂,b₄]
  rw [j_eq_zero _ hz,Ne,j_eq_zero_iff,model_c₄]
  norm_num

/-- The same holomorphic sections serve on every fibre, including the
central curve and the fibre at infinity. -/
@[expose] def Sections (M : Marked n) (T : Over Plane (fibration H).π)
    (c : (fibration H).Chart (↑(0:ℂ))) : Prop :=
  ∃ σ₀ σ₁ : Elliptic.Base → Surface hn,
    ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω σ₀ ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω σ₁ ∧
    (∀ a, (fibration H).π (σ₀ a) = a ∧ (fibration H).π (σ₁ a) = a ∧ T.e (σ₀ a) = σ₁ a) ∧
    (∀ s : ℂ, σ₀ ↑s = up hn 0 s origin ∧ σ₁ ↑s = up hn 0 s (pair 2 (-4+s^6))) ∧
    σ₁ OnePoint.infty = up hn 1 0 (pair 0 1) ∧
    (∀ s ∈ openDisk M.ε, ((lifting H).cusp M).p (s,1) = σ₀ ↑s ∧
      ((lifting H).cusp M).p (s,M.μ s) = σ₁ ↑s) ∧
    M.μ 0 = 2 ∧ M.ψ 0 = -2 ∧
    (∀ z : ℂ, z ≠ 0 →
      ((lifting H).cusp M).p (0,z) = (lineMap H c (mainIndex hn) ↑z).val ∧
      T.e (lineMap H c (mainIndex hn) ↑z).val =
        (lineMap H c (mainIndex hn) ↑(2*z)).val)

omit [CompactSpace (Surface hn)] [MeasurableSpace (Surface hn)] [BorelSpace (Surface hn)] in
theorem sections (M : Marked n) {T : Over Plane (fibration H).π} (hT : (lifting H).Translation T)
    (c : (fibration H).Chart (↑(0:ℂ))) : Sections H M T c :=
  ⟨σ H (zeroSection H),σ H (markedSection H),σ_hol H _,σ_hol H _,
    fun a => ⟨σ_base H _ a,σ_base H _ a,translates H hT a⟩,
    fun s => ⟨rfl,affine_section H s⟩,infinite_section H,
    fun _ hs => ⟨Kodaira.identity H M hs,Kodaira.marked H M hs⟩,M.origin,M.leading,
    fun _ hz => ⟨Kodaira.center H c M hz,central_action H c hT hz⟩⟩

/-- A common witness for the closed local form, its smooth cut-off and the
pair of globally closed forms obtained from a translation. -/
@[expose] def Realization : Prop :=
  K3.IsK3 (Surface hn) ∧ Nonconstant n ∧ Elliptic.Uniformized (fibration H) ∧
  ∃ (M : Marked n) (T : Over Plane (fibration H).π) (δ ε : ℝ)
    (c : (fibration H).Chart (↑(0:ℂ))),
    IsTypeI c.family n ∧ Nat.card (Irreducible c.family) = n ∧
    Nat.card (ArchimedeanHeightPairing.Central.critical c.family) = n ∧ Reduced c.family ∧
    Sections H M T c ∧ (lifting H).Translation T ∧
    0 < δ ∧ (∀ u, c.x u = ↑((δ:ℂ)*u)) ∧ 0 < ε ∧ ε ≤ M.ε ∧
    SemiFlat.Motion T n 1 ε M.μ M.ψ ∧
    LocalExample H c (fun u => ((δ:ℂ)*u)^n * M.ψ ((δ:ℂ)*u)) ∧
    GlobalExample H c T ε M.μ M.ψ

theorem realization : Realization H := by
  obtain ⟨M,T,δ,ε,c,hT,hδ,hc,hε,hε',h,hB,hC⟩ := applications H
  exact ⟨isK3 H,nonconstant hn,uniformized H,M,T,δ,ε,c,typeI H c,count H c,
    (resolutionCycle H c).node_count,Kodaira.reduced H c,sections H M hT c,
    hT,hδ,hc,hε,hε',h,hB,hC⟩

end ArchimedeanHeightPairing.Weierstrass

namespace ArchimedeanHeightPairing

open Weierstrass Embedded

/-- The charted projective surface, its K3 property, the fibration, the
automorphism and both examples are all constructed from the exponent. -/
@[expose] def ExplicitK3 {n : ℕ} (hn : n = 1 ∨ n = 2) : Prop :=
  let : CompactSpace (Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  let : MeasurableSpace (Surface hn) := borel _
  let : BorelSpace (Surface hn) := ⟨rfl⟩
  ∃ (_c : ChartedSpace Plane (Surface hn)) (_m : IsManifold 𝓘(ℂ,Plane) ω (Surface hn))
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn)), Realization H

theorem explicit_K3 {n : ℕ} (hn : n = 1 ∨ n = 2) : ExplicitK3 hn := by
  obtain ⟨c,m,H⟩ := Weierstrass.atlas hn
  let : CompactSpace (Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  let : MeasurableSpace (Surface hn) := borel _
  let : BorelSpace (Surface hn) := ⟨rfl⟩
  exact ⟨c,m,H,realization H⟩

theorem appendix_C : ExplicitK3 (n := 2) (Or.inr rfl) := explicit_K3 _

theorem remark_C2 : ExplicitK3 (n := 1) (Or.inl rfl) := explicit_K3 _

end ArchimedeanHeightPairing
