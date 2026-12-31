module

public import ArchimedeanHeightPairing.Kodaira.Components
import Mathlib.Tactic

/-!
# The smooth locus of the rational curves and reducedness
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))


open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2

theorem central_eq (h : t ≠ -1) : central (t/(t+1)) = nodal t := by
  have ht : t+1 ≠ 0 := mt (eq_neg_iff_add_eq_zero.mpr) h
  have he : 1 - t/(t+1) = 1/(t+1) := by field_simp; ring
  have hn : t/(t+1) ≠ 1 := (ne_of_apply_ne (fun z : ℂ => 1-z)
    (by simpa only [he,sub_self] using (one_div_ne_zero ht)))
  rw [central_pair hn,he,nodal,pair_inj]
  unfold abscissa
  constructor <;> field_simp

theorem smooth_main (hn : n = 1 ∨ n = 2) (ha : a ≠ (↑(0:ℂ):Base))
    (ha' : a ≠ (↑(-1:ℂ):Base)) : Submersive n 0 (main n a) := by
  apply smooth_coordinates (main_mem hn a)
  cases a using OnePoint.rec with
  | infty => exact smooth_origin _
  | coe t =>
    have h₀ : t ≠ 0 := fun h => ha (congrArg OnePoint.some h)
    have h₁ : t ≠ -1 := fun h => ha' (congrArg OnePoint.some h)
    change Smooth (model n 0) (nodal t)
    rw [←central_eq h₁]
    exact central_smooth (by omega)
      (div_ne_zero h₀ (mt (eq_neg_iff_add_eq_zero.mpr) h₁))

theorem smooth_exc (ha : a ≠ (↑(0:ℂ):Base)) (ha' : a ≠ OnePoint.infty) :
    Submersive 2 0 (exc a) := by
  obtain ⟨t,rfl⟩ := OnePoint.ne_infty_iff_exists.mp ha'
  have h₀ : t ≠ 0 := fun h => ha (congrArg OnePoint.some h)
  have he : (front t).rep 2 ≠ 0 := by
    rw [front,pole,line_coord (pole_ne _ _)]
    exact h₀
  have hv : Kind.valid 2 0 .alongBase (exc (↑t)) := ⟨⟨rfl,rfl⟩,pair_last _ _,he⟩
  have hx := exc_mem (↑t)
  have hz := Kind.eqn_zero hx hv
  have hp : partialAt (Kind.eqn 2 0 .alongBase) 1 (Kind.project .alongBase (exc (↑t))) ≠ 0 ∨
      partialAt (Kind.eqn 2 0 .alongBase) 2 (Kind.project .alongBase (exc (↑t))) ≠ 0 :=
    smooth_sChart_exceptional (vec (front t) 2 0) (vec (front t) 2 1) hz
  rcases hp with hp|hp
  · obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) hz hp
    exact ⟨_,_,(Kind.germ hx hv).trans hg,Or.inr fun _ => rfl⟩
  obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) hz hp
  exact ⟨_,_,(Kind.germ hx hv).trans hg,Or.inl fun _ => rfl⟩

/-- The inverse images of the nodes in the normalizations. -/
@[expose] def ends (i : Fin n) (a : Base) : Prop :=
  a = (↑(0:ℂ):Base) ∨ if i.val = 0 then a = (↑(-1:ℂ):Base) else a = OnePoint.infty

theorem smooth_branch (hn : n = 1 ∨ n = 2) {i : Fin n} (h : ¬ends i a) :
    Submersive n 0 (branch i a) := by
  unfold ends at h
  unfold branch
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    exact smooth_main hn (not_or.mp h).1 (not_or.mp h).2
  rw [ite_eq_right hi] at h
  obtain rfl : n = 2 := by omega
  exact smooth_exc (not_or.mp h).1 (not_or.mp h).2

variable [CompactSpace (Surface hn)]

theorem restrict_regular (y : c.region)
    (hg : Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) (fibration H).π y.val)) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) c.family.π y) := by
  have hy : (fibration H).π y.val ∈ c.U := y.property
  have h := (c.forward _ hy).mdifferentiableAt (by simp)
  have h₁ := ((fibration H).hol y.val).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) Subtype.val y :=
    (contMDiff_subtypeVal y).mdifferentiableAt one_ne_zero
  change Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) (c.z ∘ (fibration H).π ∘ Subtype.val) y)
  rw [mfderiv_comp y h (h₁.comp y h₂), mfderiv_comp y h₁ h₂,
    TauCeti.Manifold.mfderiv_subtype_val]
  exact (c.toBaseDisc.submersion hy).comp (hg.comp
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ,Plane)) y).surjective)

theorem regular {i : Fin n} (h : ¬ends i a) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) c.family.π (curve H c i a)) :=
  restrict_regular H c _ (submersion_of_coordinates H (branch_mem hn i a)
    (smooth_branch hn h) (Or.inl rfl))

theorem reduced : Reduced c.family := by
  apply reduced_of_regular H c
  intro i
  apply regular
  unfold ends
  split <;> norm_num

end ArchimedeanHeightPairing.Kodaira
