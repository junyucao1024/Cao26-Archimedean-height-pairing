module

public import ArchimedeanHeightPairing.Kodaira.Rational
import Mathlib.Tactic

/-!
# The irreducible components of the special fibre and their multiplicities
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

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic
variable [CompactSpace (Surface hn)]


@[expose] def support (i : Fin n) := range (curve H c i)

theorem cover : ⋃₀ range (support H c) = level c.family.π 0 := by
  ext y
  constructor
  · rintro ⟨_,⟨i,rfl⟩,a,rfl⟩
    exact curve_base H c i a
  intro hy
  obtain ⟨i,a,rfl⟩ := curve_onto H c hy
  exact mem_sUnion.mpr ⟨_,mem_range_self (f := support H c) i,mem_range_self a⟩

theorem inside {A : Set c.region} (h : Irred (analytic Plane c.family.π) A) :
    ∃ i, A ⊆ support H c i := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := c.family.noetherian.subset_sUnion h (finite_range (support H c))
    (fun _ ⟨j,he⟩ => he ▸ (curve_irred H c j).1) (by rw [cover]; exact h.1.1)
  exact ⟨i,hi⟩

theorem irreducible (i : Fin n) :
    support H c i ∈ components (analytic Plane c.family.π) := by
  refine mem_components_iff.mpr ⟨curve_irred H c i,?_⟩
  intro A h hs
  obtain ⟨j,hj⟩ := inside H c h
  have he : i = j := exclusive H c (hj (hs (mem_range_self _)))
  subst j
  exact Subset.antisymm hj hs

@[expose] def component (i : Fin n) : Irreducible c.family :=
  ⟨support H c i,irreducible H c i⟩

theorem bijective : Function.Bijective (component H c) := by
  constructor
  · intro i j hij
    have he : support H c i = support H c j := congrArg Subtype.val hij
    have hm : curve H c i (↑(1:ℂ)) ∈ support H c i := mem_range_self _
    rw [he] at hm
    exact exclusive H c hm
  intro A
  obtain ⟨ha,hm⟩ := mem_components_iff.mp A.property
  obtain ⟨j,hj⟩ := inside H c ha
  exact ⟨j,Subtype.ext (hm _ (curve_irred H c j) hj)⟩

theorem count : Nat.card (Irreducible c.family) = n :=
  (Nat.card_congr (Equiv.ofBijective _ (bijective H c)).symm).trans (Nat.card_fin n)

/-- A single submersion point on each parametrized curve detects its multiplicity. -/
theorem order_one (i : Fin n) (hi : Function.Surjective
    (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) c.family.π (curve H c i (↑(1:ℂ))))) :
    localPower Plane c.family.π (support H c i) 1 := by
  let U : Set c.region := ⋂ j : Fin n, ⋂ _ : i ≠ j, (support H c j)ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => (curve_irred H c j).1.2.1.isOpen_compl
  have hm : curve H c i (↑(1:ℂ)) ∈ U :=
    mem_iInter.mpr fun _ => mem_iInter.mpr fun h => fun ha => h (exclusive H c ha)
  refine ⟨by decide,_,mem_range_self _,U,ho,hm,c.family.π,c.family.holomorphic.contMDiffOn,hi,?_⟩
  intro y hy
  refine ⟨(pow_one _).symm,fun h => (curve_irred H c i).1.1 h,?_⟩
  intro hz
  obtain ⟨j,a,rfl⟩ := curve_onto H c hz
  have he : i = j := by
    by_contra h
    exact (mem_iInter.mp (mem_iInter.mp hy j) h) (mem_range_self a)
  subst j
  exact mem_range_self a

theorem reduced_of_regular (h : ∀ i, Function.Surjective
    (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) c.family.π (curve H c i (↑(1:ℂ))))) : Reduced c.family := by
  intro A
  obtain ⟨i,rfl⟩ := (bijective H c).surjective A
  exact c.family.localPower_eq (irreducible H c i)
    (c.family.multiplicity_spec (irreducible H c i)) (order_one H c i (h i))

end ArchimedeanHeightPairing.Kodaira
