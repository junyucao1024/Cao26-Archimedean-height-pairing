module

public import ArchimedeanHeightPairing.Kodaira.Cycle
import Mathlib.Tactic

/-!
# A geometric Kodaira fibre in the original degeneration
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


open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic
variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] {D : Degeneration Plane X 1} {n : ℕ}


/-- The geometric definition uses the actual irreducible components, their
multiplicities and their normalizations. The linking rule also covers a single
nodal curve and two curves meeting twice. -/
structure Cycle (D : Degeneration Plane X 1) (n : ℕ) where
  pos : 1 ≤ n
  reduced : Reduced D
  index : Fin n ≃ Irreducible D
  p : Fin n → Base → X
  hol : ∀ i, ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω (p i)
  immersion : ∀ i a, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,Plane) (p i) a)
  image : ∀ i, range (p i) = (index i).val
  glue : ∀ i a j b, p i a = p j b ↔ Linked i a j b
  singular : ∀ i a, p i a ∈ ArchimedeanHeightPairing.Central.critical D ↔
    a = (↑(0:ℂ)) ∨ a = OnePoint.infty
  crossing : ∀ y ∈ ArchimedeanHeightPairing.Central.critical D, Crossing D.π y

@[expose] def IsTypeI (D : Degeneration Plane X 1) (n : ℕ) : Prop := Nonempty (Cycle D n)

namespace Cycle

variable (C : Cycle D n) {a b : Base} {i j : Fin n} {x : X}

include C

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem card : Nat.card (Irreducible D) = n :=
  (Nat.card_congr C.index.symm).trans (Nat.card_fin n)

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem base (i : Fin n) (a : Base) : D.π (C.p i a) = 0 := by
  have hm : C.p i a ∈ (C.index i).val := by rw [←C.image]; exact mem_range_self _
  exact (mem_components_iff.mp (C.index i).property).1.1.1 hm

theorem onto (hx : D.π x = 0) : ∃ i, ∃ a, C.p i a = x := by
  have hm : x ∈ ⋃₀ components (analytic Plane D.π) := by rw [D.cover_components]; exact hx
  obtain ⟨S,hS,hx⟩ := mem_sUnion.mp hm
  obtain ⟨i,hi⟩ := C.index.surjective ⟨S,hS⟩
  refine ⟨i,?_⟩
  change x ∈ range (C.p i)
  rw [C.image,hi]
  exact hx

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem link (i : Fin n) : C.p i (↑(0:ℂ)) = C.p (after i) OnePoint.infty :=
  (C.glue ..).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩))

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem interior (ha : a ≠ (↑(0:ℂ))) (ha' : a ≠ OnePoint.infty) (he : C.p i a = C.p j b) :
    i = j ∧ a = b := by
  rcases (C.glue ..).mp he with h|h|h
  · exact h
  · exact (ha h.2.1).elim
  exact (ha' h.2.2).elim

@[expose] def node (i : Fin n) : ArchimedeanHeightPairing.Central.critical D :=
  ⟨C.p i (↑(0:ℂ)),(C.singular ..).mpr (Or.inl rfl)⟩

omit C in
theorem before (i : Fin n) : ∃ j, after j = i := by
  by_cases hi : i.val = 0
  · refine ⟨⟨n-1,by omega⟩,Fin.ext ?_⟩
    change (n-1+1)%n = _
    rw [Nat.sub_add_cancel (by omega),Nat.mod_self,hi]
  refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
  change (i.val-1+1)%n = _
  rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt i.isLt]

theorem nodes : Function.Bijective C.node := by
  constructor
  · intro i j h
    have he := (C.glue i (↑(0:ℂ)) j (↑(0:ℂ))).mp (congrArg Subtype.val h)
    simpa [Linked] using he
  intro y
  obtain ⟨i,a,h⟩ := C.onto (ArchimedeanHeightPairing.Central.critical_base y.property)
  have hs : C.p i a ∈ ArchimedeanHeightPairing.Central.critical D := h.symm ▸ y.property
  rcases (C.singular i a).mp hs with rfl|rfl
  · exact ⟨i,Subtype.ext h⟩
  obtain ⟨j,rfl⟩ := before i
  exact ⟨j,Subtype.ext ((C.link _).trans h)⟩

theorem node_count : Nat.card (ArchimedeanHeightPairing.Central.critical D) = n :=
  (Nat.card_congr (Equiv.ofBijective _ C.nodes).symm).trans (Nat.card_fin n)

end Cycle

variable {hn : n = 1 ∨ n = 2} [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))


variable [CompactSpace (Surface hn)]

@[expose] def resolutionCycle : Cycle c.family n where
  pos := by omega
  reduced := reduced H c
  index := Equiv.ofBijective _ (bijective H c)
  p := lineMap H c
  hol := line_hol H c
  immersion := line_immersion H c
  image := line_range H c
  glue _ _ _ _ := line_eq H c
  singular _ _ := line_critical H c
  crossing _ := critical_nodes H c

theorem typeI : IsTypeI c.family n := ⟨resolutionCycle H c⟩

end ArchimedeanHeightPairing.Kodaira
