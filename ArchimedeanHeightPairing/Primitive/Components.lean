module

public import ArchimedeanHeightPairing.Primitive.Defect
public import ArchimedeanHeightPairing.Statements.Height
public import ArchimedeanHeightPairing.Hodge.Index
import Mathlib.Tactic

/-!
# The permutation representation on component cycles

The action on analytic subsets is inverse image. This order agrees
with the multiplication convention for the inverse automorphisms.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace Components

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {D : Degeneration E X 1} {Y : Set X}

section
omit [IsManifold 𝓘(ℂ,E) ω X]

theorem analytic_preimage (P : Over E D.π) (h : analytic E D.π Y) :
    analytic E D.π (P.e ⁻¹' Y) := by
  obtain ⟨h, hc, ht⟩ := h
  refine ⟨fun x hx => (P.base x).symm.trans (h hx), hc.preimage P.e.continuous, ?_⟩
  intro x hx
  obtain ⟨U,ho,hm,n,f,hf,he⟩ := ht _ hx
  exact ⟨P.e ⁻¹' U, ho.preimage P.e.continuous,hm,n,fun i => f i ∘ P.e,
    fun i => (hf i).comp P.hol.contMDiffOn (mapsTo_preimage _ _),fun y hy => he _ hy⟩

theorem irreducible_preimage (P : Over E D.π) (h : Irred (analytic E D.π) Y) :
    Irred (analytic E D.π) (P.e ⁻¹' Y) := by
  obtain ⟨hc,hn,hi⟩ := h
  refine ⟨analytic_preimage P hc, hn.preimage P.e.surjective, ?_⟩
  intro A B hA hB he
  have he' := congrArg (fun Z => P.e.symm ⁻¹' Z) he
  simp only [preimage_union] at he'
  have hh := hi _ _ (analytic_preimage P.flip hA) (analytic_preimage P.flip hB)
    ((P.e.symm_preimage_preimage Y).symm.trans he')
  rcases hh with h | h
  · left
    rw [h]
    exact P.e.preimage_symm_preimage A
  · right
    rw [h]
    exact P.e.preimage_symm_preimage B

theorem component_preimage (P : Over E D.π) (C : Irreducible D) :
    P.e ⁻¹' C.val ∈ components (analytic E D.π) := by
  obtain ⟨h,hc⟩ := mem_components_iff.mp C.property
  refine mem_components_iff.mpr ⟨irreducible_preimage P h, ?_⟩
  intro Z hz he
  have hsub : C.val ⊆ P.e.symm ⁻¹' Z := by
    intro x hx
    exact he (show P.e (P.e.symm x) ∈ C.val by rwa [P.e.apply_symm_apply])
  have hh := hc _ (irreducible_preimage P.flip hz) hsub
  rw [← hh]
  exact (P.e.preimage_symm_preimage Z).symm

end

@[expose] def permutation (P : Over E D.π) : Equiv.Perm (Irreducible D) where
  toFun C := ⟨_,component_preimage P C⟩
  invFun C := ⟨_,component_preimage P.flip C⟩
  left_inv C := Subtype.ext (P.e.symm_preimage_preimage C.val)
  right_inv C := Subtype.ext (P.e.preimage_symm_preimage C.val)

variable [CompactSpace X] {F : Surface E X} {b : Base}

@[expose] def action (c : F.Chart b) :
    Over E F.π →* Equiv.Perm (Irreducible c.family) where
  toFun P := permutation (c.action P)
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

end Components

end ArchimedeanHeightPairing.Elliptic
