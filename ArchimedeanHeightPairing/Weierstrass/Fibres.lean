module

public import ArchimedeanHeightPairing.Weierstrass.Conic
import Mathlib.Tactic

/-!
# Connected fibres of the resolution and of the elliptic fibration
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


theorem connected_total {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [CompactSpace M] [T2Space Y] [ConnectedSpace Y] {f : M → Y} (hf : Continuous f)
    (h : ∀ y, IsConnected (f ⁻¹' {y})) : ConnectedSpace M := by
  have hs : Function.Surjective f := fun y => (h y).nonempty
  have hc := (hf.isClosedMap.isQuotientMap hf hs).isCoinducing.isConnected_preimage_of_isClosed
    h isClosed_univ isConnected_univ
  rw [preimage_univ] at hc
  exact connectedSpace_iff_univ.mpr hc

theorem connected_directions (h : On (W n b s) p) :
    IsConnected {e | (s,p,e) ∈ resolved n b} := by
  by_cases ha : arrow n b s p.rep = 0
  · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := arrow_zero.mp ha
    rw [show {e | ((0:ℂ),pair 0 0,e) ∈ resolved 2 0} = conic from Set.ext fun _ => exceptional_iff]
    exact connected_conic
  rw [show {e | (s,p,e) ∈ resolved n b} = {direction n b s p} from
    Set.ext fun _ => (graph ha).trans (and_iff_right h)]
  exact isConnected_singleton

@[expose] def slice (n : ℕ) (b : Fin 2) (s : ℂ) : Set (P2 × P2) :=
  {z | (s,z) ∈ resolved n b}

theorem connected_slice (n : ℕ) (b : Fin 2) (s : ℂ) :
    ConnectedSpace (slice n b s) := by
  let T := {p | On (W n b s) p}
  let S := slice n b s
  have hS : IsClosed S := (closed n b).preimage
    (show Continuous (fun z : P2 × P2 => (s,z)) by fun_prop)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp (connected_cubic n b s)
  let f : S → T := fun z => ⟨z.val.1,on z.property⟩
  have hf : Continuous f := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
  apply connected_total hf
  intro p
  let U : Set P2 := {e | (s,p.val,e) ∈ resolved n b}
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (connected_directions (s := s) (n := n) (b := b) p.property)
  let g : U → S := fun e => ⟨(p.val,e.val),e.property⟩
  have hg : Continuous g := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  suffices he : f ⁻¹' {p} = range g from he.symm ▸ isConnected_range hg
  ext z
  constructor
  · intro hz
    have h : z.val.1 = p.val := congrArg Subtype.val (show f z = p from hz)
    have hu : z.val.2 ∈ U := by
      change (s,p.val,z.val.2) ∈ resolved n b
      rw [←h]
      exact z.property
    exact ⟨⟨_,hu⟩,Subtype.ext (Prod.ext h.symm rfl)⟩
  rintro ⟨e,rfl⟩
  exact rfl

@[expose] def atBase (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ)
    (p : slice n b s) : Surface hn :=
  (data hn).point b (s,p.val) p.property

theorem atBase_continuous (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ) :
    Continuous (atBase hn b s) :=
  (((chart_hol n b).continuous.comp (continuous_const.prodMk continuous_subtypeVal))).subtype_mk _

theorem connected (hn : n = 1 ∨ n = 2) (t : Elliptic.Base) :
    IsConnected ((data hn).π ⁻¹' {t}) := by
  cases t using OnePoint.rec with
  | coe s =>
    have he : (data hn).π ⁻¹' {(s : Elliptic.Base)} = range (atBase hn 0 s) := by
      ext a
      constructor
      · intro ha
        obtain ⟨p,e,h,rfl⟩ := (data hn).finite (s := s) ha
        exact ⟨⟨(p,e),h⟩,rfl⟩
      rintro ⟨z,rfl⟩
      exact (data hn).π_point _
    let := connected_slice n 0 s
    rw [he]
    exact isConnected_range (atBase_continuous _ _ _)
  | infty =>
    have he : (data hn).π ⁻¹' {OnePoint.infty} = range (atBase hn 1 0) := by
      ext a
      constructor
      · intro ha
        obtain ⟨p,e,h,rfl⟩ := (data hn).infinite ha
        exact ⟨⟨(p,e),h⟩,rfl⟩
      rintro ⟨z,rfl⟩
      exact ((data hn).π_point _).trans base_infty
    let := connected_slice n 1 0
    rw [he]
    exact isConnected_range (atBase_continuous _ _ _)

end ArchimedeanHeightPairing.Weierstrass
