module

public import ArchimedeanHeightPairing.Betti.Subsequence
import Mathlib.Tactic

/-!
# A nonempty open set of failure of local uniform convergence

No subsequence converges locally uniformly on any open set meeting
the region below. In particular one cannot restore convergence by
removing an additional closed nowhere dense set from the smooth locus.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {k : ℕ → ℕ} {V : Set X} {l : TangentBundle 𝓘(ℂ,E) X → ℝ}

open Betti

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X] (S : Symplectic E X)
    (hu : Uniformized F) (hd : Discriminant F) (hn : NoMultiple F)
    (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Positive)
include S hu hd hn hp hΩ

theorem obstruction :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ (∀ x ∈ W, F.π x ∉ F.bad) ∧
      ∀ V : Set X, IsOpen V → (V ∩ W).Nonempty →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ ∃ l, LocalOn P Ω k V l := by
  obtain ⟨C,s,hs,hc⟩ := exists_nonflat S hu hd hn hΩ
  obtain ⟨D,he,_,hm,_,_,t,ht⟩ := C.small_patch hp hs
  have h' : ¬ D.Flat Ω s := by unfold Patch.Flat Patch.vertical; rw [he]; exact hc
  let U := {w | w ∈ D.U ∧ ¬ D.Flat Ω w}
  let A := U ∩ {w | shear D.τ t w ≠ 0}
  have ho : IsOpen U := D.nonflat_open Ω
  have ha : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ h =>
    (ho.eventually_mem h.1).and ((ht.cont_shear h.1.1).eventually_ne h.2)
  have hne : A.Nonempty := by
    by_contra hh
    apply nonstationary S hp
    refine Patch.all_stationary hu hp ⟨s,Patch.stationary_of_zero ht hm ?_⟩
    filter_upwards [ho.eventually_mem (show s ∈ U from ⟨hm,h'⟩)] with w hw
    exact ⟨hw.1,Classical.byContradiction fun e => hh ⟨w,hw,e⟩⟩
  let W := D.p '' (Prod.fst ⁻¹' A)
  refine ⟨W,?_,?_,?_,?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨⟨w,z⟩,hw,rfl⟩
    change w ∈ A at hw
    rw [← Patch.local_open (C := D) hw.1.1 z, Filter.mem_map]
    exact mem_of_superset ((ha.preimage continuous_fst).mem_nhds hw)
      (subset_preimage_image _ _)
  · obtain ⟨w,hw⟩ := hne
    exact ⟨_,(w,0),hw,rfl⟩
  · rintro _ ⟨⟨w,z⟩,hw,rfl⟩
    change w ∈ A at hw
    rw [D.base w hw.1.1]
    exact D.regular w hw.1.1
  · rintro V hv ⟨_,hx,⟨w,z⟩,hw,rfl⟩ k hk ⟨l,hl⟩
    change w ∈ A at hw
    exact hw.1.2 (ht.local_flat hk hl hv hw.1.1 hw.2 hx)

theorem no_subsequence (hv : IsOpen V) (h' : Dense V) (hk : Tendsto k atTop atTop) :
    ¬ ∃ l, LocalOn P Ω k V l := by
  obtain ⟨W,hw,hw',_,h⟩ := obstruction S hu hd hn hp hΩ
  exact h V hv (by rw [inter_comm]; exact h'.inter_open_nonempty W hw hw') k hk

theorem not_locally_uniform : ¬ F.C0Loc P Ω := by
  obtain ⟨W,_,hw,hg,h⟩ := obstruction S hu hd hn hp hΩ
  obtain ⟨x,hx⟩ := hw
  exact h (F.π ⁻¹' F.badᶜ) (F.finite.isClosed.isOpen_compl.preimage F.hol.continuous)
    ⟨x,hg x hx,hx⟩ id tendsto_id

end Elliptic
end ArchimedeanHeightPairing
