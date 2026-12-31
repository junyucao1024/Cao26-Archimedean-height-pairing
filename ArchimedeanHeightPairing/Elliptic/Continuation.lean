module

public import ArchimedeanHeightPairing.Elliptic.Change
import Mathlib.Tactic

/-!
# Propagation of constant Betti translations

A choice of two constant real coefficients in one chart leaves only
countably many possible pairs of coefficients in an overlapping chart.
The holomorphic identity theorem forces one of them to work throughout
the connected chart. This continues the property over the regular base.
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

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

namespace Patch

@[expose] def FixedBetti (C : Patch F) (P : Over E F.π) (a b : ℝ) :=
  ∀ s ∈ C.U, C.Shifted P s a b

@[expose] def stationary (P : Over E F.π) : Set ℂ :=
  {s | ∃ (C : Patch F) (a b : ℝ), s ∈ C.U ∧ C.FixedBetti P a b}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem open_stationary (P : Over E F.π) : IsOpen (stationary P) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨C,a,b,hs,h⟩
  filter_upwards [C.isOpen.eventually_mem hs] with w hw
  exact ⟨C,a,b,hw,h⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem stationary_of_zero (ht : C.Translation P t) (hs : s ∈ C.U)
    (he : ∀ᶠ w in 𝓝 s, w ∈ C.U ∧ shear C.τ t w = 0) : s ∈ stationary P := by
  have hc := constant_near (C.analytic _ hs) (ht.1 _ hs) (C.upper _ hs)
    (he.mono fun _ h => h.2)
  obtain ⟨V,hv,ho,h₀⟩ := _root_.mem_nhds_iff.mp (he.and hc)
  obtain ⟨D,hd,hτ,hp⟩ := C.restrict_exists ho (fun _ hw => (hv hw).1.1)
  refine ⟨D,x C.τ t s,y C.τ t s,hd ▸ h₀,?_⟩
  unfold FixedBetti Shifted fibre
  rw [hd, hp, hτ]
  intro r hr z
  rw [ht.2 _ (hv hr).1.1, (hv hr).2]
  rfl

theorem stationary_of_nonflat (ht : C.Translation P t) (h : F.C0Loc P Ω)
    (hs : s ∈ C.U) (hn : ¬ C.Flat Ω s) : s ∈ stationary P :=
  stationary_of_zero ht hs (ht.zero h hs hn)

variable [T2Space X]

theorem FixedBetti.extend (h : C.FixedBetti P a b)
    (hd : IsPreconnected D.U) (ht : D.Translation P t) (hs : s ∈ C.U) (hs' : s ∈ D.U) :
    ∃ a' b', D.FixedBetti P a' b' := by
  let g (i : Triple × Triple) (r : ℂ) :=
    point (D.τ r) (combine i.1 a b) (combine i.2 a b)
  have hg (i) : AnalyticOnNhd ℂ (g i) D.U :=
    fun w hw => analyticAt_const.add (analyticAt_const.mul (D.analytic w hw))
  have e : ∃ i, EqOn t (g i) D.U := by
    by_contra! hn
    have ha : ∀ᵐ r ∂volume.restrict D.U, ∀ i, t r ≠ g i r :=
      ae_all_iff.mpr fun i => ae_restrict_le_codiscreteWithin D.isOpen.measurableSet
        ((ht.1.eqOn_or_eventually_ne_of_preconnected (hg i) hd).resolve_left (hn i))
    obtain ⟨r,⟨hr,hr'⟩,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (((C.isOpen.inter D.isOpen).measure_pos volume ⟨s,hs,hs'⟩).ne')
      (ha.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))
    obtain ⟨i,hi⟩ := possibilities hr hr' (h r hr) (ht.2 r hr')
    exact he i hi
  obtain ⟨i,hi⟩ := e
  refine ⟨combine i.1 a b,combine i.2 a b,fun r hr z => ?_⟩
  rw [fibre,ht.2 _ hr,hi hr]
  rfl

variable [CompactSpace X] [PreconnectedSpace X]

theorem all_stationary (hu : Uniformized F) (hp : ¬ IsOfFinOrder P)
    (hn : (stationary P).Nonempty) : locus F ⊆ stationary P := by
  obtain ⟨s,hs⟩ := hn
  have hg : s ∈ locus F := by
    obtain ⟨C,_,_,h,_⟩ := hs
    exact C.regular _ h
  refine (connected_locus F).2.subset_of_closure_inter_subset (open_stationary P) ⟨s,hg,hs⟩ ?_
  rintro z ⟨hz,hz'⟩
  obtain ⟨A,ha⟩ := hu _ hz'
  obtain ⟨D,_,_,hd,_,hc,t,ht⟩ := A.small_patch hp ha
  obtain ⟨w,hw,C,a,b,hw',h⟩ := mem_closure_iff_nhds.mp hz _ (D.isOpen.mem_nhds hd)
  obtain ⟨v,u,h'⟩ := FixedBetti.extend h hc ht hw' hw
  exact ⟨D,v,u,hd,h'⟩

theorem stationary_of_limit (S : Symplectic E X) (hu : Uniformized F) (hm : Mixed F)
    (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Positive) (h : F.C0Loc P Ω) :
    locus F ⊆ stationary P := by
  obtain ⟨C,s,hs,hn⟩ := nonflat S hu hm hΩ
  obtain ⟨D,hD,_,hd,_,_,t,ht⟩ := C.small_patch hp hs
  have h' : ¬ D.Flat Ω s := by unfold Flat vertical; rw [hD]; exact hn
  exact all_stationary hu hp ⟨s,stationary_of_nonflat ht h hd h'⟩

end Patch
end Elliptic
end ArchimedeanHeightPairing
