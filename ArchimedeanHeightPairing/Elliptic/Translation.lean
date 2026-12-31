module

public import ArchimedeanHeightPairing.Elliptic.Rotation
public import ArchimedeanHeightPairing.Betti.Constant
import Mathlib.Tactic

/-!
# Local translation lifts for infinite-order automorphisms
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

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X]

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace X] [PreconnectedSpace X] in
theorem above (F : Surface E X) (s : ℂ) : ∃ x, F.π x = (s:Base) :=
  (F.connected s).nonempty

theorem frequent (hp : ¬ IsOfFinOrder P) (s : ℂ) :
    ∃ᶠ r : ℂ in 𝓝 s, ∃ x, F.π x = (r:Base) ∧ Aperiodic P x := by
  obtain ⟨x,hx⟩ := above F s
  intro h
  obtain ⟨V,hv,ho,hs⟩ := _root_.mem_nhds_iff.mp h
  have hu := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (aperiodic_dense hp x) _
    ((F.hol x).continuousAt (hu.mem_nhds ⟨s,hs,hx.symm⟩))
  obtain ⟨r,hr,e⟩ := hy
  exact hv hr ⟨y,e.symm,hy'⟩

namespace Patch

variable (C : Patch F)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace X] [PreconnectedSpace X] in
theorem restrict_exists {V : Set ℂ} (ho : IsOpen V) (hv : V ⊆ C.U) :
    ∃ D : Patch F, D.U = V ∧ D.τ = C.τ ∧ D.p = C.p :=
  ⟨{ C with
      U := V, isOpen := ho, regular := fun _ h => C.regular _ (hv h),
      analytic := C.analytic.mono hv, upper := fun _ h => C.upper _ (hv h),
      hol := fun _ h => C.hol _ (hv h), base := fun _ h => C.base _ (hv h),
      onto := fun _ h => C.onto _ (hv h), periods := fun _ h => C.periods _ (hv h),
      localInverse := fun _ h => C.localInverse _ (hv h) }, rfl, rfl, rfl⟩

theorem translate (hp : ¬ IsOfFinOrder P) (hs : s ∈ C.U)
    (ht : AnalyticAt ℂ t s)
    (he : ∀ᶠ r in 𝓝 s, P.e (C.fibre r 0) = C.fibre r (t r)) (z : ℂ) :
    P.e (C.fibre s z) = C.fibre s (z+t s) := by
  have hl : ContinuousAt (fun r => P.e (C.fibre r z)) s :=
    P.e.continuous.continuousAt.comp (C.line_hol hs z).continuousAt
  have hr : ContinuousAt (fun r => C.fibre r (z+t r)) s :=
    (C.hol s hs _).continuousAt.comp (f := fun r => (r,z+t r))
      (continuousAt_id.prodMk_nhds (continuousAt_const.add ht.continuousAt))
  by_contra hn
  have h₀ := (hl.prodMk_nhds hr).eventually
    (isClosed_diagonal.isOpen_compl.eventually_mem hn)
  obtain ⟨r,⟨x,hx,hx'⟩,hu,hv,hw⟩ := ((frequent hp s).and_eventually
    ((C.isOpen.eventually_mem hs).and (he.and h₀))).exists
  exact hw (translate_on_fibre hu hx hx' hv z)

theorem translated (hp : ¬ IsOfFinOrder P) (hs : s ∈ C.U) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t s ∧ ∀ᶠ r in 𝓝 s,
      r ∈ C.U ∧ ∀ z, P.e (C.p (r,z)) = C.p (r,z+t r) := by
  obtain ⟨t,ht,he⟩ := C.germ hs (q := P.e ∘ C.line 0) (b := id)
    ((P.hol _).comp s (C.line_hol hs 0)) (by
      filter_upwards [C.isOpen.eventually_mem hs] with r hr
      exact (P.base _).trans (C.base _ hr 0)) rfl
  refine ⟨t,ht,?_⟩
  filter_upwards [C.isOpen.eventually_mem hs,ht.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with r hu ha hl
  exact ⟨hu,C.translate hp hu ha hl⟩

theorem small_patch (hp : ¬ IsOfFinOrder P) (hs : s ∈ C.U) :
    ∃ D : Patch F, D.p = C.p ∧ D.τ = C.τ ∧ s ∈ D.U ∧
      D.U ⊆ C.U ∧ IsPreconnected D.U ∧ ∃ t, D.Translation P t := by
  obtain ⟨t,ht,he⟩ := C.translated hp hs
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ht.eventually_analyticAt.and he)
  have hv : ball s r ⊆ C.U := fun _ hu => (h hu).2.1
  obtain ⟨D,hd,ha,hp⟩ := C.restrict_exists isOpen_ball hv
  refine ⟨D,hp,ha,by rw [hd]; exact mem_ball_self hr,hd ▸ hv,
    by rw [hd]; exact isPreconnected_ball,t,?_⟩
  unfold Translation
  rw [hp,hd]
  exact ⟨fun _ hu => (h hu).1,fun _ hu => (h hu).2.2⟩

end Patch
end Elliptic
end ArchimedeanHeightPairing
