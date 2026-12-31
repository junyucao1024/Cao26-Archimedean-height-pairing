module

public import ArchimedeanHeightPairing.Elliptic.Lattice
public import ArchimedeanHeightPairing.Elliptic.Identity
import Mathlib.Tactic

/-!
# Holomorphic lifts in a torus chart

A local inverse gives a lift of any germ. On a fixed fibre the
derivative is independent of the choice of lift, since two lifts
differ locally by a period. We work with these derivatives directly.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Patch

open Betti

variable (C : Patch F)

@[expose] def fibre (s : ℂ) (z : ℂ) := C.p (s,z)

theorem fibre_hol (hs : s ∈ C.U) : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω (C.fibre s) :=
  fun z => (C.hol s hs z).comp (f := fun w => (s,w)) z
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt

theorem change (hs : s ∈ C.U) {z w : ℂ} (he : C.fibre s z = C.fibre s w) (b : ℂ) :
    C.fibre s (z+b) = C.fibre s (w+b) :=
  (C.periods s hs _ _).mpr (by rw [add_sub_add_right_eq_sub]; exact (C.periods s hs _ _).mp he)

theorem germ (hs : s ∈ C.U) {q : ℂ → X} {b : ℂ → ℂ}
    (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω q w)
    (he : ∀ᶠ v in 𝓝 w, F.π (q v) = (b v : Base)) (hb : b w = s) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t w ∧ ∀ᶠ v in 𝓝 w, q v = C.p (b v,t v) := by
  obtain ⟨z,hz⟩ := C.onto s hs (q w) (by rw [he.self_of_nhds, hb])
  obtain ⟨r,hr,hl,hi⟩ := C.localInverse s hs z
  rw [hz] at hr hi
  have hf := hr.comp w hq
  refine ⟨Prod.snd ∘ r ∘ q, (contDiffAt_snd.comp w hf.contDiffAt).analyticAt, ?_⟩
  have h₀ : (r (q w)).1 ∈ C.U := by
    rw [← hz, show r (C.p (s,z)) = (s,z) from hl.eq_of_nhds]
    exact hs
  filter_upwards [he, hq.continuousAt.eventually hi,
    hf.continuousAt.fst.eventually (C.isOpen.eventually_mem h₀)] with v hv h' h''
  change C.p (r (q v)) = q v at h'
  change (r (q v)).1 ∈ C.U at h''
  have hx : (r (q v)).1 = b v := by
    apply OnePoint.coe_injective
    rw [← hv, ← C.base _ h'' (r (q v)).2, Prod.mk.eta, h']
  simp only [Function.comp_apply, ← hx, Prod.mk.eta, h']

@[expose] def Lifts (s : ℂ) (q : ℂ → X) (z : ℂ) (t : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ t z ∧ q =ᶠ[𝓝 z] C.fibre s ∘ t

theorem lift_at (hs : s ∈ C.U) {q : ℂ → X} (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω q)
    (hb : ∀ w, F.π (q w) = (s:Base)) (z : ℂ) :
    ∃ t, C.Lifts s q z t := C.germ hs (hq z) (b := fun _ => s)
      (Eventually.of_forall hb) rfl

variable {C} {q : ℂ → X} {u : ℂ → ℂ}

theorem Lifts.unique (hs : s ∈ C.U) (ht : C.Lifts s q z t) (hu : C.Lifts s q z u) :
    deriv t z = deriv u z := by
  have he : ∀ᶠ w in 𝓝 z, Period (C.τ s) ((t-u) w) := by
    filter_upwards [ht.2,hu.2] with w hw hw'
    exact (C.periods s hs _ _).mp (hw.symm.trans hw')
  have h := Period.const_near (C.upper _ hs) (ht.1.continuousAt.sub hu.1.continuousAt) he
  have hd := (ht.1.differentiableAt.hasDerivAt.sub hu.1.differentiableAt.hasDerivAt).deriv
  rw [h.deriv_eq, deriv_const', eq_comm, sub_eq_zero] at hd
  exact hd

theorem Lifts.nearby (ht : C.Lifts s q z t) : ∀ᶠ w in 𝓝 z, C.Lifts s q w t :=
  ht.1.eventually_analyticAt.and ht.2.eventuallyEq_nhds

theorem differential (hs : s ∈ C.U) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω q)
    (hb : ∀ w, F.π (q w) = (s:Base)) : ∃ d : ℂ → ℂ, Differentiable ℂ d ∧
      ∀ z t, C.Lifts s q z t → d z = deriv t z := by
  choose t ht using C.lift_at hs hq hb
  refine ⟨fun w => deriv (t w) w,fun z => ?_,fun z _ h => (ht z).unique hs h⟩
  apply (ht z).1.deriv.differentiableAt.congr_of_eventuallyEq
  filter_upwards [(ht z).nearby] with w hw
  exact (ht w).unique hs hw

end Patch
end Elliptic
end ArchimedeanHeightPairing
