module

public import ArchimedeanHeightPairing.Surface.Resolution
import Mathlib.Tactic

/-!
# Comparing a modification with the original smooth fibres

Properness makes the set-theoretic inverse continuous off the distinguished
level. Analytic left inverses identify its germ. Both directions therefore
preserve the disc parametrizations used to compute the pairing.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

namespace Resolution

variable (R : Resolution B Y D t) {x : X} {y : Y}

@[expose] def inv : X → Y := by
  let := R.inhabited
  exact Function.invFun R.f

theorem apply_inv (hx : D.π x ≠ t) : R.f (R.inv x) = x := by
  let := R.inhabited
  obtain ⟨z, _, h⟩ := R.bij.surjOn hx
  exact Function.invFun_eq ⟨z, h⟩

theorem inv_apply (hy : R.π y ≠ 0) : R.inv (R.f y) = y := by
  have h : D.π (R.f y) ≠ t := mt R.central.mpr hy
  exact R.bij.injOn (by change D.π _ ≠ t; rwa [R.apply_inv h]) h (R.apply_inv h)

theorem inv_base (hx : D.π x ≠ t) : R.π (R.inv x) = D.π x - t := by
  rw [π, R.apply_inv hx]

theorem germ (hx : D.π x ≠ t) : R.f ∘ R.inv =ᶠ[𝓝 x] id :=
  (D.continuous.continuousAt.eventually (isOpen_ne.eventually_mem hx)).mono
    fun _ h => R.apply_inv h

theorem inv_germ (hy : R.π y ≠ 0) : R.inv ∘ R.f =ᶠ[𝓝 y] id :=
  (R.continuous.continuousAt.eventually (isOpen_ne.eventually_mem hy)).mono
    fun _ h => R.inv_apply h

theorem inv_continuous (hx : D.π x ≠ t) : ContinuousAt R.inv x := by
  refine tendsto_nhds.mpr fun U ho hU => ?_
  have hc : x ∉ R.f '' Uᶜ := by
    rintro ⟨y, hy, e⟩
    subst x
    rw [R.inv_apply (mt R.central.mp hx)] at hU
    exact hy hU
  filter_upwards [(R.proper.isClosedMap _ ho.isClosed_compl).isOpen_compl.eventually_mem hc,
    R.germ hx] with z hz hz'
  by_contra hn
  exact hz ⟨_, hn, hz'⟩

theorem inv_analytic (hx : D.π x ≠ t) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, B) ω R.inv x := by
  obtain ⟨p, hp, he⟩ := R.inverse (R.inv x) (by rwa [R.apply_inv hx])
  rw [R.apply_inv hx] at hp
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(R.inv_continuous hx).eventually he, R.germ hx] with z hz hz'
  exact hz.symm.trans (congrArg p hz')

@[expose] def up (s : ℂ) (x : level D.π (s + t)) := R.inv x.val

theorem val_ne (hs : s ≠ 0) (x : level D.π (s + t)) : D.π x.val ≠ t := by
  rw [show D.π x.val = s + t from x.property]
  simpa using hs

theorem up_base (hs : s ≠ 0) (x : level D.π (s + t)) : R.π (R.up s x) = s := by
  rw [up, R.inv_base (val_ne hs x), show D.π x.val = s + t from x.property, add_sub_cancel_right]

theorem up_continuous (hs : s ≠ 0) : Continuous (R.up s) :=
  continuous_iff_continuousAt.mpr fun x =>
    (R.inv_continuous (val_ne hs x)).comp continuous_subtypeVal.continuousAt

theorem up_val (hs : s ≠ 0) (x : level D.π (s + t)) : R.f (R.up s x) = x.val :=
  R.apply_inv (val_ne hs x)

theorem up_injective (hs : s ≠ 0) : Function.Injective (R.up s) := by
  intro x y he
  exact Subtype.ext ((R.up_val hs x).symm.trans ((congrArg R.f he).trans (R.up_val hs y)))

theorem up_image (hs : s ≠ 0) : range (R.up s) = level R.π s := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact R.up_base hs x
  · intro hy
    exact ⟨⟨R.f y, R.fibre.mp hy⟩, R.inv_apply (by rwa [show R.π y = s from hy])⟩

theorem connected (hs : s ≠ 0) (ht : ‖s + t‖ < 1) : IsConnected (level R.π s) := by
  let := D.connected_space ht
  rw [← R.up_image hs]
  exact isConnected_range (R.up_continuous hs)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {q : A → level D.π (s + t)} {z : A}

theorem up_hol (hs : s ≠ 0) (hq : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z) :
    ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, B) ω (R.up s ∘ q) z :=
  (R.inv_analytic (val_ne hs (q z))).comp (f := Subtype.val ∘ q) z hq

omit [NormedAddCommGroup A] [NormedSpace ℂ A] in
theorem up_comp (hs : s ≠ 0) (q : A → level D.π (s + t)) :
    R.f ∘ R.up s ∘ q = Subtype.val ∘ q := funext fun _ => R.up_val hs _

theorem down_disc {q : ℂ → level D.π (s + t)} {z : ℂ} {p : ℂ → Y}
    (hs : s ≠ 0) (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p z)
    (hi : HasAnalyticLeftInverseAt ℂ B p z)
    (he : Subtype.val ∘ q =ᶠ[𝓝 z] R.f ∘ p) : Disc E q z := by
  have hn : D.π (R.f (p z)) ≠ t :=
    (congrArg D.π he.eq_of_nhds).symm.trans_ne (val_ne hs (q z))
  obtain ⟨r, hr, hl⟩ := (R.inverse (p z) hn).comp hi hp.continuousAt
  refine ⟨((R.hol _).comp z hp).congr_of_eventuallyEq he, r, ?_, ?_⟩
  · rw [show (q z).val = _ from he.eq_of_nhds]
    exact hr
  · exact (he.fun_comp r).trans hl

end Resolution
end ArchimedeanHeightPairing
