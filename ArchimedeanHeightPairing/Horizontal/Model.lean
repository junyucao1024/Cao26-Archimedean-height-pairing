module

public import ArchimedeanHeightPairing.Horizontal.Equation
import Mathlib.Tactic

/-!
# The modification over one open set of the surface

Only the open subset where both equations are nonzero is required
to lift isomorphically. Compactness will be used over the support of
the original cutoff.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}
variable {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}

@[expose] def Equation.good (Q : Equation D H) (t : ℂ) : Set X :=
  {x | x ∈ Q.U ∧ D.π x ≠ t ∧ Q.g x ≠ 0}

theorem Equation.good_open (Q : Equation D H) (t : ℂ) : IsOpen (Q.good t) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hn, hg⟩
  exact inter_mem (Q.U.isOpen.mem_nhds hx) (inter_mem
    (D.continuous.continuousAt.eventually_ne hn) ((Q.hol x hx).continuousAt.eventually_ne hg))

structure Model (Q : Equation D H) (t : ℂ) (Y : AnalyticManifold.{u} ℂ E) where
  p : Y → Q.U
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω p
  proper : IsProperMap p
  onto : Function.Surjective p
  bij : BijOn (Subtype.val ∘ p) ((Subtype.val ∘ p) ⁻¹' Q.good t) (Q.good t)
  inverse : ∀ y : Y, (p y).val ∈ Q.good t → HasAnalyticLeftInverseAt E E p y
  normal : ∀ y : Y, D.π (p y) = t →
    ∃ (c : Cross E (fun z => D.π (p z) - t)) (a b : ℕ), c.centre = y ∧
      Monomial ((Q.g ∘ Subtype.val ∘ p) ∘ c.e.symm) a b

theorem Equation.modify [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, E) ω X]
    (Q : Equation D H) (t : ℂ) :
    ∃ Y : AnalyticManifold.{u} ℂ E, Nonempty (Model Q t Y) := by
  let M : AnalyticManifold.{u} ℂ E := { carrier := Q.U }
  have ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω (fun x : Q.U => D.π x.val - t) :=
    (D.holomorphic.comp contMDiff_subtypeVal).sub contMDiff_const
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω (fun x : Q.U => Q.g x.val) :=
    fun x => contMDiffAt_subtype_iff.mpr (Q.hol x x.property)
  obtain ⟨Y, p, hp, hi, h⟩ := principal (M := M) D.coordinates ht hg (Q.dense t)
  have he (x : Q.U) : x.val ∈ Q.good t ↔ (D.π x.val - t) * Q.g x.val ≠ 0 := by
    simp [Equation.good, x.property, sub_ne_zero]
  refine ⟨Y, ⟨p, p.contMDiff, hp, surjective_of_dense_iso hp hi (Q.dense t), ?_, ?_, ?_⟩⟩
  · refine ⟨fun _ h' => h', fun y hy z hz ey => hi.2.injOn ((he _).mp hy)
      ((he _).mp hz) (Subtype.ext ey), ?_⟩
    intro x hx
    obtain ⟨y, hy, hy'⟩ := hi.2.surjOn ((he ⟨x, hx.1⟩).mp hx)
    exact ⟨y, (he _).mpr hy, congrArg Subtype.val hy'⟩
  · exact fun y hy => HasAnalyticLeftInverseAt.of_localDiffeomorph
      (hi.1 ⟨y, (he _).mp hy⟩)
  · intro y hy
    obtain ⟨e, he', hx, h₁, h₂⟩ := h y
    obtain ⟨q, m, n, a, b, hq, hm, ht', hg'⟩ :=
      arrange he' hx h₁ h₂ (sub_eq_zero.mpr hy)
    obtain ⟨c, hc, hgc⟩ := normalized hq hm ht' hg'
    exact ⟨c, a, b, hc, hgc⟩

namespace Model

variable (R : Model Q t Y) {x : X} {y : Y}

@[expose] def f : Y → X := Subtype.val ∘ R.p
@[expose] def π (y : Y) := D.π (R.f y) - t

theorem analytic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω R.f :=
  contMDiff_subtypeVal.comp R.hol

theorem fibre {y : Y} : R.π y = s ↔ D.π (R.f y) = s + t := sub_eq_iff_eq_add

theorem compact {K : Set X} (hk : IsCompact K) (hu : K ⊆ Q.U) : IsCompact (R.f ⁻¹' K) := by
  exact R.proper.isCompact_preimage
    (Q.U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_preimage'
      hk (by rwa [Subtype.range_val]))

theorem left (hy : R.f y ∈ Q.good t) : HasAnalyticLeftInverseAt E E R.f y := by
  obtain ⟨g, hg, he⟩ := R.inverse y hy
  let h := Function.extend (Subtype.val : Q.U → X) g (fun _ => y)
  have hh : h ∘ Subtype.val = g := Function.extend_comp Subtype.val_injective _ _
  refine ⟨h, ?_, he.mono fun z hz => (congrFun hh (R.p z)).trans hz⟩
  exact contMDiffAt_subtype_iff.mp (show ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
    (h ∘ Subtype.val) (R.p y) by rwa [hh])

section Inverse

variable [Nonempty Y]

@[expose] def inv := Function.invFun R.f

theorem apply_inv (hx : x ∈ Q.good t) : R.f (R.inv x) = x := by
  obtain ⟨z, _, h⟩ := R.bij.surjOn hx
  exact Function.invFun_eq ⟨z, h⟩

theorem inv_apply (hy : R.f y ∈ Q.good t) : R.inv (R.f y) = y := by
  have he := R.apply_inv hy
  exact R.bij.injOn (show R.f (R.inv (R.f y)) ∈ Q.good t by rwa [he]) hy he

theorem inv_hol (hx : x ∈ Q.good t) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω R.inv x := by
  let y := R.inv x
  have ey : R.f y = x := R.apply_inv hx
  have hy : R.f y ∈ Q.good t := ey.symm ▸ hx
  obtain ⟨g, hg, he⟩ := (R.inverse y hy).inverse_near_image R.proper (by
    intro w hw
    have hw' : R.f w = R.f y := congrArg Subtype.val hw
    exact R.bij.injOn (show R.f w ∈ Q.good t by rwa [hw']) hy hw')
  have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (R.inv ∘ Subtype.val) (R.p y) := by
    refine hg.congr_of_eventuallyEq ?_
    have hne := (continuous_subtypeVal.continuousAt (x := R.p y)).eventually
      ((Q.good_open t).eventually_mem hy)
    filter_upwards [he, hne] with z hz hz'
    exact (hz (R.inv z.val) (Subtype.ext (R.apply_inv hz'))).symm
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω R.inv (R.f y) :=
    contMDiffAt_subtype_iff.mp ha
  rwa [ey] at hh

end Inverse

end Model
end ArchimedeanHeightPairing.Horizontal
