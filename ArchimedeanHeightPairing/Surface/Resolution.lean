module

public import ArchimedeanHeightPairing.Surface.Coordinates
public import ArchimedeanHeightPairing.Fibre.Disc
import ArchimedeanHeightPairing.FibreAnalysis.Resolution.Modification
import Mathlib.Tactic

/-!
# A proper modification and the nearby fibres

The parameter on the modification is translated by the centre t of the
calculation. At zero we use the monomial modification of the given
holomorphic map. At a regular value the identity suffices.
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

structure Resolution (B Y : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] (D : Degeneration E X 1) (t : ℂ) where
  inside : ‖t‖ < 1
  f : Y → X
  hol : ContMDiff 𝓘(ℂ, B) 𝓘(ℂ, E) ω f
  proper : IsProperMap f
  bij : BijOn f {y | D.π (f y) ≠ t} {x | D.π x ≠ t}
  inverse : ∀ y, D.π (f y) ≠ t → HasAnalyticLeftInverseAt B E f y
  normal : ∀ y, D.π (f y) = t →
    ∃ c : Cross B (fun z => D.π (f z) - t), c.centre = y

namespace Resolution

theorem regular [IsManifold 𝓘(ℂ, E) ω X] (D : Degeneration E X 1)
    (ht : t ≠ 0) (ht' : ‖t‖ < 1) : Nonempty (Resolution E X D t) := by
  refine ⟨⟨ht', id, contMDiff_id, isProperMap_id, bijOn_id _, ?_, ?_⟩⟩
  · intro y _
    exact ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩
  · intro x hx
    obtain ⟨c, hc, _⟩ := Cross.of_regular D ht hx
    exact ⟨c, hc⟩

universe u v

private theorem resolve_on {A : Type v} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {M : AnalyticManifold.{u} ℂ A} (D : Degeneration A M 1) :
    ∃ (Z : AnalyticManifold.{u} ℂ (Fin 2 → ℂ)), Nonempty (Resolution (Fin 2 → ℂ) Z D 0) := by
  obtain ⟨P⟩ := modification_univ (M := M) D.coordinates D.holomorphic
  refine ⟨P.X, ⟨⟨by simp, Subtype.val ∘ P.f, P.analytic, P.proper, ?_, P.inverse, ?_⟩⟩⟩
  · refine ⟨fun _ h => h, fun _ h _ h' e => P.bijective.injOn h h' (Subtype.ext e), ?_⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := P.bijective.surjOn
      (show (⟨x, mem_univ x⟩ : (univ : Set M)) ∈ {w | D.π w.val ≠ 0} from hx)
    exact ⟨y, hy, congrArg Subtype.val he⟩
  · intro y hy
    have he : (fun z => D.π ((Subtype.val ∘ P.f) z) - 0) = D.π ∘ Subtype.val ∘ P.f :=
      funext fun _ => sub_zero _
    rw [he]
    exact Cross.of_monomial (P.monomial y hy)

theorem exists_zero {A : Type v} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {M : Type u} [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℂ, A) ω M]
    [T2Space M] [SecondCountableTopology M] (D : Degeneration A M 1) :
    ∃ (Z : AnalyticManifold.{u} ℂ (Fin 2 → ℂ)), Nonempty (Resolution (Fin 2 → ℂ) Z D 0) :=
  resolve_on (M := { carrier := M }) D

variable (R : Resolution B Y D t)

@[expose] def π (y : Y) := D.π (R.f y) - t

theorem continuous : Continuous R.π := (D.continuous.comp R.hol.continuous).sub continuous_const

theorem analytic : ContMDiff 𝓘(ℂ, B) 𝓘(ℂ) ω R.π :=
  (D.holomorphic.comp R.hol).sub contMDiff_const

theorem fibre {y : Y} : R.π y = s ↔ D.π (R.f y) = s + t := sub_eq_iff_eq_add

theorem central {y : Y} : R.π y = 0 ↔ D.π (R.f y) = t := sub_eq_zero

theorem compact : IsCompact (level R.π 0) := by
  have he : level R.π 0 = R.f ⁻¹' level D.π t := Set.ext fun _ => R.central
  rw [he]
  exact R.proper.isCompact_preimage (D.compact R.inside)

theorem eventually_in {U : Set Y} (ho : IsOpen U) (hc : level R.π 0 ⊆ U) :
    ∀ᶠ s in 𝓝 (0 : ℂ), level R.π s ⊆ U := by
  have h := R.proper.isClosedMap _ ho.isClosed_compl
  have ht : level D.π t ⊆ (R.f '' Uᶜ)ᶜ := by
    rintro _ hx ⟨y, hy, rfl⟩
    exact hy (hc (R.central.mpr hx))
  have ha : Tendsto (fun s => s + t) (𝓝 0) (𝓝 t) := by
    simpa using! (continuous_id.add (continuous_const (y := t))).tendsto (0 : ℂ)
  filter_upwards [ha.eventually (D.eventually_in R.inside h.isOpen_compl ht)] with s hs y hy
  by_contra hn
  exact hs (R.fibre.mp hy) ⟨y, hn, rfl⟩

theorem nearby (p : Y → Prop) (hp : ∀ y, R.π y = 0 → ∀ᶠ z in 𝓝 y, p z) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y, R.π y = s → p y := by
  have hh := R.eventually_in (U := interior {y | p y}) isOpen_interior
    fun y hy => mem_interior_iff_mem_nhds.mpr (hp y hy)
  exact hh.mono fun _ h _ hy => interior_subset (h hy)

theorem punctured (t : ℂ) (ht : ‖t‖ < 1) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ s + t ≠ 0 ∧ ‖s + t‖ < 1 := by
  have ha : Tendsto (fun s => s + t) (𝓝 0) (𝓝 t) := by
    simpa using! (continuous_id.add (continuous_const (y := t))).tendsto (0 : ℂ)
  have h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s + t ≠ 0 := by
    by_cases ht' : t = 0
    · simp only [ht', add_zero]
      exact self_mem_nhdsWithin
    · exact (ha.eventually (isOpen_ne.eventually_mem ht')).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h,
    (ha.norm.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds] with s hs hs' ht'
  exact ⟨hs, hs', ht'⟩

include R in
theorem inhabited : Nonempty Y := by
  obtain ⟨s, hs, _, ht⟩ := (punctured t R.inside).exists
  obtain ⟨x, hx⟩ := (D.connected (s + t) ht).nonempty
  obtain ⟨y, _, _⟩ := R.bij.surjOn (show D.π x ≠ t by
    rw [show D.π x = s + t from hx]; simpa using hs)
  exact ⟨y⟩

end Resolution
end ArchimedeanHeightPairing
