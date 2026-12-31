module

public import ArchimedeanHeightPairing.Pairing.Limit
import Mathlib.Tactic

/-!
# Singular asymptotics of the Archimedean height

The formula uses the intersection matrix on any normal crossings
modification and the degrees of the pulled-back forms. The asymptotic
on the original punctured disc in particular has an intrinsic slope.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc

namespace Resolution

variable {R : Resolution B Y D t} {F J : DiscForm Y}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α β : Form E X}

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem branches (R : Resolution B Y D t) : Nonempty (Branches B R.π) := by
  have h (y : Y) (hy : R.π y = 0) : ∃ c : Cross B R.π, c.centre = y :=
    R.normal y (R.central.mp hy)
  choose c hc using h
  exact ⟨c, hc, R.compact⟩

end Resolution

/-- A finite part at the origin. The value assigned to h at 0 is immaterial. -/
@[expose] def FinitePart (h : ℂ → ℝ) (c : ℝ) : Prop :=
  ∃ b, Tendsto (fun s => h s - c * ell s) (𝓝[≠] (0 : ℂ)) (𝓝 b)

namespace FinitePart

variable {h : ℂ → ℝ} {c c' : ℝ}

theorem scaled (hh : FinitePart h c) :
    Tendsto (fun s => h s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
  obtain ⟨b, hb⟩ := hh
  have ht := (hb.mul (tendsto_inv_atBot_zero.comp ell_tendsto)).add_const c
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs
  have := hs.ne
  dsimp
  field_simp
  ring

theorem unique (hh : FinitePart h c) (hh' : FinitePart h c') : c = c' :=
  tendsto_nhds_unique hh.scaled hh'.scaled

theorem zero (hh : FinitePart h 0) : ∃ b, Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  simpa only [FinitePart, zero_mul, sub_zero] using hh

theorem zero_of_bounded (hh : FinitePart h c) {C : ℝ}
    (hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |h s| ≤ C) : c = 0 := by
  apply tendsto_nhds_unique hh.scaled
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hi := ((tendsto_inv_atBot_zero.comp ell_tendsto).norm.const_mul C)
  rw [norm_zero, mul_zero] at hi
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hi
  filter_upwards [hb] with s hs
  rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end FinitePart

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {α β : Form E X} {h : ℂ → ℝ}

namespace Height

variable (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
include hh hα hβ

section Modification

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    {R : Resolution B Y D 0} (A : Branches B R.π)

theorem asymptotic :
    FinitePart h (A.coefficient (R.ambient α) (R.ambient β)) := by
  obtain ⟨U⟩ := R.family hβ
  obtain ⟨b, hb⟩ := U.growth.finite_part (R.ambient_smooth α) (A.ambient_zero hα)
  refine ⟨b, hb.congr' ?_⟩
  filter_upwards [admissible_near R.inside] with s hs
  rw [U.height (hh.symmetric hα hβ) hs, add_zero]

theorem continuous_limit (hz : A.deg (R.ambient α) = 0 ∨ A.deg (R.ambient β) = 0) :
    ∃ b, Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  have ht := hh.asymptotic hα hβ A
  rw [A.coefficient_zero hz] at ht
  exact ht.zero

end Modification

theorem singular : ∃! c, FinitePart h c := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have he := hh.asymptotic hα hβ A
  exact ⟨_, he, fun _ h' => h'.unique he⟩

theorem bounded (C : ℝ) (hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |h s| ≤ C) :
    ∃ b, Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  obtain ⟨c, hc, _⟩ := hh.singular hα hβ
  rw [hc.zero_of_bounded hb] at hc
  exact hc.zero

end Height
end ArchimedeanHeightPairing
