module

public import ArchimedeanHeightPairing.Central.Moment
import Mathlib.Tactic

/-!
# The Lᵖ criterion for varying signed densities

At the infinite exponent an almost everywhere bound on each
moving level is enough. For a finite exponent the real moment is
controlled by the corresponding power of the uniform norm bound.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X} {L M ε q : ℝ}

variable {p K : ENNReal}

theorem moment_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hp : 1 < p) (hp' : p ≠ ⊤) (hk : K ≠ ⊤)
    (hb : eLpNorm f p μ ≤ K) :
    (∫ y, |f y| ^ p.toReal ∂μ) ≤ K.toReal ^ p.toReal := by
  have hp₀ := (zero_lt_one.trans hp).ne'
  have hm : MemLp f p μ := (memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (hb.trans_lt hk.lt_top)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp₀ hp' hm,
    ENNReal.ofReal_le_iff_le_toReal hk] at hb
  have h := ENNReal.toReal_pos hp₀ hp'
  have hn : 0 ≤ ∫ y, ‖f y‖ ^ p.toReal ∂μ := integral_nonneg fun _ => by positivity
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hb h.le
  rwa [Real.rpow_inv_rpow hn h.ne',show (fun y => ‖f y‖ ^ p.toReal) =
    fun y => |f y| ^ p.toReal from funext fun y => by rw [Real.norm_eq_abs]] at he

theorem essential_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hk : K ≠ ⊤) (hf : AEStronglyMeasurable f μ) (hb : eLpNorm f ⊤ μ ≤ K) :
    ∀ᵐ y ∂μ, |f y| ≤ K.toReal := by
  rw [eLpNorm_exponent_top hf] at hb
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with y hy
  exact (ENNReal.ofReal_le_iff_le_toReal hk).mp ((Real.eNorm_eq_ofReal_abs _).symm.trans_le
    (hy.trans hb))

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
include H hb hu hc

theorem of_lp (hp : 1 < p) (hk : K ≠ ⊤)
    (hl : ∀ᶠ n in atTop, eLpNorm (U ∘ Subtype.val) p (Fibre.μ D (b n)) ≤ K) :
    Integrable u ν ∧ Tendsto (mean D U ∘ b) atTop (𝓝 (∫ x, u x ∂ν)) := by
  by_cases hp' : p = ⊤
  · subst p
    refine H.bounded hb hu hc (M := K.toReal) ?_
    filter_upwards [hc,hl] with n h h'
    exact essential_bound hk h.aestronglyMeasurable h'
  have hq := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
  rw [ENNReal.toReal_one] at hq
  refine H.of_moment hb hu hc hq (L := K.toReal ^ p.toReal) ?_
  filter_upwards [hl] with n h'
  exact moment_bound hp hp' hk h'

end Volume

end ArchimedeanHeightPairing.Central
