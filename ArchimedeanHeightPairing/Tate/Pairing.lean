module

public import ArchimedeanHeightPairing.Tate.Restrict
public import ArchimedeanHeightPairing.Fibre.Integral
import Mathlib.Tactic

/-!
# Identification of the two height pairings

The function on the covering space is the pullback of a solution on
the actual fibre. The annulus identity then applies to that solution,
irrespective of the choice of its additive constant.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {r R : ℝ} {a b : ℝ → ℝ} {z s q : ℂ}
    {α β : Form E X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem smooth_disc {p : ℂ → level D.π s} {u f : level D.π s → ℝ}
    (hu : TraceEq E 1 D.π D.frames s u f) (hp : Disc E p z) :
    ContDiffAt ℝ ∞ (u ∘ p) z := by
  have h := (hu _ _ hp.param).1
  have t := h.comp (f := toLine) z ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars
    ℝ).contDiffAt
  simpa only [Function.comp_assoc, liftLine, LinearIsometryEquiv.symm_comp_self,
    Function.comp_id] using t

@[expose] def value (a b : ℝ → ℝ) (q : ℂ) :=
  pairingConst a b - firstMoment a * firstMoment b / 2 * (1 / width q)

namespace Compatible
open ArchimedeanHeightPairing.NonHolder.AppendixB

variable {A : Tube D r R} {C : Cover D s q} (h : Compatible A C)
    (ht : ‖s‖ < 1) [T2Space X] {f g u : level D.π s → ℝ}

include ht h
theorem solution (ha : IsZeroMeanBumpOn r R a) (hf : IsDensity (A.form ha) D s f)
    (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * f x)) :
    IsTateFiberPotential r 1 a q (u ∘ C.p) := by
  refine ⟨fun z hz => (smooth_disc hu (C.chart _ hz)).contDiffWithinAt,?_,?_⟩
  · intro z hz
    simpa only [Function.comp_apply,pow_one,zpow_one] using congrArg u (C.action hz 1)
  intro z hz
  obtain ⟨V,hv,hx⟩ := D.kahler.cover (C.p z).val
  have he := (disc_curvature hu (C.chart z hz) hv hx).symm.trans
    ((hf.disc (C.chart z hz) hv hx).trans (h.pull_all ht ha hz))
  rw [density_eq] at he
  simpa only [Nat.cast_one,one_mul,width,← neg_div] using neg_eq_iff_eq_neg.mp he

variable [MeasurableSpace X] [BorelSpace X]

theorem integral (G : MetricFibre D s) (hb : IsZeroMeanBumpOn r R b)
    (hg : IsDensity (A.form hb) D s g) (hu : Continuous u) :
    (∫ x, u x * g x ∂G.volume) = tateFiberPairingIntegral r 1 b q (u ∘ C.p) := by
  let := G.atlas
  let := G.manifold
  apply C.integral G (zero_lt_one.trans A.inner) (hu.mul (hg.smooth G).continuous)
  intro z hz V hv hx
  rw [Pi.mul_apply,mul_left_comm, hg.disc (C.chart z (domain_ne (zero_lt_one.trans A.inner) hz)) hv hx,
    h.pull ht hb hz]
  rfl

theorem zero (G : MetricFibre D s) (ha : IsZeroMeanBumpOn r R a)
    (hf : IsDensity (A.form ha) D s f) :
    (∫ x, f x ∂G.volume) = 0 := by
  have hr := zero_lt_one.trans A.inner
  have hr' := hr.trans A.outer
  have he := h.integral ht G ha hf (u := fun _ => 1) continuous_const
  have h₀ := (propB2PotentialAndIntegrabilityStep_proof 1 r R (r/R) a le_rfl A.inner A.outer
    (div_pos hr hr') ((div_lt_one hr').mpr A.outer) (by simp) ha).2.1 q
      ⟨mem_ball_zero_iff.mpr h.small,C.nz⟩
  simpa only [tateFiberPairingIntegral,Function.comp_apply,one_mul,h₀] using he

theorem formula (G : MetricFibre D s) (ha : IsZeroMeanBumpOn r R a)
    (hb : IsZeroMeanBumpOn r R b) (hf : IsDensity (A.form ha) D s f)
    (hg : IsDensity (A.form hb) D s g)
    (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * f x)) :
    (∫ x, u x * g x ∂G.volume) = value a b q := by
  let := G.atlas
  let := G.manifold
  have hr := zero_lt_one.trans A.inner
  have hr' := hr.trans A.outer
  rw [h.integral ht G hb hg (G.trace_iff.mp hu).1.continuous]
  have h₀ := (propNonHolderExample_proof.1 1 r R (r/R) a b le_rfl A.inner A.outer
    (div_pos hr hr') ((div_lt_one hr').mpr A.outer) (by simp) ha hb).2.1 q
      ⟨mem_ball_zero_iff.mpr h.small,C.nz⟩ _ (h.solution ht ha hf hu)
  simpa only [Nat.cast_one,mul_one,value,width] using h₀

end Compatible
end ArchimedeanHeightPairing.Tate
