module

public import ArchimedeanHeightPairing.Central.Bounds
import Mathlib.Tactic

/-!
# Pulling the global bounds back to a fixed disc

The Jacobian absorbs the conformal factor in the energy estimate.
For the function itself the lower bound on the area is essential.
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

theorem bound_sq {K : Set ℂ} {f : ℕ → ℂ → ℝ} {L : ℝ} (hk : IsCompact K)
    (hf : Interior.Regular K f) (h : ∀ᶠ n in atTop, (∫ z in K, f n z ^ 2) ≤ L) :
    Interior.Bound 2 K f := by
  refine ⟨ENNReal.ofReal L ^ (1/2:ℝ),ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hf.cont,h] with n hn hb
  have hi : IntegrableOn (fun z => f n z ^ 2) K :=
    ContinuousOn.integrableOn_compact hk (hn.pow 2)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    (hn.aestronglyMeasurable hk.measurableSet),ENNReal.toReal_ofReal (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_mono
  intro z
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs,ENNReal.rpow_two,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

namespace Window

variable (W : Window C V c) [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ}

theorem compare (ht : t ∈ closedBall (0 : ℂ) W.r) (hne : t ≠ 0) (hlt : ‖t‖ < 1)
    {f : X → ℝ} (hf : Continuous (f ∘ (Subtype.val : level D.π t → X)))
    (hn : ∀ x : level D.π t, 0 ≤ f x.val)
    {g : ℂ → ℝ} (he : ∀ z ∈ W.K, area C V t z * f (p C t z) = g z) :
    IntegrableOn g W.K ∧ (∫ z in W.K, g z) ≤ ∫ x : level D.π t, f x.val ∂Fibre.μ D t := by
  obtain ⟨G⟩ := D.metric hne hlt
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hv (z) (hz : z ∈ W.K) := (W.mem t ht z hz).1
  have hinj : InjOn (disc C t) W.K := fun _ hw _ hz he =>
    toLine.injective ((C.lift_injective t) (hv _ hw).1 (hv _ hz).1 he)
  obtain ⟨_,hi,hs⟩ := disc_integral G (show MeasurableSet W.K from measurableSet_closedBall)
    (fun _ hz => (hv _ hz).isDisc) hinj W.frame (fun _ hz => (hv _ hz).mem) hf (F := g)
      (fun z hz => by rw [(hv z hz).factor W.frame,Function.comp_apply,(hv z hz).disc_val,he _ hz])
  rw [Fibre.μ_eq D G hne,← hs]
  exact ⟨hi,setIntegral_le_integral (Poisson.integrable G.g hf) (Eventually.of_forall hn)⟩

theorem value (ht : t ∈ closedBall (0 : ℂ) W.r) (h : Good D U T t L) :
    (∫ z in W.K, (slice C U t z) ^ 2) ≤ L / W.δ := by
  obtain ⟨hi,hs⟩ := W.compare ht h.ne h.lt (f := fun x => U x ^ 2) (by
    change Continuous (fun x : level D.π t => (U ∘ Subtype.val) x ^ 2)
    exact h.continuous.pow 2)
    (fun _ => sq_nonneg _) (g := fun z => area C V t z * slice C U t z ^ 2) (fun _ _ => rfl)
  have hc : ContinuousOn (slice C U t) W.K := fun z hz =>
    ((W.mem t ht z hz).1.smooth h.eqn).continuousAt.continuousWithinAt
  rw [le_div_iff₀' W.lower,← integral_const_mul]
  apply le_trans _ (hs.trans h.value)
  exact setIntegral_mono_on (ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    (continuousOn_const.mul (hc.pow 2))) hi measurableSet_closedBall fun z hz =>
    mul_le_mul_of_nonneg_right (W.mem _ ht _ hz).2 (sq_nonneg _)

theorem derivative (ht : t ∈ closedBall (0 : ℂ) W.r) (h : Good D U T t L) (i : Fin 2) :
    (∫ z in W.K, (Interior.D i (slice C U t) z) ^ 2) ≤ L := by
  obtain ⟨hc,hn,ha⟩ := h.differential
  obtain ⟨hi,hs⟩ := W.compare ht h.ne h.lt hc hn (g := grad (slice C U t))
    (fun z hz => h.grad_formula (W.mem _ ht _ hz).1 W.frame)
  have hd : ContinuousOn (Interior.D i (slice C U t)) W.K := fun z hz =>
    (Interior.smooth_at ((W.mem t ht z hz).1.smooth h.eqn) i).continuousAt.continuousWithinAt
  apply le_trans _ (hs.trans ha)
  apply setIntegral_mono_on (ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    (hd.pow 2)) hi measurableSet_closedBall
  intro z _
  unfold grad
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

end Window

end ArchimedeanHeightPairing.Central
