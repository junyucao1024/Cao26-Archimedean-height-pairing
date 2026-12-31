module

public import ArchimedeanHeightPairing.Central.Lp
public import ArchimedeanHeightPairing.Central.Holder
public import ArchimedeanHeightPairing.Central.Sequential
public import ArchimedeanHeightPairing.Central.Trace
import Mathlib.Tactic

/-!
# Fibre integrals from central convergence and an Lᵖ bound

The same estimate applies to any smooth ambient two-form via its
vertical trace. The exponent may be infinite and the bound on the
moving fibres only needs to hold eventually.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {D : Degeneration E X 1} {α β : Form E X} {U T : X → ℝ}

namespace Central

variable {s : ℂ}

omit [SecondCountableTopology X] [BorelSpace X] in
theorem trace_test (D : Degeneration E X 1) (hs : s ≠ 0) (U : X → ℝ) (α : Form E X) :
    mean D (U * trace D α) s = Fibre.integral D α U s := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply,trace_fibre D α hs,Fibre.test]

omit [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem test_continuous (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (hc : Continuous (U ∘ (Subtype.val : level D.π s → X))) (α : Form E X) :
    Continuous ((U * trace D α) ∘ (Subtype.val : level D.π s → X)) := by
  obtain ⟨G⟩ := D.metric hs ht
  exact (hc.mul (Fibre.continuous D α G)).congr fun x => by
    simp only [Pi.mul_apply,Function.comp_apply,trace_fibre D α hs]

@[expose] def Tests (D : Degeneration E X 1) (ν : Measure X) (b : ℕ → ℂ) (U u : X → ℝ) :=
  ∀ α : Form E X, Integrable (u * trace D α) ν ∧
    Tendsto (Fibre.integral D α U ∘ b) atTop (𝓝 (∫ x, u x * trace D α x ∂ν))

omit [SecondCountableTopology X] in
theorem SmallContribution.test {b : ℕ → ℂ} (h : SmallContribution D b U)
    (hb : Tendsto b atTop (𝓝[≠] 0))
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (α : Form E X) : SmallContribution D b (U * trace D α) := by
  intro ε he
  obtain ⟨M,hM,hb'⟩ := density_uniform D α
  obtain ⟨S,ho,hs,ht⟩ := h (ε/M) (div_pos he hM)
  refine ⟨S,ho,hs,?_⟩
  filter_upwards [eventually_regular hb,hc,ht,(tendsto_nhdsWithin_iff.mp hb).1.eventually
    (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with n hn hc' ht' hs'
  obtain ⟨G⟩ := D.metric hn.1 hn.2
  have hm := hb' _ (mem_closedBall_zero_iff.mp hs') G _ (Fibre.represents D α G)
  have hi := (moving_integrable (D := D) (U := U * trace D α) hn.1 hn.2
    (test_continuous hn.1 hn.2 hc' α)).abs
  refine le_trans ?_ ((le_div_iff₀ hM).mp ht')
  rw [contribution,contribution,← integral_mul_const]
  apply integral_mono hi.integrableOn (((moving_integrable hn.1 hn.2 hc').abs.mul_const _).integrableOn)
  intro y
  change |(U * trace D α) y.val| ≤ |U y.val| * M
  rw [Pi.mul_apply,abs_mul,trace_fibre D α hn.1]
  exact mul_le_mul_of_nonneg_left (hm y) (abs_nonneg _)

omit [IsManifold 𝓘(ℂ,E) ω X] [T2Space X] [SecondCountableTopology X] in
theorem SmallContribution.of_vanish {b : ℕ → ℂ} {S : Set X} (ho : IsOpen S)
    (hs : critical D ⊆ S)
    (hz : ∀ᶠ n in atTop, ∀ x ∈ S, D.π x = b n → U x = 0) :
    SmallContribution D b U := by
  intro ε he
  refine ⟨S,ho,hs,?_⟩
  filter_upwards [hz] with n hn
  have hm := ho.measurableSet.preimage (measurable_subtypeVal (p := fun x => x ∈ level D.π (b n)))
  refine le_trans ?_ he.le
  unfold contribution
  rw [integral_eq_zero_of_ae]
  filter_upwards [ae_restrict_mem hm] with y hy
  simp [hn _ hy y.property]

end Central

open Central

/-- It suffices to bound the mass near the singular points.
Integrability on the regular part follows from these assumptions. -/
theorem fiber_integral_of_small_contribution {ν : Measure X} {b : ℕ → ℂ} {u : X → ℝ}
    (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hs : SmallContribution D b U) : Tests D ν b U u := by
  intro α
  have hd : Joint D b (U * trace D α) (u * trace D α) :=
    hu.mul fun _ hx => (trace_continuous α hx).tendsto.comp moving_snd
  have hc' := ((eventually_regular hb).and hc).mono fun _ hn =>
    test_continuous hn.1.1 hn.1.2 hn.2 α
  obtain ⟨hi,ht⟩ := H.of_tails hb hd hc' ((hs.test hb hc α).tails hb hd hc')
  exact ⟨hi,ht.congr' ((eventually_regular hb).mono fun _ hn => trace_test D hn.1 U α)⟩

theorem fiber_integral_away_from_critical {ν : Measure X} {b : ℕ → ℂ} {u : X → ℝ}
    (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    {S : Set X} (ho : IsOpen S) (hs : critical D ⊆ S)
    (hz : ∀ᶠ n in atTop, ∀ x ∈ S, D.π x = b n → U x = 0) : Tests D ν b U u :=
  fiber_integral_of_small_contribution H hb hu hc (.of_vanish ho hs hz)

theorem fiber_integral_of_Lp_bound {ν : Measure X} {b : ℕ → ℂ} {u : X → ℝ} {p K : ENNReal}
    (hr : Reduced D) (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hp : 1 < p) (hk : K ≠ ⊤)
    (hl : ∀ᶠ n in atTop, eLpNorm (U ∘ Subtype.val) p (Fibre.μ D (b n)) ≤ K) :
    Tests D ν b U u :=
  fiber_integral_of_small_contribution H hb hu hc (H.small_contribution hr hb hp hk hl)

end ArchimedeanHeightPairing
