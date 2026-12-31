module

public import ArchimedeanHeightPairing.Central.Fatou
import Mathlib.Tactic

/-!
# Convergence of signed integrals from a uniform L² bound

Apply the nonnegative lower bound to (U + c)² for large c. The
constant term converges by the smooth volume test. The linear term
then gives the required lower bound for U. Repeat for −U.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {L : ℝ}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem measurable_reg (D : Degeneration E X 1) : MeasurableSet (reg D) := by
  obtain ⟨_,_,ho,hc,he⟩ := reg_local D
  rw [he]
  exact ho.measurableSet.inter hc.measurableSet

theorem expand {M : Type*} [MeasurableSpace M] {μ : Measure M} {f : M → ℝ}
    (c : ℝ) (hi : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ)
    (hk : Integrable (fun _ => c ^ 2) μ) :
    (∫ x, (f x + c) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) + (2*c) * (∫ x, f x ∂μ) + ∫ _, c ^ 2 ∂μ := by
  simp_rw [show ∀ x, (f x + c) ^ 2 = f x ^ 2 + (2*c)*f x + c ^ 2 from fun _ => by ring]
  rw [integral_add (f := fun x => f x ^ 2 + 2*c*f x) (hs.add (hi.const_mul (2*c))) hk,integral_add hs (hi.const_mul _),
    integral_const_mul]

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
include H hb hu

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem measurable : AEStronglyMeasurable u ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem H.regular]
  exact (hu.continuous hb).aestronglyMeasurable (measurable_reg D)

variable [SecondCountableTopology X]
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hl : ∀ᶠ n in atTop, mean D (fun x => U x ^ 2) (b n) ≤ L)
include hc hl

theorem square : MemLp u 2 ν ∧ (∫ x, u x ^ 2 ∂ν) ≤ L := by
  rw [memLp_two_iff_integrable_sq (H.measurable hb hu)]
  exact H.fatou hb hu.sq (hc.mono fun _ hn => hn.pow 2)
    (Eventually.of_forall fun _ _ _ => sq_nonneg _) hl.frequently

theorem lower {a : ℝ} (ha : a < ∫ x, u x ∂ν) :
    ∀ᶠ n in atTop, a < mean D U (b n) := by
  let := H.finite
  have hi := (H.square hb hu hc hl).1
  have hi' := (memLp_two_iff_integrable_sq (H.measurable hb hu)).mp hi
  have h0 : 0 ≤ L := (integral_nonneg fun _ => sq_nonneg _).trans (H.square hb hu hc hl).2
  let d := (∫ x, u x ∂ν) - a
  have hd : 0 < d := sub_pos.mpr ha
  let c := (L+2) / (2*d)
  have hp : 0 < c := by unfold c; positivity
  have he : c * (2*d) = L+2 := div_mul_cancel₀ _ (by positivity)
  by_contra hn
  have h' : Joint D b (fun x => (U x+c)^2) (fun x => (u x+c)^2) :=
    fun x hx => ((hu x hx).add_const c).pow 2
  let J := ∫ _ : X, c ^ 2 ∂ν
  have hh : ∃ᶠ n in atTop, mean D (fun x => (U x+c)^2) (b n) ≤ L + 2*c*a + (J+1) := by
    have ht := (H.smooth (fun _ => c^2) contMDiff_const).comp hb
    apply ((not_eventually.mp hn).and_eventually
      (hl.and (hc.and ((eventually_regular hb).and
        (ht.eventually (gt_mem_nhds (lt_add_one J))))))).mono
    rintro n ⟨hn',hl',hc',⟨hs,ht'⟩,hk⟩
    have hh := expand c (moving_integrable hs ht' hc')
      (moving_integrable (D := D) (U := fun x => U x ^ 2) hs ht' (hc'.pow 2))
      (moving_integrable (D := D) (U := fun _ => c^2) hs ht' continuous_const)
    exact hh.trans_le (add_le_add (add_le_add hl'
      (mul_le_mul_of_nonneg_left (le_of_not_gt hn') (by positivity))) hk.le)
  have hv := (H.fatou hb h' (hc.mono fun _ hs => (hs.add continuous_const).pow 2)
    (Eventually.of_forall fun _ _ _ => sq_nonneg _) hh).2
  rw [expand c (hi.integrable (by norm_num)) hi' (integrable_const _)] at hv
  unfold d at he
  unfold J at hv
  linarith [show 0 ≤ ∫ x, u x ^ 2 ∂ν from integral_nonneg fun _ => sq_nonneg _]

theorem converge : Tendsto (mean D U ∘ b) atTop (𝓝 (∫ x, u x ∂ν)) := by
  rw [tendsto_order]
  refine ⟨fun _ ha => H.lower hb hu hc hl ha,fun a ha => ?_⟩
  have hv : Joint D b (-U) (-u) := fun x hx => (hu x hx).neg
  have hl' : ∀ᶠ n in atTop, mean D (fun x => (-U) x ^ 2) (b n) ≤ L := by simpa using hl
  have ha' : -a < ∫ x, (-u) x ∂ν := by simpa [integral_neg] using ha
  filter_upwards [H.lower hb hv (hc.mono fun _ h => h.neg) hl' ha'] with n hn
  simpa [mean,integral_neg] using hn

end Volume

end ArchimedeanHeightPairing.Central
