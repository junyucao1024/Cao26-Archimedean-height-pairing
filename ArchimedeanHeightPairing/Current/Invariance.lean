module

public import ArchimedeanHeightPairing.Hodge.Boundary
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-!
# An invariant class has zero normalized energy

If the first difference is exact, each increment of any fixed test
is bounded by the sup norm of its potential times the integral of the
absolute second derivative of the test. For a positive metric this
gives L¹ decay, hence almost everywhere decay on a subsequence.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}


namespace Current.Test

variable (Q : Test E X) [CompactSpace X] {P : Over E π}
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem linear_growth (he : P.push Ω - Ω = Form.dd hf) :
    ∃ A : ℝ, ∀ n : ℕ, |Q.read (P.transport n Ω)| ≤ |Q.read Ω| + n * A := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  let A := ∫ z, |Q.L z| * K
  refine ⟨A,?_⟩
  intro n
  induction n with
  | zero => rw [Q.at_zero];simp
  | succ n ih =>
    have h := congrArg (fun η => Q.read (P.transport n η)) he
    change Q.read (P.transport n (P.push Ω - Ω)) = Q.read (P.transport n (Form.dd hf)) at h
    rw [Q.sub,Q.step,Q.transport_dd] at h
    have ha : |Q.curvature (f ∘ P.e^[n])| ≤ A := by
      have hi := Q.curvature_integrable (hf.continuous.comp (P.e.continuous.iterate n))
      refine (abs_integral_le_integral_abs).trans (integral_mono hi.abs
        (Q.integrable_L.abs.mul_const K) fun z => ?_)
      simp only [Function.comp_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (hK _ (mem_univ _)) (abs_nonneg _)
    rw [sub_eq_iff_eq_add.mp h,Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith)

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem zero_test (he : P.push Ω - Ω = Form.dd hf) :
    Tendsto (fun n : ℕ => Q.read (P.transport n Ω) / (n:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := Q.linear_growth he
  have ht (a : ℝ) : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((ht |Q.read Ω|).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add (ht A)
  rw [zero_add] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact (div_le_div_of_nonneg_right (hA n) (sq_nonneg _)).trans_eq (by field_simp)

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem zero_ae (he : P.push Ω - Ω = Form.dd hf) (hΩ : Ω.Kahler) (hp : 0 ≤ Q.χ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᵐ z : Plane,
      Tendsto (fun i => Q.χ z * ((P.transport (k i) Ω).pull Q.p z Q.v / (k i:ℝ)^2))
        atTop (𝓝 0) := by
  let g (n : ℕ) (z : Plane) := Q.χ z * ((P.transport n Ω).pull Q.p z Q.v / (n:ℝ)^2)
  have hi (n : ℕ) : Integrable (g n) := by
    simp only [g,← mul_div_assoc]
    exact (Q.read_integrable _).div_const _
  have hpos (n : ℕ) (z : Plane) : 0 ≤ g n z := by
    refine mul_nonneg (hp z) (div_nonneg ?_ (sq_nonneg _))
    let v := mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, E) Q.p z Q.v
    by_cases hv : v = 0
    · change 0 ≤ (P.transport n Ω).eval ⟨Q.p z,v⟩
      have h₀ := (P.transport n Ω).homogeneous (Q.p z) 0 0
      simp at h₀
      rw [hv,h₀]
    exact ((hΩ.transport P n).2 _ _ hv).le
  have hm : TendstoInMeasure volume g atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have ht := ENNReal.tendsto_ofReal (Q.zero_test he)
    rw [ENNReal.ofReal_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [show (fun _ : Plane => (0:ℝ)) = 0 from rfl, sub_zero,
      eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hpos n _)]
    simp only [g,← mul_div_assoc,integral_div, read]
  obtain ⟨k,hk,ht⟩ := hm.exists_seq_tendsto_ae
  exact ⟨k,hk.tendsto_atTop,ht⟩

end Current.Test
end ArchimedeanHeightPairing
