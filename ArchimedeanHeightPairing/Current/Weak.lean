module

public import ArchimedeanHeightPairing.Current.Telescope
import Mathlib.Tactic

/-!
# Weak convergence with continuous potential

Apply dominated convergence to the normalized triangular sum after
moving the curvature to the test function. The exceptional fibres are
null even when singular or nonreduced.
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

namespace Current

variable {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {u : B → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

namespace Test

variable (Q : Test E X)

variable [CompactSpace X] [T2Space B]

theorem error (hc : Continuous f) (hu : F.BasePotential P f u) :
    Tendsto (fun n : ℕ => Q.curvature (P.triangle f (u ∘ F.π) n) / (n:ℝ)^2)
      atTop (𝓝 0) := by
  let g := u ∘ F.π
  have hg : Continuous g := hu.1.comp F.hol.continuous
  obtain ⟨M,hM,hb⟩ := P.crude hc hg
  let w (n : ℕ) (z : Plane) := Q.L z * P.triangle f g n (Q.p z) / (n:ℝ)^2
  have ha (n) : AEStronglyMeasurable (w n) volume :=
    ((Q.curvature_integrable (P.triangle_cont hc hg n)).div_const _).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ z ∂volume, ‖w n z‖ ≤ |Q.L z| * M := by
    refine Eventually.of_forall fun z => ?_
    by_cases hn : n = 0
    · simp only [w, hn, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero, norm_zero]
      exact mul_nonneg (abs_nonneg _) hM
    have hp : 0 < (n:ℝ) := by positivity
    unfold w
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (n:ℝ)),
      div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hb n _) (abs_nonneg _)).trans_eq (by ring)
  have ht : ∀ᵐ z ∂volume, Tendsto (fun n => w n z) atTop (𝓝 0) := by
    filter_upwards [Q.regular_ae F] with z hz
    by_cases h : z ∈ Q.K
    · obtain ⟨K,_,hk⟩ := hu.2 _ (hz h)
      have hv := P.vanish (f := f) (g := g) (x := Q.p z) (K := K) (hk _ rfl)
      simpa only [w, mul_div_assoc, mul_zero] using hv.const_mul (Q.L z)
    · simp [w, (Q.off h).2]
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun z => |Q.L z| * M) ha (Q.integrable_L.abs.mul_const M) hd ht
  simpa only [w, g, curvature, integral_div, integral_zero] using h

theorem weak (he : F.Split P (P.push Ω - Ω) γ hf) (hu : F.BasePotential P f u) :
    Tendsto (fun n : ℕ => Q.read (P.transport n Ω) / (n:ℝ)^2)
      atTop (𝓝 (Q.limit F γ u / 2)) := by
  have h := Q.error hf.continuous hu
  have ht (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := (ht (Q.read Ω)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := ht (Q.read (P.push Ω - Ω))
  have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht 1)).mul_const (Q.limit F γ u / 2)
  have hl := ((h₁.add h₂).add h₃).sub h
  simp only [sub_zero, zero_add, one_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [Q.second he hu.1]
  field_simp

end Test

/-- Convergence against all local tests to half the pullback of γ + ddᶜu. -/
@[expose] def Weak (F : Fibration E X B) (P : Over E F.π) (Ω : Form E X) (γ : Form ℂ B)
    (u : B → ℝ) : Prop :=
  ∀ Q : Test E X, Tendsto (fun n : ℕ => Q.read (P.transport n Ω) / (n:ℝ)^2)
    atTop (𝓝 (Q.limit F γ u / 2))

theorem convergence [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T2Space B] (he : F.Split P (P.push Ω - Ω) γ hf) :
    ∃! u, F.BasePotential P f u ∧ Weak F P Ω γ u := by
  obtain ⟨u,hu,hr⟩ := Fibration.pairing he (Fibration.difference P Ω)
  exact ⟨u,⟨hu,fun Q => Q.weak he hu⟩,fun _ h => hr _ h.1⟩

end Current
end ArchimedeanHeightPairing
