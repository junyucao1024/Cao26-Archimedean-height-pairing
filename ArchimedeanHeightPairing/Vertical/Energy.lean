module

public import ArchimedeanHeightPairing.Asymptotic.Specialization
import Mathlib.Tactic

/-!
# Dirichlet energy in a disc

We express the energy as the difference of two Laplacians. This
keeps all constants in the normalization of the height pairing and
allows direct use of the change of variables on a sheet.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

open ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.FibreAnalysis.Spectral

theorem square_energy {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    2 * Real.pi * (2 * f z * minusDDC f z 1 - minusDDC (fun w => f w ^ 2) z 1) =
      energy f z 1 := by
  let φ : ℝ → ℝ := fun x => x ^ 2
  have hd : deriv φ = fun x => 2 * x := by
    ext x
    simp [φ, deriv_fun_pow]
  have he := levi_scalar (φ := φ) (by unfold φ; fun_prop) (hf.of_le (by simp)) 1
  rw [hd, deriv_const_mul _ differentiableAt_id, (hasDerivAt_id' (f z)).deriv] at he
  change 2 * Real.pi * (2 * f z * minusDDC f z 1 - minusDDC (φ ∘ f) z 1) = _
  rw [minusDDC, minusDDC, he]
  have := Real.pi_pos
  field_simp
  ring

theorem log_energy {z : ℂ} (hz : z ≠ 0) {f : ℂ → ℝ} (a b : ℝ)
    (he : f =ᶠ[𝓝 z] fun w => a + b * ell w) :
    energy f z 1 = 4 * b ^ 2 / ‖z‖ ^ 2 := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hd := ((h.const_mul b).const_add a).congr_of_eventuallyEq he
  have h₁ : inner ℝ z 1 = z.re := by
    change ((1 : ℂ) * starRingEnd ℂ z).re = _
    simp
  have h₂ : inner ℝ z Complex.I = z.im := by
    change (Complex.I * starRingEnd ℂ z).re = _
    simp
  rw [energy, hd.fderiv]
  simp only [smul_eq_mul, mul_one]
  change (b * ((‖z‖ ^ 2)⁻¹ * (2 • inner ℝ z 1))) ^ 2 +
    (b * ((‖z‖ ^ 2)⁻¹ * (2 • inner ℝ z Complex.I))) ^ 2 = _
  rw [h₁, h₂, two_smul, two_smul]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp
  nlinarith only [congrArg (fun x : ℝ => 4 * b ^ 2 * x) (Complex.sq_norm_sub_sq_re z)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] {g : KahlerForm 1 M} {a u : M → ℝ}

@[expose] def densityEnergy (g : KahlerForm 1 M) (a u : M → ℝ) (x : M) :=
  2 * Real.pi * (2 * u x * a x - curvature g (fun p => u p ^ 2) x)

namespace Potential

theorem square (h : Potential g a u) :
    Potential g (curvature g (fun p => u p ^ 2)) (fun p => u p ^ 2) :=
  potential_curvature _ (h.1.pow 2)

theorem energy_continuous (h : Potential g a u) : Continuous (densityEnergy g a u) :=
  continuous_const.mul (((continuous_const.mul h.1.continuous).mul h.datum.continuous).sub
    h.square.datum.continuous)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem energy_integral (h : Potential g a u) :
    (∫ x, densityEnergy g a u x ∂g.volume) = 4 * Real.pi * pair g u a := by
  have hi : Integrable (fun x => 2 * u x * a x) g.volume := Poisson.integrable g ((continuous_const (y := (2 : ℝ))).mul h.1.continuous
    |>.mul h.datum.continuous)
  simp only [densityEnergy]
  rw [integral_const_mul, integral_sub hi (Poisson.integrable g h.square.datum.continuous),
    h.square.degree, sub_zero]
  simp_rw [mul_assoc (2 : ℝ), integral_const_mul, pair]
  ring

end Potential

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s z : ℂ} {q : ℂ → level D.π s}
    {V : Frame X} {a u : level D.π s → ℝ}

theorem energy_disc (G : MetricFibre D s)
    (hu : let := G.atlas
          let := G.manifold
          Potential G.g a u) (hq : Disc E q z) (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    let := G.atlas
    let := G.manifold
    areaFactor V q z * densityEnergy G.g a u (q z) = energy (u ∘ q) z 1 := by
  let := G.atlas
  let := G.manifold
  have hd : ContDiffAt ℝ ∞ (u ∘ q) z := by
    have h := ((G.trace_iff.mpr hu) _ _ hq.param).1
    have t := h.comp (f := toLine) z ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars
      ℝ).contDiffAt
    simpa only [Function.comp_assoc, liftLine, LinearIsometryEquiv.symm_comp_self,
      Function.comp_id] using t
  rw [densityEnergy, mul_left_comm, mul_sub, mul_left_comm (areaFactor _ _ _),
    disc_curvature (G.trace_iff.mpr hu) hq hv hx,
    disc_curvature (G.trace_iff.mpr hu.square) hq hv hx]
  exact square_energy hd

theorem energy_nonneg (G : MetricFibre D s)
    (hu : let := G.atlas
          let := G.manifold
          Potential G.g a u) (x : level D.π s) :
    let := G.atlas
    let := G.manifold
    0 ≤ densityEnergy G.g a u x := by
  obtain ⟨q, z, hq, rfl, _⟩ := disc_through G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  apply nonneg_of_mul_nonneg_right _ (area_positive hq hv hx)
  rw [energy_disc G hu hq hv hx, energy]
  positivity

end ArchimedeanHeightPairing
