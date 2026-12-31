module

public import ArchimedeanHeightPairing.Regular.Integral
import ArchimedeanHeightPairing.FibreAnalysis.Regular.Lower
import Mathlib.Tactic

/-!
# A local bound on the mass of the preferred solution

A uniform spectral gap and a bound for the datum suffice. We use the
elementary square inequality to absorb the right hand side of the
variance estimate and leave a multiple of the first moment.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Regular

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Heat

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm 1 M} {f v : M → ℝ} {c C : ℝ}

theorem mass_estimate (hv : Preferred g f v) (hc : 0 < c) (he : c ≤ eigenvalue g 1)
    (hf : ∀ x, |f x| ≤ C) :
    mass g v ≤ g.volume.real univ * ((1 + 2 * Real.pi * C) ^ 2 / (4 * c)) := by
  let k := (1 + 2 * Real.pi * C) ^ 2 / (4 * c)
  have h₁ := variance g one_pos hv.1.1
  have hz : (⨍ y, v y ∂g.volume) = 0 := by rw [average_eq, hv.2, smul_zero]
  simp only [hz, sub_zero] at h₁
  have h₂ : c * (∫ x, v x ^ 2 ∂g.volume) ≤ -(∫ x, v x * g.laplacian v x ∂g.volume) :=
    (mul_le_mul_of_nonneg_right he (integral_nonneg fun _ => sq_nonneg _)).trans h₁
  have h₃ (x : M) : |v x| - v x * g.laplacian v x ≤ c * v x ^ 2 + k := by
    rw [hv.1.2]
    have hle := (le_abs_self (v x * f x)).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)))
    have h₄ : (1 + 2 * Real.pi * C) * |v x| ≤ c * v x ^ 2 + k := by
      rw [← sub_le_iff_le_add', show k = (1 + 2 * Real.pi * C) ^ 2 / (4 * c) from rfl, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * c * |v x| - (1 + 2 * Real.pi * C)),
        congrArg (fun z : ℝ => 4 * c ^ 2 * z) (sq_abs (v x))]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]) h₄
  have hi := Poisson.integrable g hv.1.1.continuous.abs
  have hj : Integrable (fun x => v x * g.laplacian v x) g.volume :=
    Poisson.integrable g (hv.1.1.continuous.mul (g.contMDiff_laplacian hv.1.1).continuous)
  have hl : Integrable (fun x => c * v x ^ 2) g.volume :=
    (Poisson.integrable g (hv.1.1.continuous.pow 2)).const_mul _
  have h₅ := integral_mono (hi.sub hj) (hl.add (integrable_const k)) h₃
  rw [integral_sub' hi hj, integral_add' hl (integrable_const k), integral_const_mul,
    integral_const, smul_eq_mul] at h₅
  change (∫ x, |v x| ∂g.volume) ≤ g.volume.real univ * k
  linarith

end

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem mass_near (D : Degeneration E X 1) (α : Form E X) (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 s, ∀ (G : MetricFibre D t) a, IsDensity α D t a →
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ u, Preferred G.g a u → mass G.g u ≤ M := by
  obtain ⟨C, _, hC⟩ := density_near D α ht
  obtain ⟨V, hV, hv⟩ := FibreVolume.constant (D.kahler.relative 1 D.π) (D := D)
  obtain ⟨c, hc, h⟩ := D.regular_lower one_pos hs ht
  let k := V * ((1 + 2 * Real.pi * C) ^ 2 / (4 * c))
  refine ⟨|k| + 1, by positivity, ?_⟩
  filter_upwards [open_level hs ht, hC, h] with t hh h' hl G a ha
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  dsimp only
  intro u hu
  have h₀ := hl 1 one_pos
  rw [G.realizes.frequency_eq one_pos] at h₀
  have hm : G.g.volume.real univ = V := by
    change G.volume.real univ = V
    rw [Measure.real, hv t hh.1 hh.2 G, ENNReal.toReal_ofReal hV.le]
  have hu' := mass_estimate hu hc h₀ (h' G _ ha)
  rw [hm] at hu'
  exact hu'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end ArchimedeanHeightPairing.Regular
