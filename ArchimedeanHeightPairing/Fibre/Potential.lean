module

public import ArchimedeanHeightPairing.FibreAnalysis.Poisson.Approximation
public import ArchimedeanHeightPairing.FibreAnalysis.Applications.Variational
import Mathlib.Tactic

/-!
# Potentials on a compact curve

We record a real (1,1)-form on the curve by its density with respect to
the Kähler form. The signed operator of the Kähler library is the negative
of the nonnegative Laplacian of the paper. Thus the equation for the
potential used in the pairing has right hand side `-2π a`.
-/

public section
noncomputable section

open Set MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped ContDiff Manifold

namespace ArchimedeanHeightPairing

abbrev Line := EuclideanSpace ℂ (Fin 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] {g : KahlerForm 1 M}
    {a b u v : M → ℝ}

/-- No choice of an additive constant is involved in this equation. -/
@[expose] def Potential (g : KahlerForm 1 M) (a u : M → ℝ) : Prop :=
  Smooth 1 u ∧ ∀ x, g.laplacian u x = -(2 * Real.pi) * a x

namespace Potential

theorem smooth (h : Potential g a u) : Smooth 1 u := h.1

theorem datum (h : Potential g a u) : Smooth 1 a := by
  have he : a = (-(2 * Real.pi))⁻¹ • g.laplacian u := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, h.2, inv_mul_cancel_left₀ (neg_ne_zero.mpr (by positivity))]
  rw [he]
  have hl : Smooth 1 (g.laplacian u) := g.contMDiff_laplacian h.1
  exact hl.smul _

theorem add (hu : Potential g a u) (hv : Potential g b v) : Potential g (a + b) (u + v) := by
  refine ⟨hu.1.add hv.1, fun x => ?_⟩
  rw [KahlerForm.laplacian_add hu.1 hv.1, Pi.add_apply, Pi.add_apply, hu.2, hv.2, mul_add]

theorem smul (hu : Potential g a u) (r : ℝ) : Potential g (r • a) (r • u) := by
  refine ⟨hu.1.smul r, fun x => ?_⟩
  rw [KahlerForm.laplacian_smul hu.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hu.2, mul_left_comm]

theorem sub (hu : Potential g a u) (hv : Potential g b v) : Potential g (a - b) (u - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem degree (hu : Potential g a u) : (∫ x, a x ∂g.volume) = 0 := by
  have h := g.integral_laplacian hu.1
  simp_rw [hu.2, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (by positivity))

theorem coefficient (hu : Potential g a u) {r : ℝ} (hv : IsEigenfunction g r v) :
    r * pair g u v = 2 * Real.pi * pair g a v := by
  have he := green g hu.1 hv.1
  rw [show g.laplacian v = -r • v from funext hv.2.2,
    show g.laplacian u = -(2 * Real.pi) • a from funext hu.2,
    pair_smul_right, pair_smul_left] at he
  simpa only [neg_mul, neg_inj] using he

theorem symmetry (hu : Potential g a u) (hv : Potential g b v) :
    pair g u b = pair g v a := by
  have he := green g hu.1 hv.1
  rw [pair_comm g v a]
  rw [show g.laplacian v = -(2 * Real.pi) • b from funext hv.2,
    show g.laplacian u = -(2 * Real.pi) • a from funext hu.2,
    pair_smul_right, pair_smul_left] at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : 2 * Real.pi ≠ 0)) he

theorem energy (hu : Potential g a u) :
    2 * Real.pi * pair g u a = ∫ x, g.gradNormSq u x ∂g.volume := by
  have h := g.integral_mul_laplacian_self hu.1
  simp_rw [hu.2, mul_left_comm (u _) (-(2 * Real.pi)), integral_const_mul] at h
  simpa only [pair, neg_mul, neg_inj] using h

theorem nonneg (hu : Potential g a u) : 0 ≤ pair g u a :=
  nonneg_of_mul_nonneg_right
    (hu.energy.symm ▸ integral_nonneg (g.gradNormSq_nonneg u)) (by positivity : 0 < 2 * Real.pi)

variable [ConnectedSpace M]

theorem constant (hu : Potential g a u) (hv : Potential g a v) :
    ∃ c : ℝ, ∀ x, u x - v x = c := by
  apply g.eq_const_of_laplacian_eq_zero (hu.sub hv).1
  ext x
  simp [(hu.sub hv).2]

theorem zero_iff (hu : Potential g a u) : pair g u a = 0 ↔ a = 0 := by
  refine ⟨fun hz => ?_, fun he => by rw [he, pair_zero_right]⟩
  have h := variance g one_pos hu.1
  simp_rw [hu.2, mul_left_comm (u _) (-(2 * Real.pi)), integral_const_mul,
    show (∫ x, u x * a x ∂g.volume) = 0 from hz, mul_zero, neg_zero] at h
  obtain ⟨hp, _⟩ := positive_eigenfunction g one_pos (k := 1) one_pos
  let w (x : M) := (u x - ⨍ y, u y ∂g.volume)^2
  have hw : Continuous w := (hu.1.continuous.sub continuous_const).pow 2
  have h0 : (∫ x, w x ∂g.volume) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hp) (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
    (show ∀ x, 0 ≤ w x from fun _ => sq_nonneg _)) (Poisson.integrable g hw)).mp h0
  have he : u = fun _ => ⨍ y, u y ∂g.volume := by
    ext x
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun ((hw.ae_eq_iff_eq _ continuous_zero).mp hae) x))
  have hc : g.laplacian u = 0 := by rw [he, KahlerForm.laplacian_const]
  funext x
  exact (mul_eq_zero.mp ((hu.2 x).symm.trans (congrFun hc x))).resolve_left (neg_ne_zero.mpr (by positivity))

end Potential

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Normalized solution, equivalently the preferred potential. -/
@[expose] def Preferred (g : KahlerForm 1 M) (a u : M → ℝ) : Prop :=
  Potential g a u ∧ (∫ x, u x ∂g.volume) = 0

omit [ConnectedSpace M] in
theorem Preferred.strong (hu : Preferred g a u) : Poisson.Strong g ((2 * Real.pi) • a) u := by
  refine ⟨hu.1.1, hu.2, fun x => ?_⟩
  simp only [average_eq, Pi.smul_apply, smul_eq_mul, integral_const_mul, hu.1.degree, mul_zero,
    zero_sub, hu.1.2, neg_mul]

theorem preferred_existsUnique (ha : Smooth 1 a) (hz : (∫ x, a x ∂g.volume) = 0) :
    ∃! u, Preferred g a u := by
  obtain ⟨u, hu⟩ := Poisson.solve g (ha.smul (2 * Real.pi))
  refine ⟨u, ⟨⟨hu.smooth, fun x => ?_⟩, hu.zero⟩, fun v hv => ?_⟩
  · simp only [hu.equation, average_eq, Pi.smul_apply, smul_eq_mul, integral_const_mul, hz,
      mul_zero, zero_sub, neg_mul]
  · exact (hv.strong.weak (ha.smul _).continuous).unique (hu.weak (ha.smul _).continuous)

end ArchimedeanHeightPairing
