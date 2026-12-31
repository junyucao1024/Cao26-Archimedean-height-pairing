module

public import ArchimedeanHeightPairing.Fibre.Density
import Mathlib.Tactic

/-!
# Pointwise form of the Poisson equation

The measure of a coordinate patch is computed using twice the determinant
of its one by one Levi matrix. Multiplying the trace by this density
cancels the inverse metric. This is useful on a resolution, where the
pulled back metric need not be positive on exceptional curves.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open scoped ComplexOrder

theorem axis_levi {f : Line → ℝ} {z : Line} {A : Matrix (Fin 1) (Fin 1) ℂ}
    (ha : LeviMatrix f z A) : levi f z axis = 4 * A.det.re := by
  rw [ha.2, Matrix.det_fin_one]
  simp [matrixLength, dotProduct, Matrix.mulVec]

theorem trace_area {A B : Matrix (Fin 1) (Fin 1) ℂ} (ha : A.PosDef) :
    (A⁻¹ * B).trace.re * A.det.re = B.det.re := by
  have hz : A.det.im = 0 := by
    rw [Matrix.det_fin_one]
    exact Complex.conj_eq_iff_im.mp (ha.isHermitian.apply 0 0)
  have he : (A⁻¹ * B).det * A.det = B.det := by
    rw [mul_comm, ← Matrix.det_mul, ← mul_assoc, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ha.det_pos.ne'), one_mul]
  have h := congrArg Complex.re he
  rw [Complex.mul_re, hz, mul_zero, sub_zero, Matrix.det_fin_one] at h
  rwa [Matrix.trace_fin_one]

/-- Directional area density of the form -ddᶜu. -/
@[expose] def minusDDC {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (u : A → ℝ) (z v : A) : ℝ := -(levi u z v) / (4 * Real.pi)

theorem minusDDC_congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {u v : A → ℝ} {z : A} (he : u =ᶠ[𝓝 z] v) (w : A) :
    minusDDC u z w = minusDDC v z w := by rw [minusDDC, minusDDC, levi_congr he]

theorem minusDDC_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {p : A → B} {u : B → ℝ} {z : A}
    (hu : ContDiffAt ℝ ∞ u (p z)) (hp : ContDiffAt ℂ ω p z) (v : A) :
    minusDDC (u ∘ p) z v = minusDDC u (p z) (fderiv ℂ p z v) := by
  rw [minusDDC, minusDDC, levi_comp (hu.of_le (by simp)) (hp.of_le (by simp))]

variable {D : Degeneration E X 1} {s : ℂ} {a u : level D.π s → ℝ}
    {q : Line → level D.π s} {z : Line} {V : Frame X}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem curvature_axis (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * a x))
    (hq : Param E q z) (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    minusDDC (u ∘ q) z axis = a (q z) * (levi (V.pot ∘ Subtype.val ∘ q) z axis / 2) := by
  obtain ⟨A, B, ha, h₁, h₂, ht⟩ := (hu q z hq).2 V hv hx
  have h := trace_area (B := B) ha
  rw [ht] at h
  rw [minusDDC, axis_levi h₁, axis_levi h₂, ← h]
  field_simp
  ring

@[expose] def curvature {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] (g : KahlerForm 1 M) (v : M → ℝ) (x : M) : ℝ :=
  g.laplacian v x / -(2 * Real.pi)

theorem potential_curvature {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] (g : KahlerForm 1 M) {v : M → ℝ}
    (hv : Smooth 1 v) : Potential g (curvature g v) v := by
  refine ⟨hv, fun x => ?_⟩
  rw [curvature, mul_div_cancel₀ _ (neg_ne_zero.mpr (by positivity))]

theorem curvature_iff (G : MetricFibre D s)
    (hu : let := G.atlas
          let := G.manifold
          Smooth 1 u) :
    (let := G.atlas
     let := G.manifold
     Potential G.g a u) ↔
    ∀ q z, Param (n := 1) E q z → ∀ V ∈ D.frames, (q z).val ∈ V.domain →
      minusDDC (u ∘ q) z axis = a (q z) * (levi (V.pot ∘ Subtype.val ∘ q) z axis / 2) := by
  let := G.atlas
  let := G.manifold
  constructor
  · intro h q z hq V hv hx
    exact curvature_axis (G.trace_iff.mpr h) hq hv hx
  · intro h
    have hp := potential_curvature G.g hu
    have he : a = curvature G.g u := by
      funext x
      obtain ⟨p, w, hw, rfl, _⟩ := through G x
      obtain ⟨V, hv, hx⟩ := D.kahler.cover (p w).val
      exact mul_right_cancel₀ (half_pos (param_positive D hw hv hx)).ne'
        ((h p w hw V hv hx).symm.trans
          (curvature_axis (G.trace_iff.mpr hp) hw hv hx))
    rwa [he]

end ArchimedeanHeightPairing
