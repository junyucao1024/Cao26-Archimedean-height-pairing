module

public import ArchimedeanHeightPairing.Asymptotic.Partition
public import ArchimedeanHeightPairing.Bridge.Bound
import Mathlib.Tactic

/-!
# Specialization of signed, absolute and logarithmic fibre integrals

This is the surface case of the estimates used in Appendix A. No
closedness is imposed on the smooth forms. In particular the tangential
criterion applies to errors in the Poisson equation on the modification.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]
variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

omit [MeasurableSpace X] [BorelSpace X] in
theorem lift_continuous (L : A.Bridge v) (hv : Smooth 1 v) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted L.H s) := by
  obtain ⟨F, J, hF, hJ, _, he, _⟩ := L.decompose hv
  filter_upwards [admissible_near R.inside, R.eventually_potential hF hJ he] with s hs hh
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  exact (hh G).1.continuous

theorem logarithmic (L : A.Bridge v) (hv : Smooth 1 v) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Expansion (R.integral F L.H) (A.value F false v) :=
  (bridge_expansion hF L hv.continuous (lift_continuous L hv)).asymptotic

theorem logarithmic_constant {a : A.Index → ℝ} (L : A.Bridge (a ∘ A.label))
    (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Expansion (R.integral F L.H) (A.total fun i => a i * A.deg F i) := by
  rw [← A.value_const]
  exact logarithmic L (A.constants_smooth a) hF

variable (A)

theorem signed (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Specializes (R.total F) (A.total (A.deg F)) := by
  rw [← A.value_one]
  exact (specialize hF A false).specializes

theorem absolute (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Specializes (R.mass F) (A.value F true (fun _ => 1)) :=
  (specialize hF A true).specializes

include A in
theorem bounded (hF : ∀ y, DiscForm.SmoothAt B F y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), R.mass F s ≤ C := by
  let a := A.value F true (fun _ => 1)
  exact ⟨|a| + 1, by positivity, ((A.absolute hF).tendsto.eventually
    (gt_mem_nhds (show a < |a| + 1 by linarith [le_abs_self a]))).mono fun _ h => h.le⟩

theorem total_zero (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), R.total F s = 0) : A.total (A.deg F) = 0 :=
  tendsto_nhds_unique (A.signed hF).tendsto (tendsto_const_nhds.congr' (hz.mono fun _ e => e.symm))

theorem ambient_zero {α : Form E X} (h : FibreTrivial D α) :
    A.total (A.deg (R.ambient α)) = 0 :=
  A.total_zero (R.ambient_smooth α) <|
    (admissible_near R.inside).mono fun _ hs => R.total_ambient h hs

variable {A}

omit [IsManifold 𝓘(ℂ, E) ω X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem TangentialZero.density (h : A.TangentialZero F)
    (hf : ∀ y, DiscForm.SmoothAt B F y) (i : A.Index) : A.density F i = 0 := by
  funext z
  have hp := Curve.area_pos (A.metric i) (Curve.target z)
  rw [centre_zero] at hp
  exact (mul_eq_zero.mp ((density_at_centre (fun y _ => (hf y).toRegularAt) z).trans
    (h _))).resolve_left hp.ne'

theorem TangentialZero.rapid (h : A.TangentialZero F) (hf : ∀ y, DiscForm.SmoothAt B F y) :
    Rapid (R.mass F) := by
  have he : A.value F true (fun _ => 1) = 0 := by
    simp [value, integrand, total, h.density hf, mode]
  have hh := A.absolute hf
  rw [he] at hh
  exact hh.rapid

end Branches
end ArchimedeanHeightPairing
