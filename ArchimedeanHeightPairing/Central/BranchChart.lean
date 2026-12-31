module

public import ArchimedeanHeightPairing.Central.Pull
import Mathlib.Tactic

/-!
# Coordinate identities on a normalized branch

The background metric on the normalization is auxiliary. Its area
coefficient converts the pullbacks to Lebesgue densities.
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

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

variable (A) (i) {y : A.part i} {w : ℂ} {e : X → ℝ}

@[expose] def param (y : A.part i) := A.curve i ∘ (Curve.chart y).symm

omit [IsManifold 𝓘(ℂ,E) ω X] [T2Space X] [T2Space Y] in
theorem along_curve (hw : w ∈ (Curve.chart y).target) (hr : param A i y w ∈ reg D) :
    Along D (param A i y) w :=
  ⟨(A.curve_hol i _).comp _ (Curve.backward hw),Eventually.of_forall fun _ =>
    A.curve_base i _,hr⟩

omit [T2Space X] in
theorem area_chart (hw : w ∈ (Curve.chart y).target) :
    Curve.area (A.metric i) y w * A.density R.area i ((Curve.chart y).symm w) =
      MetricForm.form D.kahler.toLocalPotentials (param A i y) w :=
  Curve.coefficient_change _ (Branches.part_regular
    (fun y _ => (R.area_smooth y).toRegularAt) _) hw

omit [T2Space X] in
theorem energy_chart (hl : LocalLimit D b U T u) (hd : Differential D u e)
    (hw : w ∈ (Curve.chart y).target) (hr : param A i y w ∈ reg D) :
    grad (u ∘ param A i y) w =
      Curve.area (A.metric i) y w * weight A i e ((Curve.chart y).symm w) := by
  rw [(along_curve A i hw hr).energy_eq hl hd,← area_chart A i hw,weight,mul_left_comm]
  rfl

theorem trace_chart (α : Form E X) (y : A.part i) (hr : A.curve i y ∈ reg D) :
    A.density (R.ambient α) i y = trace D α (A.curve i y) * A.density R.area i y := by
  have he : param A i y (Curve.chart y y) = A.curve i y := by
    rw [param,Function.comp_apply,(Curve.chart y).left_inv (Curve.source y)]
  have H := (along_curve A i (Curve.target y) (by rwa [he])).trace_eq α
  rw [he] at H
  change DiscForm.ofForm α (param A i y) (Curve.chart y y) / _ =
    _ * (MetricForm.form D.kahler.toLocalPotentials (param A i y) (Curve.chart y y) / _)
  rw [H,mul_div_assoc]

theorem trace_ae (hr : Reduced D) (hi : A.Strict i) (α : Form E X) (u : X → ℝ) :
    weight A i (u * trace D α) =ᵐ[(A.metric i).volume]
      (fun y => u (A.curve i y) * A.density (R.ambient α) i y) := by
  filter_upwards [regular_ae hr hi] with y hy
  rw [weight,Pi.mul_apply,trace_chart A i α y hy,mul_assoc]

end ArchimedeanHeightPairing.Central
