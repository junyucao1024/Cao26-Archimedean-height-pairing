module

public import ArchimedeanHeightPairing.Correlation.Cut
public import ArchimedeanHeightPairing.Spectrum.Bridge
import Mathlib.Tactic

/-!
# Removing the harmonic part of a test on the normalization

Solve the Poisson equation after subtracting the average on each
component. A test pulled back from the original surface has degree
zero on every contracted curve. No division by a positive area is
needed there.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]

variable {F J : DiscForm Y} {i : A.Index}

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y] in
theorem scale_smooth (h : ∀ y, DiscForm.SmoothAt B F y) (c : ℝ) (y : Y) :
    DiscForm.SmoothAt B (c • F) y :=
  DiscForm.SmoothAt.scale (f := fun _ => c) contMDiffAt_const (h y)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem deg_scale (F : DiscForm Y) (c : ℝ) (i : A.Index) :
    A.deg (c • F) i = c * A.deg F i := by
  have he : A.density (c • F) i = fun x => c * A.density F i x := by
    ext x
    simp only [density, Curve.coefficient, DiscForm.pull, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  change (∫ x, A.density (c • F) i x ∂(A.metric i).volume) =
    c * ∫ x, A.density F i x ∂(A.metric i).volume
  rw [he, integral_const_mul]

@[expose] def average (F : DiscForm Y) (i : A.Index) := A.deg F i / A.deg R.area i

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem average_supported (h : A.Supported (A.deg F)) : A.Supported (A.average F) :=
  fun i hi => by rw [average, h i hi, zero_div]

theorem average_mul (h : A.Supported (A.deg F)) (i : A.Index) :
    A.average F i * A.deg R.area i = A.deg F i := by
  by_cases hi : A.Strict i
  · exact div_mul_cancel₀ _ hi.positive.ne'
  rw [A.average_supported h i hi, h i hi, zero_mul]

theorem on_parts (hF : ∀ y, DiscForm.SmoothAt B F y) (h : A.Supported (A.deg F)) :
    ∃ v : A.Point → ℝ, Smooth 1 v ∧ ∀ z : A.Point,
      minusDDC (v ∘ z.param) 0 1 =
        F z.cross.left 0 - A.average F (A.label z) * R.area z.cross.left 0 := by
  let H (i : A.Index) := F - A.average F i • R.area
  have hr (i : A.Index) (y : Y) (_ : R.π y = 0) : DiscForm.RegularAt B (H i) y :=
    ((hF y).sub (scale_smooth R.area_smooth _ y)).toRegularAt
  have hz (i : A.Index) : A.deg (H i) i = 0 := by
    unfold H
    rw [A.deg_sub (fun y _ => (hF y).toRegularAt)
      (fun y _ => (scale_smooth R.area_smooth _ y).toRegularAt), Pi.sub_apply,
      deg_scale, average_mul _ h, sub_self]
  have hs (i : A.Index) := Curve.solve (A.metric i) (part_regular (hr i) i) (hz i)
  choose u hu he using hs
  refine ⟨_, A.assemble_smooth hu, fun z => ?_⟩
  let x := A.onPart z
  have ht := Curve.target x
  rw [centre_zero] at ht
  have h₁ := he _ x 0 ht
  exact (minusDDC_congr (A.assemble_param u z) 1).trans
    (h₁.trans ((hr _ _ (loc_central _)).congr rfl (loc_chart x)))

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem density_vanishes (hF : ∀ y, DiscForm.SmoothAt B F y) (i : A.Index)
    (h : ∀ z : A.part i, F z.val.cross.left 0 = 0) : A.density F i = 0 := by
  ext z
  have hp := Curve.area_pos (A.metric i) (Curve.target z)
  rw [centre_zero] at hp
  exact (mul_eq_zero.mp ((density_at_centre (fun y _ => (hF y).toRegularAt) z).trans (h z))).resolve_left
    hp.ne'

variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem lift_zero_mean (hF : ∀ y, DiscForm.SmoothAt B F y) (h : A.Supported (A.deg F)) :
    ∃ P : DiscForm Y, (∀ y, DiscForm.SmoothAt B P y) ∧ A.deg P = 0 ∧
      ∀ i, A.share (F - P - A.average F i • R.area) i = 0 := by
  obtain ⟨v, hv, he⟩ := A.on_parts hF h
  obtain ⟨L⟩ := A.bridge_exists v hv
  obtain ⟨P, _, hp, _, he', _, _⟩ := L.decompose hv
  have hd (i : A.Index) : A.density (F - P - A.average F i • R.area) i = 0 := by
    apply A.density_vanishes (fun y => ((hF y).sub (hp y)).sub
      (scale_smooth R.area_smooth _ y)) i
    intro z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he', he, A.mem_part.mp z.property]
    ring
  refine ⟨P, hp, ?_, fun i => by simp [share, hd]⟩
  ext i
  have hz : A.deg (F - P - A.average F i • R.area) i = 0 := by
    change (∫ z, A.density _ i z ∂(A.metric i).volume) = 0
    rw [hd]; exact integral_zero _ _
  rw [A.deg_sub (fun y _ => ((hF y).sub (hp y)).toRegularAt)
    (fun y _ => (scale_smooth R.area_smooth _ y).toRegularAt), Pi.sub_apply,
    A.deg_sub (fun y _ => (hF y).toRegularAt) (fun y _ => (hp y).toRegularAt),
    Pi.sub_apply, deg_scale, A.average_mul h] at hz
  exact show A.deg P i = 0 by linarith

end Branches
end ArchimedeanHeightPairing
