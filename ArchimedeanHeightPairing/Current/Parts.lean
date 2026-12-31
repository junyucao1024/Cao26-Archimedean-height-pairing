module

public import ArchimedeanHeightPairing.Current.Test
public import ArchimedeanHeightPairing.Lelong.Directions
public import ArchimedeanHeightPairing.Surface.Cutoff
import Mathlib.Tactic

/-!
# The distributional curvature of a potential in a test chart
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

@[expose] def L (z : Plane) := minusDDC Q.χ z Q.v

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem continuous_L : Continuous Q.L :=
  continuous_iff_continuousAt.mpr fun _ =>
    (levi_smooth Q.smooth.contDiffAt Q.v).continuousAt.neg.div_const _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem support_L : tsupport Q.L ⊆ Q.K := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hn
  have he : Q.χ =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  exact hz (by rw [L, minusDDC_congr he, minusDDC, ArchimedeanHeightPairing.LocalGeometry.TestFunction.levi]
               simp [ArchimedeanHeightPairing.LocalGeometry.TestFunction.second])

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem off {z : Plane} (hz : z ∉ Q.K) : Q.χ z = 0 ∧ Q.L z = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport
    (fun h => hz (Q.support_L h))⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem integrable_L : Integrable Q.L :=
  Q.continuous_L.integrable_of_hasCompactSupport
    (Q.compact.of_isClosed_subset (isClosed_tsupport _) Q.support_L)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem integrable_mul {g h : Plane → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Q.K)
    (hh : ∀ z ∈ Q.K, ContinuousAt h z) : Integrable (fun z => g z * h z) := by
  have hc : Continuous (fun z => g z * h z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ Q.K
    · exact hg.continuousAt.mul (hh z hz)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show z ∉ tsupport g from fun hz' => hz (hs hz'))] with w hw
      change g w = 0 at hw
      rw [hw, zero_mul]
  exact hc.integrable_of_hasCompactSupport
    ((show HasCompactSupport g from Q.compact.of_isClosed_subset (isClosed_tsupport _) hs).mul_right)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem parts {g : Plane → ℝ} (hg : ∀ z ∈ Q.K, SmoothNear Plane g z) :
    (∫ z, Q.χ z * minusDDC g z Q.v) = ∫ z, Q.L z * g z := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℂ)
  let U := {z | SmoothNear Plane g z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => SmoothNear.nearby h
  have hd : Disjoint Uᶜ Q.K := Set.disjoint_left.mpr fun _ h hz => h (hg _ hz)
  obtain ⟨h,hh,_,he⟩ := smooth_extension ho.isClosed_compl (isClosed_tsupport Q.χ) hd
    (B := Plane) (f := g) (fun z hz => (show SmoothNear Plane g z from not_not.mp hz).self)
  have hh' := contMDiff_iff_contDiff.mp hh
  calc
    _ = ∫ z, Q.χ z * minusDDC h z Q.v := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Q.K
      · exact congrArg (Q.χ z * ·) (minusDDC_congr (he z hz).symm _)
      · simp [(Q.off hz).1]
    _ = ∫ z, Q.L z * h z := Lelong.green_general Q.smooth hh' Q.compact Q.v
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Q.K
      · exact congrArg (Q.L z * ·) (he z hz).eq_of_nhds
      · simp [(Q.off hz).2]

end Test
end Current
end ArchimedeanHeightPairing
