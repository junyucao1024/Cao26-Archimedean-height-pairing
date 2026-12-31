module

public import ArchimedeanHeightPairing.Current.Representative
import Mathlib.Tactic

/-!
# Evaluating the base current

A test on the curve uses a smooth compactly supported function in a
holomorphic coordinate. Continuous parametrizations holomorphic near
the support are allowed as well. Adding a constant to a potential
does not change the test on the base or the pullback test.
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

structure BaseTest (B : Type*) [TopologicalSpace B] [ChartedSpace ℂ B] where
  q : ℂ → B
  continuous : Continuous q
  χ : ℂ → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  hol : ∀ z ∈ tsupport χ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω q z

namespace BaseTest

variable (T : BaseTest B)

@[expose] def L (z : ℂ) := minusDDC T.χ z 1

omit [IsManifold 𝓘(ℂ) ω B] in
theorem L_integrable : Integrable T.L := by
  have h (v : ℂ) : Integrable (fun z => ArchimedeanHeightPairing.LocalGeometry.TestFunction.second T.χ z v) :=
    (Lelong.second_smooth T.smooth v).continuous.integrable_of_hasCompactSupport
    (Lelong.second_support T.smooth T.compact v)
  exact ((h 1).add (h (Complex.I • (1:ℂ)))).neg.div_const _

theorem read_integrable (γ : Form ℂ B) :
    Integrable (fun z => T.χ z * γ.pull T.q z 1) := by
  have h : Continuous (fun z => T.χ z * γ.pull T.q z 1) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport T.χ
    · exact T.smooth.continuous.continuousAt.mul (γ.pull_fixed (T.hol _ hz) _).continuousAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    exact (zero_mul _).symm.trans (congrArg (· * _) hw.symm)
  exact h.integrable_of_hasCompactSupport T.compact.mul_right

omit [IsManifold 𝓘(ℂ) ω B] in
theorem L_mul {u : B → ℝ} (hu : Continuous u) :
    Integrable (fun z => T.L z * u (T.q z)) := by
  have h : Continuous T.L := continuous_iff_continuousAt.mpr fun _ =>
    (levi_smooth T.smooth.contDiffAt _).continuousAt.neg.div_const _
  have hc : HasCompactSupport T.L := by
    refine T.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => ?_)
      (isClosed_tsupport _))
    by_contra hn
    have he := notMem_tsupport_iff_eventuallyEq.mp hn
    exact hz ((minusDDC_congr he _).trans (minusDDC_const _ _))
  exact (h.mul (hu.comp T.continuous)).integrable_of_hasCompactSupport hc.mul_right

end BaseTest

variable {u v : B → ℝ} {c : ℝ}

@[expose] def η (γ : Form ℂ B) (u : B → ℝ) (T : BaseTest B) :=
  (∫ z, T.χ z * γ.pull T.q z 1) - ∫ z, T.L z * u (T.q z)

theorem eta_congr (γ : Form ℂ B) (hv : Continuous v) (he : ∀ b, u b = v b + c) :
    η γ u = η γ v := by
  funext T
  have h : (∫ z, T.L z * c) = 0 := by
    unfold BaseTest.L
    rw [← Lelong.green_general T.smooth (contDiff_const (c := c)) T.compact]
    simp only [minusDDC_const,mul_zero,integral_zero]
  simp only [η, he, mul_add,integral_add (T.L_mul hv) (T.L_integrable.mul_const c),h,add_zero]

theorem Test.limit_congr (F : Fibration E X B) (γ : Form ℂ B)
    (hv : Continuous v) (he : ∀ b, u b = v b + c) (Q : Test E X) :
    Q.limit F γ u = Q.limit F γ v := by
  have h : Q.curvature (fun _ => c) = 0 := by
    unfold curvature
    rw [← Q.parts (g := fun _ => c) (fun _ _ => Eventually.of_forall
      fun _ => contMDiffAt_const)]
    simp [minusDDC,ArchimedeanHeightPairing.LocalGeometry.TestFunction.levi,ArchimedeanHeightPairing.LocalGeometry.TestFunction.second]
  have e : u ∘ F.π = v ∘ F.π + (fun _ => c) := funext fun x => he _
  rw [limit,limit,e,Q.curvature_add (hv.comp F.hol.continuous) continuous_const,h,add_zero]

end Current
end ArchimedeanHeightPairing
