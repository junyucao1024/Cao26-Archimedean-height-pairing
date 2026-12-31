module

public import ArchimedeanHeightPairing.Lelong.Directions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Green's formula for planar test functions

The area coefficient of -ddᶜ is minus the ordinary real Laplacian
divided by 4π. Use the two coordinate directions on ℂ.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.Lelong

variable {f g : ℂ → ℝ} {z : ℂ} {a r : ℝ}

@[expose] def dd (f : ℂ → ℝ) (z : ℂ) := minusDDC f z 1

theorem dd_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dd f) :=
  ((second_smooth hf _).add (second_smooth hf _)).neg.div_const _

theorem dd_local (h : f =ᶠ[𝓝 z] (fun _ => 0)) : dd f z = 0 := by
  rw [dd, minusDDC_congr h, minusDDC, levi]
  simp [second]

theorem dd_support : tsupport (dd f) ⊆ tsupport f :=
  closure_minimal (fun _ hx => by_contra fun h => hx (dd_local
    (notMem_tsupport_iff_eventuallyEq.mp h))) (isClosed_tsupport _)

theorem dd_compact (h : HasCompactSupport f) : HasCompactSupport (dd f) :=
  h.of_isClosed_subset (isClosed_tsupport _) dd_support

theorem green (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : HasCompactSupport f) :
    (∫ z, f z * dd g z) = ∫ z, dd f z * g z := green_general hf hg h 1

end ArchimedeanHeightPairing.Lelong
