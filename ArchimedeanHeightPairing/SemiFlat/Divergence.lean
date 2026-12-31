module

public import ArchimedeanHeightPairing.SemiFlat.Closed
import Mathlib.Tactic

/-!
# Fibrewise integration by parts before integration

Subtracting the polarized Hessian leaves two vertical derivatives.
Both primitives are supported where the first factor is supported.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Curvature

open Lelong

variable {p : Plane} {f g : Plane → ℝ} {C : Plane → Plane → ℝ}


@[expose] def green (f : Plane → ℝ) (C : Plane → Plane → ℝ) (w : Plane) (p : Plane) :=
  f p * dir w (H C) p - H C p * dir w f p

@[expose] def fluxU (f : Plane → ℝ) (C : Plane → Plane → ℝ) (p : Plane) :=
  green f C vert p + 2 * (A C p * dir horiz f p - B C p * dir ih f p)

@[expose] def fluxV (f : Plane → ℝ) (C : Plane → Plane → ℝ) (p : Plane) :=
  green f C iv p + 2 * (A C p * dir ih f p + B C p * dir horiz f p)

theorem reg_green (hf : Reg f p) (h : Local C p) (w) : Reg (green f C w) p :=
  (hf.mul (h.hreg.der w)).sub (h.hreg.mul (hf.der w))

theorem reg_u (hf : Reg f p) (h : Local C p) : Reg (fluxU f C) p :=
  (reg_green hf h vert).add ((Reg.const 2).mul ((h.areg.mul (hf.der horiz)).sub
    (h.breg.mul (hf.der ih))))

theorem reg_v (hf : Reg f p) (h : Local C p) : Reg (fluxV f C) p :=
  (reg_green hf h iv).add ((Reg.const 2).mul ((h.areg.mul (hf.der ih)).add
    (h.breg.mul (hf.der horiz))))

theorem d_green (hf : Reg f p) (h : Local C p) (w) :
    dir w (green f C w) p = f p * dir w (dir w (H C)) p - H C p * dir w (dir w f) p := by
  unfold green
  rw [d_sub (hf.mul (h.hreg.der w)) (h.hreg.mul (hf.der w)),
    d_mul hf (h.hreg.der w),d_mul h.hreg (hf.der w)]
  ring

theorem d_u (hf : Reg f p) (h : Local C p) :
    dir vert (fluxU f C) p = f p * dir vert (dir vert (H C)) p -
      H C p * dir vert (dir vert f) p + 2 * (A C p * dir vert (dir horiz f) p +
      dir horiz f p * dir vert (A C) p - (B C p * dir vert (dir ih f) p +
      dir ih f p * dir vert (B C) p)) := by
  have a := h.areg.mul (hf.der horiz)
  have b := h.breg.mul (hf.der ih)
  unfold fluxU
  rw [d_add (reg_green hf h vert) ((Reg.const 2).mul (a.sub b)),d_green hf h,
    d_scale (a.sub b),d_sub a b,d_mul h.areg (hf.der horiz),d_mul h.breg (hf.der ih)]

theorem d_v (hf : Reg f p) (h : Local C p) :
    dir iv (fluxV f C) p = f p * dir iv (dir iv (H C)) p -
      H C p * dir iv (dir iv f) p + 2 * (A C p * dir iv (dir ih f) p +
      dir ih f p * dir iv (A C) p + (B C p * dir iv (dir horiz f) p +
      dir horiz f p * dir iv (B C) p)) := by
  have a := h.areg.mul (hf.der ih)
  have b := h.breg.mul (hf.der horiz)
  unfold fluxV
  rw [d_add (reg_green hf h iv) ((Reg.const 2).mul (a.add b)),d_green hf h,
    d_scale (a.add b),d_add a b,d_mul h.areg (hf.der ih),d_mul h.breg (hf.der horiz)]

/-- Local formula for the horizontal Hessian of a vertical density. -/
theorem divergence (hf : Reg f p) (h : Local C p) :
    minusDDC (fun q => f q * Vt C q) p horiz =
      mixed (minusDDC f p) (C p) + κ * (dir vert (fluxU f C) p + dir iv (fluxV f C) p) := by
  change H (minusDDC _) p = H (minusDDC f) p * Vt C p + Vt (minusDDC f) p * H C p -
    2 * (A (minusDDC f) p * A C p + B (minusDDC f) p * B C p) + _
  rw [horizontal (hf.mul h.vreg),horizontal hf,vertical hf,mixed_re hf,mixed_im hf,
    dd_mul hf h.vreg,dd_mul hf h.vreg,h.vx,h.vy,d_u hf h,d_v hf h]
  linear_combination κ * f p * h.laplace

end Curvature

end ArchimedeanHeightPairing.Elliptic
