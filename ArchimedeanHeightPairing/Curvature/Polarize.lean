module

public import ArchimedeanHeightPairing.Curvature.Direction
import Mathlib.Tactic

/-!
# The mixed coefficient and the polarized determinant

The imaginary direction is tested on (1,i). Keeping the real and
imaginary parts separate fixes the signs in the closedness equations.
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


@[expose] def κ := -1 / (4 * Real.pi)
@[expose] def ih := Complex.I • horiz
@[expose] def iv := Complex.I • vert

@[expose] def H (C : Plane → Plane → ℝ) (p : Plane) := C p horiz
@[expose] def Vt (C : Plane → Plane → ℝ) (p : Plane) := C p vert
@[expose] def R (Q : Plane → ℝ) := (Q (1,1) - Q horiz - Q vert)/2
@[expose] def J (Q : Plane → ℝ) := (Q (1,Complex.I) - Q horiz - Q vert)/2
@[expose] def A (C : Plane → Plane → ℝ) (p : Plane) := R (C p)
@[expose] def B (C : Plane → Plane → ℝ) (p : Plane) := J (C p)

@[expose] def mixed (Q T : Plane → ℝ) :=
  Q horiz * T vert + Q vert * T horiz - 2 * (R Q * R T + J Q * J T)

theorem determinant (Q : Plane → ℝ) :
    Gram.det Q = Q horiz * Q vert - (R Q)^2 - (J Q)^2 := by
  norm_num [Gram.det,R,J,horiz,vert]

theorem polar (Q T : Plane → ℝ) :
    mixed Q T = Gram.det (Q + T) - Gram.det Q - Gram.det T := by
  simp only [mixed,determinant,Pi.add_apply,R,J]
  ring

theorem difference (Q T : Plane → ℝ) :
    mixed Q (fun v => 2 * T v - Q v) = 2 * (Gram.det T - Gram.det (T-Q)) := by
  simp only [mixed,determinant,Pi.sub_apply,R,J]
  ring

theorem diag (hf : Reg f p) (w : Plane) :
    minusDDC f p w = κ * (dir w (dir w f) p + dir (Complex.I • w) (dir (Complex.I • w) f) p) := by
  rw [d_hessian hf,d_hessian hf]
  unfold minusDDC levi second κ
  ring

theorem horizontal (hf : Reg f p) :
    H (minusDDC f) p = κ * (dir horiz (dir horiz f) p + dir ih (dir ih f) p) :=
  diag hf _

theorem vertical (hf : Reg f p) :
    Vt (minusDDC f) p = κ * (dir vert (dir vert f) p + dir iv (dir iv f) p) :=
  diag hf _

theorem mixed_re (hf : Reg f p) :
    A (minusDDC f) p = κ * (dir vert (dir horiz f) p + dir iv (dir ih f) p) := by
  have he : ((1,1) : Plane) = horiz + vert := by simp [horiz,vert]
  have hs := hf.here.isSymmSndFDerivAt (by simp)
  rw [d_hessian hf,d_hessian hf]
  simp only [A,R,he,minusDDC,levi,second,smul_add,map_add,add_apply,
    κ,ih,iv,hs.eq horiz vert,hs.eq (Complex.I • horiz) (Complex.I • vert)]
  ring

theorem mixed_im (hf : Reg f p) :
    B (minusDDC f) p = κ * (dir iv (dir horiz f) p - dir vert (dir ih f) p) := by
  have he : ((1,Complex.I) : Plane) = horiz + iv := by simp [horiz,vert,iv]
  have hi : Complex.I • iv = -vert := by simp [iv,smul_smul]
  have hs := hf.here.isSymmSndFDerivAt (by simp)
  rw [d_hessian hf,d_hessian hf]
  simp only [B,J,he,minusDDC,levi,second,smul_add,hi,map_add,add_apply,
    map_neg,neg_apply,κ,ih,hs.eq horiz iv,hs.eq (Complex.I • horiz) vert]
  unfold iv
  ring

theorem Reg.dd (hf : Reg f p) (w : Plane) : Reg (fun q => minusDDC f q w) p := by
  refine ((Reg.const κ).mul (((hf.der w).der w).add
    ((hf.der (Complex.I • w)).der (Complex.I • w)))).of_eq ?_
  exact hf.near.mono fun _ h => diag h w

@[expose] def Local (C : Plane → Plane → ℝ) (p : Plane) : Prop :=
  ∃ f, Reg f p ∧ C =ᶠ[𝓝 p] minusDDC f

namespace Local

theorem near (h : Local C p) : ∀ᶠ q in 𝓝 p, Local C q := by
  obtain ⟨f,hf,he⟩ := h
  filter_upwards [hf.near,eventually_eventually_nhds.mpr he] with q hq hr
  exact ⟨f,hq,hr⟩

theorem reg (h : Local C p) (w : Plane) : Reg (fun q => C q w) p := by
  obtain ⟨f,hf,he⟩ := h
  exact (hf.dd w).of_eq (he.mono fun _ h => congrFun h w)

theorem hreg (h : Local C p) : Reg (H C) p := h.reg _
theorem vreg (h : Local C p) : Reg (Vt C) p := h.reg _

theorem areg (h : Local C p) : Reg (A C) p := by
  obtain ⟨f,hf,he⟩ := h
  refine ((Reg.const κ).mul (((hf.der horiz).der vert).add ((hf.der ih).der iv))).of_eq ?_
  filter_upwards [he,hf.near] with q hq hq'
  rw [show A C q = A (minusDDC f) q from congrArg R hq,mixed_re hq']

theorem breg (h : Local C p) : Reg (B C) p := by
  obtain ⟨f,hf,he⟩ := h
  refine ((Reg.const κ).mul (((hf.der horiz).der iv).sub ((hf.der ih).der vert))).of_eq ?_
  filter_upwards [he,hf.near] with q hq hq'
  rw [show B C q = B (minusDDC f) q from congrArg J hq,mixed_im hq']

end Local

end Curvature

end ArchimedeanHeightPairing.Elliptic
