module

public import ArchimedeanHeightPairing.Curvature.Polarize
import Mathlib.Tactic

/-!
# The four closedness equations in a product chart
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


theorem d_H {φ : Plane → ℝ} (hf : Reg φ p) (he : C =ᶠ[𝓝 p] minusDDC φ) (u : Plane) :
    dir u (H C) p = κ * (dir u (dir horiz (dir horiz φ)) p +
      dir u (dir ih (dir ih φ)) p) := by
  have ht : H C =ᶠ[𝓝 p] fun q =>
      κ * (dir horiz (dir horiz φ) q + dir ih (dir ih φ) q) := by
    filter_upwards [he,hf.near] with q hq hq'
    rw [show H C q = H (minusDDC φ) q from congrArg (fun v => v horiz) hq,horizontal hq']
  have ha := (hf.der horiz).der horiz
  have hb := (hf.der ih).der ih
  rw [d_eq ht,d_scale (ha.add hb),d_add ha hb]

theorem d_Vt {φ : Plane → ℝ} (hf : Reg φ p) (he : C =ᶠ[𝓝 p] minusDDC φ) (u : Plane) :
    dir u (Vt C) p = κ * (dir u (dir vert (dir vert φ)) p +
      dir u (dir iv (dir iv φ)) p) := by
  have ht : Vt C =ᶠ[𝓝 p] fun q =>
      κ * (dir vert (dir vert φ) q + dir iv (dir iv φ) q) := by
    filter_upwards [he,hf.near] with q hq hq'
    rw [show Vt C q = Vt (minusDDC φ) q from congrArg (fun v => v vert) hq,vertical hq']
  have ha := (hf.der vert).der vert
  have hb := (hf.der iv).der iv
  rw [d_eq ht,d_scale (ha.add hb),d_add ha hb]

theorem d_A {φ : Plane → ℝ} (hf : Reg φ p) (he : C =ᶠ[𝓝 p] minusDDC φ) (u : Plane) :
    dir u (A C) p = κ * (dir u (dir vert (dir horiz φ)) p +
      dir u (dir iv (dir ih φ)) p) := by
  have ht : A C =ᶠ[𝓝 p] fun q =>
      κ * (dir vert (dir horiz φ) q + dir iv (dir ih φ) q) := by
    filter_upwards [he,hf.near] with q hq hq'
    rw [show A C q = A (minusDDC φ) q from congrArg R hq,mixed_re hq']
  have ha := (hf.der horiz).der vert
  have hb := (hf.der ih).der iv
  rw [d_eq ht,d_scale (ha.add hb),d_add ha hb]

theorem d_B {φ : Plane → ℝ} (hf : Reg φ p) (he : C =ᶠ[𝓝 p] minusDDC φ) (u : Plane) :
    dir u (B C) p = κ * (dir u (dir iv (dir horiz φ)) p -
      dir u (dir vert (dir ih φ)) p) := by
  have ht : B C =ᶠ[𝓝 p] fun q =>
      κ * (dir iv (dir horiz φ) q - dir vert (dir ih φ) q) := by
    filter_upwards [he,hf.near] with q hq hq'
    rw [show B C q = B (minusDDC φ) q from congrArg J hq,mixed_im hq']
  have ha := (hf.der horiz).der iv
  have hb := (hf.der ih).der vert
  rw [d_eq ht,d_scale (ha.sub hb),d_sub ha hb]

namespace Local

theorem vx (h : Local C p) :
    dir horiz (Vt C) p = dir vert (A C) p + dir iv (B C) p := by
  obtain ⟨φ,hf,he⟩ := h
  rw [d_Vt hf he,d_A hf he,d_B hf he,commute (hf.der vert) horiz vert,
    commute (hf.der iv) horiz iv,swap hf vert horiz vert,swap hf iv horiz iv,
    commute (hf.der ih) vert iv]
  ring

theorem vy (h : Local C p) :
    dir ih (Vt C) p = dir iv (A C) p - dir vert (B C) p := by
  obtain ⟨φ,hf,he⟩ := h
  rw [d_Vt hf he,d_A hf he,d_B hf he,commute (hf.der vert) ih vert,
    commute (hf.der iv) ih iv,swap hf vert ih vert,swap hf iv ih iv,
    commute (hf.der horiz) vert iv]
  ring

theorem hu (h : Local C p) :
    dir vert (H C) p = dir horiz (A C) p - dir ih (B C) p := by
  obtain ⟨φ,hf,he⟩ := h
  rw [d_H hf he,d_A hf he,d_B hf he,commute (hf.der horiz) vert horiz,
    commute (hf.der ih) vert ih,commute (hf.der ih) horiz iv,
    commute (hf.der horiz) ih iv,swap hf iv horiz ih]
  ring

theorem hv (h : Local C p) :
    dir iv (H C) p = dir ih (A C) p + dir horiz (B C) p := by
  obtain ⟨φ,hf,he⟩ := h
  rw [d_H hf he,d_A hf he,d_B hf he,commute (hf.der horiz) iv horiz,
    commute (hf.der ih) iv ih,commute (hf.der ih) horiz vert,
    commute (hf.der horiz) ih vert,swap hf vert horiz ih]
  ring

theorem laplace (h : Local C p) :
    dir horiz (dir horiz (Vt C)) p + dir ih (dir ih (Vt C)) p =
    dir vert (dir vert (H C)) p + dir iv (dir iv (H C)) p := by
  have ex : dir horiz (Vt C) =ᶠ[𝓝 p] fun q => dir vert (A C) q + dir iv (B C) q :=
    h.near.mono fun _ hq => hq.vx
  have ey : dir ih (Vt C) =ᶠ[𝓝 p] fun q => dir iv (A C) q - dir vert (B C) q :=
    h.near.mono fun _ hq => hq.vy
  have eu : dir vert (H C) =ᶠ[𝓝 p] fun q => dir horiz (A C) q - dir ih (B C) q :=
    h.near.mono fun _ hq => hq.hu
  have ev : dir iv (H C) =ᶠ[𝓝 p] fun q => dir ih (A C) q + dir horiz (B C) q :=
    h.near.mono fun _ hq => hq.hv
  rw [d_eq ex,d_eq ey,d_eq eu,d_eq ev,d_add (h.areg.der vert) (h.breg.der iv),
    d_sub (h.areg.der iv) (h.breg.der vert),d_sub (h.areg.der horiz) (h.breg.der ih),
    d_add (h.areg.der ih) (h.breg.der horiz),commute h.areg horiz vert,
    commute h.areg ih iv,commute h.breg horiz iv,commute h.breg ih vert]
  ring

end Local

end Curvature

end ArchimedeanHeightPairing.Elliptic
