module

public import ArchimedeanHeightPairing.Primitive.Liouville
import Mathlib.Tactic

/-!
# Commuting directional derivatives near a regular fibre

The identities are local. A function defined by coordinates can be
used without a smooth extension to the boundary of its domain.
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


@[expose] def Reg (f : Plane → ℝ) (p : Plane) := ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q

namespace Reg

theorem here (hf : Reg f p) : ContDiffAt ℝ ∞ f p := hf.self_of_nhds

theorem near (hf : Reg f p) : ∀ᶠ q in 𝓝 p, Reg f q := eventually_eventually_nhds.mpr hf

theorem of_eq (hf : Reg f p) (he : g =ᶠ[𝓝 p] f) : Reg g p := by
  filter_upwards [hf,eventually_eventually_nhds.mpr he] with q h h'
  exact h.congr_of_eventuallyEq h'

theorem const (c : ℝ) : Reg (fun _ => c) p := Eventually.of_forall fun _ => contDiffAt_const

theorem add (hf : Reg f p) (hg : Reg g p) : Reg (fun q => f q + g q) p :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem sub (hf : Reg f p) (hg : Reg g p) : Reg (fun q => f q - g q) p :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem mul (hf : Reg f p) (hg : Reg g p) : Reg (fun q => f q * g q) p :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem der (hf : Reg f p) (v : Plane) : Reg (dir v f) p :=
  hf.mono fun _ h => (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem diff (hf : Reg f p) : HasFDerivAt f (fderiv ℝ f p) p :=
  (hf.here.differentiableAt (by simp)).hasFDerivAt

end Reg

theorem d_eq (he : f =ᶠ[𝓝 p] g) (u : Plane) : dir u f p = dir u g p :=
  congrArg (fun L : Plane →L[ℝ] ℝ => L u) he.fderiv_eq

theorem d_germ (he : f =ᶠ[𝓝 p] g) (u : Plane) : dir u f =ᶠ[𝓝 p] dir u g :=
  (eventually_eventually_nhds.mpr he).mono fun _ h => d_eq h u

theorem d_add (hf : Reg f p) (hg : Reg g p) (u : Plane) :
    dir u (fun q => f q + g q) p = dir u f p + dir u g p := by
  change fderiv ℝ (f + g) p u = _
  rw [(hf.diff.add hg.diff).fderiv]
  rfl

theorem d_sub (hf : Reg f p) (hg : Reg g p) (u : Plane) :
    dir u (fun q => f q - g q) p = dir u f p - dir u g p := by
  change fderiv ℝ (f - g) p u = _
  rw [(hf.diff.sub hg.diff).fderiv]
  rfl

theorem d_mul (hf : Reg f p) (hg : Reg g p) (u : Plane) :
    dir u (fun q => f q * g q) p = f p * dir u g p + g p * dir u f p := by
  change fderiv ℝ (f * g) p u = _
  rw [(hf.diff.mul hg.diff).fderiv]
  rfl

theorem d_scale (hf : Reg f p) (c : ℝ) (u : Plane) :
    dir u (fun q => c * f q) p = c * dir u f p := by
  unfold dir
  rw [(hf.diff.const_mul c).fderiv]
  rfl

theorem dd_mul (hf : Reg f p) (hg : Reg g p) (u : Plane) :
    dir u (dir u (fun q => f q * g q)) p = f p * dir u (dir u g) p +
      2 * dir u f p * dir u g p + g p * dir u (dir u f) p := by
  have he : dir u (fun q => f q * g q) =ᶠ[𝓝 p]
      fun q => f q * dir u g q + g q * dir u f q :=
    (hf.near.and hg.near).mono fun _ h => d_mul h.1 h.2 u
  rw [d_eq he,d_add (hf.mul (hg.der u)) (hg.mul (hf.der u)),d_mul hf (hg.der u),
    d_mul hg (hf.der u)]
  ring

theorem d_hessian (hf : Reg f p) (u v : Plane) :
    dir u (dir v f) p = fderiv ℝ (fderiv ℝ f) p u v := by
  have hd := (hf.here.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  rw [dir, show fderiv ℝ (dir v f) p = _ from he.fderiv]
  simp

theorem commute (hf : Reg f p) (u v : Plane) :
    dir u (dir v f) p = dir v (dir u f) p := by
  rw [d_hessian hf,d_hessian hf]
  exact (hf.here.isSymmSndFDerivAt (by simp)).eq _ _

theorem swap (hf : Reg f p) (u v w : Plane) :
    dir u (dir v (dir w f)) p = dir u (dir w (dir v f)) p :=
  d_eq (hf.near.mono fun _ h => commute h v w) u

end Curvature

end ArchimedeanHeightPairing.Elliptic
