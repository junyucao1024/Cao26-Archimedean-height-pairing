module

public import ArchimedeanHeightPairing.SemiFlat.Section
import Mathlib.Tactic

/-!
# The shear of translation in the Betti frame
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti


@[expose] def sample (C : Patch F) (Ω : Form E X) (s v w : ℂ) :=
  Ω.pull C.p (plane C w s) (1,slope C s w + v)

theorem sample_cont (hs : s ∈ C.U) (Ω : Form E X) (v : ℂ) : Continuous (sample C Ω s v) := by
  rw [continuous_iff_continuousAt]
  intro w
  let g (z : ℂ) : Plane × Plane := (plane C z s,(1,slope C s z + v))
  have hg : Continuous g := (continuous_const.prodMk (lin _).continuous).prodMk
    (continuous_const.prodMk ((continuous_const.mul Complex.continuous_im.ofReal).add
      continuous_const))
  exact (Ω.pull_smooth (C.hol s hs (lin (C.τ s) w)) (1,slope C s w + v)).continuousAt.comp
    (f := g) hg.continuousAt

theorem sample_path (hs : s ∈ C.U) (Ω : Form E X) (w : ℂ) :
    Ω.pull (path C w) s 1 = sample C Ω s 0 w := by
  change Ω.pull (C.p ∘ plane C w) s 1 = _
  rw [Ω.pull_comp (plane_hol hs w) (C.hol _ hs _),fderiv_apply_one_eq_deriv,
    (plane_der hs w).deriv,sample,add_zero]

/-- A section with a specified vertical velocity at the chosen point. -/
@[expose] def probe (C : Patch F) (s v w : ℂ) (x : ℂ) : Plane :=
  (x,lin (C.τ x) w + (x - s) * v)

theorem sample_probe (hs : s ∈ C.U) (Ω : Form E X) (v w : ℂ) :
    sample C Ω s v w = Ω.pull (C.p ∘ probe C s v w) s 1 := by
  have ha : ContDiffAt ℂ ω (probe C s v w) s :=
    contDiffAt_id.prodMk (((plane_hol hs w).snd).add
      ((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const))
  have hd := (hasDerivAt_id' s).prodMk ((((C.analytic _ hs).differentiableAt.hasDerivAt.mul_const
    (w.im : ℂ)).const_add (w.re : ℂ)).add
    (((hasDerivAt_id' s).sub_const s).mul_const v))
  have he : probe C s v w s = plane C w s := by simp [probe,plane]
  have hu : HasDerivAt (probe C s v w) (1,slope C s w + 1 * v) s := hd
  rw [Ω.pull_comp ha (C.hol _ hs _),he,fderiv_apply_one_eq_deriv,hu.deriv,one_mul]
  rfl

theorem sample_period (hs : s ∈ C.U) (Ω : Form E X) (v w : ℂ) (m n : ℤ) :
    sample C Ω s v (m + n * Complex.I + w) = sample C Ω s v w := by
  rw [sample_probe hs,sample_probe hs]
  apply Ω.pull_congr
  filter_upwards [C.isOpen.eventually_mem hs] with x hx
  apply (C.periods _ hx _ _).mpr
  refine ⟨m,n,?_⟩
  rw [map_add,lin_int]
  ring

theorem transported (hs : s ∈ C.U) (ht : C.Translation P t) (Ω : Form E X) (n : ℕ) (w : ℂ) :
    (P.transport n Ω).pull (path C w) s 1 =
      sample C Ω s (n * shear C.τ t s) (betti (C.τ s) (n * t s) + w) := by
  let g (x : ℂ) := (x,lin (C.τ x) w + n * t x)
  have he : P.e^[n] ∘ path C w =ᶠ[𝓝 s] C.p ∘ g := by
    filter_upwards [C.isOpen.eventually_mem hs] with x hx
    exact ht.iter hx (lin (C.τ x) w) n
  have hd : HasDerivAt g (1,slope C s w + n * deriv t s) s :=
    (hasDerivAt_id' s).prodMk ((((C.analytic _ hs).differentiableAt.hasDerivAt.mul_const
    (w.im : ℂ)).const_add (w.re : ℂ)).add
      ((ht.1 _ hs).differentiableAt.hasDerivAt.const_mul (n : ℂ)))
  have ha : ContDiffAt ℂ ω g s := contDiffAt_id.prodMk
    ((plane_hol hs w).snd.add (contDiffAt_const.mul (ht.1 _ hs).contDiffAt))
  have hx : g s = plane C (betti (C.τ s) (n * t s) + w) s := by
    simp only [g,plane,map_add,lin_betti (C.upper _ hs),add_comm]
  have hv : slope C s w + n * deriv t s =
      slope C s (betti (C.τ s) (n * t s) + w) + n * shear C.τ t s := by
    simp [slope,betti,shear,y]
    ring
  rw [P.transport_pull n (path_hol hs w),Ω.pull_congr he,Ω.pull_comp ha (C.hol _ hs _),
    fderiv_apply_one_eq_deriv,hd.deriv,hx,hv]
  rfl

theorem mean_transport (hs : s ∈ C.U) (ht : C.Translation P t) (Ω : Form E X) (n : ℕ) :
    mean (fun w => (P.transport n Ω).pull (path C w) s 1) =
      mean (sample C Ω s (n * shear C.τ t s)) := by
  simp_rw [transported hs ht Ω n]
  exact mean_shift _ (sample_period hs Ω _) _

end ArchimedeanHeightPairing.SemiFlat
