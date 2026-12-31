module

public import ArchimedeanHeightPairing.SemiFlat.Average
public import ArchimedeanHeightPairing.SemiFlat.Parameter
import Mathlib.Tactic

/-!
# Horizontal sections and differentiation of their Haar average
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


@[expose] def path (C : Patch F) (w : ℂ) (s : ℂ) := point C s w

@[expose] def plane (C : Patch F) (w : ℂ) (s : ℂ) : Plane := (s,lin (C.τ s) w)

@[expose] def slope (C : Patch F) (s w : ℂ) := deriv C.τ s * w.im

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem plane_hol (hs : s ∈ C.U) (w : ℂ) : ContDiffAt ℂ ω (plane C w) s :=
  contDiffAt_id.prodMk (contDiffAt_const.add ((C.analytic _ hs).contDiffAt.mul contDiffAt_const))

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem plane_der (hs : s ∈ C.U) (w : ℂ) :
    HasDerivAt (plane C w) ((1,slope C s w) : Plane) s :=
  (hasDerivAt_id' s).prodMk (((C.analytic _ hs).differentiableAt.hasDerivAt.mul_const
    (w.im : ℂ)).const_add (w.re : ℂ))

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem path_hol (hs : s ∈ C.U) (w : ℂ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω (path C w) s :=
  (C.hol _ hs _).comp (f := plane C w) s (plane_hol hs w).contMDiffAt

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem path_base (hs : s ∈ C.U) (w : ℂ) :
    F.π ∘ path C w =ᶠ[𝓝 s] (fun z : ℂ => (z : Base)) := by
  filter_upwards [C.isOpen.eventually_mem hs] with z hz
  exact C.base _ hz _

@[expose] def read (C : Patch F) (f : X → ℝ) (p : Plane) := f (point C p.1 p.2)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem read_reg (hs : s ∈ C.U) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (w : ℂ) :
    Reg (read C f) (s,w) := by
  filter_upwards [(continuousAt_fst (p := (s,w))).eventually (C.isOpen.eventually_mem hs)]
      with p hp
  have ht : ContDiffAt ℝ ∞ (fun q : Plane => C.τ q.1) p :=
    (((C.analytic _ hp).contDiffAt (n := ∞)).restrict_scalars ℝ).comp
      p contDiffAt_fst
  have hL : ContDiffAt ℝ ∞ (fun q : Plane => lin (C.τ q.1) q.2) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd)).add
      (ht.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd)))
  have hu := ((hf _).comp _ (hol_smooth (C.hol _ hp (lin (C.τ p.1) p.2)))).contDiffAt
  exact hu.comp (f := fun q : Plane => (q.1,lin (C.τ q.1) q.2)) p (contDiffAt_fst.prodMk hL)

theorem haar_derivative (hs : s ∈ C.U) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    ContDiffAt ℝ ∞ (haar C f) s ∧
    dd (haar C f) s = mean (fun w => (Form.dd hf).pull (path C w) s 1) := by
  have he : haar C f = avg box (read C f) := funext fun _ => mean_box _
  have hr := fun w (_ : w ∈ box) => read_reg hs hf w
  rw [he,avg_dd compact_box hr,mean_box]
  refine ⟨avg_smooth compact_box hr,?_⟩
  apply setIntegral_congr_fun compact_box.measurableSet
  intro w _
  have ha : ContDiffAt ℂ ω (fun z : ℂ => (z,w)) s := contDiffAt_id.prodMk contDiffAt_const
  have hd := minusDDC_comp (p := fun z => (z,w)) (read_reg hs hf w).here ha 1
  rw [fderiv_apply_one_eq_deriv,((hasDerivAt_id' s).prodMk (hasDerivAt_const s w)).deriv] at hd
  dsimp only
  rw [Form.dd_pull hf (path_hol hs w)]
  exact hd.symm

end ArchimedeanHeightPairing.SemiFlat
