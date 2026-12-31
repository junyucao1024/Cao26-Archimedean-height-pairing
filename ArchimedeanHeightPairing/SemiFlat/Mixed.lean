module

public import ArchimedeanHeightPairing.SemiFlat.Cylinder
public import ArchimedeanHeightPairing.SemiFlat.Limit
public import Mathlib.Analysis.Complex.Conformal
import Mathlib.Tactic

/-!
# The mixed part of a vertically trivial closed form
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

variable {T : Plane → Plane → ℝ} {p : Plane} {u v : Plane → ℝ}


/-- The mixed coefficient is holomorphic in the vertical coordinate when
the entire vertical coefficient vanishes as a germ on the surface. -/
@[expose] def mixedCoefficient (T : Plane → Plane → ℝ) (s z : ℂ) :=
  (A T (s,z) : ℂ) - Complex.I • (B T (s,z) : ℂ)

theorem coefficient_hol (h : Local T (s,z))
    (hz : Vt T =ᶠ[𝓝 (s,z)] fun _ => 0) :
    DifferentiableAt ℂ (mixedCoefficient T s) z := by
  have h₁ : dir vert (A T) (s,z) + dir iv (B T) (s,z) = 0 := by
    rw [← h.vx,d_eq hz]
    simp [dir]
  have h₂ : dir iv (A T) (s,z) - dir vert (B T) (s,z) = 0 := by
    rw [← h.vy,d_eq hz]
    simp [dir]
  have hr (w : Plane → ℝ) (hw : Reg w (s,z)) :
      HasFDerivAt (𝕜 := ℝ) (fun r : ℂ => (w (s,r):ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun r => w (s,r)) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((hw.here.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt
  have hd := (hr _ h.areg).sub ((hr _ h.breg).const_smul Complex.I)
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd.differentiableAt,?_⟩
  rw [show fderiv ℝ (mixedCoefficient T s) z = _ from hd.fderiv]
  have he {w : Plane → ℝ} (hw : Reg w (s,z)) (v : ℂ) :
      fderiv ℝ (fun r => w (s,r)) z v = dir (0,v) w (s,z) := slice_v hw v
  simp only [sub_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    smul_eq_mul,he h.areg,he h.breg]
  rw [show (0,Complex.I) = iv by simp [iv,vert],show (0,1) = vert from rfl]
  apply Complex.ext <;> simp <;> linarith

theorem grid_pair (m n : ℤ) : ∃ l : Grid, l.val = m + n * Complex.I := by
  have hm (j : Fin 2) : Complex.basisOneI j ∈ Grid :=
    Submodule.subset_span (mem_range_self j)
  exact ⟨m • (⟨_,hm 0⟩ : Grid) + n • (⟨_,hm 1⟩ : Grid),by
    simp [Complex.coe_basisOneI]⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem coefficient_constant (hs : s ∈ C.U) (h : ∀ z, Local T (s,z))
    (hz : ∀ z, Vt T =ᶠ[𝓝 (s,z)] fun _ => 0) (hd : Descends C.τ T s)
    (z w : ℂ) : A T (s,z) = A T (s,w) ∧ B T (s,z) = B T (s,w) := by
  have hh : Differentiable ℂ (mixedCoefficient T s) := fun z => coefficient_hol (h z) (hz z)
  have he (z w : ℂ) (he : C.fibre s z = C.fibre s w) :
      mixedCoefficient T s z = mixedCoefficient T s w := by
    obtain ⟨m,n,hm⟩ := (C.periods s hs z w).mp he
    obtain ⟨l,hl⟩ := grid_pair m n
    have hv : deck C.τ l (s,w) = (s,z) := by
      rw [deck,Symplectic.shift,period,hl,lin_int,← hm,add_sub_cancel]
    have hg := hd w l
    rw [hv] at hg
    obtain ⟨_,hr,hi⟩ := (h z).quadratic.change (deriv (period C.τ l) s)
    have h₀ : T (s,z) vert = 0 := (hz z).eq_of_nhds
    simp only [hg,h₀,mul_zero,add_zero] at hr hi
    simp only [mixedCoefficient,A,B,hr,hi]
  have e := hh.apply_eq_apply_of_bounded (C.bounded hs hh.continuous he) z w
  exact ⟨by simpa [mixedCoefficient] using congrArg Complex.re e,
    by simpa [mixedCoefficient] using congrArg Complex.im e⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem deck_equal (hs : s ∈ C.U) (z : ℂ) (l : Grid) :
    C.p (deck C.τ l (s,z)) = C.p (s,z) := by
  obtain ⟨m,n,he⟩ := grid_int l
  apply (C.periods _ hs (z + period C.τ l s) z).mpr
  exact ⟨m,n,by rw [period,he,lin_int,add_sub_cancel_left]⟩

theorem closed_lift (hs : s ∈ C.U) (hα : α.Closed) (z : ℂ) :
    Local (α.pull C.p) (s,z) := by
  obtain ⟨g,hg⟩ := hα (C.p (s,z))
  have hm := (C.hol _ hs z).continuousAt.tendsto.eventually hg
  have hh : ∀ᶠ q : Plane in 𝓝 (s,z), ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω C.p q :=
    germ ((C.isOpen.eventually_mem hs).mono (fun _ ht => C.hol _ ht))
  refine ⟨g ∘ C.p,?_,?_⟩
  · filter_upwards [hm,hh] with q h h'
    exact (h.1.comp _ (hol_smooth h')).contDiffAt
  filter_upwards [hm,hh] with q h h'
  exact funext (test_vector h' h.1 h.2)

theorem descends (hs : s ∈ C.U) (α : Form E X) : Descends C.τ (α.pull C.p) s := by
  intro z l
  have he : C.p ∘ deck C.τ l =ᶠ[𝓝 (s,z)] C.p := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem hs)] with q h
    exact deck_equal h _ _
  have ha := C.analytic _ hs
  have hq : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω C.p (deck C.τ l (s,z)) := C.hol s hs _
  funext v
  rw [← α.pull_congr he,α.pull_comp (deck_hol (p := (s,z)) ha l) hq,deck_der (p := (s,z)) ha]
  rfl

end ArchimedeanHeightPairing.SemiFlat
