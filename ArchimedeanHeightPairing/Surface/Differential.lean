module

public import ArchimedeanHeightPairing.Fibre.Disc
public import ArchimedeanHeightPairing.Surface.Chart
import Mathlib.Tactic

/-!
# Local representatives of forms on a modification

A disc computes the coefficient of a form with respect to standard area.
The regularity used here is local along the central fibre. It allows
the curvature of a logarithm to be filled in by a smooth local primitive
after removing its logarithmic factors.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

abbrev DiscForm (Y : Type*) := (ℂ → Y) → ℂ → ℝ

namespace DiscForm

/-- Evaluation on a reparametrized disc acquires the squared derivative. -/
structure RegularAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (F : DiscForm Y) (x : Y) : Prop where
  smooth : ∀ {p : ℂ → Y} {z : ℂ}, p z = x → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p z →
    ContDiffAt ℝ ∞ (F p) z
  congr : ∀ {p q : ℂ → Y} {z : ℂ}, p z = x → p =ᶠ[𝓝 z] q → F p z = F q z
  comp : ∀ {p : ℂ → Y} {u : ℂ → ℂ} {z : ℂ}, p (u z) = x →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p (u z) → ContDiffAt ℂ ω u z →
      F (p ∘ u) z = ‖fderiv ℂ u z 1‖ ^ 2 * F p (u z)

/-- Smooth dependence on the first jet in a surface chart. -/
structure SmoothAt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (F : DiscForm Y) (x : Y) : Prop extends RegularAt B F x where
  plane : ∀ {p : Plane → Y} {z : Plane}, p z = x → ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, B) ω p z →
    ∃ H : Plane × Plane → ℝ, (∀ v, ContDiffAt ℝ ∞ H (z, v)) ∧
      ∀ᶠ w in 𝓝 z, ∀ (u : ℂ → Plane) (a : ℂ), u a = w → ContDiffAt ℂ ω u a →
        F (p ∘ u) a = H (w, fderiv ℂ u a 1)

variable {F G : DiscForm Y}

theorem RegularAt.sub (h : RegularAt B F x) (h' : RegularAt B G x) :
    RegularAt B (F - G) x where
  smooth e hp := (h.smooth e hp).sub (h'.smooth e hp)
  congr e he := congrArg₂ (· - ·) (h.congr e he) (h'.congr e he)
  comp e hp hu := by simp only [Pi.sub_apply, h.comp e hp hu, h'.comp e hp hu, mul_sub]

theorem SmoothAt.sub (h : SmoothAt B F x) (h' : SmoothAt B G x) :
    SmoothAt B (F - G) x where
  toRegularAt := h.toRegularAt.sub h'.toRegularAt
  plane e hp := by
    obtain ⟨f, hf, hh⟩ := h.plane e hp
    obtain ⟨g, hg, hi⟩ := h'.plane e hp
    refine ⟨f - g, fun v => (hf v).sub (hg v), ?_⟩
    filter_upwards [hh, hi] with w hw hw' u a he hu
    exact congrArg₂ (· - ·) (hw u a he hu) (hw' u a he hu)

@[expose] def pull {X : Type*} (f : X → Y) (F : DiscForm Y) : DiscForm X :=
  fun q => F (f ∘ q)

theorem RegularAt.pull {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace X] [ChartedSpace A X] {f : X → Y} {y : X}
    (h : RegularAt B F (f y)) (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, B) ω f y) :
    RegularAt A (DiscForm.pull f F) y where
  smooth e hp := h.smooth (congrArg f e) (hf.comp_of_eq hp e)
  congr e he := h.congr (congrArg f e) (he.fun_comp f)
  comp e hp hu := h.comp (congrArg f e) (hf.comp_of_eq hp e) hu

theorem SmoothAt.pull {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace X] [ChartedSpace A X] {f : X → Y} {y : X}
    (h : SmoothAt B F (f y)) (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, B) ω f y) :
    SmoothAt A (DiscForm.pull f F) y where
  toRegularAt := h.toRegularAt.pull hf
  plane e hp := h.plane (congrArg f e) (hf.comp_of_eq hp e)

variable [IsManifold 𝓘(ℂ, B) ω Y]

/-- The coefficient of the pullback of the given ambient form. -/
@[expose] def ofForm (α : Form B Y) : DiscForm Y := fun q z => α.pull q z 1

theorem ofForm_smooth (α : Form B Y) (x : Y) : SmoothAt B (ofForm α) x where
  smooth _ hp := α.pull_fixed hp _
  congr _ he := α.pull_congr he _
  comp := by
    intro p u z _ hp hu
    rw [ofForm, α.pull_comp hu hp]
    simpa only [smul_eq_mul, mul_one] using! α.pull_smul p (u z) 1 (fderiv ℂ u z 1)
  plane := by
    intro p z _ hp
    refine ⟨fun v => α.pull p v.1 v.2, α.pull_smooth hp, ?_⟩
    filter_upwards [holomorphic_near hp] with w hw u a he hu
    subst w
    exact α.pull_comp hu hw _

/-- A local potential has the sign convention of the paper. -/
@[expose] def dd (f : Y → ℝ) : DiscForm Y := fun q z => minusDDC (f ∘ q) z 1

omit [TopologicalSpace Y] in
theorem dd_congr {f g : Y → ℝ} {q : ℂ → Y} {z : ℂ} (he : f ∘ q =ᶠ[𝓝 z] g ∘ q) :
    dd f q z = dd g q z := minusDDC_congr he _

theorem dd_smooth {f : Y → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f y) : SmoothAt B (dd f) x := by
  have hpull {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] {p : A → Y} {z : A}
      (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, B) ω p z) (hf : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f (p z)) :
      ContDiffAt ℝ ∞ (f ∘ p) z := by
    let e := chartAt B (p z)
    have he : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ e.symm (e (p z)) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds
        (e.map_source (mem_chart_source _ _)))
    have hq := ((Background.analytic_coord hp).of_le (m := ∞) (by simp)).restrict_scalars ℝ
    exact (((hf.comp_of_eq he (e.left_inv (mem_chart_source _ _))).contDiffAt).comp z hq
      ).congr_of_eventuallyEq (Background.coord_eq hp.continuousAt f)
  constructor
  · constructor
    · intro p z e hp
      subst x
      exact (levi_smooth (hpull hp h.self_of_nhds) 1).neg.div_const _
    · intro p q z _ he
      exact minusDDC_congr (he.fun_comp f) _
    · intro p u z e hp hu
      subst x
      change minusDDC ((f ∘ p) ∘ u) z 1 = _ * minusDDC (f ∘ p) (u z) 1
      rw [minusDDC_comp (hpull hp h.self_of_nhds) hu, minusDDC, minusDDC]
      have he := levi_complex (f ∘ p) (u z) 1 (fderiv ℂ u z 1)
      rw [smul_eq_mul, mul_one] at he
      rw [he]
      ring
  · intro p z e hp
    subst x
    refine ⟨fun q => minusDDC (f ∘ p) q.1 q.2, ?_, ?_⟩
    · intro v
      have h₂ := ((hpull hp h.self_of_nhds).fderiv_right (m := ∞)
        (by simp)).fderiv_right (m := ∞) (by simp)
      have hl := h₂.comp (f := Prod.fst) (z, v) contDiffAt_fst
      have hi : ContDiffAt ℝ ∞ (fun q : Plane × Plane => Complex.I • q.2) (z, v) :=
        contDiffAt_snd.const_smul Complex.I
      have h₁ : ContDiffAt ℝ ∞ (fun q : Plane × Plane => q.2) (z, v) := contDiffAt_snd
      exact (((hl.clm_apply h₁).clm_apply h₁).add
        ((hl.clm_apply hi).clm_apply hi)).neg.div_const _
    · filter_upwards [holomorphic_near hp, hp.continuousAt.eventually h] with w hw hw' u a e hu
      subst w
      exact minusDDC_comp (hpull hw hw') hu _

end DiscForm
end ArchimedeanHeightPairing
