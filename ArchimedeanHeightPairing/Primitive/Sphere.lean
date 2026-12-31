module

public import ArchimedeanHeightPairing.Primitive.Projection
public import ArchimedeanHeightPairing.Lelong.Kernel
import Mathlib.Tactic

/-!
# A positive base class on the Riemann sphere

The two logarithmic potentials differ by a harmonic logarithm on
the overlap. The local area coefficient is explicit.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace FS

open ArchimedeanHeightPairing.Sphere Lelong

@[expose] def frames : Set (Frame Base) :=
  {V | ∃ d ∈ atlas ℂ Base, V.domain = d.source ∧ V.pot = regular 1 ∘ d}

theorem lev (x v : ℂ) : levi (regular 1) x v = ‖v‖^2 * (4 / (‖x‖^2 + 1)^2) := by
  have h := dd_regular one_pos x
  rw [dd, minusDDC, kernel] at h
  have h₁ : levi (regular 1) x 1 = 4 / (‖x‖^2 + 1)^2 := by
    field_simp at h ⊢
    linarith
  have h₂ := levi_complex (regular 1) x 1 v
  rw [smul_eq_mul, mul_one, h₁] at h₂
  exact h₂

theorem overlap {x : ℂ} (hx : x ≠ 0) :
    (regular 1 ∘ Inv.inv : ℂ → ℝ) =ᶠ[𝓝 x] regular 1 - ell := by
  filter_upwards [isOpen_ne.eventually_mem hx] with z hz
  have hn := norm_ne_zero_iff.mpr hz
  simp only [Function.comp_apply,regular,square,ell,Pi.sub_apply,norm_inv]
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem atlas_levi {V : Frame Base} (h : V ∈ frames) (x : Base) (hx : x ∈ V.domain) :
    let e := chartAt ℂ x
    ContDiffAt ℝ ∞ (V.pot ∘ e.symm) (e x) ∧
    ∀ v, levi (V.pot ∘ e.symm) (e x) v = ‖v‖^2 * (4 / (‖e x‖^2 + 1)^2) := by
  dsimp only
  have hsame (d : OpenPartialHomeomorph Base ℂ) (hx : x ∈ d.source)
      (he : V.pot = regular 1 ∘ d) (hd : chartAt ℂ x = d) :
      ContDiffAt ℝ ∞ (V.pot ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ∧
        ∀ v, levi (V.pot ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v =
          ‖v‖^2 * (4 / (‖chartAt ℂ x x‖^2 + 1)^2) := by
    have heq : V.pot ∘ d.symm =ᶠ[𝓝 (d x)] regular 1 := by
      filter_upwards [d.open_target.eventually_mem (d.map_source hx)] with w hw
      simp only [he,Function.comp_apply,d.right_inv hw]
    rw [hd]
    exact ⟨(smooth_regular one_pos).contDiffAt.congr_of_eventuallyEq heq,
        fun v => (levi_congr heq v).trans (lev _ _)⟩
  obtain ⟨d,hd,he,hpot⟩ := h
  rw [he] at hx
  change d ∈ ({affineChart,invChart} : Set (OpenPartialHomeomorph Base ℂ)) at hd
  rcases hd with rfl | rfl
  · apply hsame _ hx hpot
    cases x using OnePoint.rec with
    | infty => exact False.elim (hx rfl)
    | coe _ => rfl
  cases x using OnePoint.rec with
  | infty => exact hsame _ hx hpot rfl
  | coe x =>
    have hn : x ≠ 0 := fun e => hx (congrArg (fun z : ℂ => (z : Base)) e)
    have hr := (smooth_regular one_pos).contDiffAt (x := x)
    have hu := ell_smooth hn
    rw [hpot, chartAt_coe, affineChart_coe]
    change ContDiffAt ℝ ∞ (regular 1 ∘ Inv.inv) x ∧
      ∀ v, levi (regular 1 ∘ Inv.inv) x v = _
    refine ⟨(hr.sub hu).congr_of_eventuallyEq (overlap hn),fun v => ?_⟩
    have hd := Branches.dd_sub hr hu
    have hz : minusDDC ell x 1 = 0 := minusDDC_ell (f := id) contDiffAt_id hn
    rw [hz,sub_zero,minusDDC,minusDDC] at hd
    have hh := (neg_inj.mp ((div_left_inj₀ (by positivity : (4:ℝ)*Real.pi ≠ 0)).mp hd))
    have h₁ := levi_complex (regular 1 - ell) x 1 v
    have h₂ := levi_complex (regular 1) x 1 v
    rw [levi_congr (overlap hn)]
    rw [smul_eq_mul,mul_one] at h₂
    rw [smul_eq_mul,mul_one,hh,← h₂] at h₁
    exact h₁.trans (lev x v)

theorem background : Background ℂ frames where
  cover x := by
    let d := chartAt ℂ x
    have hc : ContinuousOn (regular 1 ∘ d) d.source :=
      (smooth_regular one_pos).continuous.comp_continuousOn d.continuousOn
    exact ⟨⟨d.source,d.open_source,regular 1 ∘ d,hc⟩,
      ⟨d,chart_mem_atlas _ _,rfl,rfl⟩,mem_chart_source _ _⟩
  smooth _ h _ hx := (atlas_levi h _ hx).1
  agree _ h _ k x hx v := ((atlas_levi h x hx.1).2 v).trans
    ((atlas_levi k x hx.2).2 v).symm
  positive _ h x hx v hv := by
    rw [(atlas_levi h x hx).2]
    positivity

@[expose] def base : Form ℂ Base := MetricForm.ambient background.toLocalPotentials

theorem kahler : base.Kahler := MetricForm.kahler background

end FS

end ArchimedeanHeightPairing.Elliptic
