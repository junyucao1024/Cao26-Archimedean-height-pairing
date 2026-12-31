module

public import ArchimedeanHeightPairing.Hodge.Group
public import ArchimedeanHeightPairing.Dynamics.Normalized
public import ArchimedeanHeightPairing.Vertical.Independent
import Mathlib.Tactic

/-!
# Closed forms and local potentials

Closedness of a smooth real (1,1)-form is expressed by local potentials
on the surface. The equality of Hermitian forms is tested in every
holomorphic disc and does not depend on a choice of chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Form

@[expose] def Closed (α : Form E X) : Prop :=
  ∀ x, ∃ g : X → ℝ, ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g y ∧
    ∀ (p : ℂ → X) z, p z = y → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z →
      α.pull p z 1 = minusDDC (g ∘ p) z 1

@[expose] def Positive (α : Form E X) : Prop :=
  ∀ x (v : TangentSpace 𝓘(ℂ, E) x), v ≠ 0 → 0 < α.eval ⟨x,v⟩

@[expose] def Kahler (α : Form E X) : Prop := Closed α ∧ Positive α

theorem closed_dd (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : Closed (dd hf) :=
  fun _ => ⟨f, Eventually.of_forall fun y => ⟨hf y,fun _ _ _ hp => dd_pull hf hp 1⟩⟩

theorem Closed.sub (ha : Closed α) (hb : Closed β) : Closed (α - β) := by
  intro x
  obtain ⟨g,hg⟩ := ha x
  obtain ⟨h,hh⟩ := hb x
  refine ⟨g-h,?_⟩
  filter_upwards [hg,hh] with y hy hy'
  refine ⟨hy.1.sub hy'.1,fun p z e hp => ?_⟩
  change (α - β).eval _ = minusDDC ((g ∘ p) - (h ∘ p)) z 1
  rw [sub_eval, Branches.dd_sub (hy.1.comp_of_eq (hol_smooth hp) e).contDiffAt
    (hy'.1.comp_of_eq (hol_smooth hp) e).contDiffAt]
  exact congrArg₂ (· - ·) (hy.2 _ _ e hp) (hy'.2 _ _ e hp)

theorem Closed.scale (ha : Closed α) (r : ℝ) : Closed (r • α) := by
  intro x
  obtain ⟨g,hg⟩ := ha x
  refine ⟨fun x => r * g x,?_⟩
  filter_upwards [hg] with y hy
  refine ⟨contMDiffAt_const.mul hy.1,fun p z e hp => ?_⟩
  exact (congrArg (r * ·) (hy.2 _ _ e hp)).trans
    (minusDDC_mul (hy.1.comp_of_eq (hol_smooth hp) e).contDiffAt r).symm

theorem Closed.pullback {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace Y] [ChartedSpace A Y] [IsManifold 𝓘(ℂ, A) ω Y]
    {q : Y → X} (ha : Closed α) (hq : ContMDiff 𝓘(ℂ, A) 𝓘(ℂ, E) ω q) :
    Closed (Form.pullback hq α) := by
  intro x
  obtain ⟨g,hg⟩ := ha (q x)
  refine ⟨g ∘ q,?_⟩
  filter_upwards [(hq x).continuousAt.eventually hg] with y hy
  refine ⟨hy.1.comp y (hol_smooth (hq y)),fun p z e hp => ?_⟩
  rw [pullback_apply hq α hp]
  exact hy.2 _ _ (congrArg q e) ((hq _).comp z hp)

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem Closed.push (ha : Closed α) (P : Over E π) : Closed (P.push α) :=
  ha.pullback P.hol

end Form

namespace MetricForm

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {S : Set (Frame X)}

theorem closed (a : LocalPotentials E S) : (ambient a).Closed := by
  intro x
  obtain ⟨V,hv,hx⟩ := a.cover x
  refine ⟨fun y => -(2 * Real.pi) * V.pot y,?_⟩
  filter_upwards [V.isOpen.eventually_mem hx] with y hy
  have hs := (potential a hv hy).self
  refine ⟨contMDiffAt_const.mul hs,fun p z e hp => ?_⟩
  have h := param a hp hv (show p z ∈ V.domain from e ▸ hy) 1
  refine h.trans ((Eq.trans ?_ (minusDDC_mul
    (hs.comp_of_eq (hol_smooth hp) e).contDiffAt (-(2 * Real.pi))).symm))
  unfold minusDDC
  have := Real.pi_pos
  field_simp
  ring

end MetricForm
end ArchimedeanHeightPairing
