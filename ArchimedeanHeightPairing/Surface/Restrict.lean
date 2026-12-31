module

public import ArchimedeanHeightPairing.Surface.Inverse
public import ArchimedeanHeightPairing.Fibre.Reparam
public import ArchimedeanHeightPairing.Bridge.Curvature
import Mathlib.Tactic

/-!
# Forms on a modification measured on the original fibre

On a punctured fibre there is a unique trace of a smooth form against
the original Kähler metric. A uniform supremum bound is used only
for forms coming from downstairs. The other traces will be controlled
by integration of their absolute values.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

@[expose] def Admissible (t s : ℂ) := s ≠ 0 ∧ s + t ≠ 0 ∧ ‖s + t‖ < 1

theorem admissible_near (ht : ‖t‖ < 1) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Admissible t s :=
  Resolution.punctured t ht

namespace Resolution

variable (R : Resolution B Y D t)

@[expose] def Traces (s : ℂ) (F : DiscForm Y) (a : level D.π (s + t) → ℝ) : Prop :=
  ∀ (q : ℂ → level D.π (s + t)) (z : ℂ), Disc E q z →
    ∀ V ∈ D.frames, (q z).val ∈ V.domain →
      areaFactor V q z * a (q z) = F (R.up s ∘ q) z

@[expose] def den (s : ℂ) (F : DiscForm Y) : level D.π (s + t) → ℝ :=
  Classical.epsilon (R.Traces s F)

variable {R} {F J : DiscForm Y} {a b : level D.π (s + t) → ℝ}
    {q : ℂ → level D.π (s + t)} {z : ℂ} {V : Snc.Frame X}

theorem Traces.add (h : R.Traces s F a) (h' : R.Traces s J b) :
    R.Traces s (F + J) (a + b) := by
  intro q z hq V hv hx
  simp only [Pi.add_apply, mul_add, h q z hq V hv hx, h' q z hq V hv hx]

theorem Traces.sub (h : R.Traces s F a) (h' : R.Traces s J b) :
    R.Traces s (F - J) (a - b) := by
  intro q z hq V hv hx
  simp only [Pi.sub_apply, mul_sub, h q z hq V hv hx, h' q z hq V hv hx]

theorem Traces.smul (h : R.Traces s F a) (c : ℝ) : R.Traces s (c • F) (c • a) := by
  intro q z hq V hv hx
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (areaFactor _ _ _) c, h q z hq V hv hx]

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem Traces.ratio (h : R.Traces s F a) (hq : Disc E q z) (hv : V ∈ D.frames)
    (hx : (q z).val ∈ V.domain) :
    a (q z) = F (R.up s ∘ q) z / areaFactor V q z :=
  (eq_div_iff (area_positive hq hv hx).ne').mpr ((mul_comm _ _).trans (h q z hq V hv hx))

theorem Traces.unique (G : MetricFibre D (s + t)) (h : R.Traces s F a) (h' : R.Traces s F b) :
    a = b := by
  funext x
  obtain ⟨q, z, hq, rfl, _⟩ := disc_through G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  rw [h.ratio hq hv hx, h'.ratio hq hv hx]

theorem Traces.den_eq (G : MetricFibre D (s + t)) (h : R.Traces s F a) : R.den s F = a :=
  Traces.unique G (Classical.epsilon_spec (show ∃ b, R.Traces s F b from ⟨a, h⟩)) h

theorem traces_exists (R : Resolution B Y D t) (G : MetricFibre D (s + t)) (hs : s ≠ 0)
    (h : ∀ y, DiscForm.RegularAt B F y) : ∃ a, R.Traces s F a := by
  have h₀ (x : level D.π (s + t)) : ∃ c : ℝ, ∀ (q : ℂ → level D.π (s + t)) (z : ℂ),
      Disc E q z → q z = x → ∀ V ∈ D.frames, (q z).val ∈ V.domain →
        areaFactor V q z * c = F (R.up s ∘ q) z := by
    obtain ⟨p, w, hp, _, hq⟩ := disc_through G x
    obtain ⟨V, hv, hx⟩ := D.kahler.cover (p w).val
    refine ⟨F (R.up s ∘ p) w / areaFactor V p w, fun q z hd he W hw hy => ?_⟩
    obtain ⟨f, hf, rfl, hg⟩ := hq q z hd he
    have hi := (h _).comp rfl (R.up_hol hs hp.1) hf
    have hh : (R.up s ∘ p) ∘ f =ᶠ[𝓝 z] R.up s ∘ q := hg.fun_comp _
    rw [area_comp hp hv hx hd hw hy hf hg, mul_assoc,
      mul_div_cancel₀ _ (area_positive hp hv hx).ne', ← hi]
    exact (h _).congr rfl hh
  choose a ha using h₀
  exact ⟨a, fun q z hq => ha (q z) q z hq rfl⟩

theorem Traces.smooth (G : MetricFibre D (s + t)) (hs : s ≠ 0) (h : R.Traces s F a)
    (hf : ∀ y, DiscForm.RegularAt B F y) :
    let := G.atlas
    let := G.manifold
    Smooth 1 a := by
  apply smooth_of_disc G
  intro q z hq
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  have hh := (hf _).smooth rfl (R.up_hol hs hq.1)
  have hg := (levi_smooth (D.kahler.smooth_pull hq.1 hv hx) 1).div_const 2
  refine (hh.div hg (area_positive hq hv hx).ne').congr_of_eventuallyEq ?_
  filter_upwards [disc_near hq, hq.1.continuousAt.eventually
    (V.isOpen.eventually_mem hx)] with w hw hw'
  exact h.ratio hw hv hw'

@[expose] def ambient (R : Resolution B Y D t) (α : Form E X) : DiscForm Y :=
  DiscForm.pull R.f (DiscForm.ofForm α)

theorem ambient_smooth (R : Resolution B Y D t) (α : Form E X) (y : Y) :
    DiscForm.SmoothAt B (R.ambient α) y :=
  (DiscForm.ofForm_smooth α _).pull (R.hol y)

theorem from_density (R : Resolution B Y D t) {α : Form E X} (hs : s ≠ 0)
    (ha : IsDensity α D (s + t) a) : R.Traces s (R.ambient α) a := by
  intro q z hq V hv hx
  rw [ha.disc hq hv hx, ambient, DiscForm.pull, R.up_comp hs]
  rfl

variable [T2Space X]

theorem traces (R : Resolution B Y D t) (hs : Admissible t s)
    (h : ∀ y, DiscForm.SmoothAt B F y) : R.Traces s F (R.den s F) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  exact Classical.epsilon_spec (R.traces_exists G hs.1 fun y => (h y).toRegularAt)

theorem den_smooth (R : Resolution B Y D t) (hs : Admissible t s)
    (h : ∀ y, DiscForm.SmoothAt B F y) (G : MetricFibre D (s + t)) :
    let := G.atlas
    let := G.manifold
    Smooth 1 (R.den s F) :=
  (R.traces hs h).smooth G hs.1 fun y => (h y).toRegularAt

theorem den_continuous (R : Resolution B Y D t) (hs : Admissible t s)
    (h : ∀ y, DiscForm.SmoothAt B F y) : Continuous (R.den s F) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  exact (R.den_smooth hs h G).continuous

theorem den_sub (R : Resolution B Y D t) (hs : Admissible t s)
    (h : ∀ y, DiscForm.SmoothAt B F y) (h' : ∀ y, DiscForm.SmoothAt B J y) :
    R.den s (F - J) = R.den s F - R.den s J := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  exact ((R.traces hs h).sub (R.traces hs h')).den_eq G

end Resolution
end ArchimedeanHeightPairing
