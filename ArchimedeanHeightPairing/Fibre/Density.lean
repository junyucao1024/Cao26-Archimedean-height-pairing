module

public import ArchimedeanHeightPairing.Fibre.Param
import Mathlib.Tactic

/-!
# Restricting an ambient form to a regular fibre

The density is measured against the area of the induced Kähler metric.
Its definition uses all holomorphic parametrizations, with no preferred
trivialization of the family. Compactness in the total space gives one
bound valid even for fibres tending to the discriminant.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

@[expose] def IsDensity (α : Form E X) (D : Degeneration E X 1) (s : ℂ)
    (a : level D.π s → ℝ) : Prop :=
  ∀ (q : Line → level D.π s) (z : Line), Param E q z →
    ∀ V ∈ D.frames, (q z).val ∈ V.domain → ∀ v,
      α.pull (Subtype.val ∘ q) z v = a (q z) * (levi (V.pot ∘ Subtype.val ∘ q) z v / (↑(2 : ℕ) : ℝ))

variable {α : Form E X} {D : Degeneration E X 1} {s : ℂ} {a b : level D.π s → ℝ}
    {p q : Line → level D.π s} {w z : Line} {V : Frame X}

/-- One nonzero direction in one chart suffices to determine the ratio. -/
theorem density_change {c : ℝ} (hp : Param E p w)
    (hv : V ∈ D.frames) (hx : (p w).val ∈ V.domain)
    (he : α.pull (Subtype.val ∘ p) w axis =
      c * (levi (V.pot ∘ Subtype.val ∘ p) w axis / 2))
    (hq : Param E q z) {f : Line → Line} (hf : ContDiffAt ℂ ω f z)
    (hw : f z = w) (h : p ∘ f =ᶠ[𝓝 z] q)
    {W : Frame X} (ht : W ∈ D.frames) (hy : (q z).val ∈ W.domain) (v : Line) :
    α.pull (Subtype.val ∘ q) z v = c * (levi (W.pot ∘ Subtype.val ∘ q) z v / 2) := by
  subst w
  have hd := D.kahler.smooth_pull hp.1 hv hx
  have h' : (Subtype.val ∘ p) ∘ f =ᶠ[𝓝 z] Subtype.val ∘ q := h.fun_comp Subtype.val
  have hi : (q z).val ∈ V.domain := by rwa [← h.eq_of_nhds]
  rw [D.kahler.agree_pull hq.1 ht hy hv hi, α.pull_congr h'.symm, α.pull_comp hf hp.1,
    levi_congr (h'.symm.fun_comp V.pot), ← Function.comp_assoc,
    levi_comp (hd.of_le (by simp)) (hf.of_le (by simp))]
  generalize fderiv ℂ f z v = u
  obtain ⟨d, rfl⟩ : ∃ d : ℂ, d • axis = u := ⟨u 0, mul_axis u⟩
  rw [α.pull_smul, levi_complex, he]
  ring

theorem density_exists (G : MetricFibre D s) (α : Form E X) :
    ∃ a, IsDensity α D s a := by
  have h : ∀ x : level D.π s, ∃ c : ℝ, ∀ (q : Line → level D.π s) (z : Line),
      Param E q z → q z = x → ∀ V ∈ D.frames, (q z).val ∈ V.domain → ∀ v,
        α.pull (Subtype.val ∘ q) z v = c * (levi (V.pot ∘ Subtype.val ∘ q) z v / 2) := by
    intro x
    obtain ⟨p, w, hp, _, h⟩ := through G x
    obtain ⟨V, hv, hx⟩ := D.kahler.cover (p w).val
    have hpos := param_positive D hp hv hx
    refine ⟨α.pull (Subtype.val ∘ p) w axis / (levi (V.pot ∘ Subtype.val ∘ p) w axis / 2),
      fun q z hq he W ht hy v => ?_⟩
    obtain ⟨f, hf, hw, hh⟩ := h q z hq he
    exact density_change hp hv hx (div_mul_cancel₀ _ (by positivity)).symm hq hf hw hh ht hy v
  choose a ha using h
  exact ⟨a, fun q z hq => ha (q z) q z hq rfl⟩

namespace IsDensity

theorem ratio (ha : IsDensity α D s a) (hq : Param E q z)
    (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    a (q z) = α.pull (Subtype.val ∘ q) z axis / (levi (V.pot ∘ Subtype.val ∘ q) z axis / 2) := by
  have h := param_positive D hq hv hx
  exact (eq_div_iff (by positivity)).mpr (ha q z hq V hv hx axis).symm

theorem unique (G : MetricFibre D s) (ha : IsDensity α D s a) (hb : IsDensity α D s b) :
    a = b := by
  funext x
  obtain ⟨q, z, hq, rfl, _⟩ := through G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  rw [ha.ratio hq hv hx, hb.ratio hq hv hx]

theorem smooth_param (ha : IsDensity α D s a) (hq : Param E q z) :
    ContDiffAt ℝ ∞ (a ∘ q) z := by
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  have hd := D.kahler.smooth_pull hq.1 hv hx
  have hpos := param_positive D hq hv hx
  have hm := (levi_smooth hd axis).div_const (2 : ℝ)
  apply ((α.pull_fixed hq.1 axis).div hm (by dsimp; positivity)).congr_of_eventuallyEq
  filter_upwards [param_near hq, hq.1.continuousAt.eventually
    (V.isOpen.eventually_mem hx)] with w hw hw'
  exact ha.ratio hw hv hw'

theorem smooth (G : MetricFibre D s) (ha : IsDensity α D s a) :
    let := G.atlas
    let := G.manifold
    Smooth 1 a :=
  smooth_on_fibre G fun _ _ hq => ha.smooth_param hq

theorem bounded (G : MetricFibre D s) (ha : IsDensity α D s a) {C : ℝ}
    (hC : ∀ x : level D.π s, α.bound.Dominates D x.val C) (x : level D.π s) :
    |a x| ≤ 2 * C := by
  obtain ⟨q, z, hq, rfl, _⟩ := through G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
  obtain ⟨w, rfl⟩ := toLine.surjective z
  have hp := param_positive D hq hv hx
  have hf := hq.1.comp w toLine_analytic.contDiffAt.contMDiffAt
  have h : |α.pull ((Subtype.val ∘ q) ∘ toLine) w 1| ≤
      C * levi (V.pot ∘ (Subtype.val ∘ q) ∘ toLine) w 1 :=
    hC (q (toLine w)) _ w rfl hf V hv hx 1
  have hd := D.kahler.smooth_pull hq.1 hv hx
  have he : fderiv ℂ toLine w 1 = axis := by
    rw [show fderiv ℂ toLine w = toLine.toContinuousLinearEquiv.toContinuousLinearMap from
      toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv]
    rfl
  rw [α.pull_comp toLine_analytic.contDiffAt hq.1, ← Function.comp_assoc,
    levi_comp (hd.of_le (by simp)) (toLine_analytic.contDiffAt.of_le (by simp)), he,
    ha _ _ hq V hv hx, Nat.cast_ofNat, abs_mul, abs_of_pos (half_pos hp)] at h
  exact le_of_mul_le_mul_right (by linarith : |a (q (toLine w))| *
    (levi (V.pot ∘ Subtype.val ∘ q) (toLine w) axis / 2) ≤
    2 * C * (levi (V.pot ∘ Subtype.val ∘ q) (toLine w) axis / 2)) (half_pos hp)

end IsDensity

theorem density_uniform (D : Degeneration E X 1) (α : Form E X) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ∀ _G : MetricFibre D s,
      ∀ a, IsDensity α D s a → ∀ x, |a x| ≤ R := by
  obtain ⟨C, hc, h⟩ := α.bound.uniform D
  refine ⟨2 * C, by positivity, fun s hs G _ ha => ha.bounded G fun x => h _ ?_⟩
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, show D.π x.val = s from x.property]
  exact hs

end ArchimedeanHeightPairing
