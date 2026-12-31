module

public import ArchimedeanHeightPairing.Model.Edge
import Mathlib.Tactic

/-!
# Specialization after cutting off a vertical logarithm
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

namespace Resolution

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc Model

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {V : Frame X}
    {H w q : Y → ℝ} {k a : ℝ} {F : DiscForm Y} {d : ℕ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem Fits.clipping (h : R.Fits c r V) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (J : c.Jet F r) (hw : c.Weight r w) (hwc : Continuous w)
    (hH : Formula c r H (fun _ => a) q k) (ha : a = 0 ∨ a = 1)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted (R.clipped H d) s))
    (hd : d ≠ 0) (m j : Bool) :
    Specializes (fun s => ∫ x in R.zone c r j s,
      R.lifted (R.clipped H d) s x * mode m (w (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s)
      (a * (c.m * ∫ y in ball (0 : ℂ) r, mode m (w (c.left y) * F c.left y))) := by
  let T (s : ℂ) (i : Bool × ℂ) (y : ℂ) :=
    mode m (c.jetWeight w J.coeff (c.sample s i.1 i.2 y)) *
      (R.clipped H d (c.e.symm (c.graph s i.1 i.2 y)) - a)
  have hf := Rapid.sum c.labels (fun i s => ∫ y in c.domain r j s i.1, T s i y)
    (h.edge J hw hH ha hd m j)
  have h₁ := (h.ordinary hF J hwc hw m j).specializes.const_mul a
  refine (hf.add h₁).congr ?_
  filter_upwards [admissible_near R.inside, hc, c.scale_rapid.tendsto.eventually
    (gt_mem_nhds h.pos)] with s hs hc' he
  let f (x : level D.π (s+t)) := R.lifted (R.clipped H d) s x * mode m (w (R.up s x) * R.den s F x)
  let g (x : level D.π (s+t)) := a * mode m (w (R.up s x) * R.den s F x)
  have hw' := hwc.comp (R.up_continuous hs.1)
  have hden := R.den_continuous hs hF
  have hmode := (mode_continuous m).comp (hw'.mul hden)
  have hf' : Continuous f := hc'.mul hmode
  have hg' : Continuous g := continuous_const.mul hmode
  have h' := h.area hs he (hf'.sub hg') j (T s) (by
    intro i hi y hy
    have hv := (area_positive (h.disc hs he hi hy) h.frame (h.frame_mem hs he hi hy)).le
    change _ * (R.clipped H d (R.up s _) * mode m _ - a * mode m _) = _
    rw [← sub_mul, mul_left_comm, ← mode_mul m hv, mul_left_comm _ (w _),
      h.trace hs he hF J hi hy, h.up hs he hi hy]
    dsimp only [T, sample, jetWeight]
    ring)
  rw [← h'.2, integral_sub' (Resolution.integrable hs hf').integrableOn
    (Resolution.integrable hs hg').integrableOn]
  rw [mul_sub, ← integral_const_mul a]
  exact sub_add_sub_cancel _ _ _

end Resolution
end ArchimedeanHeightPairing
