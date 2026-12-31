module

public import ArchimedeanHeightPairing.Asymptotic.Area
public import ArchimedeanHeightPairing.Asymptotic.Expansion
import Mathlib.Tactic

/-!
# Logarithmic integrals on a sector

The coefficient multiplying log |s|² is the integral on the axis of
the smooth leading coefficient p. Both q and the transverse logarithm
contribute finite parts. No holomorphicity of the cutoff is needed.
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

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {j d : Bool}
    {b y : ℂ} {i : Bool × ℂ} {V : Frame X}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable {H w p q : Y → ℝ} {k : ℝ} {F : DiscForm Y}

structure Formula (c : Cross B R.π) (r : ℝ) (H p q : Y → ℝ) (k : ℝ) : Prop where
  first : c.Weight r p
  second : c.Weight r q
  eq : ∀ z ∈ ball (0 : Plane) r, R.π (c.e.symm z) ≠ 0 →
    H (c.e.symm z) = p (c.e.symm z) * ell (R.π (c.e.symm z)) +
      q (c.e.symm z) + k * ell z.2

theorem Fits.log_area (h : R.Fits c r V) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (J : c.Jet F r) (hw : c.Weight r w) (hH : Formula c r H p q k)
    (hs : Admissible t s) (he : c.scale s < r)
    (hwc : Continuous w) (hc : Continuous (R.lifted H s)) (j : Bool) :
    (∫ x in R.zone c r j s, w (R.up s x) * R.lifted H s x * R.den s F x
      ∂vol (D := D) (t := t) s) =
    ell s * c.sectorSum r j (c.jetWeight (fun u => w u * p u) J.coeff) (fun _ => 1) s +
      c.sectorSum r j (c.jetWeight (fun u => w u * q u) J.coeff) (fun _ => 1) s +
      k * c.sectorSum r j (c.jetWeight w J.coeff) ell s := by
  let P := c.jetWeight (fun u => w u * p u) J.coeff
  let Q := c.jetWeight (fun u => w u * q u) J.coeff
  let T := c.jetWeight w J.coeff
  let I (i : Bool × ℂ) (y : ℂ) :=
    ell s * (P (c.sample s i.1 i.2 y) * 1) + Q (c.sample s i.1 i.2 y) * 1 +
      k * (T (c.sample s i.1 i.2 y) * ell y)
  trans ∑ i ∈ c.labels, ∫ y in c.domain r j s i.1, I i y
  · refine (h.area hs he (((hwc.comp (R.up_continuous hs.1)).mul hc).mul
      (R.den_continuous hs hF)) j I ?_).2
    intro i hi y hy
    have hb := c.label_mem.mp hi
    have hp := R.sheet_base c hi (h.mem hs he hi hy) (c.valid hy)
    have ha := hH.eq _ (c.graph_mem hs.1 he hb hy).1 (hp.trans_ne hs.1)
    rw [hp] at ha
    change _ * (w (R.up s _) * H (R.up s _) * _) = _
    rw [mul_left_comm, h.trace hs he hF J hi hy, h.up hs he hi hy, ha]
    dsimp only [I, P, Q, T, jetWeight, sample, graph]
    ring
  · unfold sectorSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hb := c.label_mem.mp hi
    have hp := (J.controlled (hw.mul hH.first)).moving h.small plain hs.1 he hb j i.1
    have hq := (J.controlled (hw.mul hH.second)).moving h.small plain hs.1 he hb j i.1
    have ht := (J.controlled hw).moving h.small logarithm hs.1 he hb j i.1
    have hh : IntegrableOn (fun y => ell s * (P (c.sample s i.1 i.2 y) * 1) +
        Q (c.sample s i.1 i.2 y) * 1) (c.domain r j s i.1) := (hp.const_mul _).add hq
    dsimp only [I, P, Q, T] at hh ⊢
    rw [integral_add hh (ht.const_mul _),
      integral_add (hp.const_mul _) hq, integral_const_mul, integral_const_mul]

theorem Fits.logarithmic (h : R.Fits c r V) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (J : c.Jet F r) (hw : c.Weight r w) (hH : Formula c r H p q k)
    (hwc : Continuous w) (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s)) (j : Bool) :
    Holder.Expansion (fun s => ∫ x in R.zone c r j s, w (R.up s x) * R.lifted H s x * R.den s F x
      ∂vol (D := D) (t := t) s)
      (c.m * ∫ y in ball (0 : ℂ) r, w (c.left y) * p (c.left y) * F c.left y) := by
  have h₀ {P : Profile} {g : ℂ → ℝ} (hP : c.Controlled r P) (hg : LogWeight g) :
      Holder.Value (c.sectorSum r j P g) (c.limitSum r P g) := hP.holder h.pos h.small hg j
  have hp := (h₀ (J.controlled (hw.mul hH.first)) plain).log
  have hq := (h₀ (J.controlled (hw.mul hH.second)) plain).finite
  have ht := (h₀ (J.controlled hw) logarithm).finite.mul k
  refine ((hp.add hq).add ht).congr ?_ ?_
  · filter_upwards [admissible_near R.inside, c.scale_rapid.tendsto.eventually
      (gt_mem_nhds h.pos), hc] with s hs he hc'
    exact (h.log_area hF J hw hH hs he hwc hc' j).symm
  · rw [add_zero, mul_zero, add_zero, limitSum]
    apply congrArg (fun z : ℝ => c.m * z)
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [J.axis hy, mul_one]
    rfl

end Resolution
end ArchimedeanHeightPairing
