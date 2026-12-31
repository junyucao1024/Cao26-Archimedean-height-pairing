module

public import ArchimedeanHeightPairing.Smooth.Transfer
import Mathlib.Tactic

/-!
# The averaging equation on the entire smooth fibre

The partition adds the local formulas without differentiating any
cutoffs. In particular the total kernel has row mass one.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem Tile.equation (P : Tile D s) (ht : t ∈ ball s P.r) (G : MetricFibre D t)
    (ha : IsDensity α D t a) (hc : Continuous u)
    (hu : TraceEq E 1 D.π D.frames t u (fun x => -(2 * Real.pi) * a x))
    (x : level D.π t) :
    P.χ x.val * u x - (∫ y, P.M x.val y.val * u y ∂G.volume) = P.g α x.val := by
  let := G.connected
  rw [P.transfer ht G x.val hc, g, ← mul_sub]
  by_cases hx : P.χ x.val = 0
  · rw [hx,zero_mul,zero_mul]
  congr 1
  have hs (w : ℂ) (hw : w ∈ ball (0:ℂ) (2*P.δ)) :
      ContDiffAt ℝ ∞ (u ∘ P.disc t x.val) w :=
    P.smooth_disc (P.moves_inside ht hx (ball_subset_closedBall hw)).1 hu
  have hh := Profile.identity P.positive P.bound hs
  simp only [Function.comp_apply,P.at_zero hx] at hh
  rw [hh,term]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro w hw
  obtain ⟨h, hv⟩ := P.inside ht hx hw
  have hq := P.isDisc h
  dsimp only
  rw [Lelong.dd, ← disc_curvature hu hq P.frame hv, ha.disc hq P.frame hv, P.form_disc h,
    integrand, ← P.C.at_level (P.inner_mem hx).1 (show D.π x.val = t from x.property)]

namespace Cover

variable (H : Cover D s)

@[expose] def M (x y : X) := ∑ i, (H.tile i).M x y

@[expose] def g (α : Form E X) (x : X) := ∑ i, (H.tile i).g α x

variable {H}

omit [MeasurableSpace X] [BorelSpace X] in
theorem Good.continuous_M (ht : H.Good t) (x : X) :
    Continuous (fun y : level D.π t => H.M x y.val) :=
  continuous_finsetSum _ fun i _ => (H.tile i).continuous_M (ht.mem i) x

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem Good.nonneg_M (ht : H.Good t) (x : X) (y : level D.π t) : 0 ≤ H.M x y.val :=
  Finset.sum_nonneg fun i _ => (H.tile i).nonneg_M
    (by rw [show D.π y.val = t from y.property]; exact ht.mem i) x

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem Good.diagonal (ht : H.Good t) (x : level D.π t) : 0 < H.M x.val x.val := by
  have h (i) : D.π x.val ∈ ball s (H.tile i).r := by
    rw [show D.π x.val = t from x.property]; exact ht.mem i
  obtain ⟨i, hi, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((ht.one x.val x.property).trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun i _ => (H.tile i).nonneg_M (h i) x.val)
    ⟨i, hi, (H.tile i).diagonal (h i) hχ⟩

theorem Good.integrate_M (ht : H.Good t) (G : MetricFibre D t) (x : X) (hc : Continuous u) :
    (∫ y, H.M x y.val * u y ∂G.volume) =
      ∑ i, ∫ y, (H.tile i).M x y.val * u y ∂G.volume := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  simp only [M,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => Poisson.integrable G.g
    (((H.tile i).continuous_M (ht.mem i) x).mul hc)

theorem Good.mass (ht : H.Good t) (G : MetricFibre D t) (x : level D.π t) :
    (∫ y, H.M x.val y.val ∂G.volume) = 1 := by
  have hh := ht.integrate_M G x.val (continuous_const (y := (1:ℝ)))
  simp only [mul_one,fun i => (H.tile i).mass (ht.mem i) G x.val,ht.one x.val x.property] at hh
  exact hh

theorem Good.equation (ht : H.Good t) (G : MetricFibre D t)
    (ha : IsDensity α D t a) (hc : Continuous u)
    (hu : TraceEq E 1 D.π D.frames t u (fun x => -(2 * Real.pi) * a x))
    (x : level D.π t) :
    u x - (∫ y, H.M x.val y.val * u y ∂G.volume) = H.g α x.val := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => (H.tile i).equation (ht.mem i) G ha hc hu x)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ht.one _ x.property, one_mul,
    ← ht.integrate_M G x.val hc] at he
  exact he

end Cover

end ArchimedeanHeightPairing.Regular
