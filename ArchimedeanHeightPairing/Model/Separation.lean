module

public import ArchimedeanHeightPairing.Model.Continuity
import Mathlib.Tactic

/-!
# Disjoint supports on all nearby fibres

Two different labels cannot be simultaneously active. Indeed, in
the two coordinate logarithms their combined coefficients are
bounded by the respective multiplicities. The local smooth terms
are absorbed by the margin between 1 and twice the cutoff threshold.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

variable {z : A.Point} {d : ℕ}

theorem Bridge.local_order (L : A.Bridge (a ∘ A.label)) (i : level R.π 0) :
    let c := A.atCentre i
    let u := a (A.label (A.primary i))
    let v := a (A.label (A.alternate i))
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
      L.H y = u * ell c.a + L.q i y + u * (c.m * ell (c.e y).1) +
        v * (c.n * ell (c.e y).2) := by
  let c := A.atCentre i
  filter_upwards [(L.data i).constant a rfl, (L.data i).eq,
    c.e.open_source.eventually_mem (A.chart_source i.property)] with y he hy hm hn
  rw [hy hn, he, c.log_eq hm hn, factor, jump]
  dsimp only [c, Function.comp_apply]
  ring

theorem Bridge.margin (L : A.Bridge (a ∘ A.label)) (W : A.Bridge (b ∘ A.label))
    (h : ∀ j, a j + b j ≤ 1) (i : level R.π 0) :
    ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
      L.H y / ell (R.π y) + W.H y / ell (R.π y) < 4 / 3 := by
  let c := A.atCentre i
  let u := A.label (A.primary i)
  let v := A.label (A.alternate i)
  let q (y : Y) := (a u + b u - 1) * ell c.a + L.q i y + W.q i y
  have hq : ContinuousAt q i.val :=
    (continuousAt_const.add (L.data i).second.self.continuousAt).add
      (W.data i).second.self.continuousAt
  have hh : Tendsto c.e (𝓝 i.val) (𝓝 0) := by
    rw [← show c.centre = i.val from A.centre_at i]
    simpa using (c.e.continuousAt c.mem).tendsto
  filter_upwards [L.local_order i, W.local_order i, near_log i (3 * (|q i.val| + 1)),
    hq.abs.eventually (gt_mem_nhds (lt_add_one _)),
    hh.fst_nhds.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)),
    hh.snd_nhds.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)),
    c.e.open_source.eventually_mem (A.chart_source i.property)] with y hl hw ht hq' hx hz hm hn
  have hx' : (c.m : ℝ) * ell (c.e y).1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (ell_nonpos hx.le)
  have hz' : (c.n : ℝ) * ell (c.e y).2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (ell_nonpos hz.le)
  have he : ell (R.π y) < 0 := by rw [ell_length]; linarith [ht hn, abs_nonneg (q i.val)]
  have hq'' : ell (R.π y) / 3 < q y := by
    rw [ell_length]; linarith [ht hn, abs_nonneg (q i.val), neg_le_abs (q y)]
  rw [← add_div, div_lt_iff_of_neg he, hl hn, hw hn]
  dsimp only [q, c, u, v] at *
  linarith only [hq'', c.log_eq hm hn, mul_le_mul_of_nonpos_right (h u) hx',
    mul_le_mul_of_nonpos_right (h v) hz']

theorem Bridge.separation (L : A.Bridge (a ∘ A.label)) (W : A.Bridge (b ∘ A.label))
    (h : ∀ j, a j + b j ≤ 1) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x,
      R.lifted L.H s x / ell s + R.lifted W.H s x / ell s < 4 / 3 := by
  have hh := R.nearby (fun y => R.π y ≠ 0 →
      L.H y / ell (R.π y) + W.H y / ell (R.π y) < 4 / 3)
    (fun x hx => L.margin W h ⟨x, hx⟩)
  filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with s hs h' x
  have hp := h' _ (R.up_base hs x) ((R.up_base hs x).trans_ne hs)
  rw [R.up_base hs x] at hp
  exact hp

theorem step_support {M : Type*} [TopologicalSpace M] {f : M → ℝ} (hf : Continuous f) (c : ℝ) :
    tsupport (fun x => c * Model.step (f x)) ⊆ {x | 2 / 3 ≤ f x} := by
  apply closure_minimal _ (isClosed_le continuous_const hf)
  intro x hx
  exact le_of_not_gt fun he => hx (by simp only [Model.zero he.le, mul_zero])

end Branches
end ArchimedeanHeightPairing
