module

public import ArchimedeanHeightPairing.Interior.Cutoff
import Mathlib.Tactic

/-!
# From the energy norm to arbitrary interior exponents

Use two nested cutoffs. The L² estimate for the first one places
the gradient in every finite Lᵖ on the smaller ball. This controls
the first-order errors in the equation for the second cutoff.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {a : ℂ} {r : ℝ}

structure Data (K : Set ℂ) (f : ℕ → ℂ → ℝ) : Prop where
  reg : Regular K f
  value : Bound 2 K f
  der : ∀ i, Bound 2 K (fun n => D i (f n))
  rhs : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖lap (f n) z‖ ≤ C

structure Estimates (K : Set ℂ) (f : ℕ → ℂ → ℝ) : Prop where
  cut : Cut K f
  value : ∀ p : ℝ, 2 ≤ p → Bound p K f
  der : ∀ p : ℝ, 2 ≤ p → ∀ i, Bound p K (fun n => D i (f n))
  hess : ∀ p : ℝ, 2 ≤ p → ∀ i j, Bound p K (fun n => D j (D i (f n)))

theorem smaller (a : ℂ) (hr : 0 < r) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall a r ∧
      ∀ z ∈ closedBall a (r/2), χ =ᶠ[𝓝 z] 1 := by
  let η : ContDiffBump a := ⟨3*r/4,r,by linarith,by linarith⟩
  refine ⟨η,η.contDiff,η.tsupport_eq.subset,fun z hz => η.eventuallyEq_one_of_mem_ball ?_⟩
  exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (show r/2 < 3*r/4 by linarith))

theorem Data.subset (h : Data K f) (he : L ⊆ K) : Data L f := by
  obtain ⟨C,hC⟩ := h.rhs
  exact ⟨h.reg.subset he,h.value.subset he,fun i => (h.der i).subset he,
    C,hC.mono fun _ hn y hy => hn _ (he hy)⟩

theorem Data.lap (h : Data K f) (hk : IsCompact K) (p : ℝ) :
    Bound p K (fun n => Interior.lap (f n)) :=
  Bound.of_sup hk h.reg.laplacian h.rhs.choose_spec

theorem Data.first (h : Data (closedBall a r) f) (hr : 0 < r) (hp : 2 ≤ p) :
    Bound p (closedBall a (r/2)) f ∧
      ∀ i, Bound p (closedBall a (r/2)) (fun n => D i (f n)) := by
  obtain ⟨χ,hχ,hs,he⟩ := smaller a hr
  have hk := isCompact_closedBall a r
  have hc := cut_smooth h.reg hχ hs
  obtain ⟨_,hd,hl⟩ := cut_bounds hk (by norm_num) h.reg hχ h.value h.der (h.lap hk _)
  have hh := hessian hk le_rfl hc hl
  refine ⟨?_,fun i => ?_⟩
  · apply ((sobolev hk hp hc hd).subset (subset_univ _)).congr measurableSet_closedBall
    exact Eventually.of_forall fun n _ hz => (cut_agree (he _ hz) _ n).self_of_nhds
  apply ((sobolev hk hp (hc.der i) (hh i)).subset (subset_univ _)).congr measurableSet_closedBall
  exact Eventually.of_forall fun n _ hz => d_eq (cut_agree (he _ hz) _ n) _

theorem Data.interior (h : Data (closedBall a r) f) (hr : 0 < r) :
    ∃ g, Estimates (closedBall a (r/2)) g ∧ ∀ n, ∀ z ∈ closedBall a (r/4),
      g n =ᶠ[𝓝 z] f n := by
  obtain ⟨χ,hχ,hs,he⟩ := smaller a (half_pos hr)
  have hk := isCompact_closedBall a (r/2)
  have h' := h.subset (closedBall_subset_closedBall (half_le_self hr.le))
  have hc := cut_smooth h'.reg hχ hs
  have hb (p : ℝ) (hp : 2 ≤ p) :=
    cut_bounds hk (by linarith : 1 ≤ p) h'.reg hχ (h.first hr hp).1
      (h.first hr hp).2 (h'.lap hk p)
  refine ⟨cut χ f,⟨hc,fun p hp => (hb p hp).1,fun p hp => (hb p hp).2.1,
    fun p hp => hessian hk hp hc (hb p hp).2.2⟩,fun n z hz => ?_⟩
  exact cut_agree (he _ (by rw [show r/2/2 = r/4 by ring]; exact hz)) _ _

end ArchimedeanHeightPairing.Interior
