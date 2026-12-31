module

public import ArchimedeanHeightPairing.Betti.Phase
import Mathlib.Tactic

/-!
# Period lattices of complex tori

Two holomorphic lifts to the cover of a fixed torus have constant
difference locally. A complex linear automorphism of a period lattice
has finite order. Only separation of lattice points and compactness
of the closed unit disc are used.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Betti

variable {U : Set ℂ} {τ t : ℂ → ℂ} {s : ℂ}

variable {a b u v : ℂ}

@[expose] def Period (a w : ℂ) := ∃ m n : ℤ, w = m + n * a

theorem Period.one (a : ℂ) : Period a 1 := ⟨1,0,by simp⟩

theorem Period.sub (hu : Period a u) (hv : Period a v) : Period a (u-v) := by
  obtain ⟨m,n,rfl⟩ := hu
  obtain ⟨i,j,rfl⟩ := hv
  exact ⟨m-i,n-j,by push_cast; ring⟩

theorem int_bound {m : ℤ} (hm : m ≠ 0) : (1:ℝ) ≤ |(m:ℝ)| := by
  have h : (1:ℤ) ≤ |m| := by have := abs_pos.mpr hm; omega
  exact_mod_cast h

theorem Period.separate (ha : 0 < a.im) (hu : Period a u) (hn : u ≠ 0) :
    min 1 a.im ≤ ‖u‖ := by
  obtain ⟨m,n,rfl⟩ := hu
  by_cases h : n = 0
  · subst n
    simp at hn ⊢
    exact Or.inl (int_bound hn)
  refine (min_le_right _ _).trans ((show a.im ≤ |(m + n * a : ℂ).im| from ?_).trans
    (Complex.abs_im_le_norm _))
  simpa [abs_mul,abs_of_pos ha] using mul_le_mul_of_nonneg_right (int_bound h) ha.le

theorem Period.const_near {f : ℂ → ℂ} (ha : 0 < a.im) (hc : ContinuousAt f s)
    (h : ∀ᶠ w in 𝓝 s, Period a (f w)) : f =ᶠ[𝓝 s] (fun _ => f s) := by
  have ht := hc.eventually (ball_mem_nhds (f s) (lt_min one_pos ha))
  filter_upwards [h,ht] with w hw h'
  rw [dist_eq_norm] at h'
  exact sub_eq_zero.mp (Classical.byContradiction fun e =>
    not_lt.mpr ((hw.sub h.self_of_nhds).separate ha e) h')

theorem Period.root (ha : 0 < a.im) (hu : u ≠ 0) (hb : ‖u‖ ≤ 1)
    (h : ∀ w, Period a w → Period a (u*w)) : ∃ n : ℕ, 0 < n ∧ u^n = 1 := by
  have hp (n : ℕ) : Period a (u^n) := by
    induction n with
    | zero => rw [pow_zero]; exact Period.one _
    | succ n ih => rw [pow_succ']; exact h _ ih
  have hm (n : ℕ) : u^n ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hb
  obtain ⟨l,_,k,hk,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  have hh : Tendsto (fun i => u^(k (i+1)) - u^(k i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  obtain ⟨i,hi⟩ := (hh.eventually (ball_mem_nhds _ (lt_min one_pos ha))).exists
  rw [dist_zero_right] at hi
  have he : u^(k (i+1)) = u^(k i) := sub_eq_zero.mp (Classical.byContradiction fun e =>
    not_lt.mpr (((hp _).sub (hp _)).separate ha e) hi)
  have hlt := hk (Nat.lt_succ_self i)
  refine ⟨k (i+1) - k i, Nat.sub_pos_of_lt hlt, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (k i) hu)
  rw [← pow_add, Nat.sub_add_cancel hlt.le, he, one_mul]

theorem Period.automorphism (ha : 0 < a.im) (hu : u ≠ 0)
    (h : ∀ w, Period a (u*w) ↔ Period a w) : ∃ n : ℕ, 0 < n ∧ u^n = 1 := by
  rcases le_total ‖u‖ 1 with h₁ | h₁
  · exact root ha hu h₁ fun w => (h w).mpr
  have hb : ‖u⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h₁
  obtain ⟨n,hn,he⟩ := root ha (inv_ne_zero hu) hb (fun w hw => (h _).mp
    (by rw [mul_inv_cancel_left₀ hu]; exact hw))
  exact ⟨n,hn,by simpa using he⟩

end ArchimedeanHeightPairing.Betti
