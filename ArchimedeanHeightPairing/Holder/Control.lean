module

public import ArchimedeanHeightPairing.Asymptotic.Expansion
import Mathlib.Tactic

/-!
# Two-point estimates on a punctured neighbourhood

For the chart computations we use the equivalent formulation of
a Hölder bound with integral reciprocal exponent. Given a scale ρ,
distances at most ρⁿ produce oscillation at most Cρ. This permits
changes of variables with ramification without choosing a root on
the punctured disc.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing

namespace Holder

@[expose] def Bound (f : ℂ → ℝ) (n : ℕ) (C : ℝ) (s t : ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ‖s - t‖ ≤ ρ ^ n → |f s - f t| ≤ C * ρ

@[expose] def Near (f : ℂ → ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝[≠] (0 : ℂ),
    ∀ s ∈ U, ∀ t ∈ U, Bound f n C s t

structure Value (f : ℂ → ℝ) (a : ℝ) : Prop where
  near : Near f
  tendsto : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 a)

/-- The finite part has a Hölder representative through zero. -/
@[expose] def Expansion (f : ℂ → ℝ) (a : ℝ) : Prop :=
  ∃ b, Value (fun s => f s - ell s * a) b

variable {f g : ℂ → ℝ} {s t : ℂ} {a b C : ℝ} {n m : ℕ}

theorem Bound.mono (h : Bound f n C s t) (hm : n ≤ m) : Bound f m C s t :=
  fun ρ hp hr he => h ρ hp hr (he.trans (pow_le_pow_of_le_one hp.le hr hm))

namespace Near

theorem const (c : ℝ) : Near (fun _ => c) :=
  ⟨1, one_pos, 0, le_rfl, univ, univ_mem, by simp [Bound]⟩

theorem congr (h : Near f) (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : Near g := by
  obtain ⟨n, hn, C, hc, U, hu, hh⟩ := h
  refine ⟨n, hn, C, hc, U ∩ {s | f s = g s}, inter_mem hu he, ?_⟩
  intro s hs t ht ρ hp hr ha
  rw [← show f s = g s from hs.2, ← show f t = g t from ht.2]
  exact hh s hs.1 t ht.1 ρ hp hr ha

theorem add (h : Near f) (h' : Near g) : Near (fun s => f s + g s) := by
  obtain ⟨n, hn, C, hc, U, hu, hh⟩ := h
  obtain ⟨m, _, D, hd, V, hv, hh'⟩ := h'
  refine ⟨max n m, hn.trans_le (le_max_left _ _), C + D, add_nonneg hc hd,
    U ∩ V, inter_mem hu hv, ?_⟩
  intro s hs t ht ρ hp hr ha
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hh s hs.1 t ht.1).mono (le_max_left _ _) ρ hp hr ha)
    ((hh' s hs.2 t ht.2).mono (le_max_right _ _) ρ hp hr ha))

theorem mul (h : Near f) (a : ℝ) : Near (fun s => a * f s) := by
  obtain ⟨n, hn, C, hc, U, hu, hh⟩ := h
  refine ⟨n, hn, |a| * C, by positivity, U, hu, ?_⟩
  intro s hs t ht ρ hp hr ha
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh s hs t ht ρ hp hr ha) (abs_nonneg _)

theorem sub (h : Near f) (h' : Near g) : Near (fun s => f s - g s) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.mul (-1))

theorem sum {ι : Type*} (S : Finset ι) (u : ι → ℂ → ℝ) (h : ∀ i ∈ S, Near (u i)) :
    Near (fun s => ∑ i ∈ S, u i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Near

namespace Value

theorem congr (h : Value f a) (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) (e : a = b := by rfl) : Value g b :=
  ⟨h.near.congr he, e ▸ h.tendsto.congr' he⟩

theorem add (h : Value f a) (h' : Value g b) :
    Value (fun s => f s + g s) (a + b) := ⟨h.near.add h'.near, h.tendsto.add h'.tendsto⟩

theorem mul (h : Value f a) (b : ℝ) : Value (fun s => b * f s) (b * a) :=
  ⟨h.near.mul b, h.tendsto.const_mul b⟩

theorem sum {ι : Type*} (S : Finset ι) (u : ι → ℂ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Value (u i) (a i)) :
    Value (fun s => ∑ i ∈ S, u i s) (∑ i ∈ S, a i) :=
  ⟨Near.sum S u (fun i hi => (h i hi).near), tendsto_finsetSum S (fun i hi => (h i hi).tendsto)⟩

theorem finite (h : Value f a) : Expansion f 0 := ⟨a, by simpa only [mul_zero, sub_zero]⟩

end Value

namespace Expansion

theorem congr (h : Expansion f a) (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) (e : a = b := by rfl) :
    Expansion g b := by
  subst b
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.congr (he.mono fun _ h' => congrArg (· - _) h')⟩

theorem add (h : Expansion f a) (h' : Expansion g b) :
    Expansion (fun s => f s + g s) (a + b) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨_, (hk.add hl).congr (b := k+l) (Eventually.of_forall fun _ => ?_)⟩
  dsimp
  ring

theorem mul (h : Expansion f a) (b : ℝ) : Expansion (fun s => b * f s) (b * a) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨_, (hk.mul b).congr (b := b*k) (Eventually.of_forall fun _ => ?_)⟩
  dsimp
  ring

theorem sum {ι : Type*} (S : Finset ι) (u : ι → ℂ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion (u i) (a i)) :
    Expansion (fun s => ∑ i ∈ S, u i s) (∑ i ∈ S, a i) := by
  unfold Expansion at h
  choose! b hb using h
  refine ⟨∑ i ∈ S, b i, (Value.sum S (fun i s => u i s - ell s * a i) b hb).congr ?_⟩
  exact Eventually.of_forall fun _ => by dsimp; rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem zero (h : Expansion f 0) : ∃ b, Value f b := by simpa [Expansion] using h

end Expansion
end Holder
end ArchimedeanHeightPairing
