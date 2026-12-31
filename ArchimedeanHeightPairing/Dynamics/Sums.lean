module

public import ArchimedeanHeightPairing.Fibration.Cover
import Mathlib.Tactic

/-!
# Characterization of the limit potential by its Birkhoff sums

Use a bound on each individual smooth fibre. In particular there is
no need to extend a preferred potential over a singular fibre, or
even to identify the choices of potentials in overlapping charts.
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

namespace Over

variable (P : Over E π)

@[expose] def remainder (f : X → ℝ) (c : ℝ) (n : ℕ) (x : X) :=
  ∑ i ∈ Finset.range n, (f (P.e^[i] x) - c)

omit [IsManifold 𝓘(ℂ, E) ω X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem remainder_sub (f : X → ℝ) (c d : ℝ) (n : ℕ) (x : X) :
    P.remainder f c n x - P.remainder f d n x = n * (d - c) := by
  simp only [remainder, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_left,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Over

namespace Fibration

@[expose] def Stable (F : Fibration E X B) (P : Over E F.π) (f : X → ℝ) (b : B) (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x, F.π x = b → ∀ n : ℕ, |P.remainder f c n x| ≤ K

variable {F : Fibration E X B} {P : Over E F.π} {a d : ℝ}

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem Stable.unique (h : F.Stable P f b a) (h' : F.Stable P f b d) : a = d := by
  obtain ⟨x,hx⟩ := (F.connected b).nonempty
  obtain ⟨K,_,hk⟩ := h
  obtain ⟨L,_,hl⟩ := h'
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨n,hn⟩ := exists_nat_gt ((K+L)/|d-a|)
  have h := (abs_sub (P.remainder f a n x) (P.remainder f d n x)).trans
    (add_le_add (hk x hx n) (hl x hx n))
  rw [P.remainder_sub, abs_mul, Nat.abs_cast] at h
  exact not_lt.mpr h ((div_lt_iff₀ hp).mp hn)

namespace Chart

variable [CompactSpace X] [T2Space B] (c : F.Chart b)

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem sum {u : level c.family.π s → ℝ}
    (h : (c.action P).Difference s (fun y => f y.val) u a) (n : ℕ)
    (x : level c.family.π s) :
    P.remainder f a n x.val.val = u x - u (((c.action P).fibre s).e^[n] x) := by
  let T := ((c.action P).fibre s).e
  have he (n : ℕ) : (T^[n] x).val.val = P.e^[n] x.val.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' P.e, ← ih]
      rfl
  induction n with
  | zero => simp [Over.remainder]
  | succ n ih =>
    unfold Over.remainder at *
    rw [Finset.sum_range_succ, ih, ← he, Function.iterate_succ_apply']
    change u x - u (T^[n] x) + (f (T^[n] x).val.val - a) = u x - u (T (T^[n] x))
    have h' : f (T^[n] x).val.val + u (T (T^[n] x)) - u (T^[n] x) = a := h _
    linarith

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem stable (ht : ‖s‖ < 1) (h : (c.action P).Limit s (fun y => f y.val) a) :
    F.Stable P f (c.x s) a := by
  obtain ⟨u, hu, he⟩ := h
  let := c.family.compact_space ht
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hh (x) : |u x| ≤ |K| := (hK x trivial).trans (le_abs_self K)
  refine ⟨|K|+|K|, by positivity, fun x hx n => ?_⟩
  have hy : x ∈ c.region := show F.π x ∈ c.U from hx ▸ c.mem s ht
  have hz : c.family.π ⟨x,hy⟩ = s := (congrArg c.z hx).trans (c.right s ht)
  exact (congrArg abs (c.sum he n ⟨⟨x,hy⟩,hz⟩)).trans_le
    ((abs_sub _ _).trans (add_le_add (hh _) (hh _)))

end Chart
end Fibration
end ArchimedeanHeightPairing
