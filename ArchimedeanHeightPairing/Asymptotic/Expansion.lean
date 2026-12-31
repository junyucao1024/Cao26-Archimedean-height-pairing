module

public import ArchimedeanHeightPairing.Asymptotic.Rapid
import Mathlib.Tactic

/-!
# Finite parts and leading logarithmic coefficients
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

@[expose] def Specializes (f : ℂ → ℝ) (a : ℝ) := Rapid (fun s => f s - a)

@[expose] def Expansion (f : ℂ → ℝ) (a : ℝ) :=
  ∃ b, Specializes (fun s => f s - ell s * a) b

variable {f g : ℂ → ℝ} {a b : ℝ}

namespace Specializes

theorem tendsto (h : Specializes f a) : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  simpa using (Rapid.tendsto h).add_const a

theorem congr (h : Specializes f a) (e : f =ᶠ[𝓝[≠] (0 : ℂ)] g) (u : a = b := by rfl) :
    Specializes g b :=
  Rapid.congr h (e.mono fun _ he => congrArg₂ (· - ·) he u)

theorem add (h : Specializes f a) (h' : Specializes g b) :
    Specializes (fun s => f s + g s) (a + b) :=
  (Rapid.add h h').congr <| Eventually.of_forall fun _ => by dsimp; ring

theorem sub (h : Specializes f a) (h' : Specializes g b) :
    Specializes (fun s => f s - g s) (a - b) :=
  (Rapid.sub h h').congr <| Eventually.of_forall fun _ => by dsimp; ring

theorem mul (h : Specializes f a) (b : ℝ) :
    Specializes (fun s => b * f s) (b * a) :=
  (Rapid.const_mul h b).congr <| Eventually.of_forall fun _ => mul_sub _ _ _

theorem sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Specializes (f i) (a i)) :
    Specializes (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, a i) := by
  exact (Rapid.sum S (fun i s => f i s - a i) h).congr <|
    Eventually.of_forall fun s => Finset.sum_sub_distrib (fun i => f i s) a

theorem rapid (h : Specializes f 0) : Rapid f := by simpa [Specializes] using h

theorem log (h : Specializes f a) : Expansion (fun s => ell s * f s) a := by
  refine ⟨0, (Rapid.log h).congr <| Eventually.of_forall fun _ => ?_⟩
  dsimp
  ring

theorem finite (h : Specializes f a) : Expansion f 0 := by
  exact ⟨a, by simpa only [mul_zero, sub_zero]⟩

end Specializes

namespace Expansion

theorem congr (h : Expansion f a) (e : f =ᶠ[𝓝[≠] (0 : ℂ)] g) (u : a = b := by rfl) :
    Expansion g b := by
  subst b
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.congr (e.mono fun _ he => congrArg (· - _) he)⟩

theorem add (h : Expansion f a) (h' : Expansion g b) :
    Expansion (fun s => f s + g s) (a + b) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k + l, (hk.add hl).congr <| Eventually.of_forall fun _ => by dsimp; ring⟩

theorem sub (h : Expansion f a) (h' : Expansion g b) :
    Expansion (fun s => f s - g s) (a - b) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k - l, (hk.sub hl).congr <| Eventually.of_forall fun _ => by dsimp; ring⟩

theorem mul (h : Expansion f a) (b : ℝ) :
    Expansion (fun s => b * f s) (b * a) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨b * k, (hk.mul b).congr <| Eventually.of_forall fun _ => by dsimp; ring⟩

theorem sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion (f i) (a i)) :
    Expansion (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, a i) := by
  unfold Expansion at h
  choose! b hb using h
  refine ⟨∑ i ∈ S, b i, (Specializes.sum S (fun i s => f i s - ell s * a i) b hb).congr ?_⟩
  exact Eventually.of_forall fun _ => by dsimp; rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem finite (h : Expansion f 0) : ∃ b, Specializes f b := by
  simpa only [Expansion, mul_zero, sub_zero] using h

theorem scaled (h : Expansion f a) : Tendsto (fun s => f s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  obtain ⟨b, hb⟩ := h
  have hi := ((hb.tendsto.mul (tendsto_inv_atBot_zero.comp ell_tendsto)).add_const a)
  rw [mul_zero, zero_add] at hi
  refine hi.congr' ?_
  filter_upwards [ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs
  dsimp
  have hh := hs.ne
  field_simp
  ring

theorem zero (h : Expansion f a) (hf : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s = 0) : a = 0 :=
  tendsto_nhds_unique (h.scaled.congr' (hf.mono fun _ e => by rw [e, zero_div])) tendsto_const_nhds

end Expansion
end ArchimedeanHeightPairing
