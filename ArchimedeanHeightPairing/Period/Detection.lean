module

public import ArchimedeanHeightPairing.Elliptic.Continuation
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Detecting an irrational translation by a rational linear functional

The coefficients of a nontorsion constant translation cannot both
belong to ℚ. A linear functional annihilating 1 but detecting one
coefficient removes all integral ambiguities in the lifts.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

namespace Patch

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Shifted.iter (h : C.Shifted P s a b) (z : ℂ) (n : ℕ) :
    P.e^[n] (C.fibre s z) = C.fibre s (z+n*point (C.τ s) a b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]
    congr 1
    push_cast
    ring

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Shifted.torsion {r t : ℚ} (hs : s ∈ C.U) (h : C.Shifted P s (r:ℝ) (t:ℝ))
    (z : ℂ) : ¬ Aperiodic P (C.fibre s z) := by
  intro hp
  apply hp (r.den * t.den) (Nat.mul_pos r.den_pos t.den_pos)
  rw [h.iter, fibre, fibre, C.periods _ hs, add_sub_cancel_left]
  refine ⟨r.num*t.den, t.num*r.den, ?_⟩
  have hn : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have hn' : (t.den : ℂ) ≠ 0 := by exact_mod_cast t.den_pos.ne'
  unfold point
  push_cast
  rw [Rat.cast_def, Rat.cast_def]
  field_simp

theorem FixedBetti.irrational [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (h : C.FixedBetti P a b) (hs : s ∈ C.U) (hp : ¬ IsOfFinOrder P) :
    ¬ (a ∈ Submodule.span ℚ {(1:ℝ)} ∧ b ∈ Submodule.span ℚ {(1:ℝ)}) := by
  rintro ⟨ha,hb⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hb
  simp only [Rat.smul_def,mul_one] at hr ht
  obtain ⟨w,⟨x,hx,hx'⟩,hw⟩ := ((frequent hp s).and_eventually
    (C.isOpen.eventually_mem hs)).exists
  obtain ⟨z,hz⟩ := C.onto _ hw _ hx
  rw [← hr,← ht] at h
  exact (h w hw).torsion hw z (by unfold fibre; rwa [hz])

end Patch

structure Detector where
  map : ℝ →ₗ[ℚ] ℝ
  integral : map 1 = 0

namespace Detector

theorem separate {a : ℝ} (ha : a ∉ Submodule.span ℚ {(1:ℝ)}) :
    ∃ χ : Detector, χ.map a ≠ 0 := by
  obtain ⟨l,hl,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  let f := (LinearMap.toSpanSingleton ℚ ℝ 1).comp l
  have he (x) : f x = (l x:ℝ) := by simp [f]
  have hn : l 1 = 0 := by
    have ht : l 1 ∈ (Submodule.span ℚ {(1:ℝ)}).map l :=
      Submodule.mem_map_of_mem (Submodule.subset_span (mem_singleton _))
    rwa [h, Submodule.mem_bot] at ht
  exact ⟨⟨f,by rw [he,hn,Rat.cast_zero]⟩, by change f a ≠ 0; rw [he]; exact_mod_cast hl⟩

theorem exists_of_translation [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (h : C.FixedBetti P a b) (hs : s ∈ C.U) (hp : ¬ IsOfFinOrder P) :
    ∃ χ : Detector, ¬(χ.map a = 0 ∧ χ.map b = 0) := by
  by_cases ha : a ∈ Submodule.span ℚ {(1:ℝ)}
  · obtain ⟨χ,hχ⟩ := separate (a := b) (fun hb => h.irrational hs hp ⟨ha,hb⟩)
    exact ⟨χ,fun e => hχ e.2⟩
  · obtain ⟨χ,hχ⟩ := separate ha
    exact ⟨χ,fun e => hχ e.1⟩

theorem int (χ : Detector) (n : ℤ) : χ.map n = 0 := by
  simpa [χ.integral] using map_zsmul χ.map n (1:ℝ)

theorem combine (χ : Detector) (i : Patch.Triple) (a b : ℝ) :
    χ.map (Patch.combine i a b) = i.2.1 * χ.map a + i.2.2 * χ.map b := by
  unfold Patch.combine
  simp only [← zsmul_eq_mul, map_add, χ.int, zero_add, map_zsmul]

end Detector
end Elliptic
end ArchimedeanHeightPairing
