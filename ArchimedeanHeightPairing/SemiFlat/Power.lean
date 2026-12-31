module

public import ArchimedeanHeightPairing.SemiFlat.Rigidity
public import ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier
public import ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2
import Mathlib.Tactic

/-!
# The non-torsion translation and the finite-index power
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixC InnerProductSpace

variable {n m : ℕ} {ε δ : ℝ} {μ ψ : ℂ → ℂ}
    {γ : Form ℂ Base} {k g : Base → ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {d : F.Chart (↑(0 : ℂ))}


section
omit [IsManifold 𝓘(ℂ,E) ω X]

theorem Motion.inverse (M : Motion P n m ε μ ψ) :
    Motion P⁻¹ n m ε (fun z => (μ z)⁻¹) ψ := by
  refine ⟨M.order,M.power,M.pos,⟨M.multiplier.1.inv M.multiplier.2,
    fun z hz => inv_ne_zero (M.multiplier.2 z hz)⟩,M.unit,?_,M.small,?_⟩
  · rcases M.origin with h|h
    · exact Or.inr (congrArg Inv.inv h)
    · exact Or.inl (by rw [h,inv_inv])
  intro s hs
  obtain ⟨C,t,hu,ht,h⟩ := M.localModel s hs
  refine ⟨C,fun z => -t z,hu,⟨?_,?_⟩,?_⟩
  · simp only [mul_neg]
    exact fun z hz => (ht.1 _ hz).neg
  · intro z hz w
    change P.e.symm _ = _
    apply P.e.injective
    rw [P.e.apply_symm_apply,ht.2 _ hz]
    simp only [mul_neg,add_assoc,neg_add_cancel,add_zero]
  filter_upwards [h] with w hw
  exact ⟨hw.1,by rw [hw.2,mul_neg,Complex.exp_neg]⟩

theorem Motion.iterate (M : Motion P n 1 ε μ ψ) (hm : 1 ≤ m) :
    Motion (P^m) n m ε μ ψ := by
  refine ⟨M.order,hm,M.pos,M.multiplier,M.unit,M.origin,M.small,?_⟩
  intro s hs
  obtain ⟨C,t,hu,ht,h⟩ := M.localModel s hs
  simp only [Nat.cast_one,one_mul] at ht
  refine ⟨C,t,hu,⟨fun z hz => analyticAt_const.mul (ht.1 _ hz),?_⟩,h⟩
  intro z hz w
  rw [Over.pow_iter,ht.iter hz w m]

theorem Motion.not_period (M : Motion P n 1 ε μ ψ) (hn : n = 1 ∨ n = 2)
    (a : ℕ) (ha : 1 ≤ a) : ∃ s ∈ puncturedDisk ε,
      ∀ j : ℤ, (μ s)^a ≠ (s^n * ψ s)^j := by
  have hh : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ s ∈ puncturedDisk δ, ∀ j : ℤ, (μ s)^a ≠ (s^n * ψ s)^j := by
    rcases hn with rfl|rfl
    · simp only [pow_one]
      exact RemarkC2.remarkC2_multiplier_nonTorsion ε μ ψ M.pos M.multiplier M.unit M.origin
        (by simpa only [pow_one] using M.small) a ha
    exact SectionAndMultiplier.multiplier_nonTorsion_fixed_k M.pos M.multiplier M.unit M.origin
      M.small a ha
  obtain ⟨δ,hδ,hle,h⟩ := hh
  have hs : ((δ/2:ℝ):ℂ) ∈ puncturedDisk δ := by
    rw [mem_puncturedDisk,Complex.norm_real,Real.norm_of_nonneg (half_pos hδ).le]
    exact ⟨half_lt_self hδ,Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'⟩
  exact ⟨_,puncturedDisk_mono hle hs,h _ hs⟩

theorem Motion.infinite (M : Motion P n 1 ε μ ψ) (hn : n = 1 ∨ n = 2) :
    ¬ IsOfFinOrder P := by
  intro h
  obtain ⟨a,ha,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  obtain ⟨s,hs,hne⟩ := M.not_period hn a ha
  obtain ⟨C,t,hu,ht,h⟩ := M.localModel s hs
  simp only [Nat.cast_one,one_mul] at ht
  obtain ⟨hq,hμ⟩ := h.self_of_nhds
  have hv := ht.iter hu 0 a
  rw [← Over.pow_iter,he,zero_add] at hv
  have hv' : C.p (s,(a:ℂ) * t s) = C.p (s,0) := hv.symm
  obtain ⟨i,j,hij⟩ := (C.periods s hu _ _).mp hv'
  rw [sub_zero] at hij
  apply hne j
  rw [hq,hμ,← Complex.exp_natCast_mul,← Complex.exp_intCast_mul]
  have h' : (a:ℂ) * (2 * Real.pi * Complex.I * t s) =
      i * (2 * Real.pi * Complex.I) + j * (2 * Real.pi * Complex.I * C.τ s) := by
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hij
  rw [h',Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

end

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

theorem even_power (S : Symplectic E X) (hu : Uniformized F) (P : Over E F.π) (c : F.Chart b) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ action c (P^m) = 1 ∧
      (∀ x, S.multiplier (P^m) x = 1) ∧
      ∀ y ∈ F.bad, ∃ e : F.Chart y, action e (P^m) = 1 := by
  obtain ⟨H,_,hH,h⟩ := geometric_index S hu
  let k := H.index.factorial
  let l := orderOf (action c P)
  have hk : 0 < k := Nat.factorial_pos _
  have hl : 0 < l := orderOf_pos _
  have hm : P ^ (k * (2 * l)) ∈ H := by
    rw [pow_mul]
    exact H.pow_mem (hH P) _
  refine ⟨k*(2*l),le_trans (show 2 ≤ 2*l by omega) (Nat.le_mul_of_pos_left _ hk),
    (even_two.mul_right _).mul_left _,?_,h _ hm⟩
  rw [map_pow,← mul_assoc,mul_comm,pow_mul,show action c P ^ l = 1 from pow_orderOf_eq_one _,
    one_pow]

end ArchimedeanHeightPairing.SemiFlat
