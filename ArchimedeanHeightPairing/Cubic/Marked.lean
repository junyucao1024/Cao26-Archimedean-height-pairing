module

public import ArchimedeanHeightPairing.Cubic.Section
import Mathlib.Tactic

/-!
# The marked relative Tate equation on the full disc
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open ArchimedeanHeightPairing.NonHolder.Core

structure Marked (n : ℕ) where
  order : n = 1 ∨ n = 2
  ε : ℝ
  pos : 0 < ε
  ψ : ℂ → ℂ
  D : ℂ → ℂ
  μ : ℂ → ℂ
  leading : ψ 0 = -2
  scale : D 0 = 1
  origin : μ 0 = 2
  unit : IsHolomorphicUnitOn (openDisk ε) ψ
  analytic : AnalyticOnNhd ℂ D (openDisk ε)
  multiplier : IsHolomorphicUnitOn (openDisk ε) μ
  equation : ∀ s ∈ openDisk ε, Match (model n s) (s^n * ψ s) (D s)
  sectionData : ∀ s ∈ openDisk ε, Band (s^n * ψ s) (μ s) ∧ μ s ≠ 1 ∧
    U 1 (D s) (s^n * ψ s) (μ s) = 2 ∧ V 1 (D s) (s^n * ψ s) (μ s) = -4 + s ^ 6

namespace Marked

theorem exists_marked (hn : n = 1 ∨ n = 2) : Nonempty (Marked n) := by
  obtain ⟨ψ,D,hψ,hD,h₀,h₁,hm⟩ := local_model hn
  let Q := fun s : ℂ => s ^ n * ψ s
  have hq : AnalyticAt ℂ Q 0 := (analyticAt_id.pow n).mul hψ
  have hz : Q 0 = 0 := by simp [Q,zero_pow (show n ≠ 0 by omega)]
  have hu := hψ.continuousAt.eventually_ne (show ψ 0 ≠ 0 by norm_num [h₀])
  have hp : ∀ᶠ s in 𝓝[≠] (0:ℂ), Q s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with s hs h
    exact mul_ne_zero (pow_ne_zero _ (show s ≠ 0 from hs)) h
  obtain ⟨μ,hμ,h₂,hc⟩ := solve_both hq hD hz h₁ hm hp
  have hall := hψ.eventually_analyticAt.and (hu.and (hD.eventually_analyticAt.and
    (hμ.eventually_analyticAt.and (hm.and hc))))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨⟨hn,ε,hε,ψ,D,μ,h₀,h₁,h₂,
    ⟨fun _ hs => (he hs).1.differentiableAt.differentiableWithinAt,fun _ hs => (he hs).2.1⟩,
    fun _ hs => (he hs).2.2.1,
    ⟨fun _ hs => (he hs).2.2.2.1.differentiableAt.differentiableWithinAt,
      fun _ hs => (he hs).2.2.2.2.2.1.nz⟩,
    fun _ hs => (he hs).2.2.2.2.1,fun _ hs => (he hs).2.2.2.2.2⟩⟩

variable (M : Marked n)

@[expose] def Q (s : ℂ) := s^n * M.ψ s

include M in
theorem positive : 1 ≤ n := by rcases M.order with h|h <;> omega

@[simp] theorem zero : M.Q 0 = 0 := by simp [Q,zero_pow (Nat.ne_of_gt M.positive)]

theorem nonzero (hs : s ∈ puncturedDisk M.ε) : M.Q s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (show s ≠ 0 from hs.2)) (M.unit.2 _ hs.1)

theorem parameter (hs : s ∈ openDisk M.ε) : AnalyticAt ℂ M.Q s :=
  (analyticAt_id.pow n).mul (M.unit.1.analyticOnNhd isOpen_ball _ hs)

theorem small (hs : s ∈ openDisk M.ε) : ‖M.Q s‖ < 1 := (M.sectionData _ hs).1.small

theorem curve (hs : s ∈ openDisk M.ε) :
    change 1 (M.equation _ hs).nz • model n s = complexTateCurve (M.Q s) :=
  (M.equation _ hs).curve rfl rfl

theorem regular (hs : s ∈ puncturedDisk M.ε) : (model n s).IsElliptic := by
  have h := (isElliptic_complexTateCurve (M.nonzero hs) (M.small hs.1)).isUnit
  rw [← M.curve hs.1,variableChange_Δ] at h
  exact ⟨isUnit_of_mul_isUnit_right h⟩

end Marked
end ArchimedeanHeightPairing.Cubic
