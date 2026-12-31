module

public import ArchimedeanHeightPairing.Primitive.Maximum
import Mathlib.Tactic

/-!
# Comparison with the limit at infinity

The test achieves its maximum on a compact superlevel set. A large
positive exponent puts that maximum in the interior.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace SphereMaximum

open Lelong

@[expose] def vanish (T : Finset ℂ) (w : ℂ) := ∏ p ∈ T, (w - p)

theorem hol (T : Finset ℂ) : ContDiff ℂ ω (vanish T) := by
  induction T using Finset.induction_on with
  | empty => simpa [show vanish ∅ = fun _ => 1 by ext; simp [vanish]] using
      (contDiff_const (𝕜 := ℂ) (E := ℂ) (n := ω) (c := (1 : ℂ)))
  | insert a T ha ih =>
    rw [show vanish (insert a T) = fun z => (z-a) * vanish T z by
      ext; simp [vanish,Finset.prod_insert ha]]
    exact (contDiff_id.sub contDiff_const).mul ih

theorem nonzero {T : Finset ℂ} {w : ℂ} : vanish T w ≠ 0 ↔ w ∉ T := by
  simp [vanish,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem bound {g : ℂ → ℝ} {l : ℝ} {T : Set ℂ} {x : ℂ} (hT : T.Finite)
    (hc : Continuous g) (hl : Tendsto g (cocompact ℂ) (𝓝 l))
    (hg : ∀ w ∉ T, ContDiffAt ℝ ∞ g w ∧ dd g w ≤ 0) (hx : x ∉ T) : g x ≤ l := by
  by_contra! hh
  obtain ⟨a,ha,hx'⟩ := exists_between hh
  obtain ⟨K,hK,hk⟩ := mem_cocompact.mp (hl.eventually (gt_mem_nhds ha))
  have hi {y : ℂ} (hy : a < g y) : y ∈ K := by
    by_contra he
    exact not_lt.mpr hy.le (hk he)
  let Q := vanish hT.toFinset
  have hQ (w : ℂ) : Q w ≠ 0 ↔ w ∉ T := nonzero.trans (by simp)
  have hu := (hol hT.toFinset).continuous
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    ((smooth_square 0).continuous.add (hu.norm.pow 2)).continuousOn
  let n := max 0 ((M - penalty Q x) / (g x - a) + 1)
  have hn : 0 ≤ n := le_max_left ..
  have hn' : M - penalty Q x < n * (g x - a) :=
    (div_lt_iff₀ (sub_pos.mpr hx')).mp ((lt_add_one _).trans_le (le_max_right ..))
  have ht : Continuous (test g Q n) :=
    (((continuous_const.mul hc).add (smooth_square _).continuous).rexp).mul (hu.norm.pow 2)
  obtain ⟨y,hy,h⟩ := hK.exists_isMaxOn ⟨x,hi hx'⟩ ht.continuousOn
  have hl' : test g Q n x ≤ test g Q n y := h (hi hx')
  have hp : 0 < test g Q n x := positive g ((hQ x).mpr hx)
  have he : Q y ≠ 0 := by
    intro e
    have := hp.trans_le hl'
    simp [test,e] at this
  have hh' := Real.log_le_log hp hl'
  rw [log_test g ((hQ x).mpr hx),log_test g he] at hh'
  have hb : penalty Q y ≤ M := by
    have h1 : square 0 y + ‖Q y‖^2 ≤ M := (le_abs_self _).trans (hM y hy)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ‖Q y‖^2 by positivity)
    change square 0 y + Real.log (‖Q y‖^2) ≤ M
    linarith
  have hy' : a < g y := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle hn]
  obtain ⟨h1,h2⟩ := hg y ((hQ y).mp he)
  apply excludes hn h1 h2 (hol _).contDiffAt he (h.isLocalMax _)
  exact Filter.mem_of_superset (hc.continuousAt.eventually (lt_mem_nhds hy')) fun _ h => hi h

end SphereMaximum

end ArchimedeanHeightPairing.Elliptic
