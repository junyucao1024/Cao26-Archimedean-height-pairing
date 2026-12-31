module

public import ArchimedeanHeightPairing.SemiFlat.Coordinates
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-!
# A smooth normalized partition over the moving period lattice
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat


abbrev Grid := Submodule.span ℤ (range (⇑Complex.basisOneI))

theorem grid_int (l : Grid) : ∃ m n : ℤ, l.val = m + n * Complex.I := by
  obtain ⟨m,hm⟩ := (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mp l.property 0
  obtain ⟨n,hn⟩ := (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mp l.property 1
  have hr : (m : ℝ) = l.val.re := hm
  have hi : (n : ℝ) = l.val.im := hn
  exact ⟨m,n,by apply Complex.ext <;> simp [hr,hi]⟩

theorem grid_cover (w : ℂ) : ∃ l : Grid, l.val + w ∈ tile := by
  let a := ⌊w.re⌋
  let b := ⌊w.im⌋
  have hm (j : Fin 2) : Complex.basisOneI j ∈ Grid :=
    Submodule.subset_span (mem_range_self j)
  let l : Grid := -(a • (⟨_,hm 0⟩ : Grid) + b • (⟨_,hm 1⟩ : Grid))
  refine ⟨l, tile_mem.mpr ?_⟩
  have he : l.val + w = ⟨Int.fract w.re,Int.fract w.im⟩ := by
    apply Complex.ext <;> simp [l,a,b,Complex.coe_basisOneI,Int.fract,
      -Int.self_sub_floor,sub_eq_neg_add]
  rw [he]
  exact ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

theorem tile_bound {w : ℂ} (hw : w ∈ tile) : ‖w‖ < 2 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := tile_mem.mp hw
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [abs_of_nonneg a,abs_of_nonneg c]
  linarith

namespace Cut

theorem finite (r : ℝ) : {l : Grid | ‖l.val‖ ≤ r}.Finite := by
  refine ((ZSpan.setFinite_inter Complex.basisOneI
    (Metric.isBounded_closedBall (x := (0:ℂ)) (r := r))).preimage_embedding (.subtype _)).subset ?_
  exact fun l hl => ⟨mem_closedBall_zero_iff.mpr hl,l.property⟩

@[expose] def shifts (r : ℝ) : Finset Grid := (finite (3 + r)).toFinset

theorem far {w : ℂ} {r : ℝ} {l : Grid} (hw : ‖w‖ < r) (hl : l ∉ shifts r) :
    3 < ‖l.val + w‖ := by
  simp only [shifts,Set.Finite.mem_toFinset,mem_ofPred_eq,not_le] at hl
  linarith [show ‖l.val‖ ≤ ‖l.val + w‖ + ‖w‖ by simpa using norm_sub_le (l.val + w) w]

@[expose] def bump : ContDiffBump (0:ℂ) := ⟨2,3,by norm_num,by norm_num⟩
@[expose] def normal (w : ℂ) := ∑' l : Grid, bump (l.val + w)
@[expose] def weight (w : ℂ) := bump w / normal w

variable {w : ℂ} {r : ℝ}

theorem sum (hw : ‖w‖ < r) :
    normal w = ∑ l ∈ shifts r, bump (l.val + w) := by
  refine tsum_eq_sum fun l hl => bump.zero_of_le_dist ?_
  rw [dist_zero_right]
  exact (far hw hl).le

theorem translate (w : ℂ) (a : Grid) : normal (a.val + w) = normal w := by
  unfold normal
  rw [← (Equiv.addRight a).tsum_eq (fun l : Grid => bump (l.val+w))]
  simp [add_assoc]

theorem pos (w : ℂ) : 0 < normal w := by
  obtain ⟨l,hl⟩ := grid_cover w
  rw [← translate w l,sum (tile_bound hl)]
  apply Finset.sum_pos' (fun _ _ => bump.nonneg)
  refine ⟨0,by simp [shifts]; norm_num,?_⟩
  rw [Submodule.coe_zero,zero_add,bump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (tile_bound hl).le)]
  exact one_pos

theorem smooth : ContDiff ℝ ∞ weight := by
  refine contDiff_iff_contDiffAt.mpr fun w =>
    bump.contDiff.contDiffAt.div ?_ (pos w).ne'
  let r := ‖w‖ + 1
  have he : normal =ᶠ[𝓝 w] fun z => ∑ l ∈ shifts r, bump (l.val + z) :=
    (continuous_norm.continuousAt.tendsto.eventually
      (eventually_lt_nhds (show ‖w‖ < r by unfold r; linarith))).mono fun _ hz => sum hz
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact ContDiffAt.sum fun l _ => bump.contDiff.contDiffAt.comp w
    (contDiffAt_const.add contDiffAt_id)

theorem zero (hw : 3 ≤ ‖w‖) : weight w = 0 := by
  rw [weight,bump.zero_of_le_dist (by rw [dist_zero_right]; exact hw),zero_div]

theorem unity (hw : ‖w‖ < r) : ∑ l ∈ shifts r, weight (l.val+w) = 1 := by
  simp only [weight,translate,← Finset.sum_div,← sum hw,div_self (pos w).ne']

end Cut
end ArchimedeanHeightPairing.SemiFlat
