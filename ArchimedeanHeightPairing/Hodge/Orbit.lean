module

public import ArchimedeanHeightPairing.Hodge.Index
import Mathlib.Tactic

/-!
# Parabolic action on Kähler classes

The difference has degree zero. Its next difference lies on the
fibre ray. Summing the two differences gives the quadratic formula
and the class limit, with the coefficient appearing in the weak limit.
-/

public section
noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace ArchimedeanHeightPairing.Hodge.Action

variable {G : Type*} [Group G] (A : Action G) {g : G} {x : Space}

@[expose] def change (g : G) (x : Space) := A.R g x - x
@[expose] def slope (g : G) (x : Space) := A.coefficient g (A.change g x)

theorem vertical (g : G) (x : Space) : degree (A.change g x) = 0 :=
  sub_eq_zero.mpr (A.degree_invariant g x)

theorem change_type (g : G) (hx : type11 x) : type11 (A.change g x) :=
  sub_eq_zero.mpr ((A.hodge g x hx).trans hx.symm)

theorem next (hg : g ∈ A.subgroup) (hx : type11 x) :
    A.R g (A.change g x) = A.change g x + A.slope g x • fibre :=
  (sub_eq_iff_eq_add'.mp (A.formula hg (A.change_type g hx) (A.vertical g x)))

theorem add_change (g : G) (x : Space) : A.R g x = x + A.change g x :=
  (add_sub_cancel x (A.R g x)).symm

theorem orbit (hg : g ∈ A.subgroup) (hx : type11 x) (n : ℕ) :
    A.R (g^n) x = x + (n:ℝ) • A.change g x +
      ((n:ℝ) * (n - 1) / 2 * A.slope g x) • fibre := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_add,map_add,map_smul,map_smul,
      A.next hg hx,A.fixed,A.add_change g x,Nat.cast_succ]
    module

theorem limit (hg : g ∈ A.subgroup) (hx : type11 x) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹ • A.R (g^n) x) atTop
      (𝓝 ((A.slope g x / 2) • fibre)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h₁ := (ht.pow 2).smul (tendsto_const_nhds (x := x))
  have h₂ := ht.smul (tendsto_const_nhds (x := A.change g x))
  have h₃ := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const
    (A.slope g x / 2)).smul (tendsto_const_nhds (x := fibre))
  have h := (h₁.add h₂).add h₃
  simp only [zero_pow (by decide : 2 ≠ 0),zero_smul,zero_add,sub_zero,one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [A.orbit hg hx,smul_add,smul_add,smul_smul,smul_smul,inv_pow]
  congr 2 <;> field_simp

theorem cup_add (x y z : Space) : cup (x + y) z = cup x z + cup y z := by
  simp only [cup, degree, pairing, middle, Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem cup_shift (x y : Space) (a : ℝ) :
    cup x (y + a • fibre) = cup x y + a * degree x := by
  simp [cup, degree, pairing, middle, fibre]
  ring

theorem energy (hg : g ∈ A.subgroup) (hx : type11 x) :
    A.slope g x * degree x = ‖(middle (A.change g x)).1‖^2 := by
  have e := A.isometry g x (A.change g x)
  rw [A.next hg hx,cup_shift,A.degree_invariant,A.add_change g x,cup_add] at e
  have ee : cup (A.change g x) (A.change g x) = -(‖(middle (A.change g x)).1‖^2) := by
    rw [cup,A.vertical,negative_sq (middle (A.change g x)) (A.change_type g hx),mul_zero,zero_mul,zero_add,zero_add]
  rw [ee] at e
  linarith

theorem fixed_of_zero (hg : g ∈ A.subgroup) (hx : type11 x) (hd : 0 < degree x)
    (ha : A.slope g x = 0) : A.change g x = 0 := by
  have he := A.energy hg hx
  rw [ha,zero_mul,eq_comm,sq_eq_zero_iff,norm_eq_zero] at he
  have hp := primitive _ (A.vertical g x)
  have hm : middle (A.change g x) = 0 := Prod.ext he (A.change_type g hx)
  have hl : lift 0 = 0 := rfl
  rw [hm,hl,add_zero] at hp
  have h := A.isometry g x x
  rw [A.add_change g x,hp,cup_shift] at h
  have hh (a : ℝ) : cup (x + a • fibre) x = cup x x + a * degree x := by
    simp [cup, degree, pairing, middle, fibre]
    ring
  have hd' : degree (x + (A.change g x).1 • fibre) = degree x := by simp [degree,fibre]
  rw [hh,hd'] at h
  have h₀ : (A.change g x).1 * degree x = 0 := by linarith
  have hz := (mul_eq_zero.mp h₀).resolve_right hd.ne'
  exact hp.trans (by rw [hz,zero_smul])

end ArchimedeanHeightPairing.Hodge.Action
