module

public import ArchimedeanHeightPairing.Asymptotic.Rapid
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# The sheets over one coordinate

We cut the y-disc into two *disjoint* measurable pieces. On each, the
formula for a root extends to a holomorphic germ through every point in
the piece, including points on the cut. Multiplying by the m-th roots
of unity gives the entire fibre without repetitions.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}

@[expose] def side (d : Bool) : Set ℂ :=
  if d then {z | 0 ≤ z.re} else {z | z.re < 0}

theorem side_measurable (d : Bool) : MeasurableSet (side d) := by
  cases d
  · exact measurableSet_lt Complex.continuous_re.measurable measurable_const
  · exact measurableSet_le measurable_const Complex.continuous_re.measurable

theorem side_unique {e : Bool} (h : y ∈ side d) (h' : y ∈ side e) : d = e := by
  cases d <;> cases e <;> simp_all [side] <;> linarith

theorem side_exists (y : ℂ) : ∃ d, y ∈ side d := by
  rcases le_or_gt 0 y.re with h|h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

@[expose] def sign (d : Bool) : ℂ := if d then 1 else -1

theorem sign_ne (d : Bool) : sign d ≠ 0 := by cases d <;> simp [sign]

theorem in_slit (h : y ∈ side d) (hy : y ≠ 0) : sign d * y ∈ Complex.slitPlane := by
  cases d
  · change y.re < 0 at h
    simp [sign, Complex.mem_slitPlane_iff, h]
  · change 0 ≤ y.re at h
    simp only [sign, ↓reduceIte, one_mul, Complex.mem_slitPlane_iff]
    exact or_iff_not_imp_right.mpr fun hn => h.lt_of_ne fun he =>
      hy (Complex.ext he.symm (not_ne_iff.mp hn))

@[expose] def roots := Polynomial.nthRootsFinset c.m (1 : ℂ)

theorem card_roots : c.roots.card = c.m :=
  (Complex.isPrimitiveRoot_exp _ c.pos.ne').card_nthRootsFinset

theorem root_mem : b ∈ c.roots ↔ b ^ c.m = 1 := Polynomial.mem_nthRootsFinset c.pos 1

@[expose] def sheet (s : ℂ) (d : Bool) (b y : ℂ) :=
  b * ((s / c.a * sign d ^ c.n) ^ (c.m : ℂ)⁻¹) /
    ((sign d * y) ^ (c.m : ℂ)⁻¹) ^ c.n

theorem sheet_pow (s : ℂ) (d : Bool) (hb : b ∈ c.roots) (hy : c.n = 0 ∨ y ≠ 0) :
    c.sheet s d b y ^ c.m * y ^ c.n = s / c.a := by
  have hw : y ^ c.n ≠ 0 := by rcases hy with h|h; simp [h]; exact pow_ne_zero _ h
  rw [sheet, div_pow, mul_pow, c.root_mem.mp hb, one_mul, Complex.cpow_nat_inv_pow _ c.pos.ne',
    pow_right_comm, Complex.cpow_nat_inv_pow _ c.pos.ne', mul_pow]
  have hn := pow_ne_zero c.n (sign_ne d)
  field_simp

theorem sheet_ne (hs : s ≠ 0) (d : Bool) (hb : b ∈ c.roots) (hy : c.n = 0 ∨ y ≠ 0) :
    c.sheet s d b y ≠ 0 := by
  intro h
  have e := c.sheet_pow s d hb hy
  rw [h, zero_pow c.pos.ne', zero_mul] at e
  exact div_ne_zero hs c.unit e.symm

theorem cover (hs : s ≠ 0) (d : Bool) (he : x ^ c.m * y ^ c.n = s / c.a) :
    ∃ b ∈ c.roots, c.sheet s d b y = x := by
  have hy : c.n = 0 ∨ y ≠ 0 := by
    by_cases h : c.n = 0
    · exact Or.inl h
    · exact Or.inr fun hz => div_ne_zero hs c.unit <| he.symm.trans (by simp [hz, zero_pow h])
  have h1 : (1 : ℂ) ∈ c.roots := c.root_mem.mpr (one_pow _)
  have h0 := c.sheet_ne hs d h1 hy
  have e := c.sheet_pow s d h1 hy
  have hn := right_ne_zero_of_mul (he.trans_ne (div_ne_zero hs c.unit))
  refine ⟨x / c.sheet s d 1 y, c.root_mem.mpr ?_, ?_⟩
  · rw [div_pow, mul_right_cancel₀ hn (he.trans e.symm), div_self (pow_ne_zero _ h0)]
  · rw [show c.sheet s d (x / c.sheet s d 1 y) y =
        x / c.sheet s d 1 y * c.sheet s d 1 y by simp only [sheet]; ring,
      div_mul_cancel₀ _ h0]

theorem unique (hs : s ≠ 0) (d : Bool) (hy : c.n = 0 ∨ y ≠ 0) {b' : ℂ}
    (he : c.sheet s d b y = c.sheet s d b' y) : b = b' := by
  have h1 : (1 : ℂ) ∈ c.roots := c.root_mem.mpr (one_pow _)
  apply mul_right_cancel₀ (c.sheet_ne hs d h1 hy)
  simpa only [sheet, one_mul, ← mul_div_assoc, ← mul_assoc] using he

theorem sheet_hol (s : ℂ) (b : ℂ) (h : y ∈ side d) (hy : c.n = 0 ∨ y ≠ 0) :
    ContDiffAt ℂ ω (c.sheet s d b) y := by
  rcases hy with hn|hy
  · unfold sheet
    simp only [hn, pow_zero, div_one]
    exact contDiffAt_const
  · have hh : AnalyticAt ℂ (fun w => (sign d * w) ^ (c.m : ℂ)⁻¹) y :=
      (analyticAt_const.mul analyticAt_id).cpow analyticAt_const (in_slit h hy)
    exact (analyticAt_const.div (hh.pow _) (pow_ne_zero _
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
        (in_slit h hy)))))).contDiffAt

theorem sheet_deriv (hs : s ≠ 0) (hb : b ∈ c.roots)
    (h : y ∈ side d) (hy : c.n = 0 ∨ y ≠ 0) :
    deriv (c.sheet s d b) y = -(c.n / c.m : ℂ) * c.sheet s d b y / y := by
  by_cases hn : c.n = 0
  · unfold sheet
    simp [hn]
  have hy' := hy.resolve_left hn
  have hm := c.pos.ne'
  have hx := c.sheet_ne hs d hb hy
  have hf := ((c.sheet_hol s b h hy).differentiableAt (by simp)).hasDerivAt
  have H := (hf.pow c.m).mul ((hasDerivAt_id' y).pow c.n)
  have he := H.unique ((hasDerivAt_const y (s / c.a)).congr_of_eventuallyEq
    ((isOpen_ne.eventually_mem hy').mono fun z hz => c.sheet_pow s d hb (Or.inr hz)))
  simp only [mul_one, Pi.pow_apply] at he
  have he' := congrArg (fun u => u * (c.sheet s d b y * y)) he
  simp only [zero_mul] at he'
  have em : c.sheet s d b y ^ (c.m - 1) * c.sheet s d b y = c.sheet s d b y ^ c.m := by
    rw [← pow_succ, Nat.sub_add_cancel c.pos]
  have en : y ^ (c.n - 1) * y = y ^ c.n := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  have hh : (c.m * deriv (c.sheet s d b) y * y + c.n * c.sheet s d b y) *
      (c.sheet s d b y ^ c.m * y ^ c.n) = 0 := by
    calc
      _ = (c.m * (c.sheet s d b y ^ (c.m - 1) * c.sheet s d b y) *
        deriv (c.sheet s d b) y * y ^ c.n * y +
        c.sheet s d b y ^ c.m * c.n * (y ^ (c.n - 1) * y) * c.sheet s d b y) := by
          rw [em, en]; ring
      _ = _ := by convert he' using 1; ring
  have heq := (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy'))
  have hm' : (c.m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp
  linear_combination heq

end Cross
end ArchimedeanHeightPairing
