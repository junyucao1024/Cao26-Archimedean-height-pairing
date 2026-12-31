module

public import ArchimedeanHeightPairing.Scroll.Extraction
import Mathlib.Tactic

/-!
# Change of trivialization and the common projective closure
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}


variable {a : Fin 3 → ℕ} {u : Triple} {x : Raw}

@[expose] def scale (a : Fin 3 → ℕ) (w : ℂ) (u : Triple) : Triple :=
  fun i => w ^ a i * u i

@[expose] def act (a : Fin 3 → ℕ) (w : ℂ) (p : P2) : P2 :=
  line (scale a w p.rep)

theorem scale_ne (hw : w ≠ 0) (hu : u ≠ 0) : scale a w u ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact fun h => mul_ne_zero (pow_ne_zero (a i) hw) hi (congrFun h i)

theorem act_line (a : Fin 3 → ℕ) (w : ℂ) (hu : u ≠ 0) :
    act a w (line u) = line (scale a w u) := by
  obtain ⟨c,hc,hr⟩ := rep_multiple hu (line_mk hu)
  rw [act,hr,show scale a w (c • u) = c • scale a w u by
    ext i; simp only [scale,Pi.smul_apply,smul_eq_mul]; ring,line_smul hc]

theorem act_act (hw : w ≠ 0) (a : Fin 3 → ℕ) (p : P2) :
    act a w⁻¹ (act a w p) = p := by
  change act a w⁻¹ (line (scale a w p.rep)) = p
  rw [act_line _ _ (scale_ne hw p.rep_ne_zero),
    show scale a w⁻¹ (scale a w p.rep) = p.rep by
      ext i; simp only [scale,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hw)],line_rep]

@[expose] def change (n : ℕ) (x : Raw) : Raw :=
  (x.1⁻¹,act weight x.1⁻¹ x.2.1,act (secondWeight n) x.1⁻¹ x.2.2)

theorem involution (n : ℕ) (h : x.1 ≠ 0) : change n (change n x) = x := by
  simp only [change,act_act (inv_ne_zero h)]
  rw [inv_inv]

theorem transition (n : ℕ) (hs : s ≠ 0) (u v : Triple) :
    tensor n 1 s⁻¹ (scale weight s⁻¹ u) (scale (secondWeight n) s⁻¹ v) =
      (s⁻¹ ^ 14) • tensor n 0 s u v := by
  ext a
  obtain ⟨t,rfl⟩ := index.surjective a
  rw [Pi.smul_apply,smul_eq_mul,tensor_index,tensor_index]
  simp only [scale,inv_pow]
  have he : s ^ 14 = s ^ degree n 1 t * s ^ degree n 0 t *
      s ^ weight t.2.2.1 * s ^ secondWeight n t.2.2.2 := by
    rw [← pow_add,← pow_add,← pow_add,complement]
  rw [he]
  field_simp

theorem chart_change (n : ℕ) (h : x.1 ≠ 0) :
    chart n 1 (change n x) = chart n 0 x := by
  rw [chart,change,chart]
  exact (embed_line n 1 x.1⁻¹ (scale_ne (inv_ne_zero h) x.2.1.rep_ne_zero)
    (scale_ne (inv_ne_zero h) x.2.2.rep_ne_zero)).trans
      ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,(transition n h _ _).symm⟩)

theorem chart_change' (n : ℕ) (h : x.1 ≠ 0) :
    chart n 0 (change n x) = chart n 1 x := by
  rw [← chart_change n (show (change n x).1 ≠ 0 from inv_ne_zero h),involution n h]

theorem chart_overlap (n : ℕ) (h : b ≠ d) (hx : x.1 ≠ 0) :
    chart n b (change n x) = chart n d x := by
  fin_cases b <;> fin_cases d
  · exact (h rfl).elim
  · exact chart_change' n hx
  · exact chart_change n hx
  · exact (h rfl).elim

theorem chart_disjoint (h : b ≠ d) {y : Raw} (he : chart n b y = chart n d x) :
    x.1 ≠ 0 := by
  obtain ⟨i,hi⟩ := exists_coord y.2.1
  obtain ⟨j,hj⟩ := exists_coord y.2.2
  have hn : (chart n b y).rep (index (b,0,i,j)) ≠ 0 := embed_coord.mpr ⟨hi,hj⟩
  rw [he,chart] at hn
  intro hx
  rw [hx] at hn
  exact hn (embed_zero h)

theorem same (h : b ≠ d) {y : Raw} :
    chart n b y = chart n d x ↔ x.1 ≠ 0 ∧ y = change n x := by
  constructor
  · intro he
    have hx := chart_disjoint h he
    exact ⟨hx,injective n b (he.trans (chart_overlap n h hx).symm)⟩
  rintro ⟨hx,rfl⟩
  exact chart_overlap n h hx

variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace H] {I : ModelWithCorners ℂ A H} [TopologicalSpace M]
    [ChartedSpace H M] {z : M}

theorem act_hol {u : M → P2} {w : M → ℂ} (a : Fin 3 → ℕ)
    (hw : ContMDiffAt I 𝓘(ℂ) ω w z) (hu : ContMDiffAt I P ω u z) (hn : w z ≠ 0) :
    ContMDiffAt I P ω (fun y => act a (w y) (u y)) z := by
  obtain ⟨i,hi⟩ := exists_coord (u z)
  have hv := (vec_hol hi).comp z hu
  have hv' : ContMDiffAt I 𝓘(ℂ,Triple) ω (fun y => scale a (w y) (vec (u y) i)) z :=
    contMDiffAt_pi_module_iff.mpr fun j =>
      (hw.pow (a j)).mul (contMDiffAt_pi_module_iff.mp hv j)
  refine (line_hol hv' (scale_ne hn (vec_ne hi))).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.eventually (coord_open hi)] with y hy
  exact (congrArg (act a (w y)) (vec_line hy).symm).trans (act_line a _ (vec_ne hy))

theorem change_hol (n : ℕ) (hx : x.1 ≠ 0) : ContMDiffAt R R ω (change n) x := by
  have hf : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have hg : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hw := hf.inv₀ hx
  exact hw.prodMk ((act_hol weight hw hg.fst (inv_ne_zero hx)).prodMk
    (act_hol (secondWeight n) hw hg.snd (inv_ne_zero hx)))

end ArchimedeanHeightPairing.Scroll
