module

public import ArchimedeanHeightPairing.Shift.Laws
import Mathlib.Tactic

/-!
# Local addition formulas over regular and singular cubics
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Shift

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}


variable {hn : n = 1 ∨ n = 2} {δ : Sign}


open WeierstrassCurve.Projective

theorem central_smooth (h : On (model 2 0) p) (hp : p ≠ pair 0 0) :
    Smooth (model 2 0) p := by
  rcases options h with rfl|⟨u,v,rfl⟩
  · exact smooth_origin _
  rw [smooth_pair,Affine.nonsingular_iff']
  have hh := on_pair.mp h
  refine ⟨hh,?_⟩
  by_contra! he
  rw [Affine.equation_iff'] at hh
  norm_num [model,ArchimedeanHeightPairing.Cubic.normal] at hh he
  have hu : u^2 = 0 := by
    linear_combination -12 * hh + 4 * u * he.1 + (6*v+u) * he.2
  have h₀ := sq_eq_zero_iff.mp hu
  have h₁ : v = 0 := by linear_combination (he.2 - h₀) / 2
  exact hp (by rw [h₀,h₁])

namespace Sign

@[expose] def triple (δ : Sign) (b : Fin 2) (s : ℂ) : Triple :=
  ![first b s,δ.second b s,1]

theorem triple_ne (δ : Sign) (b : Fin 2) (s : ℂ) : δ.triple b s ≠ 0 := by
  intro he; simpa [triple] using congrFun he 2

theorem triple_line (δ : Sign) (b : Fin 2) (s : ℂ) :
    line (δ.triple b s) = δ.sectionPoint b s := line_pair _ _

theorem triple_hol (δ : Sign) (b : Fin 2) (x : Raw) :
    ContMDiffAt R 𝓘(ℂ,Triple) ω (fun y : Raw => δ.triple b y.1) x := by
  have hf : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have hv : ContDiffAt ℂ ω (fun s => δ.triple b s) x.1 := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases b <;> fin_cases i <;> simp [triple,first,second] <;> fun_prop
  exact hv.contMDiffAt.comp x hf

theorem smooth_section (δ : Sign) (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ s = 0) :
    Smooth (W n b s) (δ.sectionPoint b s) := by
  by_cases h : b = 0
  · subst b
    exact smooth_pair.mpr (δ.smooth hn s)
  have hb' : b = 1 := by omega
  have hs := hb.resolve_left h
  subst b s
  let := infinity_elliptic hn
  exact (δ.on_section hn _ _).smooth

theorem nonsingular_of_equal (δ : Sign) (hn : n = 1 ∨ n = 2)
    (hb : b = 0 ∨ s = 0) (hB : B ≠ 0) (h : On (W n b s) (line B))
    (he : δ.triple b s 0 * B 2 = B 0 * δ.triple b s 2) :
    Smooth (W n b s) (line B) := by
  by_cases ht : b = 0
  · subst b
    by_cases h₂ : B 2 = 0
    · have hm : (line B).rep 2 = 0 := by
        by_contra he'
        exact ((line_coord hB 2).mp he') h₂
      rw [at_infinity h hm]
      exact smooth_origin _
    have hx := pair_of_last ((line_coord hB 2).mpr h₂)
    have hu : vec (line B) 2 0 = 2 := by
      rw [vec_triple hB,Pi.smul_apply,smul_eq_mul]
      change 2 * B 2 = B 0 * 1 at he
      rw [mul_one] at he
      rw [←he]
      field_simp
    rw [hu] at hx
    rw [←hx] at h ⊢
    exact smooth_two hn h
  have hb' : b = 1 := by omega
  have hs := hb.resolve_left ht
  subst b s
  let := infinity_elliptic hn
  exact h.smooth

theorem nonvanishing (δ : Sign) (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ s = 0)
    (hB : B ≠ 0) (h : On (W n b s) (line B)) :
    ∃ l : Law, l.run (W n b s) (δ.triple b s) B ≠ 0 := by
  have hp : (W n b s).toProjective.Nonsingular (δ.triple b s) := by
    rw [← smooth_line (δ.triple_ne _ _),δ.triple_line]
    exact δ.smooth_section hn hb
  by_cases he : δ.triple b s 0 * B 2 = B 0 * δ.triple b s 2
  · have hq := (smooth_line hB).mp (δ.nonsingular_of_equal hn hb hB h he)
    rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero hp hq with h'|h'
    · exact ⟨.chord,h'⟩
    · exact ⟨.tangent,h'⟩
  refine ⟨.chord,fun hz => ?_⟩
  exact addZ_ne_zero_of_X_ne hp.1 ((on_line hB).mp h) he (congrFun hz 2)

theorem formula (δ : Sign) (hn : n = 1 ∨ n = 2) (hb : b = 0 ∨ x.1 = 0)
    (h : x ∈ resolved n b) :
    ∃ f : Raw → P2, ContMDiffAt R P ω f x ∧
      ∀ᶠ y in 𝓝 x, ∀ a c : (W n b y.1).toAffine.Point, point a = δ.sectionPoint b y.1 →
        point c = y.2.1 → f y = point (a+c) := by
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hv := (vec_hol hi).comp (f := fun y : Raw => y.2.1) x hd.fst
  obtain ⟨l,hl⟩ := δ.nonvanishing hn hb (vec_ne hi) (by rw [vec_line hi]; exact on h)
  have hg := l.hol n b (δ.triple_hol b x) hv
  refine ⟨_,line_hol hg hl,?_⟩
  filter_upwards [hd.fst.continuousAt.eventually (coord_open hi),hg.continuousAt.eventually_ne hl]
    with y hy hn' a c ha hc
  exact l.sum (δ.triple_ne _ _) (vec_ne hy) (ha.trans (δ.triple_line _ _).symm)
    (hc.trans (vec_line hy).symm) hn'

end Sign

end ArchimedeanHeightPairing.Shift
