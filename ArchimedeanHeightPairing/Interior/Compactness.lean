module

public import ArchimedeanHeightPairing.Interior.Equation
import Mathlib.Tactic

/-!
# Local compactness for a family of Poisson equations

All three hypotheses are local on the chosen closed ball. After
passing to an interior ball the same subsequence provides the
function, both partial derivatives and the Hölder seminorms.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ} {a b r : ℝ} {c : ℂ} {σ : ℕ → ℕ}

structure Convergence (a : ℝ) (K : Set ℂ) (f : ℕ → ℂ → ℝ) (u : ℂ → ℝ) : Prop where
  value : TendstoUniformlyOn f u atTop K
  der : ∀ i, TendstoUniformlyOn (fun n => D i (f n)) (D i u) atTop K
  holder : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ Seminorm a K (D i u) C
  error : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, Seminorm a K (D i (f n) - D i u) ε

theorem exponent (ha : 0 < a) (ha' : a < 1) :
    ∃ p : ℝ, 2 < p ∧ 1 - 2 / p = a := by
  have hp := sub_pos.mpr ha'
  refine ⟨2 / (1-a), (lt_div_iff₀ hp).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem Estimates.moduli (h : Estimates K f) (ha : 0 < a) (ha' : a < 1) :
    Modulus a f ∧ ∀ i, Modulus a (fun n => D i (f n)) := by
  obtain ⟨p,hp,he⟩ := exponent ha ha'
  rw [← he]
  exact ⟨morrey hp h.cut (h.der p hp.le),fun i =>
    morrey hp (h.cut.der i) (h.hess p hp.le i)⟩

theorem Estimates.extract (h : Estimates K f) (hk : IsCompact K)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
      Convergence a univ (f ∘ σ) u := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨hm,hd⟩ := h.moduli (ha.trans hb) hb'
  obtain ⟨σ,hσ,u,v,w,hu,hv,hw⟩ := triple hk (ha.trans hb) h.cut hm hd
  obtain ⟨hs,hf⟩ := identify (h.cut.comp hσ) hu hv hw
  refine ⟨σ,hσ,u,hs,hu.tendstoUniformlyOn,fun i => (hf i).tendstoUniformlyOn,fun i => ?_,
    fun i => (interpolate ha hb ((hd i).comp hσ) (hf i)).2⟩
  obtain ⟨C,hC,he⟩ := ((h.moduli ha ha').2 i).comp hσ
  exact ⟨C,hC,fun x _ y _ =>
    le_of_tendsto (((hf i).tendsto_at x).sub ((hf i).tendsto_at y)).norm
      (he.mono fun _ hn => hn x y)⟩

theorem Convergence.transfer (h : Convergence a K f u) (hl : L ⊆ K)
    (he : ∀ᶠ n in atTop, ∀ x ∈ L, f n =ᶠ[𝓝 x] g n)
    (hv : ∀ x ∈ L, u =ᶠ[𝓝 x] v) : Convergence a L g v := by
  have hd (i) : ∀ᶠ n in atTop, EqOn (D i (f n)) (D i (g n)) L :=
    he.mono fun _ hn x hx => d_eq (hn x hx) i
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he,Metric.tendstoUniformlyOn_iff.mp h.value ε hε] with n hn hε' x hx
    rw [← (hn x hx).self_of_nhds,← (hv x hx).self_of_nhds]
    exact hε' _ (hl hx)
  · intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hd i,Metric.tendstoUniformlyOn_iff.mp (h.der i) ε hε] with n hn hε' x hx
    rw [← hn hx,← d_eq (hv x hx)]
    exact hε' _ (hl hx)
  · intro i
    obtain ⟨C,hC,hb⟩ := h.holder i
    refine ⟨C,hC,fun x hx y hy => ?_⟩
    rw [← d_eq (hv x hx),← d_eq (hv y hy)]
    exact hb _ (hl hx) _ (hl hy)
  intro i ε hε
  filter_upwards [hd i,h.error i ε hε] with n hn hε' x hx y hy
  simp only [Pi.sub_apply,← hn hx,← hn hy,← d_eq (hv x hx),← d_eq (hv y hy)]
  exact hε' _ (hl hx) _ (hl hy)

theorem Data.extract (h : Data (closedBall c r) f) (hr : 0 < r)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
      Convergence a (closedBall c (r/4)) (f ∘ σ) u := by
  obtain ⟨g,hg,he⟩ := h.interior hr
  obtain ⟨σ,hσ,u,hu,hl⟩ := hg.extract (isCompact_closedBall ..) ha ha'
  exact ⟨σ,hσ,u,hu,hl.transfer (subset_univ _)
    (Eventually.of_forall fun n z hz => he (σ n) z hz) (fun _ _ => EventuallyEq.rfl)⟩

theorem Data.comp (h : Data K f) (hσ : StrictMono σ) : Data K (f ∘ σ) := by
  have hb {g : ℕ → ℂ → ℝ} (hg : Bound 2 K g) : Bound 2 K (g ∘ σ) := by
    obtain ⟨C,hC,h⟩ := hg
    exact ⟨C,hC,hσ.tendsto_atTop.eventually h⟩
  exact ⟨hσ.tendsto_atTop.eventually h.reg,hb h.value,fun i => hb (h.der i),h.rhs.choose,
    hσ.tendsto_atTop.eventually h.rhs.choose_spec⟩

end ArchimedeanHeightPairing.Interior
