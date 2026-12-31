module

public import ArchimedeanHeightPairing.Interior.Compactness
import Mathlib.Tactic

/-!
# Identifying all local derivatives from convergence of values

A limit on a closed ball is unique in its interior. The extraction
criterion applies to every further subsequence, including ones selected
by a bad Hölder seminorm.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f : ℕ → ℂ → ℝ} {K : Set ℂ} {u v : ℂ → ℝ}
variable {a r : ℝ} {c : ℂ} {σ : ℕ → ℕ}

theorem eventually_subseq {P : ℕ → Prop}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, ∀ᶠ n in atTop, P (σ (τ n))) :
    ∀ᶠ n in atTop, P n := by
  by_contra hc
  choose m hm hb using frequently_atTop.mp (not_eventually.mp hc)
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_id_le hm
  obtain ⟨τ,hτ⟩ := h _ hφ
  obtain ⟨n,hn⟩ := hτ.exists
  exact hb (φ (τ n)) hn

theorem uniform_subseq
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ,
      TendstoUniformlyOn (f ∘ σ ∘ τ) u atTop K) :
    TendstoUniformlyOn f u atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply eventually_subseq
  intro σ hσ
  obtain ⟨τ,hτ⟩ := h σ hσ
  exact ⟨τ,Metric.tendstoUniformlyOn_iff.mp hτ ε hε⟩

theorem uniformOn_comp (h : TendstoUniformlyOn f u atTop K) (hσ : StrictMono σ) :
    TendstoUniformlyOn (f ∘ σ) u atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

theorem convergence_subseq
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, Convergence a K (f ∘ σ ∘ τ) u) :
    Convergence a K f u := by
  obtain ⟨_,hi⟩ := h id strictMono_id
  refine ⟨uniform_subseq (fun σ hσ => (h σ hσ).imp fun _ hs => hs.value),
    fun i => uniform_subseq (fun σ hσ => (h σ hσ).imp fun _ hs => hs.der i),
    hi.holder,?_⟩
  exact fun i ε hε => eventually_subseq (fun σ hσ => (h σ hσ).imp fun _ hs => hs.error i ε hε)

theorem Data.identify (h : Data (closedBall c r) f) (hr : 0 < r)
    (ha : 0 < a) (ha' : a < 1)
    (ht : ∀ z ∈ closedBall c r, Tendsto (fun n => f n z) atTop (𝓝 (u z)))
    (hl : TendstoUniformlyOn (fun n => Interior.lap (f n)) v atTop (closedBall c r)) :
    (∀ z ∈ closedBall c (r/8), ContDiffAt ℝ 1 u z) ∧
    Convergence a (closedBall c (r/8)) f u ∧
    ∀ p : ℝ, Solves (closedBall c (r/8)) u v p := by
  have h4 : closedBall c (r/4) ⊆ closedBall c r := closedBall_subset_closedBall (by linarith)
  have h8 : closedBall c (r/8) ⊆ ball c (r/4) := closedBall_subset_ball (by linarith)
  have H (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, (∀ z ∈ closedBall c (r/8), ContDiffAt ℝ 1 u z) ∧
        Convergence a (closedBall c (r/8)) (f ∘ σ ∘ τ) u ∧
        ∀ p : ℝ, Solves (closedBall c (r/8)) u v p := by
    obtain ⟨τ,hτ,w,hw,hc⟩ := (h.comp hσ).extract hr ha ha'
    have hs := hσ.comp hτ
    have he : EqOn w u (closedBall c (r/4)) := fun z hz =>
      tendsto_nhds_unique (hc.value.tendsto_at hz) ((ht z (h4 hz)).comp hs.tendsto_atTop)
    have hg (x) (hx : x ∈ closedBall c (r/8)) : w =ᶠ[𝓝 x] u :=
      he.eventuallyEq.filter_mono (le_principal_iff.mpr
        (mem_of_superset (isOpen_ball.mem_nhds (h8 hx)) ball_subset_closedBall))
    refine ⟨τ,fun z hz => hw.contDiffAt.congr_of_eventuallyEq (hg z hz).symm,
      hc.transfer (h8.trans ball_subset_closedBall)
        (Eventually.of_forall fun _ _ _ => EventuallyEq.rfl) hg,fun p => ?_⟩
    have hf : Regular (closedBall c (r/4)) (f ∘ σ ∘ τ) :=
      (h.comp hs).reg.mono fun _ hn x hx => hn x (h4 hx)
    have hp := equation (by positivity) hf hw hc.value hc.der (uniformOn_comp (hl.mono h4) hs) p
    exact hp.restrict (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
      hg (fun _ _ => rfl)
  obtain ⟨_,hu,_,hp⟩ := H id strictMono_id
  exact ⟨hu,convergence_subseq fun σ hσ => (H σ hσ).imp fun _ hs => hs.2.1,hp⟩

end ArchimedeanHeightPairing.Interior
