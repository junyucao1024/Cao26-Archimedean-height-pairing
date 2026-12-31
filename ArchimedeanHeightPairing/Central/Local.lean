module

public import ArchimedeanHeightPairing.Central.Control
import Mathlib.Tactic

/-!
# Interior compactness on every product chart

The right hand side converges in the uniform norm on the full
coordinate window. No estimate across a critical point is used.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

@[expose] def samples (C : Box E D.π 1) (U : X → ℝ) (b : ℕ → ℂ) :=
  slice C U ∘ b

theorem bounded_lap {K : Set ℂ} {f : ℕ → ℂ → ℝ} {v : ℂ → ℝ} (hk : IsCompact K)
    (hv : ContinuousOn v K) (hl : TendstoUniformlyOn f v atTop K) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ M := by
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn hv
  refine ⟨M+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with n hn z hz
  calc
    _ ≤ ‖v z‖ + dist (v z) (f n z) := by
      simpa only [dist_zero_left] using dist_triangle 0 (v z) (f n z)
    _ ≤ M+1 := add_le_add (hm _ hz) (hn z hz).le

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Window

variable (W : Window C V c) (h : Hypotheses D U T) (hb : Tendsto b atTop (𝓝[≠] 0))

include h hb

theorem local_data :
    Interior.Data W.K (samples C U b) ∧
    TendstoUniformlyOn (fun n => Interior.lap (samples C U b n)) (rhs C V T 0) atTop W.K := by
  obtain ⟨L,hL⟩ := h.bounds
  have hb' := tendsto_nhdsWithin_iff.mp hb |>.1
  have hs := (hb'.eventually (closedBall_mem_nhds 0 W.pos)).and (hb.eventually hL)
  have hr : Interior.Regular W.K (samples C U b) := hs.mono fun _ hn z hz =>
    (W.mem _ hn.1 z hz).1.smooth hn.2.eqn
  have hu : TendstoUniformlyOn (fun n => Interior.lap (samples C U b n))
      (rhs C V T 0) atTop W.K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hs,hb'.eventually (Metric.tendstoUniformlyOn_iff.mp
      (W.uniform h.trace) ε hε)] with n hn hx z hz
    rw [samples,Function.comp_apply,(W.mem _ hn.1 _ hz).1.equation W.frame hn.2.eqn]
    exact hx z hz
  have hc : ContinuousOn (rhs C V T 0) W.K := fun _ hz =>
    (((W.valid hz).rhs_continuous W.frame h.trace).tendsto.comp (f := fun z => ((0:ℂ),z))
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).mono_left nhdsWithin_le_nhds
  have hk : IsCompact W.K := isCompact_closedBall ..
  exact ⟨⟨hr,bound_sq hk hr (hs.mono fun _ hn => W.value hn.1 hn.2),
    fun i => bound_sq hk (hr.der i) (hs.mono fun _ hn => W.derivative hn.1 hn.2 i),
    bounded_lap hk hc hu⟩,hu⟩

theorem extract (ha : 0 < a) (ha' : a < 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : ℂ → ℝ, ContDiff ℝ 1 f ∧
      Interior.Convergence a (closedBall c (W.r/4)) (samples C U (b ∘ σ)) f :=
  (W.local_data h hb).1.extract W.pos ha ha'

include W in
theorem point_compact :
    ∃ S : Set ℝ, IsCompact S ∧ ∀ n, U (p C (b n) c) ∈ S :=
  (W.local_data h hb).1.point_compact W.pos

end Window

end ArchimedeanHeightPairing.Central
