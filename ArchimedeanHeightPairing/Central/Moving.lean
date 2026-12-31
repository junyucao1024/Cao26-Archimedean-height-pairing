module

public import ArchimedeanHeightPairing.Central.Local
import Mathlib.Tactic

/-!
# Convergence along moving points

This filter requires y to approach a regular point x with π(y) = bₙ.
It captures all sections through x, including the ones chosen in other
charts. It will also allow products and sums of varying integrands.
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

@[expose] def moving (D : Degeneration E X 1) (b : ℕ → ℂ) (x : X) :=
  (atTop ×ˢ 𝓝 x) ⊓ 𝓟 {w : ℕ × X | D.π w.2 = b w.1}

@[expose] def Joint (D : Degeneration E X 1) (b : ℕ → ℂ) (U u : X → ℝ) : Prop :=
  ∀ x ∈ reg D, Tendsto (U ∘ Prod.snd) (moving D b x) (𝓝 (u x))

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem moving_fst : Tendsto Prod.fst (moving D b x) atTop :=
  tendsto_fst.mono_left inf_le_left

theorem moving_snd : Tendsto Prod.snd (moving D b x) (𝓝 x) :=
  tendsto_snd.mono_left inf_le_left

theorem moving_eq : ∀ᶠ w in moving D b x, D.π w.2 = b w.1 :=
  mem_of_superset (inter_mem_inf univ_mem (mem_principal_self _)) fun _ hw => hw.2

theorem moving_path {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    (he : ∀ᶠ n in atTop, D.π (y n) = b n) :
    Tendsto (fun n => (n,y n)) atTop (moving D b x) :=
  tendsto_inf.mpr ⟨tendsto_id.prodMk hy,tendsto_principal.mpr he⟩

theorem section_limit (hb : Tendsto b atTop (𝓝[≠] 0)) (hz : toLine z ∈ C.domain 0) :
    Tendsto (fun n => p C (b n) z) atTop (𝓝 (p C 0 z)) ∧
    ∀ᶠ n in atTop, toLine z ∈ C.domain (b n) := by
  have ht := (tendsto_nhdsWithin_iff.mp hb).1
  exact ⟨(p_continuous hz).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds),
    (ht.prodMk_nhds tendsto_const_nhds).eventually (C.chart.open_target.eventually_mem hz)⟩

theorem Joint.point (h : Joint D b U u) (hb : Tendsto b atTop (𝓝[≠] 0))
    (hz : toLine z ∈ C.domain 0) :
    Tendsto (fun n => samples C U b n z) atTop (𝓝 (slice C u 0 z)) := by
  obtain ⟨ht,he⟩ := section_limit hb hz
  exact (h _ (reg_p hz)).comp (moving_path ht (he.mono fun _ hn => level_p hn))

theorem moving_local {K : Set ℂ} {f : ℂ → ℝ}
    (hc : x ∈ C.chart.source) (hk : K ∈ 𝓝 (coord C x)) (hf : ContinuousAt f (coord C x))
    (ht : TendstoUniformlyOn (samples C U b) f atTop K) :
    Tendsto (U ∘ Prod.snd) (moving D b x) (𝓝 (f (coord C x))) := by
  have hz := (coord_hol hc).continuousAt.tendsto.comp (moving_snd (D := D) (b := b))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' := half_pos hε
  filter_upwards [moving_eq,moving_snd.eventually (C.chart.open_source.eventually_mem hc),
    hz.eventually hk,Metric.tendsto_nhds.mp (hf.tendsto.comp hz) _ hε',
    moving_fst.eventually (Metric.tendstoUniformlyOn_iff.mp ht _ hε')] with w he hw hs hd hu
  have hv := hu _ hs
  change dist (f (coord C w.2)) (U (p C (b w.1) (coord C w.2))) < ε/2 at hv
  rw [recover hw he,dist_comm] at hv
  exact lt_of_le_of_lt (dist_triangle _ (f (coord C w.2)) _)
    ((add_lt_add hv hd).trans_eq (add_halves ε))

theorem along {K : Set ℂ} {f : ℂ → ℝ} {y : ℕ → X}
    (hc : x ∈ C.chart.source) (hk : K ∈ 𝓝 (coord C x)) (hf : ContinuousAt f (coord C x))
    (ht : TendstoUniformlyOn (samples C U b) f atTop K)
    (hy : Tendsto y atTop (𝓝 x)) (he : ∀ᶠ n in atTop, D.π (y n) = b n) :
    Tendsto (U ∘ y) atTop (𝓝 (f (coord C x))) :=
  (moving_local hc hk hf ht).comp (moving_path hy he)

end ArchimedeanHeightPairing.Central
