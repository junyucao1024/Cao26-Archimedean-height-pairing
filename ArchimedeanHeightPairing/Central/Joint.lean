module

public import ArchimedeanHeightPairing.Central.Extract
import Mathlib.Tactic

/-!
# The moving filter detects regular limits

Sections ensure this filter is nontrivial. The central values are
continuous along the regular locus even when the nearby integrands
vary only fibrewise continuously.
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

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem moving_neBot (hb : Tendsto b atTop (𝓝[≠] 0)) (hx : x ∈ reg D) :
    (moving D b x).NeBot := by
  obtain ⟨he,C,hc⟩ := hx
  obtain ⟨ht,hd⟩ := section_limit hb (mem_coord hc he)
  rw [recover hc he] at ht
  exact (moving_path ht (hd.mono fun _ hn => level_p hn)).neBot

theorem moving_rect {P : X → Prop} (h : ∀ᶠ w in moving D b x, P w.2) :
    ∃ S ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ S, D.π y = b n → P y := by
  obtain ⟨I,hi,S,hs,hh⟩ := mem_prod_iff.mp (mem_inf_principal.mp h)
  exact ⟨S,hs,mem_of_superset hi fun n hn y hy => hh (a := (n,y)) ⟨hn,hy⟩⟩

theorem moving_open {P : X → Prop} (h : ∀ᶠ w in moving D b x, P w.2) :
    ∃ S, IsOpen S ∧ x ∈ S ∧ ∀ᶠ n in atTop, ∀ y ∈ S, D.π y = b n → P y := by
  obtain ⟨S,hs,hh⟩ := moving_rect h
  exact ⟨interior S,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,
    hh.mono fun _ hn y hy => hn y (interior_subset hy)⟩

theorem Joint.continuous (h : Joint D b U u) (hb : Tendsto b atTop (𝓝[≠] 0)) :
    ContinuousOn u (reg D) := by
  intro x hx
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S,ho,hs,hh⟩ := moving_open (P := fun y => dist (U y) (u x) < ε / 2)
    (Metric.tendsto_nhds.mp (h x hx) _ (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs)] with y hy hy'
  let := moving_neBot hb hy
  have H := moving_snd (D := D) (b := b) (x := y)
  obtain ⟨w,hw,hw',he,hd⟩ := ((H.eventually (ho.eventually_mem hy')).and
    ((moving_fst.eventually hh).and (moving_eq.and
      (Metric.tendsto_nhds.mp (h y hy) _ (half_pos hε))))).exists
  rw [dist_comm] at hd
  exact (dist_triangle _ (U w.2) _).trans_lt
    ((add_lt_add hd (hw' w.2 hw he)).trans_eq (add_halves _))

theorem Joint.nonneg (h : Joint D b U u) (hb : Tendsto b atTop (𝓝[≠] 0))
    (hn : ∀ᶠ n in atTop, ∀ y, D.π y = b n → 0 ≤ U y) (hx : x ∈ reg D) : 0 ≤ u x := by
  let := moving_neBot hb hx
  exact ge_of_tendsto (h x hx) ((moving_fst.eventually hn).and moving_eq |>.mono
    fun w hw => hw.1 w.2 hw.2)

theorem Joint.of_local {v : X → ℝ}
    (h : ∀ x ∈ reg D, ∃ l, Tendsto (v ∘ Prod.snd) (moving D b x) (𝓝 l)) :
    ∃ u, Joint D b v u ∧ ∀ x ∉ reg D, u x = 0 := by
  choose! u hu using h
  refine ⟨(reg D).indicator u,fun x hx => ?_,fun _ hx => indicator_of_notMem hx _⟩
  rw [indicator_of_mem hx]
  exact hu x hx

theorem Joint.mul {V v : X → ℝ} (h : Joint D b U u) (h' : Joint D b V v) :
    Joint D b (U * V) (u * v) := fun x hx => (h x hx).mul (h' x hx)

theorem Joint.sq (h : Joint D b U u) : Joint D b (fun x => U x ^ 2) (fun x => u x ^ 2) :=
  fun x hx => (h x hx).pow 2

end ArchimedeanHeightPairing.Central
