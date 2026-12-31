module

public import ArchimedeanHeightPairing.Period.Harmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import Mathlib.Tactic

/-!
# Lower bound for the normalized area

Use the maximum principle with one exceptional point from Tau Ceti
at each puncture, including infinity. The only bound needed near a
puncture is positivity of the harmonic function.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

variable (S : Symplectic E X) (χ : Detector)

open InnerProductSpace

theorem punctured_min {g : ℂ → ℝ}
    (h : ∀ᶠ w in 𝓝[≠] s, 0 < g w ∧ HarmonicAt g w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝[≠] s, c ≤ g w := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  let r := ε/2
  have hr := half_pos hε
  have hh (w : ℂ) (hw : w ∈ closedBall s r) (hn : w ≠ s) :
      0 < g w ∧ HarmonicAt g w := hb ⟨closedBall_subset_ball (half_lt_self hε) hw,hn⟩
  have ha : HarmonicOnNhd g (closedBall s r \ {s}) := fun w hw => (hh _ hw.1 hw.2).2
  have hc := ha.contDiffOn.continuousOn
  obtain ⟨z,hz,hz'⟩ := (isCompact_sphere s r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (hc.mono (fun _ he => ⟨sphere_subset_closedBall he,ne_of_mem_sphere he hr.ne'⟩))
  have hp := (hh _ (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr.ne')).1
  have he : closure (ball s r) = closedBall s r := closure_ball s hr.ne'
  have hlo : HarmonicOnNhd g (ball s r \ {s}) :=
    fun _ h => ha _ ⟨ball_subset_closedBall h.1,h.2⟩
  have ht := TauCeti.SubharmonicOn.le_of_le_frontier_of_isBoundedUnder (E := ℂ)
    (by simp) isOpen_ball isBounded_ball (a := s) (u := fun _ => g z)
    ((harmonicOnNhd_const _).subharmonicOn) continuousOn_const hlo.neg.subharmonicOn
    (show ContinuousOn g (closure (ball s r) \ {s}) from he ▸ hc)
    (isBoundedUnder_of_eventually_le (a := g z) (by
      rw [he]
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_le_self _ (hh _ hw.1 hw.2).1.le))
    (fun _ hy _ => hz' (frontier_ball s hr.ne' ▸ hy))
  refine ⟨g z,hp,?_⟩
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds s hr)] with w hw
  exact ht w ⟨subset_closure hw.2,hw.1⟩

namespace Atlas

variable (A : Atlas P) [T2Space X] (h : ∀ s ∈ locus F, A.p S χ s ≠ 0)
include h

theorem finite_min (s : ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝 s, w ∈ locus F → c ≤ A.height S χ w := by
  by_cases hs : s ∈ locus F
  · have hg : HarmonicAt (A.height S χ) s := A.harmonic S χ h (g := id) analyticAt_id hs
    obtain ⟨c,hc,he⟩ := exists_between (A.positive S χ h hs)
    exact ⟨c,hc,(hg.1.continuousAt.eventually (lt_mem_nhds he)).mono fun _ hu _ => hu.le⟩
  obtain ⟨c,hc,h'⟩ := punctured_min (s := s) (g := A.height S χ) (by
    filter_upwards [(nhdsNE_le_cofinite s) (finite_punctures F).compl_mem_cofinite] with w hw
    exact ⟨A.positive S χ h hw, A.harmonic S χ h (g := id) analyticAt_id hw⟩)
  refine ⟨c,hc,?_⟩
  rw [eventually_nhdsWithin_iff] at h'
  filter_upwards [h'] with w hw hm
  exact hw (fun e : w = s => hs (e ▸ hm))

theorem compact_min {K : Set ℂ} (hk : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, w ∈ locus F → c ≤ A.height S χ w := by
  refine hk.induction_on (p := fun K =>
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, w ∈ locus F → c ≤ A.height S χ w) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · intro _ _ hst ht
    obtain ⟨c,hc,he⟩ := ht
    exact ⟨c,hc,fun w hw => he w (hst hw)⟩
  · intro _ _ hu hv
    obtain ⟨c,hc,he⟩ := hu
    obtain ⟨d,hd,hf⟩ := hv
    exact ⟨min c d,lt_min hc hd,fun w hw hm => hw.elim
      (fun hy => (min_le_left _ _).trans (he _ hy hm))
      (fun hy => (min_le_right _ _).trans (hf _ hy hm))⟩
  · intro w _
    obtain ⟨c,hc,he⟩ := A.finite_min S χ h w
    exact ⟨_,mem_nhdsWithin_of_mem_nhds he, c, hc, fun _ hw => hw⟩

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ locus F, c ≤ A.height S χ s := by
  have hi : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (cocompact ℂ) :=
    by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
  have hh : ∀ᶠ w in 𝓝[≠] (0:ℂ), w⁻¹ ∈ locus F :=
    (hi.mono_right cocompact_le_cofinite).eventually (finite_punctures F).compl_mem_cofinite
  obtain ⟨c,hc,he⟩ := punctured_min (s := 0) (g := A.height S χ ∘ Inv.inv) (by
    filter_upwards [hh,self_mem_nhdsWithin] with w hw hn
    exact ⟨A.positive S χ h hw, A.harmonic S χ h (g := Inv.inv) (analyticAt_id.inv hn) hw⟩)
  have ht : ∀ᶠ w in cocompact ℂ, c ≤ A.height S χ w := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa only [Function.comp_apply,inv_inv] using tendsto_inv₀_cobounded'.eventually he
  obtain ⟨K,hK,hk⟩ := mem_cocompact.mp ht
  obtain ⟨d,hd,hg⟩ := A.compact_min S χ h hK
  refine ⟨min c d,lt_min hc hd,fun s hs => ?_⟩
  by_cases h' : s ∈ K
  · exact (min_le_right _ _).trans (hg _ h' hs)
  · exact (min_le_left _ _).trans (hk h')

end Atlas
end Elliptic
end ArchimedeanHeightPairing
