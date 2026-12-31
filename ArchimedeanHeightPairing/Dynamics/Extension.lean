module

public import ArchimedeanHeightPairing.Dynamics.Mean
public import ArchimedeanHeightPairing.Pairing.Continuity
public import ArchimedeanHeightPairing.Holder.Integral
import Mathlib.Tactic

/-!
# Continuity of the potential of the current-valued pairing

Tate's estimate bounds the Archimedean height after subtracting a
Hölder integral. Removability then gives the continuous extension,
without restrictions on the multiplicities of the central fibre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {π : X → B} {D : Degeneration E X 1} {s : ℂ} {α β Ω : Form E X}
    {f : X → ℝ} {a u : level D.π s → ℝ}

namespace Over

variable (P : Over E D.π) {c m : ℝ} {h k : ℂ → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {P}
    (he : P.Equation α f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (ha : FibreTrivial D α) (hΩ : UnitMass D Ω)
    (hh : Height D α (P.flip.push Ω - Ω) h)

variable [SecondCountableTopology X]

include he hf ha hΩ hh in
theorem Equation.removable : Extends h 0 := by
  obtain ⟨r,hr,hc⟩ := D.proper_at_zero
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨g,hg,hi⟩ := Fibre.smooth D Ω hf
  have hR : min r (1/2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) (min r (1/2))).exists_bound_of_continuousOn
    (hg.continuous.mono (closedBall_subset_ball hR))
  apply (hh.removable_iff ha (P.flip.difference Ω)).mpr
  refine ⟨M+K, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (closedBall_mem_nhds (0 : ℂ) (show 0 < min r (1/2) by positivity))]
    with s hs hu
  have ht := (mem_closedBall_zero_iff.mp hu).trans_lt hR
  have hb := he.bound hf ha hΩ hh hs ht (M := M) (fun x => hM x.val
    (by change D.π x.val ∈ closedBall 0 r
        rw [show D.π x.val = s from x.property]
        exact closedBall_subset_closedBall (min_le_left _ _) hu))
  rw [hi s hs ht] at hb
  have hk : |g s| ≤ K := hK s hu
  exact (by simpa only [add_sub_cancel_left] using
    (abs_sub (g s + h s) (g s)).trans (add_le_add hb hk))

include he hf ha hΩ hh in
theorem Equation.continuous :
    ∃ k : ℂ → ℝ, ContinuousOn k (ball 0 1) ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → P.Limit s f (k s) ∧
        k s = Fibre.integral D Ω f s + h s := by
  obtain ⟨g,hg,hi⟩ := Fibre.smooth D Ω hf
  obtain ⟨j,hj,hr⟩ := (he.removable hf ha hΩ hh).plain
  refine ⟨g + j, hg.continuous.add hj, fun s hs ht => ?_⟩
  rw [Pi.add_apply, ← hi s hs ht, ← hr s hs ht]
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  obtain ⟨u,hu,hc⟩ := he.mean hf ha hΩ hh hs ht G
  exact ⟨⟨u,hu.1.1.continuous,hc⟩, rfl⟩

include he hf ha in
theorem Equation.extend :
    ∃ k : ℂ → ℝ, ContinuousOn k (ball 0 1) ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → P.Limit s f (k s) := by
  obtain ⟨Ω,hΩ⟩ := unit_mass D
  obtain ⟨h,hh⟩ := height_exists (α := α) (P.flip.difference Ω)
  obtain ⟨k,hk,he'⟩ := he.continuous hf ha hΩ hh
  exact ⟨k,hk,fun s hs ht => (he' s hs ht).1⟩

end Over
end ArchimedeanHeightPairing
