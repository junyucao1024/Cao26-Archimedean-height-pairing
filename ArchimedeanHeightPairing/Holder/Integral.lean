module

public import ArchimedeanHeightPairing.Holder.Disc
public import ArchimedeanHeightPairing.Fibre.Weight
public import ArchimedeanHeightPairing.Pairing.Asymptotic
public import ArchimedeanHeightPairing.Regular.Integral
import Mathlib.Tactic

/-!
# Local Hölder continuity of smooth fibre integrals

Combine the sector estimates, translated to the given fibre, with
continuity in submersion charts at every nonzero base point.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s : ℂ} {x : X} {q : ℂ → level D.π s}
    {z : ℂ} {v b u : level D.π s → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (D : Degeneration E X 1) (α : Form E X) {t : ℂ}

namespace Fibre

theorem continuous_integral {p : X → ℝ} (hp : Continuous p)
    (hn : t ≠ 0) (ht : ‖t‖ < 1) : ContinuousAt (integral D α p) t := by
  obtain ⟨I,hI,he⟩ := Regular.continuous_integral hn ht D α hp
  apply hI.congr
  filter_upwards [he, eventually_ne_nhds hn, isOpen_ball.eventually_mem
    (mem_ball_zero_iff.mpr ht)] with s he hs hu
  obtain ⟨G⟩ := D.metric hs (mem_ball_zero_iff.mp hu)
  rw [equiv D α G hs p (represents D α G)]
  exact he G _ (represents D α G)

omit [SecondCountableTopology X] in
theorem weighted {p : X → ℝ} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p)
    (hn : t ≠ 0) (ht : ‖t‖ < 1) :
    integral D α p t = integral D (α.weight hp) (fun _ => 1) t := by
  obtain ⟨G⟩ := D.metric hn ht
  rw [equiv D α G hn p (represents D α G), equiv D _ G hn _
    (Form.weight_density hp (represents D α G))]
  simp only [one_mul]

omit [SecondCountableTopology X] in
theorem specialize {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℂ B]
    (R : Resolution B Y D t) (A : Branches B R.π) :
    Holder.Value (fun s => integral D α (fun _ => 1) (s+t))
      (A.value (R.ambient α) false (fun _ => 1)) := by
  apply (A.specialize (R.ambient_smooth α) false).congr
  filter_upwards [admissible_near R.inside] with s hs
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have ha := represents D α G
  rw [Resolution.vol_eq hs G, (R.from_density hs.1 ha).den_eq G,
    equiv D α G hs.2.1 _ ha]
  simp [mode]

theorem extend :
    ∃ f, Holder.Local f ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → integral D α (fun _ => 1) s = f s := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have h := specialize D α R A
  simp only [add_zero] at h
  refine ⟨_, Holder.fill_local h ?_, fun s hs _ => (Holder.fill_of_ne hs).symm⟩
  intro t hn ht
  let := Regular.finite D
  obtain ⟨Q⟩ := Resolution.regular D hn ht
  obtain ⟨P⟩ := Q.branches
  have hh := specialize D α Q P
  have hu : Tendsto (fun s => s+t) (𝓝[≠] (0 : ℂ)) (𝓝 t) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℂ)ᶜ)
      (show Tendsto (fun s : ℂ => s) (𝓝 0) (𝓝 0) from tendsto_id)).add_const t
  exact ⟨hh.near, (continuous_integral D α continuous_const hn ht).tendsto.comp hu⟩

theorem smooth {p : X → ℝ} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) :
    ∃ f, Holder.Local f ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → integral D α p s = f s := by
  obtain ⟨f,hf,h⟩ := extend D (α.weight hp)
  exact ⟨f,hf,fun _ hs ht => (weighted D α hp hs ht).trans (h _ hs ht)⟩

end Fibre
end ArchimedeanHeightPairing
