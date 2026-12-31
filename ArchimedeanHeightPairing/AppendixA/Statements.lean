module

public import ArchimedeanHeightPairing.AppendixA.Strict
public import ArchimedeanHeightPairing.Pairing.Preferred
public import ArchimedeanHeightPairing.Statements.Divisors
import Mathlib.Tactic

/-!
# Appendix A. The finite part of a logarithmic fibre integral
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.AppendixA

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic ArchimedeanHeightPairing.LocalGeometry.Reduction Resolution

variable {D : Degeneration E X 1} {C : Irreducible D} {H : X → ℝ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y]
    [ChartedSpace B Y] [IsManifold 𝓘(ℂ,B) ω Y] {R : Resolution B Y D 0}
    {A : Branches B R.π}


@[expose] def Regularized [MeasurableSpace X] (D : Degeneration E X 1) (α : Form E X)
    (H : X → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (Fibre.test D α H s) (Fibre.μ D s)) ∧
  ∃ (f : ℂ → ℝ) (r p K : ℝ), 0 < r ∧ 0 < p ∧ 0 ≤ K ∧
    (∀ s : ℂ, s ≠ 0 → f s = Fibre.integral D α H s - d * ell s) ∧
    ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, |f s - f t| ≤ K * ‖s - t‖ ^ p

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {α : Form E X} {d : ℝ}

omit [IsManifold 𝓘(ℂ,B) ω Y] [SecondCountableTopology X] in
theorem integral (R : Resolution B Y D 0) (α : Form E X) (H : X → ℝ) :
    R.integral (R.ambient α) (H ∘ R.f) =ᶠ[𝓝[≠] (0 : ℂ)] Fibre.integral D α H := by
  filter_upwards [admissible_near R.inside] with s hs
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have he : R.integral (R.ambient α) (H ∘ R.f) s = Fibre.integral D α H (s+0) := by
    rw [Fibre.equiv D α G hs.2.1 _ (R.ambient_density hs α),Resolution.integral,vol_eq hs G]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [Function.comp_apply]
    rw [R.up_val hs.1]
  rwa [add_zero] at he

omit [SecondCountableTopology X] in
theorem Section.integrable {m : ℕ} (h : Section D C m H) (α : Form E X) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (Fibre.test D α H s) (Fibre.μ D s) := by
  let U := interior {x | D.π x ≠ 0 → ContinuousAt H x}
  have hu : level D.π 0 ⊆ U := by
    intro x hx
    obtain ⟨g,_,w,hg,_,hw,he⟩ := h _ hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [holomorphic_near hg,hw,eventually_eventually_nhds.mpr he] with y hy hv hy' hn
    have hn' : g y ≠ 0 := mt hy'.self_of_nhds.2.1.mp (fun h =>
      hn ((mem_components_iff.mp C.property).1.1.1 h))
    apply (((ell_smooth hn').continuousAt.comp hy.continuousAt).add hv.continuousAt).congr
    filter_upwards [hy',D.continuous.continuousAt.eventually
      (isOpen_ne.eventually_mem hn)] with z hz hnz
    exact (hz.2.2.2 hnz).symm
  filter_upwards [(D.eventually_in (s := 0) (by simp) isOpen_interior hu).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) one_pos)] with s hs hn ht
  obtain ⟨G⟩ := D.metric hn (mem_ball_zero_iff.mp ht)
  let := G.atlas
  let := G.manifold
  let := G.compact
  have h' : Continuous (fun x : level D.π s => H x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (show ContinuousAt H x.val from
        (interior_subset (hs x.property) : D.π x.val ≠ 0 → ContinuousAt H x.val)
          (x.property.trans_ne hn)).comp continuous_subtypeVal.continuousAt
  rw [Fibre.μ_eq D G hn]
  exact Poisson.integrable G.g (h'.mul ((Fibre.represents D α G).smooth G).continuous)

/-- A.1, vertical case. Only local equations on X enter. -/
theorem vertical_log (h : Section D C (Central.multiplicity E D.π C.val) H)
    (hd : IsDegree D α C d) : Regularized D α H d := by
  obtain ⟨Y,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  let M := fun c : Cross _ R.π => Classical.choice (h.model (D.multiplicity_spec C.property).1 c)
  have he := Branches.component_log (A₀ := A) (h.strict M) (weight M R.continuous) α
  have ht : Holder.Expansion (Fibre.integral D α H) d :=
    he.congr (integral R α H) ((A.degree_iff α C).mp hd).symm
  obtain ⟨b,hb⟩ := ht
  obtain ⟨r,p,K,hr,hp,hK,hf⟩ := hb.extend
  exact ⟨h.integrable α,_,r,p,K,hr,hp,hK,fun _ hs =>
    (Holder.fill_of_ne hs).trans (by rw [mul_comm]),hf⟩

/-- A.2. The reduced formula holds without imposing normal crossings downstairs. -/
theorem reduced_log (hr : Reduced D) (h : Section D C 1 H)
    (hd : IsDegree D α C d) : Regularized D α H d := by
  exact vertical_log (C := C) (by rw [hr C]; exact h) hd

end ArchimedeanHeightPairing.AppendixA
