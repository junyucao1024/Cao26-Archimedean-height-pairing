module

public import ArchimedeanHeightPairing.Embedded.Inclusion
import Mathlib.Tactic

/-!
# Gluing local analytic extensions from a dense graph
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Embedded

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace Y] [ChartedSpace B Y] [TopologicalSpace Z] [ChartedSpace C Z]
    {S : Set X} {T : Set Y} {U : Set Z} {x : X} {f : X → Y} {g : Y → X}



variable [T2Space X] [IsManifold 𝓘(ℂ,A) ω X] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) ω S]

/-- It suffices to have ambient holomorphic formulas for the image on a dense open locus.
Closedness of the target and uniqueness on overlaps do the rest. -/
theorem extension (H : Induced A B S) (hS : IsClosed S) {G : S → S → Prop}
    (hd : Dense {a | ∃ b, G a b})
    (h : ∀ a : S, ∃ F : S → X, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,A) ω F a ∧
      ∀ᶠ y in 𝓝 a, ∀ z, G y z → F y = z.val) :
    ∃ T : S → S, ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,B) ω T ∧ ∀ a b, G a b → T a = b := by
  choose F ha he using h
  have hm (a : S) : F a a ∈ S := by
    by_contra hn
    obtain ⟨y,⟨z,hz⟩,hy,h'⟩ := ((mem_closure_iff_frequently.mp (hd a)).and_eventually
      ((he a).and ((ha a).continuousAt.eventually (hS.isOpen_compl.eventually_mem hn)))).exists
    exact h' ((hy z hz).symm ▸ z.property)
  let T : S → S := fun a => ⟨F a a,hm a⟩
  refine ⟨T,fun a => H.test ((ha a).congr_of_eventuallyEq ?_),fun a b h' =>
    Subtype.ext ((he a).self_of_nhds b h')⟩
  filter_upwards [holomorphic_near (ha a),eventually_eventually_nhds.mpr (he a)] with y hy he'
  apply tendsto_nhds_unique_of_frequently_eq (ha y).continuousAt.tendsto hy.continuousAt.tendsto
  exact ((mem_closure_iff_frequently.mp (hd y)).and_eventually ((he y).and he')).mono
    fun _ ⟨⟨z,hz⟩,h₁,h₂⟩ => (h₁ z hz).trans (h₂ z hz).symm

end ArchimedeanHeightPairing.Embedded
