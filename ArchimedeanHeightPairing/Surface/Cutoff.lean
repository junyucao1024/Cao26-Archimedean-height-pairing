module

public import ArchimedeanHeightPairing.Surface.Partition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Smooth separation and local extension
-/

public section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [T2Space Y] [SecondCountableTopology Y]

theorem smooth_separation (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    {S T : Set Y} (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T) :
    ∃ χ : Y → ℝ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ χ ∧
      (∀ y ∈ S, ∀ᶠ x in 𝓝 y, χ x = 0) ∧ (∀ y ∈ T, ∀ᶠ x in 𝓝 y, χ x = 1) := by
  let : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace B Y
  let : SigmaCompactSpace Y := inferInstance
  let : IsManifold 𝓘(ℝ, B) ∞ Y :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, B) ω Y)).of_le (by simp)
  obtain ⟨χ, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, B) (n := ⊤) hs ht hd
  exact ⟨χ, χ.contMDiff, fun _ h => h₀.filter_mono (nhds_le_nhdsSet h),
    fun _ h => h₁.filter_mono (nhds_le_nhdsSet h)⟩

theorem smooth_extension {S T : Set Y} (hs : IsClosed S) (ht : IsClosed T)
    (hd : Disjoint S T) {f : Y → ℝ}
    (hf : ∀ y ∉ S, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f y) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ g ∧
      (∀ y ∈ S, ∀ᶠ x in 𝓝 y, g x = 0) ∧ (∀ y ∈ T, g =ᶠ[𝓝 y] f) := by
  obtain ⟨χ, hχ, h₀, h₁⟩ := smooth_separation B hs ht hd
  have h (y) (hy : y ∈ S) : (fun x => χ x * f x) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [h₀ y hy] with x hx
    exact by rw [hx, zero_mul]
  refine ⟨_, ?_, h, fun y hy => ?_⟩
  · intro y
    by_cases hy : y ∈ S
    · exact contMDiffAt_const.congr_of_eventuallyEq (h y hy)
    exact (hχ y).mul (hf y hy)
  · filter_upwards [h₁ y hy] with x hx
    rw [hx, one_mul]

theorem SmoothNear.extend {f : Y → ℝ} {y : Y} (hf : SmoothNear B f y) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ g ∧ g =ᶠ[𝓝 y] f := by
  obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp hf
  obtain ⟨g, hg, _, he⟩ := smooth_extension ho.isClosed_compl
    (isClosed_singleton (X := Y) (x := y)) (by simp [hy])
    (f := f) (B := B) fun x h => hu (not_not.mp h)
  exact ⟨g, hg, he y rfl⟩

end ArchimedeanHeightPairing
