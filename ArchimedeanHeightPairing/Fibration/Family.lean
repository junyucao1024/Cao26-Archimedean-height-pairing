module

public import ArchimedeanHeightPairing.Fibration.Open
public import ArchimedeanHeightPairing.Fibration.Sphere
import Mathlib.Tactic

/-!
# Local families for a compact fibred surface

Only the fibre dimension, connectedness, a Kähler background and a
finite exceptional set are needed here. The elliptic and K3 hypotheses
enter in different parts of the argument.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

structure Fibration (E X B : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B] where
  coordinates : E ≃L[ℂ] (Fin 2 → ℂ)
  π : X → B
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π
  connected : ∀ b, IsConnected (π ⁻¹' {b})
  bad : Set B
  finite : bad.Finite
  regular : ∀ x, π x ∉ bad → Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)
  frames : Set (Frame X)
  kahler : Background E frames

namespace BaseDisc

omit [IsManifold 𝓘(ℂ) ω B] in
theorem submersion (c : BaseDisc b) {y : B} (hy : y ∈ c.U) :
    Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.z y) := by
  suffices h : ∀ s : ℂ, ‖s‖ < 1 →
      Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.z (c.x s)) by
    exact Eq.mp (congrArg (fun t => Function.Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.z t))
      (c.left y hy)) (h _ (c.bound y hy))
  intro s hs
  have he : c.z ∘ c.x =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hs)] with z hz
    exact c.right z (mem_ball_zero_iff.mp hz)
  have hd := he.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp s ((c.forward _ (c.mem s hs)).mdifferentiableAt (by simp))
    ((c.backward s hs).mdifferentiableAt (by simp)), mfderiv_id] at hd
  exact Function.Surjective.of_comp (g := mfderiv 𝓘(ℂ) 𝓘(ℂ) c.x s)
    (fun v => ⟨v, congrArg (fun L => L v) hd⟩)

end BaseDisc

namespace Fibration

variable (F : Fibration E X B)

structure Chart (F : Fibration E X B) (b : B) extends BaseDisc b where
  good : ∀ y ∈ U, y ≠ b → y ∉ F.bad

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem chart [T2Space B] (b : B) : Nonempty (F.Chart b) := by
  have h : (F.bad \ {b})ᶜ ∈ 𝓝 b :=
    (show (F.bad \ {b}).Finite from F.finite.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨d,hd⟩ := BaseDisc.exists_subset b h
  exact ⟨d, fun _ hy hn hf => hd hy ⟨hf,hn⟩⟩

namespace Chart

variable {F} (c : F.Chart b)

@[expose] def region : Opens X :=
  ⟨F.π ⁻¹' c.U, c.U.isOpen.preimage F.hol.continuous⟩

@[expose] def base (x : c.region) := c.z (F.π x.val)

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem fibre (x : c.region) : c.x (c.base x) = F.π x.val := c.left _ x.property

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem range_eq {S : Set ℂ} (h : ∀ s ∈ S, ‖s‖ < 1) :
    Subtype.val '' (c.base ⁻¹' S) = F.π ⁻¹' (c.x '' S) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,c.fibre y⟩
  · rintro ⟨s,hs,he⟩
    refine ⟨⟨x,show F.π x ∈ c.U from he ▸ c.mem s (h s hs)⟩,?_,rfl⟩
    change c.z (F.π x) ∈ S
    rwa [← he, c.right s (h s hs)]

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem connected (s : ℂ) (hs : ‖s‖ < 1) : IsConnected (level c.base s) := by
  have h : Subtype.val '' level c.base s = F.π ⁻¹' {c.x s} := by
    simpa only [image_singleton] using! c.range_eq (S := {s}) (by rintro _ rfl; exact hs)
  have hc := F.connected (c.x s)
  rw [← h] at hc
  exact ⟨image_nonempty.mp hc.1, Topology.IsInducing.subtypeVal.isPreconnected_image.mp hc.2⟩

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem proper [CompactSpace X] [T2Space B] (r : ℝ) (hr : r < 1) :
    IsCompact (c.base ⁻¹' closedBall 0 r) := by
  have h : ∀ s ∈ closedBall (0 : ℂ) r, ‖s‖ < 1 :=
    fun _ hs => (mem_closedBall_zero_iff.mp hs).trans_lt hr
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, c.range_eq h]
  have hx : ContinuousOn c.x (closedBall 0 r) :=
    fun z hz => (c.backward z (h z hz)).continuousAt.continuousWithinAt
  exact (((isCompact_closedBall 0 r).image_of_continuousOn hx).isClosed.preimage
    F.hol.continuous).isCompact

end Chart
end Fibration
end ArchimedeanHeightPairing
