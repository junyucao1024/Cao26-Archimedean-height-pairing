module

public import ArchimedeanHeightPairing.Tate.Cutoff
public import ArchimedeanHeightPairing.Tate.Height
import Mathlib.Tactic

/-!
# Effect of a base-dependent weight on the height
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {r R : ℝ} {a b : ℝ → ℝ} {z s q : ℂ}
    {α β : Form E X}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {h f : ℂ → ℝ}

/-- Scaling of the vertical restriction on each punctured fibre. -/
@[expose] def Scales (D : Degeneration E X 1) (α β : Form E X) (f : ℂ → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ a, IsDensity α D s a → IsDensity β D s (f s • a)

namespace Scales

omit [BorelSpace X] in
theorem trivial (he : Scales D α β f) (ha : FibreTrivial D α) : FibreTrivial D β := by
  intro s hs ht μ hμ a h
  obtain ⟨G⟩ := D.metric hs ht
  obtain ⟨b,hb⟩ := density_exists G α
  rw [h.unique G (he _ hs ht b hb)]
  simp only [Pi.smul_apply, integral_smul, ha s hs ht μ hμ b hb, smul_zero]

theorem height (he : Scales D α β f) (ha : FibreTrivial D α) (hh : Height D α α h) :
    Height D β β (fun s => (f s)^2 * h s) := by
  intro s hs ht μ hμ a b ha' hb' u hu
  obtain ⟨G⟩ := D.metric hs ht
  obtain ⟨d,hd⟩ := density_exists G α
  have eq := he _ hs ht d hd
  have he₁ : IsDensity (f s • α) D s a := (ha'.unique G eq).symm ▸ hd.smul _
  have he₂ : IsDensity (f s • α) D s b := (hb'.unique G eq).symm ▸ hd.smul _
  have he₃ := ((hh.scale_left ha ha (f s)).scale_right (ha.smul _) ha (f s))
    s hs ht μ hμ a b he₁ he₂ u hu
  simpa only [Pi.smul_apply,smul_eq_mul,pow_two,mul_assoc] using he₃

end Scales

open ArchimedeanHeightPairing.NonHolder.Modulus

theorem same_modulus {h k : ℂ → ℝ} (he : h =ᶠ[𝓝 0] k)
    (hh : IsLogHolderNearZero h) (hn : ¬ IsHolderAtZero h) :
    IsLogHolderNearZero k ∧ ¬ IsHolderAtZero k := by
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp he
  have hs : ∀ s ∈ openDisk d, h s = k s := fun _ h => hd' h
  exact ⟨isLogHolderNearZero_congr_on hd hs hh,
    fun hc => hn (isHolderAtZero_congr_on hd (fun s h => (hs s h).symm) hc)⟩

end ArchimedeanHeightPairing.Tate
