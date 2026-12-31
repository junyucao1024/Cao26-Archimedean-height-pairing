module

public import ArchimedeanHeightPairing.Dynamics.Coboundary
public import ArchimedeanHeightPairing.Dynamics.Normalized
import Mathlib.Tactic

/-!
# Mean value and the Archimedean pairing

The coboundary constant is the sum of the ordinary fibre integral of f
and the height of α against (T* − I)Ω. This uses the push/pull adjunction
on each fibre without assuming an invariant metric.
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

include hΩ hh in
theorem Difference.mean (hs : s ≠ 0) (ht : ‖s‖ < 1) (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D α s) u)
    (hc : P.Difference s f u c) (hf : Continuous f) :
    c = Fibre.integral D Ω f s + h s := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let b := Fibre.density D Ω s
  let a := Fibre.density D (P.flip.push Ω) s
  have hb := Fibre.represents D Ω G
  have ha := Fibre.represents D (P.flip.push Ω) G
  have hn := hh s hs ht _ (volume_top G) _ _ (Fibre.represents D α G) (ha.sub hb)
    u (G.trace_iff.mpr hu)
  have hi : Integrable (fun x => u x * a x) G.volume :=
    Poisson.integrable G.g (hu.1.continuous.mul (ha.smooth G).continuous)
  have hj : Integrable (fun x => u x * b x) G.volume :=
    Poisson.integrable G.g (hu.1.continuous.mul (hb.smooth G).continuous)
  have hk : Integrable (fun x => u ((P.fibre s).e x) * b x) G.volume :=
    Poisson.integrable G.g ((hu.1.continuous.comp (P.fibre s).e.continuous).mul (hb.smooth G).continuous)
  have hl : Integrable (fun x => f x.val * b x) G.volume :=
    Poisson.integrable G.g ((hf.comp continuous_subtypeVal).mul (hb.smooth G).continuous)
  rw [Fibre.equiv D Ω G hs f hb, hn]
  simp only [Pi.sub_apply, mul_sub]
  change c = (∫ x, f x.val * b x ∂G.volume) + ∫ x, u x * a x - u x * b x ∂G.volume
  have hm : (∫ x, b x ∂G.volume) = 1 := hΩ s hs ht G
  have hr : (∫ x, u ((P.fibre s).e x) * b x ∂G.volume) =
      ∫ x, u x * a x ∂G.volume := P.integrate G Ω hu.1.continuous
  rw [integral_sub hi hj, ← hr, ← integral_sub' hk hj, ← integral_add hl (hk.sub hj)]
  calc
    c = ∫ x, c * b x ∂G.volume := by rw [integral_const_mul, hm, mul_one]
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [← hc x, Pi.sub_apply]
      ring

include he hf ha hΩ hh in
theorem Equation.mean (hs : s ≠ 0) (ht : ‖s‖ < 1) (G : MetricFibre D s) :
    let := G.atlas; let := G.manifold; let := G.compact
    ∃ u, Preferred G.g (Fibre.density D α s) u ∧
      P.Difference s f u (Fibre.integral D Ω f s + h s) := by
  obtain ⟨u,hu,_⟩ := ha.preferred hs ht G (Fibre.represents D α G)
  obtain ⟨c,hc⟩ := he.constant hf hs ht G hu.1
  exact ⟨u, hu, (hc.mean hΩ hh hs ht G hu.1 hf.continuous) ▸ hc⟩

include he hf ha hΩ hh in
theorem Equation.bound (hs : s ≠ 0) (ht : ‖s‖ < 1)
    {M : ℝ} (hM : ∀ x : level D.π s, |f x.val| ≤ M) :
    |Fibre.integral D Ω f s + h s| ≤ M := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  obtain ⟨u,hu,hc⟩ := he.mean hf ha hΩ hh hs ht G
  exact hc.bound hu.1.1.continuous G hM

end Over
end ArchimedeanHeightPairing
