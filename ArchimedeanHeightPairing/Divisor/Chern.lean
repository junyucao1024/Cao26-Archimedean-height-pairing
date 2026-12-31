module

public import ArchimedeanHeightPairing.Divisor.Germ
import Mathlib.Tactic

/-!
# The smooth Chern form and the degree of the restricted cycle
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

namespace Cartier

variable (C : Cartier D)

theorem chern {p : ℂ → X} (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z)
    (hx : p z ∉ C.S) :
    C.θ.pull p z 1 = minusDDC (C.H ∘ p) z 1 := by
  obtain ⟨a,b,w,hw,hh,_⟩ := C.presentation (p z)
  have he : C.H ∘ p =ᶠ[𝓝 z] fun y =>
      (w ∘ p) y + ((ell ∘ a ∘ p) y - (ell ∘ b ∘ p) y) := by
    filter_upwards [hp.continuousAt.eventually hh,
      hp.continuousAt.eventually (C.closed.isOpen_compl.eventually_mem hx)] with y hy hn
    exact hy.2.2.2.1 hn
  have h := hh.self_of_nhds
  obtain ⟨ha,hb⟩ := not_or.mp (mt h.2.2.1.mpr hx)
  have ht := (h.1.comp _ hp).contDiffAt
  have hu := (h.2.1.comp _ hp).contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (ell ∘ a ∘ p) z :=
    (ell_smooth ha).comp (f := a ∘ p) z ((ht.of_le (by simp)).restrict_scalars ℝ)
  have h₂ : ContDiffAt ℝ ∞ (ell ∘ b ∘ p) z :=
    (ell_smooth hb).comp (f := b ∘ p) z ((hu.of_le (by simp)).restrict_scalars ℝ)
  rw [minusDDC_congr he, h.2.2.2.2 p z hp rfl]
  exact (weight_dd (hw.compose hp).self.contDiffAt h₁ h₂
    (minusDDC_ell ht ha) (minusDDC_ell hu hb)).symm

theorem supported (hs : s ≠ 0) (G : MetricFibre D s) {y : level D.π s}
    (hy : y ∈ (C.Z s).support) : y.val ∈ C.S := by
  obtain ⟨p, hp, rfl, _⟩ := Lelong.centered_disc G y
  obtain ⟨a,b,_,_,hh,he⟩ := C.presentation (p 0).val
  by_contra hn
  obtain ⟨ha,hb⟩ := not_or.mp (mt hh.self_of_nhds.2.2.1.mpr hn)
  have ht : analyticOrderAt (a ∘ Subtype.val ∘ p) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr ha)
  have hu : analyticOrderAt (b ∘ Subtype.val ∘ p) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hb)
  exact (Finsupp.mem_support_iff.mp hy) (by
    simp [he s hs p hp rfl, analyticOrderNatAt, ht, hu])

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem degree (hs : s ≠ 0) (G : MetricFibre D s) :
    (∫ y, Fibre.density D C.θ s y ∂G.volume) = (C.Z s).degree :=
  (C.germ hs G).degree G (C.measurable s) (Fibre.continuous D C.θ G)

theorem trivial (h : C.DegreeZero) : FibreTrivial D C.θ := by
  intro s hs ht μ hμ a ha
  obtain ⟨G⟩ := D.metric hs ht
  rw [G.topPower_unique hs hμ (volume_top G), ha.unique G (Fibre.represents D C.θ G),
    C.degree hs G, h s hs ht]

theorem identity (hs : s ≠ 0) (G : MetricFibre D s)
    {a : level D.π s → ℝ} (hu : let := G.atlas; let := G.manifold; Potential G.g a u) :
    Integrable (fun x => C.logNorm s x * a x) G.volume ∧
      (∫ x, C.logNorm s x * a x ∂G.volume) =
        (∫ x, u x * Fibre.density D C.θ s x ∂G.volume) - (C.Z s).eval u := by
  let := G.atlas
  let := G.manifold
  have he : curvature G.g u = a := by
    ext x
    rw [curvature, hu.2, mul_div_cancel_left₀ _ (neg_ne_zero.mpr (by positivity))]
  have h := (C.germ hs G).formula G (C.measurable s) (Fibre.continuous D C.θ G) hu.1
  simpa only [he, mul_comm (a _)] using h

end Cartier
end ArchimedeanHeightPairing
