module

public import ArchimedeanHeightPairing.Divisor.Cartier
import Mathlib.Tactic

/-!
# Restricting the presentation to a disc

The finite-intersection hypothesis rules out the zero germ. Factoring
out the order leaves harmonic log norms of analytic units.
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

theorem unit_log {a : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hne : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → a z ≠ 0) :
    ∃ f : ℂ → ℝ, SmoothNear ℂ f 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      (z ≠ 0 → ell (a z) = f z + analyticOrderNatAt a 0 * ell z) ∧
      minusDDC f z 1 = 0 := by
  have h : analyticOrderAt a 0 ≠ ⊤ := by
    intro ht
    obtain ⟨z, hz, he⟩ := ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and
      ((hne.and (analyticOrderAt_eq_top.mp ht)).filter_mono
        (nhdsWithin_le_nhds (a := (0 : ℂ))))).exists
    exact he.1 hz he.2
  obtain ⟨u, hu, hu₀, he⟩ := (ha.analyticOrderNatAt_eq_iff h).mp rfl
  have hh := hu.eventually_analyticAt.and (hu.continuousAt.eventually_ne hu₀)
  refine ⟨ell ∘ u, ?_, ?_⟩
  · exact hh.mono fun z hz =>
      (ell_smooth hz.2).contMDiffAt.comp _ (hol_smooth hz.1.contDiffAt.contMDiffAt)
  · filter_upwards [hh, he] with z hz he
    refine ⟨fun hn => ?_, minusDDC_ell hz.1.contDiffAt hz.2⟩
    rw [he, sub_zero, smul_eq_mul, ell_mul (pow_ne_zero _ hn) hz.2, ell_pow,
      Function.comp_apply, add_comm]

theorem weight_dd {w f g : ℂ → ℝ} (hw : ContDiffAt ℝ ∞ w z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (hf' : minusDDC f z 1 = 0) (hg' : minusDDC g z 1 = 0) :
    minusDDC (fun t => w t + (f t - g t)) z 1 = minusDDC w z 1 := by
  rw [minusDDC_add hw (hf.sub hg), show (fun t => f t - g t) = f - g from rfl,
    Branches.dd_sub hf hg, hf', hg', sub_self, add_zero]

theorem germ [T2Space X] (hs : s ≠ 0) (G : MetricFibre D s) :
    Lelong.Germ D s (C.Z s) (C.logNorm s) (Fibre.density D C.θ s) := by
  intro q hq
  let p := Subtype.val ∘ q
  obtain ⟨a, b, w, hw, hh, he⟩ := C.presentation (p 0)
  have ha : AnalyticAt ℂ (a ∘ p) 0 := (hh.self_of_nhds.1.comp _ hq.1).contDiffAt.analyticAt
  have hb : AnalyticAt ℂ (b ∘ p) 0 := (hh.self_of_nhds.2.1.comp _ hq.1).contDiffAt.analyticAt
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → a (p z) ≠ 0 ∧ b (p z) ≠ 0 := by
    filter_upwards [C.avoids hq, hq.1.continuousAt.eventually hh] with z hz h hn
    exact not_or.mp (mt h.2.2.1.mpr (hz hn))
  obtain ⟨f, hf, he₁⟩ := unit_log ha (h.mono fun _ hz hn => (hz hn).1)
  obtain ⟨g, hg, he₂⟩ := unit_log hb (h.mono fun _ hz hn => (hz hn).2)
  have hw' : SmoothNear ℂ (w ∘ p) 0 := hw.compose hq.1
  refine ⟨_, hw'.add (hf.sub hg), ?_⟩
  filter_upwards [disc_near hq, hq.1.continuousAt.eventually hh, C.avoids hq, he₁, he₂,
    hw', hf, hg] with z hz h hn h₁ h₂ hw hf hg
  constructor
  · intro hne
    change C.H (p z) = w (p z) + (f z - g z) + (C.Z s (q 0) : ℝ) * ell z
    rw [h.2.2.2.1 (hn hne), he s hs q hq rfl]
    change w (p z) + (ell ((a ∘ p) z) - ell ((b ∘ p) z)) =
      w (p z) + (f z - g z) + (((analyticOrderNatAt (a ∘ p) 0 : ℤ) -
        analyticOrderNatAt (b ∘ p) 0 : ℤ) : ℝ) * ell z
    rw [h₁.1 hne, h₂.1 hne]
    push_cast
    ring
  intro V hv hx
  exact ((Fibre.represents D C.θ G).disc hz hv hx).trans
    ((h.2.2.2.2 p z hz.1 rfl).trans
    (weight_dd hw.contDiffAt hf.contDiffAt hg.contDiffAt h₁.2 h₂.2).symm)

end Cartier
end ArchimedeanHeightPairing
