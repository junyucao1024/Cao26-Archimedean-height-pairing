module

public import ArchimedeanHeightPairing.Fibre.Measurable
import Mathlib.Tactic

/-!
# Integrals of possibly unbounded Borel weights against smooth forms

The choices of a metric density and a volume are harmless by uniqueness.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (D : Degeneration E X 1) (α : Form E X) {s : ℂ}

@[expose] def density (s : ℂ) := Classical.epsilon (IsDensity α D s)

theorem represents (G : MetricFibre D s) : IsDensity α D s (density D α s) :=
  Classical.epsilon_spec (density_exists G α)

theorem continuous (G : MetricFibre D s) : Continuous (density D α s) := by
  let := G.atlas
  let := G.manifold
  exact ((represents D α G).smooth G).continuous

@[expose] def test (H : X → ℝ) (s : ℂ) (x : level D.π s) :=
  H x.val * density D α s x

variable [MeasurableSpace X]

@[expose] def μ (s : ℂ) := Classical.epsilon (TopPower E 1 D.π D.frames s)

@[expose] def integral (H : X → ℝ) (s : ℂ) := ∫ x, test D α H s x ∂μ D s

variable [T2Space X] [BorelSpace X]

theorem μ_eq (G : MetricFibre D s) (hs : s ≠ 0) : μ D s = G.volume :=
  G.topPower_unique hs (Classical.epsilon_spec ⟨G.volume, volume_top G⟩) (volume_top G)

theorem null (G : MetricFibre D s) (hs : s ≠ 0) : NullSingletonClass (μ D s) := by
  rw [μ_eq D G hs]
  exact fibre_null G

theorem equiv (G : MetricFibre D s) (hs : s ≠ 0) (H : X → ℝ)
    {a : level D.π s → ℝ} (ha : IsDensity α D s a) :
    integral D α H s = ∫ x, H x.val * a x ∂G.volume := by
  rw [integral, μ_eq D G hs]
  simp only [test, (represents D α G).unique G ha]

end ArchimedeanHeightPairing.Fibre
