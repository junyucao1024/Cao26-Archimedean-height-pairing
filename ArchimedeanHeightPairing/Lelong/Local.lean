module

public import ArchimedeanHeightPairing.Lelong.Test
import Mathlib.Tactic

/-!
# Poincaré–Lelong for tests supported in a single disc
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing
namespace Lelong

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {D : Degeneration E X 1} {s : ℂ} {x : level D.π s} {q : ℂ → level D.π s}
    {z : ℂ} {Z : Cycle (level D.π s)} {H v b u : level D.π s → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (G : MetricFibre D s) (hH : Measurable H) (hb : Continuous b)
    (hv : let := G.atlas; let := G.manifold; Smooth 1 v)

namespace Chart

variable (P : Chart D s Z H b)

include hv hH hb in
theorem identity (hs : tsupport v ⊆ P.window) :
    let := G.atlas; let := G.manifold
    Integrable (fun y => curvature G.g v y * H y) G.volume ∧
      (∫ y, curvature G.g v y * H y ∂G.volume) =
      (∫ y, v y * b y ∂G.volume) - Z.eval v := by
  let := G.atlas
  let := G.manifold
  let F := fun z => areaFactor P.V P.p z * (curvature G.g v (P.p z) * H (P.p z))
  have hk : MeasurableSet P.K := measurableSet_ball
  have ha : (fun z => dd (P.test v) z * (P.g z + (Z (P.p 0) : ℝ) * ell z)) =ᵐ[
      volume.restrict P.K] F := by
    have hne : ∀ᵐ z : ℂ ∂volume.restrict P.K, z ≠ 0 := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [ae_restrict_mem hk, hne] with z hz hn
    dsimp only [F]
    rw [← mul_assoc, P.test_dd G hv hz, P.eq z hz hn]
  obtain ⟨hi, he⟩ := local_identity (P.test_smooth G hv hs) (P.test_compact hs) P.small
    (P.test_support hs) P.smooth (Z (P.p 0) : ℝ)
  have hc : Continuous (curvature G.g v) := (potential_curvature G.g hv).datum.continuous
  obtain ⟨_, hi', he'⟩ := disc_measurable G hk P.disc P.injective P.frame P.domain
    (hc.measurable.mul hH) (hi.congr ha) (fun _ _ => rfl)
  obtain ⟨_, _, hR⟩ := disc_integral G hk P.disc P.injective P.frame P.domain
    (hv.continuous.mul hb) (F := fun z => P.test v z * dd P.g z) (by
      intro z hz
      rw [(P.test_eq hz).eq_of_nhds, ← P.curv z hz, Function.comp_apply, Pi.mul_apply, mul_left_comm])
  have hz (y) (hy : y ∉ P.window) : curvature G.g v y * H y = 0 := by
    rw [curv_zero G hv (fun h => hy (hs h)), zero_mul]
  have hz' (y) (hy : y ∉ P.window) : v y * b y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h) : y ∉ tsupport v), zero_mul]
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (s := P.window) (fun y hy => by_contra fun hn => hy (hz y hn))).mp hi', ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz', P.test_cycle hs]
  exact he'.trans ((integral_congr_ae ha.symm).trans (he.trans (congrArg
    (fun t => t - (Z (P.p 0) : ℝ) * P.test v 0) hR.symm)))

end Chart
end Lelong
end ArchimedeanHeightPairing
