module

public import ArchimedeanHeightPairing.Spectrum.Moments
import Mathlib.Tactic

/-!
# The low integral by Green's identity

Move the Laplacian from the preferred potential of the second form
to the low projection of the first one. The √L and 1/√L factors then
cancel. This uses only the small correlations and the high bound.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Resolution.Family.Modes

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {s : ℂ}
    {R : Resolution B Y D 0}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {α β : Form E X} {A : Branches B R.π} {U : R.Family α} {V : R.Family β} (P : U.Modes)

theorem pairing_by_parts (V : R.Family β) (hs : Admissible 0 s) :
    P.lowIntegral (R.ambient β) s = ∫ x, V.u s x * P.source s x ∂vol (D := D) (t := 0) s := by
  obtain ⟨G,W,he,he'⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [lowIntegral,vol_eq hs G,he,he']
  exact ((U.preferred s hs G).1.projection W _).symmetry (V.preferred s hs G).1

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [SecondCountableTopology X]

theorem low_by_parts (Q : V.Modes) (hr : Reduced D)
    (ha : A.deg (R.ambient α) = 0) (hb : A.deg (R.ambient β) = 0) :
    Tendsto (P.lowIntegral (R.ambient β)) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := uniform_estimates D
  have hv := K.volume
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := (ε/2)/K.V
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [admissible_near R.inside,P.small_modes hr ha hp,Q.small_preferred hr hb one_pos,
    eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with s hs h₁ h₂ hd
  obtain ⟨G,W,_,he'⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hx : ‖s + (0:ℂ)‖ ≤ 1/2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hk := hK _ hs.2.1 hx G W
  rw [show logLength (s+0) = logLength s by rw [add_zero]] at hk
  have hc : Smooth 1 (P.source s) := he'.symm ▸ proj_smooth W _ _
  have hh := pair_two_bounds (g := G.g) (V.preferred s hs G).1.1 hc
    (by positivity : 0 ≤ 1 * Real.sqrt (logLength s)) h₂ (fun x => (h₁ x).2)
  have hl := Real.sqrt_pos.mpr hk.pos
  rw [hk.volume] at hh
  rw [dist_zero_right,Real.norm_eq_abs,P.pairing_by_parts V hs,vol_eq hs G]
  exact hh.trans_lt ((show K.V * (δ / Real.sqrt (logLength s)) *
    (1 * Real.sqrt (logLength s)) = ε/2 by unfold δ; field_simp).trans_lt (half_lt_self he))

end ArchimedeanHeightPairing.Resolution.Family.Modes
