module

public import ArchimedeanHeightPairing.Spectrum.Moments
public import ArchimedeanHeightPairing.Central.Continuity
public import ArchimedeanHeightPairing.Central.Assemble
import Mathlib.Tactic

/-!
# The high potential and its trace on the original family

The projected source is defined to be zero on the central fibre.
Its uniform decay makes this extension continuous at every central
point, without choosing continuous eigenvectors. The trace of the
high part then has the required joint limit at all regular points.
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

open ArchimedeanHeightPairing.Central

@[expose] def highTotal : X → ℝ := assemble D P.high

@[expose] def correction (x : X) := if D.π x = 0 then 0 else assemble D P.source x

@[expose] def highTrace := trace D α - P.correction

omit [BorelSpace X] in
theorem high_restrict (s : ℂ) :
    P.highTotal ∘ (Subtype.val : level D.π (s+0) → X) = P.high s :=
  funext (assemble_eq P.high)

omit [BorelSpace X] in
theorem trace_restrict (hs : Admissible 0 s) :
    P.highTrace ∘ (Subtype.val : level D.π (s+0) → X) =
      R.den s (R.ambient α) - P.source s := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  funext x
  have hne : D.π x.val ≠ 0 := (show D.π x.val = s+0 from x.property).trans_ne hs.2.1
  rw [Function.comp_apply,highTrace,Pi.sub_apply,trace_fibre D α hs.2.1,
    (Fibre.represents D α G).unique G (R.ambient_density hs α),correction,
    ite_eq_right hne,assemble_eq,Pi.sub_apply]

theorem high_equation (hs : Admissible 0 s) :
    OnFibre D P.highTotal P.highTrace (s+0) := by
  obtain ⟨G,W,he,he'⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  suffices ht : Potential G.g (P.highTrace ∘ Subtype.val) (P.highTotal ∘ Subtype.val) from
    G.trace_iff.mpr ht
  rw [P.high_restrict,P.trace_restrict hs,high,he,he']
  exact (U.preferred s hs G).1.remainder W _

theorem integral_restrict (hs : Admissible 0 s) (β : Form E X) :
    Fibre.integral D β P.highTotal s = P.highIntegral (R.ambient β) s := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  calc
    _ = Fibre.integral D β P.highTotal (s+0) := by rw [add_zero]
    _ = _ := by
      rw [Fibre.equiv D β G hs.2.1 P.highTotal (R.ambient_density hs β),highIntegral,vol_eq hs G]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        congrArg (· * R.den s (R.ambient β) x) (assemble_eq P.high x))

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [SecondCountableTopology X]

theorem correction_continuous (hr : Reduced D) (ha : A.deg (R.ambient α) = 0)
    {x : X} (hx : D.π x = 0) : ContinuousAt P.correction x := by
  have ht : Tendsto D.π (𝓝 x) (𝓝 0) := hx ▸ D.holomorphic.continuous.continuousAt
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (P.source_small hr ha he))] with y hy
  rw [correction,correction,ite_eq_left hx,dist_zero_right,Real.norm_eq_abs]
  split_ifs with h
  · rwa [abs_zero]
  exact hy h _

theorem trace_continuous (hr : Reduced D) (ha : A.deg (R.ambient α) = 0)
    {x : X} (hx : x ∈ reg D) : ContinuousAt P.highTrace x :=
  (Central.trace_continuous α hx).sub (P.correction_continuous hr ha hx.1)

end ArchimedeanHeightPairing.Resolution.Family.Modes
