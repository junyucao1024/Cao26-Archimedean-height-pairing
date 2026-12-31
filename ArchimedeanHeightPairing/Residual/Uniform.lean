module

public import ArchimedeanHeightPairing.Residual.Hypotheses
import Mathlib.Tactic

/-!
# The rescaled remainder test, uniformly over the small modes

Choose a violating pair wherever one exists and use the zero pair
elsewhere. Applying central convergence to this family forces the
selected integral to be small even on those fibres.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Branches

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

open Central Correlation Resolution

variable (A)

namespace Selection

variable {A}

@[expose] def moment (P : A.Selection s) (α : Form E X) :=
  ∫ x, P.val x * R.den s (R.ambient α) x ∂vol (D := D) (t := 0) s

omit [SecondCountableTopology X] in
theorem apply_metric (P : A.Selection s) (α : Form E X)
    (hs : Admissible 0 s) (G : MetricFibre D (s+0)) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    P.moment α = pair G.g P.val (R.den s (R.ambient α)) := by
  rw [moment,vol_eq hs G]
  rfl

omit [SecondCountableTopology X] in
theorem integral (P : ∀ s, A.Selection s) (α : Form E X) (hs : Admissible 0 s) :
    Fibre.integral D α (potential P) s = (P s).moment α := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  calc
    _ = Fibre.integral D α (potential P) (s+0) := by rw [add_zero]
    _ = _ := by
      rw [Fibre.equiv D α G hs.2.1 _ (R.ambient_density hs α),moment,vol_eq hs G]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        congrArg (· * R.den s (R.ambient α) x) (Central.assemble_eq _ x))

variable (A) in
theorem uniform (hr : Reduced D) (ha : ∀ J, IsDegree D α J 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ p : A.Selection s, |p.moment α| < ε := by
  let P := fun s => Classical.epsilon fun p : A.Selection s => ¬ |p.moment α| < ε
  have he := (integral_limit P hr ha).abs
  rw [abs_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hε),admissible_near R.inside] with s h hs p
  rw [integral P α hs] at h
  exact not_not.mp fun hn => (Classical.epsilon_spec
    (show ∃ p : A.Selection s, ¬ |p.moment α| < ε from ⟨p,hn⟩)) h

end Selection

theorem scaled_residual_central (hr : Reduced D) (hz : A.deg (R.ambient α) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) *
          |pair G.g (residual W (fun C => A.extended.upsilon C s) j) (R.den s (R.ambient α))| < ε := by
  have ha : ∀ J, IsDegree D α J 0 := fun J =>
    (A.degree_iff α J).mpr (congrFun ((A.degree_zero α).mpr hz) J).symm
  filter_upwards [Selection.uniform A hr ha hε,admissible_near R.inside] with s h hs G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro W j hj hj'
  let v := Real.sqrt (logLength s) • residual W (fun C => A.extended.upsilon C s) j
  let p : A.Selection s :=
    ⟨v,curvature G.g v,.inr ⟨hs.1,G,W,j,hj,hj',rfl,rfl⟩⟩
  have hp := h p
  rw [p.apply_metric α hs G,show p.val = v from rfl,pair_smul_left,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hp
  exact hp

theorem scaled_moment_central (hr : Reduced D) (hz : A.deg (R.ambient α) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) * |pair G.g (R.den s (R.ambient α)) (W.vec j)| < ε :=
  A.extended.scaled_moment_of_residual hr hz (A.scaled_residual_central hr hz) hε

end ArchimedeanHeightPairing.Branches
