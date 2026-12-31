module

public import ArchimedeanHeightPairing.Divisor.Green
import Mathlib.Tactic

/-!
# The two height pairings on the punctured disc

Both the coefficient −2 and the correction terms come from the two
applications of Poincaré–Lelong. The definition of the divisor pairing
uses only the current equation on each fibre.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

namespace Cartier

variable (C B : Cartier D)

@[expose] def Height (d : ℂ → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ G : MetricFibre D s,
    let := G.atlas; let := G.manifold; let := G.compact
    Archimedean G.g (C.Z s) (B.Z s) (d s)

@[expose] def correction (s : ℂ) :=
  Fibre.integral D C.θ B.H s + (B.Z s).eval (C.logNorm s)

@[expose] def green (u : level D.π s → ℝ) := (1 / 2 : ℝ) • (C.logNorm s - u)

theorem solves (hs : s ≠ 0) (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D C.θ s) u) :
    let := G.atlas; let := G.manifold; let := G.compact; Green G.g (C.Z s) (C.green u) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro a v hv
  obtain ⟨hi,he⟩ := C.identity hs G hv
  have hj : Integrable (fun x => u x * a x) G.volume :=
    Poisson.integrable G.g (hu.1.continuous.mul hv.datum.continuous)
  have hp : (∫ x, u x * a x ∂G.volume) = ∫ x, v x * Fibre.density D C.θ s x ∂G.volume :=
    hu.symmetry hv
  simp only [green, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_assoc, sub_mul]
  refine ⟨(hi.sub hj).const_mul _, ?_⟩
  change (∫ x, (1/2 : ℝ) * (C.logNorm s x * a x - u x * a x) ∂G.volume) = _
  rw [integral_const_mul, integral_sub hi hj, he, hp]
  ring

theorem archimedean (hs : s ≠ 0) (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D C.θ s) u)
    (hd : Disjoint C.S B.S) :
    let := G.atlas; let := G.manifold; let := G.compact
    Archimedean G.g (C.Z s) (B.Z s) ((B.Z s).eval (C.green u)) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  refine ⟨_, C.solves hs G hu, ?_, rfl⟩
  intro y hy
  have hn : y.val ∉ C.S := fun h => Set.disjoint_left.mp hd h (B.supported hs G hy)
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (C.closed.isOpen_compl.eventually_mem hn)] with x hx
  have h : ContinuousAt (C.logNorm s) x :=
    (C.smooth hx).self.continuousAt.comp continuous_subtypeVal.continuousAt
  exact continuousAt_const.smul (h.sub hu.1.continuous.continuousAt)

variable {h d : ℂ → ℝ}

theorem relation (hs : s ≠ 0) (ht : ‖s‖ < 1) (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D C.θ s) u)
    (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) :
    h s = -2 * (B.Z s).eval (C.green u) + C.correction B s := by
  have he := hh s hs ht _ (volume_top G) _ _ (Fibre.represents D C.θ G)
    (Fibre.represents D B.θ G) u (G.trace_iff.mpr hu)
  have h' := (B.identity hs G hu).2
  rw [← he] at h'
  rw [correction, Fibre.equiv D C.θ G hs B.H (Fibre.represents D C.θ G),
    green, Cycle.eval_smul, Cycle.eval_sub]
  unfold logNorm at *
  simp only [Function.comp_apply] at h'
  rw [h']
  ring

theorem exists_height (hc : C.DegreeZero) (hd : Disjoint C.S B.S)
    (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) :
    C.Height B (fun s => (C.correction B s - h s) / 2) := by
  intro s hs ht G
  obtain ⟨u,hu,_⟩ := (C.trivial hc).preferred hs ht G (Fibre.represents D C.θ G)
  have he := C.relation B hs ht G hu.1 hh
  dsimp only
  rw [show (C.correction B s - h s) / 2 = (B.Z s).eval (C.green u) by linarith]
  exact C.archimedean B hs G hu.1 hd

theorem comparison (hc : C.DegreeZero) (hb : B.DegreeZero) (hd : Disjoint C.S B.S)
    (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) (he : C.Height B d) (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    h s = -2 * d s + C.correction B s := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have ha := (he s hs ht G).unique (C.exists_height B hc hd hh s hs ht G) (hb s hs ht)
  linarith

end Cartier
end ArchimedeanHeightPairing
