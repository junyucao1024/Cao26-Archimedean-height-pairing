module

public import ArchimedeanHeightPairing.Spectrum.High
public import ArchimedeanHeightPairing.FibreAnalysis.Applications.Heat
public import ArchimedeanHeightPairing.FibreAnalysis.Applications.Green
public import ArchimedeanHeightPairing.FibreAnalysis.Volume.Constancy
import Mathlib.Tactic

/-!
# Uniform estimates on the punctured half disc

Take the spectral cutoff from the normalization of the power base change.
For a reduced fibre it is exactly the number of irreducible components.
All bounds apply to every ordered orthonormal eigenbasis, even when
individual eigenfunctions cannot be chosen continuously.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat ArchimedeanHeightPairing.LocalGeometry
open scoped ENNReal

/-- Parameters independent of the point in the base and of the two forms. -/
structure Constants where
  N : ℕ
  c : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  H : ℝ
  count : 0 < N
  lower : 0 < c
  upper : 0 < C
  wave : 0 < U
  volume : 0 < V
  high : 0 < H

/-- Spectral data on one fibre. -/
structure Estimates (B : Eigenbasis g) (L : ℝ) (K : Constants) : Prop where
  pos : 0 < L
  volume : g.volume.real univ = K.V
  bounds : ∀ i : ℕ, 0 < i → K.c / L ≤ B.value i ∧ (i < K.N → B.value i ≤ K.C / L)
  modes : Heat.Bounded B K.N K.U
  high : ∀ {a u : M → ℝ}, Preferred g a u → ∀ R : ℝ, (∀ x, |a x| ≤ R) →
    ∀ x, |tailPart B K.N u x| ≤ K.H * R

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X 1)

/-- The uniform high-frequency bound and small modes used in §3. -/
theorem uniform_estimates :
    ∃ K : Constants, K.N = Central.count E D.π ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ G : MetricFibre D s,
        let := G.atlas
        let := G.manifold
        let := G.compact
        ∀ B : Eigenbasis G.g, Estimates B (logLength s) K := by
  obtain ⟨V, hV, hv⟩ := FibreVolume.constant (D.kahler.relative 1 D.π) (D := D)
  obtain ⟨S, b, _, hS, hb, _, hs⟩ := Heat.family D one_pos
  obtain ⟨γ, hg, hgap⟩ := uniform_spectral_gap D one_pos
  obtain ⟨c, C, hc, hC, h⟩ := D.bounds one_pos
  have hp := zero_lt_one.trans_le hS
  let U := Moser.factor (ArchimedeanHeightPairing.FibreAnalysis.Sobolev.exponent 1) S b
  have hU : 0 < U := Moser.factor_pos _ hp _
  let N := Central.count E D.π
  have hn : 0 < N := D.count_pos
  let H := (N * U ^ 2 + bound 1 S 1 / γ) * V * (2 * Real.pi)
  have hH : 0 < H := by
    have := Heat.bound_pos one_pos hp one_pos
    unfold H
    positivity
  let K : Constants := ⟨N, c, C, U, V, H, hn, hc, hC, hU, hV, hH⟩
  refine ⟨K, rfl, fun s hz ht G => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  dsimp only
  intro B
  obtain ⟨hsob, he⟩ := hs s hz ht G
  have ht' := half_lt_one ht
  have hb' : Heat.Bounded B N U := bounded_of_sobolev one_pos hsob hS hb.le (he B).1
  have heq (i : ℕ) : frequency E 1 D.π D.frames s i = B.value i := by
    rw [G.realizes.frequency_eq one_pos, B.value_eq]
  have hm : G.g.volume.real univ = V := by
    change G.volume.real univ = V
    rw [Measure.real, hv s hz ht' G, ENNReal.toReal_ofReal hV.le]
  refine ⟨log_pos hz ht', hm, fun i hi => ?_, hb', ?_⟩
  · have hl := h s (norm_pos_iff.mpr hz) ht i hi
    rw [abs_log_eq hz ht', heq] at hl
    exact hl
  · intro a u hu R ha x
    have hw := hgap s hz ht
    rw [heq] at hw
    have hctl : Control B S := ⟨one_pos, hp, hsob⟩
    obtain ⟨_, _, H'⟩ := G.control one_pos hz ht'
    have hl := high_estimate hctl hn hg hw hb' H' hu ha x
    rw [hm] at hl
    exact hl

end ArchimedeanHeightPairing
