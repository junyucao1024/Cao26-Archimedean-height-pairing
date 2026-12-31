module

public import ArchimedeanHeightPairing.Intrinsic.Integrals
public import ArchimedeanHeightPairing.Spectrum.Bridge
import Mathlib.Tactic

/-!
# Vertical classes on the original family

A logarithmic weight has the given order as a current and its fibre
curvature differs from the smooth representative by O(1/L) in mass.
We use only the punctured family to impose these two conditions.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

open scoped Classical Matrix

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]

variable [SecondCountableTopology X]
variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X]

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {α β γ : Form E X} {H K : X → ℝ} {C T : Irreducible D}

@[expose] def CurvatureBound (D : Degeneration E X 1) (γ : Form E X) (H : X → ℝ)
    (L M : ℝ) (s : ℂ) : Prop :=
  (∀ x : level D.π s, |H x.val| ≤ M * L) ∧
  ∃ k : level D.π s → ℝ, TraceEq E 1 D.π D.frames s (H ∘ Subtype.val) (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * k x) ∧
    (∫ x, |k x - Fibre.density D γ s x| ∂Fibre.μ D s) ≤ M / L

@[expose] def VerticalOrder (D : Degeneration E X 1) (C : Irreducible D)
    (γ : Form E X) : Prop :=
  ∃ (H : X → ℝ) (M : ℝ), 0 ≤ M ∧
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), CurvatureBound D γ H (logLength s) M s) ∧
    ∀ (α : Form E X) (r : ℝ), IsDegree D α C r →
      Tendsto (fun s => Fibre.integral D α H s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 r)

@[expose] def IsIntersection (D : Degeneration E X 1)
    (M : Matrix (Irreducible D) (Irreducible D) ℝ) : Prop :=
  ∀ C, ∃ γ, VerticalOrder D C γ ∧ ∀ T, IsDegree D γ T (M T C)

namespace CurvatureBound

variable {L M N : ℝ}
omit [SecondCountableTopology X]

theorem compare (G : MetricFibre D s) (hs : s ≠ 0) (hl : 0 < L)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : CurvatureBound D α H L M s) (k : CurvatureBound D β K L N s) :
    |Fibre.integral D β H s - Fibre.integral D α K s| ≤ M * N + N * M := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨hu, a, ha, hma⟩ := h
  obtain ⟨hv, b, hb, hmb⟩ := k
  let u := H ∘ (Subtype.val : level D.π s → X)
  let v := K ∘ (Subtype.val : level D.π s → X)
  let c := Fibre.density D α s
  let d := Fibre.density D β s
  have hp : Potential G.g a u := G.trace_iff.mp ha
  have hq : Potential G.g b v := G.trace_iff.mp hb
  have hc : Continuous c := Fibre.continuous D α G
  have hd : Continuous d := Fibre.continuous D β G
  rw [Fibre.μ_eq D G hs] at hma hmb
  have ea : |pair G.g a v - pair G.g c v| ≤ M * N := by
    rw [← Heat.pair_sub _ hp.datum.continuous hc hq.1.continuous]
    refine (pair_bound _ (hp.datum.continuous.sub hc) hq.1.continuous hv).trans
      ((mul_le_mul_of_nonneg_right hma (mul_nonneg hn hl.le)).trans ?_)
    exact le_of_eq (by field_simp)
  have eb : |pair G.g b u - pair G.g d u| ≤ N * M := by
    rw [← Heat.pair_sub _ hq.datum.continuous hd hp.1.continuous]
    refine (pair_bound _ (hq.datum.continuous.sub hd) hp.1.continuous hu).trans
      ((mul_le_mul_of_nonneg_right hmb (mul_nonneg hm hl.le)).trans ?_)
    exact le_of_eq (by field_simp)
  rw [Fibre.equiv D β G hs H (Fibre.represents D β G),
    Fibre.equiv D α G hs K (Fibre.represents D α G)]
  change |pair G.g u d - pair G.g v c| ≤ _
  rw [pair_comm G.g u d, pair_comm G.g v c]
  have he : pair G.g b u = pair G.g a v := by
    rw [pair_comm G.g b u, pair_comm G.g a v, hp.symmetry hq]
  rw [he, abs_sub_comm] at eb
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add eb ea)

end CurvatureBound

omit [SecondCountableTopology X] in
theorem VerticalOrder.reciprocity (hc : VerticalOrder D C α) (ht : VerticalOrder D T β)
    {a b : ℝ} (ha : IsDegree D α T a) (hb : IsDegree D β C b) : a = b := by
  obtain ⟨H,M,hm,hu,hc⟩ := hc
  obtain ⟨K,N,hn,hv,ht⟩ := ht
  have h := (hc _ _ hb).sub (ht _ _ ha)
  have hw : Tendsto (fun s => (M * N + N * M) * |(ell s)⁻¹|)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, mul_zero] using
      ((tendsto_inv_atBot_zero.comp ell_tendsto).abs.const_mul (M * N + N * M))
  have he : |b-a| ≤ 0 := by
    apply le_of_tendsto_of_tendsto h.abs hw
    filter_upwards [hu,hv,admissible_near (show ‖(0 : ℂ)‖ < 1 by simp),
      tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hu hv hs hl
    obtain ⟨G⟩ := D.metric hs.1 (by simpa using hs.2.2)
    rw [← sub_div, div_eq_mul_inv, abs_mul]
    exact mul_le_mul_of_nonneg_right (hu.compare G hs.1 hl hm hn hv) (abs_nonneg _)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

end ArchimedeanHeightPairing
