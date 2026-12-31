module

public import ArchimedeanHeightPairing.Lelong.Local
import ArchimedeanHeightPairing.FibreAnalysis.Spectral.Combination
import Mathlib.Tactic

/-!
# The Poincaré–Lelong formula on a compact smooth fibre

The sign is for the convention ( -dd^c = -\Delta/(4\pi) ) on the plane.
The integral of the smooth curvature is the signed degree of the cycle.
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

variable [SecondCountableTopology X]

include hv hH hb in
theorem Germ.formula (h : Germ D s Z H b) :
    let := G.atlas; let := G.manifold
    Integrable (fun y => curvature G.g v y * H y) G.volume ∧
      (∫ y, curvature G.g v y * H y ∂G.volume) =
      (∫ y, v y * b y ∂G.volume) - Z.eval v := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  choose C hC using Chart.exists_window G h
  obtain ⟨P⟩ := Partition.exists_near Line (isCompact_univ (X := level D.π s))
    (U := fun x => (C x.val).window) (fun x => hC x.val)
  let w := fun i : P.centres => fun y => P.χ i y * v y
  have hw (i) : Smooth 1 (w i) := (P.smooth i).mul hv
  have hs (i) : tsupport (w i) ⊆ (C i.val.val).window :=
    Subset.trans (closure_mono (fun _ h => left_ne_zero_of_mul h)) (P.support i)
  have he (i) := (C i.val.val).identity G hH hb (hw i) (hs i)
  have ho : ∑ i, w i = v := by
    ext x
    simp only [Finset.sum_apply, w, ← Finset.sum_mul, (P.sum x trivial).self_of_nhds, one_mul]
  have ha : (fun y => curvature G.g v y * H y) =
      fun y => ∑ i, curvature G.g (w i) y * H y := by
    have ht : G.g.laplacian v = ∑ i, G.g.laplacian (w i) := by
      exact (congrArg G.g.laplacian ho.symm).trans (laplacian_sum G.g _ hw)
    ext y
    simp only [curvature, ht, Finset.sum_apply, Finset.sum_div, Finset.sum_mul]
  have hb' : (fun y => v y * b y) = fun y => ∑ i, w i y * b y := by
    ext y
    simp only [← Finset.sum_mul, ← Finset.sum_apply, ho]
  have hi (i) (_ : i ∈ Finset.univ) := (he i).1
  have hj (i) (_ : i ∈ Finset.univ) : Integrable (fun y => w i y * b y) G.volume :=
    Poisson.integrable G.g ((hw i).continuous.mul hb)
  rw [ha, hb', integral_finsetSum _ hi, integral_finsetSum _ hj]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  simp_rw [(he _).2]
  rw [Finset.sum_sub_distrib, Cycle.sum, show (fun y => ∑ i, w i y) = v by
    simpa only [← Finset.sum_apply] using! ho]

include hH hb in
theorem Germ.degree (h : Germ D s Z H b) : (∫ y, b y ∂G.volume) = Z.degree := by
  let := G.atlas
  let := G.manifold
  have hv : Smooth 1 (fun _ : level D.π s => (1 : ℝ)) := contMDiff_const
  have he := (h.formula G hH hb hv).2
  simp only [curvature, KahlerForm.laplacian_const, Pi.zero_apply, zero_div, zero_mul,
    integral_zero, one_mul] at he
  exact sub_eq_zero.mp he.symm

end Lelong
end ArchimedeanHeightPairing
