module

public import ArchimedeanHeightPairing.Model.Dirichlet
import Mathlib.Tactic

/-!
# The mass outside the first N columns of the Fourier matrix

Orthogonality of the tail holds both for the scalar product and for
the Dirichlet form. The second orthogonality gives a useful bound for
the first error through the spectral gap at the cutoff index.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

namespace Correlation

omit [BorelSpace M] in
theorem positive (g : KahlerForm 1 M) (u : M → ℝ) : 0 ≤ pair g u u :=
  integral_nonneg (fun _ => mul_self_nonneg _)

theorem coeff_sq (B : Eigenbasis g) (hu : Smooth 1 u) (j : ℕ) :
    pair g u (B.vec j) ^ 2 ≤ pair g u u := by
  have h := ArchimedeanHeightPairing.FibreAnalysis.Sobolev.cauchy g hu.continuous (B.smooth j).continuous
  simp only [sq] at h
  change _ ≤ pair g u u * pair g (B.vec j) (B.vec j) at h
  rw [B.orth, ite_eq_left (rfl : j = j), mul_one] at h
  exact (sq _).trans_le h

theorem tail_identity (B : Eigenbasis g) (N : ℕ) (hu : Smooth 1 u) :
    pair g (tailPart B N u) (tailPart B N u) =
      pair g u u - ∑ j ∈ Finset.range N, pair g u (B.vec j) ^ 2 := by
  have ht := tail_smooth B N hu
  have h : pair g (proj B N u) (tailPart B N u) = 0 := by
    rw [proj_pair B N u ht]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Spectral.pair_comm g (B.vec j), tail_orth B (Finset.mem_range.mp hj) hu, mul_zero]
  have hp := (proj_smooth B N u).continuous
  calc
    _ = pair g u (tailPart B N u) := by
      change pair g (u - proj B N u) (tailPart B N u) = _
      rw [pair_sub g hu.continuous hp ht.continuous, h, sub_zero]
    _ = _ := by
      rw [Spectral.pair_comm, tailPart, pair_sub g hu.continuous hp hu.continuous,
        proj_pair B N u hu]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Spectral.pair_comm g (B.vec i), sq]

theorem tail_energy (B : Eigenbasis g) (N : ℕ) (hu : Smooth 1 u) :
    dirichlet g (tailPart B N u) + dirichlet g (proj B N u) = dirichlet g u := by
  let p := proj B N u
  have hp : Smooth 1 p := proj_smooth _ _ _
  have hh : pair g (tailPart B N u) (g.laplacian p) = 0 := by
    let c (i : ℕ) := -B.value i * coeff B u 0 i
    have he : g.laplacian p = ∑ i ∈ Finset.range N, c i • B.vec i := evolve_lap B N u 0
    rw [Spectral.pair_comm, he, pair_sum g _ (fun i => (B.smooth i).smul (c i)) (tail_smooth B N hu)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [pair_smul_left, Spectral.pair_comm, tail_orth B (Finset.mem_range.mp hi) hu, mul_zero]
  rw [tailPart, pair_sub g hu.continuous hp.continuous
    (g.contMDiff_laplacian hp).continuous] at hh
  change dirichlet g (u - p) + dirichlet g p = _
  rw [Dirichlet.sub g hu hp, Dirichlet.eq g hp]
  linarith

theorem tail_gap (B : Eigenbasis g) {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ B.value N)
    (hu : Smooth 1 u) :
    pair g (tailPart B N u) (tailPart B N u) ≤ dirichlet g u / γ := by
  rw [le_div_iff₀ hγ, mul_comm]
  have h := B.le_of_orthogonal (k := N) (tail_smooth B N hu) (fun _ hi => tail_orth B hi hu)
  rw [← Dirichlet.eq g (tail_smooth B N hu)] at h
  exact (mul_le_mul_of_nonneg_right hg (positive g _)).trans <| h.trans
    ((le_add_of_nonneg_right (Dirichlet.nonneg g _)).trans_eq (tail_energy B N hu))

end Correlation
end ArchimedeanHeightPairing
