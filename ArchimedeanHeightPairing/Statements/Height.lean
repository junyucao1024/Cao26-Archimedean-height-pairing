module

public import ArchimedeanHeightPairing.Intrinsic.Intersection
public import ArchimedeanHeightPairing.Spectrum.Limit
public import ArchimedeanHeightPairing.Statements.Reduced
public import ArchimedeanHeightPairing.Pairing.Bilinear
import Mathlib.Tactic

/-!
# Public statements for the pairing of smooth forms

The matrix is not assumed invertible. Both its geometric characterization
and the four Penrose equations have unique solutions.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Matrix

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {D : Degeneration E X 1} {α β : Form E X} {h : ℂ → ℝ}

theorem normalized_potential (hα : FibreTrivial D α) (s : ℂ) (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∃! u : level D.π s → ℝ,
      TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * Fibre.density D α s x) ∧
      (∫ x, u x ∂Fibre.μ D s) = 0 := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Fibre.μ_eq D G hs]
  obtain ⟨u,hu,h⟩ := hα.preferred hs ht G (Fibre.represents D α G)
  exact ⟨u,⟨G.trace_iff.mpr hu.1,hu.2⟩,fun v hv => h v ⟨G.trace_iff.mp hv.1,hv.2⟩⟩

@[expose] def Penrose {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) : Prop :=
  M * N * M = M ∧ N * M * N = N ∧ (M * N).IsHermitian ∧ (N * M).IsHermitian

theorem penrose_unique {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ∃! N, Penrose M N := by
  classical
  exact ⟨M.moorePenroseInverse,⟨M.mul_moorePenroseInverse_mul_self,
    M.moorePenroseInverse_mul_self_mul,M.isHermitian_mul_moorePenroseInverse,
    M.isHermitian_moorePenroseInverse_mul⟩,fun _ h =>
    Matrix.eq_moorePenroseInverse_of_penrose h.1 h.2.1 h.2.2.1 h.2.2.2⟩

variable [SecondCountableTopology X]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem finite_components (D : Degeneration E X 1) : Finite (Irreducible D) :=
  D.finite_components

theorem intersection_properties [I : Fintype (Irreducible D)]
    {M : Matrix (Irreducible D) (Irreducible D) ℝ} (hM : IsIntersection D M) :
    M.IsSymm ∧ (∀ v, v ⬝ᵥ (M *ᵥ v) ≤ 0) ∧
    (∀ v, M *ᵥ v = 0 ↔ ∃ r : ℝ, v = r • orders D) ∧
    (Reduced D → ∀ v, M *ᵥ v = 0 ↔ ∃ r : ℝ, ∀ C, v C = r) := by
  cases Subsingleton.elim (component_fintype D) I
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  rw [A.intrinsic_iff.mp hM]
  exact ⟨A.original_symmetric,A.original_semidefinite,A.original_kernel,A.reduced_kernel⟩

namespace Height

theorem matrix_formula [I : Fintype (Irreducible D)] (hh : Height D α β h)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    {v w : Irreducible D → ℝ} (hv : ∀ C, IsDegree D α C (v C))
    (hw : ∀ C, IsDegree D β C (w C))
    {M N : Matrix (Irreducible D) (Irreducible D) ℝ} (hM : IsIntersection D M)
    (hN : Penrose M N) : Extends h ((N *ᵥ v) ⬝ᵥ w) := by
  classical
  cases Subsingleton.elim (component_fintype D) I
  rw [Matrix.eq_moorePenroseInverse_of_penrose hN.1 hN.2.1 hN.2.2.1 hN.2.2.2]
  exact hh.intrinsic_formula hα hβ hv hw hM

/-- For a reduced central fibre use central compactness for the high part.
The Poisson test also treats the case of higher multiplicities. -/
theorem spectral_limit (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    (ha : ∀ C, IsDegree D α C 0) (hb : ∀ C, IsDegree D β C 0) :
    ∃ b : ℝ, Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  by_cases hr : Reduced D
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hi⟩ := reduced_limit hr hα ha
    exact ⟨_,(hi β hb).2 h hh hβ⟩
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have hv : A.degree α = 0 := funext fun C => ((A.degree_iff α C).mp (ha C)).symm
  have hw : A.degree β = 0 := funext fun C => ((A.degree_iff β C).mp (hb C)).symm
  obtain ⟨N⟩ := Resolution.neutral_exists (R.ambient_smooth β) ((A.degree_zero β).mp hw)
  exact ⟨_,Height.central_value A hh hα hβ hv N⟩

/-- Continuity of the unrenormalized pairing on the whole disc. -/
theorem continuous_extension (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) (ha : ∀ C, IsDegree D α C 0) (hb : ∀ C, IsDegree D β C 0) :
    ∃ f : ℂ → ℝ, ContinuousOn f (ball 0 1) ∧ ∀ s, s ≠ 0 → ‖s‖ < 1 → h s = f s := by
  obtain ⟨b,hb⟩ := hh.spectral_limit hα hβ ha hb
  exact (hh.extends_of_finite hα hβ (c := 0) ⟨b,by simpa using hb⟩).plain

theorem self_coefficient {c : ℝ} (hh : Height D α α h) (hα : FibreTrivial D α)
    (hc : Extends h c) : c ≤ 0 ∧ (c = 0 ↔ ∀ C, IsDegree D α C 0) := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have he : c = A.slope α α := hc.unique (Height.original_formula A hh hα hα)
  rw [he, A.slope_zero_iff hα]
  exact ⟨A.slope_nonpositive hα, fun h C => (A.degree_iff α C).mpr (congrFun h C).symm,
    fun h => funext fun C => ((A.degree_iff α C).mp (h C)).symm⟩

end Height
end ArchimedeanHeightPairing
