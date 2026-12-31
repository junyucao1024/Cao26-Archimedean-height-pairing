module

public import ArchimedeanHeightPairing.Intrinsic.Correction
import Mathlib.Tactic

/-!
# Independence of the resolution

The intrinsic intersection characterization is realized by every
modification. Its columns are exactly those of the matrix computed
by logarithmic Chern metrics and numerical pullback.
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

namespace Branches

variable (A)

theorem vertical_order (hγ : ∀ T, A.degree γ T = A.original T C) : VerticalOrder D C γ := by
  let b := A.numerical (Pi.single C 1)
  let U := A.divisor b
  have hz : A.deg (U.γ - R.ambient γ) = 0 := by
    rw [A.deg_sub (fun y _ => (U.smooth y).toRegularAt)
      (fun y _ => (R.ambient_smooth γ y).toRegularAt), sub_eq_zero]
    have he : A.deg U.γ = A.intersection *ᵥ b := A.divisor_degree b
    funext i
    by_cases hi : A.Strict i
    · let T := A.identify ⟨i,hi⟩
      have he' : A.strictTransform T = i := A.strictTransform_of ⟨i,hi⟩
      rw [← he', he]
      exact (hγ T).symm
    rw [he, A.orthogonal _ _ hi, A.supported _ _ hi]
  obtain ⟨N⟩ := Resolution.neutral_exists
    (fun y => (U.smooth y).sub (R.ambient_smooth γ y)) hz
  obtain ⟨M,hm,hu⟩ := downstairs_bound U N
  refine ⟨_,M,hm,hu,fun α r hr => ?_⟩
  rw [(A.degree_iff α C).mp hr]
  have he := (A.divisor_expansion b (R.ambient_smooth α)).scaled
  rw [(A.supported α).dot, show A.restrict b = Pi.single C 1 from A.restrict_numerical _,
    single_dotProduct, one_mul] at he
  have ht := he.sub ((N.integral_limit (R.ambient_smooth α)).mul
    (tendsto_inv_atBot_zero.comp ell_tendsto))
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [downstairs_integral U N α] with s hs
  rw [hs, sub_div, div_eq_mul_inv (R.integral (R.ambient α) N.L.H s / ell s)]
  rfl

theorem intrinsic : IsIntersection D A.original := by
  intro C
  obtain ⟨γ,hγ⟩ := A.realize fun T => A.original T C
  exact ⟨γ,A.vertical_order (congrFun hγ),fun T =>
    (A.degree_iff _ T).mpr (congrFun hγ T).symm⟩

theorem intrinsic_iff {M : Matrix (Irreducible D) (Irreducible D) ℝ} :
    IsIntersection D M ↔ M = A.original := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ A.intrinsic⟩
  ext T C
  obtain ⟨α,hc,ha⟩ := h C
  obtain ⟨β,ht,hb⟩ := A.intrinsic T
  exact (hc.reciprocity ht (ha T) (hb C)).trans (A.original_symmetric.apply T C)

theorem chern_iff {M : Matrix (Irreducible D) (Irreducible D) ℝ} :
    IsIntersection D M ↔ A.Intersections M := by
  rw [A.intrinsic_iff]
  exact ⟨fun he => he.symm ▸ A.intersections, fun h => h.unique⟩

end Branches

theorem intrinsic_degrees (D : Degeneration E X 1) (α : Form E X) :
    ∃! v : Irreducible D → ℝ, ∀ C, IsDegree D α C (v C) := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  exact ⟨A.degree α, fun C => (A.degree_iff α C).mpr rfl,
    fun v hv => funext fun C => (A.degree_iff α C).mp (hv C)⟩

theorem intrinsic_matrix (D : Degeneration E X 1) :
    ∃! M, IsIntersection D M := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  exact ⟨A.original, A.intrinsic, fun M h => A.intrinsic_iff.mp h⟩

theorem Height.intrinsic_formula {h : ℂ → ℝ} (hh : Height D α β h)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    {v w : Irreducible D → ℝ} (hv : ∀ C, IsDegree D α C (v C))
    (hw : ∀ C, IsDegree D β C (w C))
    {M : Matrix (Irreducible D) (Irreducible D) ℝ} (hm : IsIntersection D M) :
    Extends h ((M.moorePenroseInverse *ᵥ v) ⬝ᵥ w) := by
  obtain ⟨Z, ⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  rw [A.intrinsic_iff.mp hm, funext fun C => (A.degree_iff α C).mp (hv C),
    funext fun C => (A.degree_iff β C).mp (hw C)]
  exact Height.original_formula A hh hα hβ

end ArchimedeanHeightPairing
