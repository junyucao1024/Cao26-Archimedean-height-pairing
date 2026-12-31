module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Archimedean height pairings and twists of elliptic K3 surfaces -/

public section
noncomputable section

/-! ## The Riemann sphere
Chart construction adapted from TauCeti, Geometry/Manifold/Instances/OnePoint/Basic.lean.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license. See vendor-licenses/tauceti/LICENSE.
The extract omits unused lemmas and comments. -/
section
open Filter Function Set Topology
open scoped ContDiff Manifold
namespace ArchimedeanHeightPairing.Sphere
attribute [local instance 2000] T2Space.t1Space TopologicalSpace.PseudoMetrizableSpace.regularSpace
open OnePoint
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
@[expose] def affineChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜 where
  toFun x := x.elim 0 id
  invFun z := z
  source := {(∞ : OnePoint 𝕜)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := coe_ne_infty z
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rfl
  right_inv' _ _ := rfl
  open_source := isClosed_infty.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine isClosed_infty.isOpen_compl.continuousOn_iff.2 fun x hx ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => exact continuousAt_coe.2 continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn
@[simp] theorem affineChart_coe (z : 𝕜) : affineChart (z : OnePoint 𝕜) = z := (rfl)
@[simp] theorem affineChart_symm_apply (z : 𝕜) : affineChart.symm z = (z : OnePoint 𝕜) := (rfl)
section Proper
variable [ProperSpace 𝕜]
open scoped Classical in
@[expose] def invChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜 where
  toFun x := x.elim 0 (·⁻¹)
  invFun w := if w = 0 then ∞ else ((w⁻¹ : 𝕜) : OnePoint 𝕜)
  source := {((0 : 𝕜) : OnePoint 𝕜)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    split_ifs with hw
    · exact infty_ne_coe 0
    · exact fun h ↦ inv_ne_zero hw (coe_injective h)
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (congrArg _ h)
      simp [hz]
  right_inv' w _ := by
    by_cases hw : w = 0 <;> simp [hw]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine isOpen_compl_singleton.continuousOn_iff.2 fun x hx ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      refine continuousAt_infty'.2 ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (congrArg _ h)
      exact continuousAt_coe.2 (continuousAt_inv₀ hz)
  continuousOn_invFun := by
    refine continuousOn_univ.2 (continuous_iff_continuousAt.2 fun w ↦ ?_)
    rcases eq_or_ne w 0 with rfl | hw
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      simp only [↓reduceIte]
      have h : Tendsto (fun v : 𝕜 ↦ ((v⁻¹ : 𝕜) : OnePoint 𝕜)) (𝓝[≠] 0)
          (𝓝 (∞ : OnePoint 𝕜)) := by
        refine tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine h.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ ?_)
      simp [show v ≠ 0 from hv]
    · refine (continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      simp [hv]
@[simp] theorem invChart_coe (z : 𝕜) : invChart (z : OnePoint 𝕜) = z⁻¹ := (rfl)
@[simp] theorem invChart_symm_zero : invChart.symm (0 : 𝕜) = (∞ : OnePoint 𝕜) := by
  simp [invChart]
@[simp] theorem invChart_symm_of_ne_zero {w : 𝕜} (hw : w ≠ 0) :
    invChart.symm w = ((w⁻¹ : 𝕜) : OnePoint 𝕜) := by
  simp [invChart, hw]
instance instChartedSpace : ChartedSpace 𝕜 (OnePoint 𝕜) where
  atlas := {affineChart, invChart}
  chartAt x := x.elim invChart fun _ ↦ affineChart
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact coe_ne_infty z
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl
instance instIsManifold : IsManifold 𝓘(𝕜) ω (OnePoint 𝕜) := by
  refine isManifold_of_contDiffOn 𝓘(𝕜) ω _ fun e e' he he' ↦ ?_
  simp only [mfld_simps]
  have hself (c : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜) :
      ContDiffOn 𝕜 ω (c ∘ c.symm) (c.target ∩ c.symm ⁻¹' c.source) :=
    contDiffOn_id.congr fun u hu ↦ c.right_inv hu.1
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hself _
  · refine ((contDiffOn_inv 𝕜).mono ?hsub).congr fun u _ ↦ ?_
    case hsub => intro u hu h; exact hu.2 (congrArg _ h)
    simp
  · have hsub : invChart.target ∩ invChart.symm ⁻¹' affineChart.source ⊆ ({0}ᶜ : Set 𝕜) := by
      rintro w ⟨-, hw⟩ (rfl : w = 0)
      exact hw (invChart_symm_zero (𝕜 := 𝕜))
    refine ((contDiffOn_inv 𝕜).mono hsub).congr fun w hw ↦ ?_
    simp [invChart_symm_of_ne_zero (hsub hw)]
  · exact hself _
end Proper
end ArchimedeanHeightPairing.Sphere
end

/-! ## The family and its background metric -/
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
section
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1
namespace ArchimedeanHeightPairing.LocalGeometry
@[expose] def logLength (t : ℂ) : ℝ := -Real.log ‖t‖
namespace TestFunction
open Matrix
@[expose] def second {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) : F := fderiv ℝ (fderiv ℝ f) x v v
@[expose] def levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x v : E) : ℝ := second f x v + second f x (Complex.I • v)
@[expose] def matrixLength {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re
end TestFunction
namespace Snc
open IsManifold
open scoped Manifold ContDiff
/-- A domain and a continuous local potential for the fixed background. -/
structure Frame (X : Type*) [TopologicalSpace X] where
  domain : Set X
  isOpen : IsOpen domain
  pot : X → ℝ
  continuous : ContinuousOn pot domain
end Snc
end ArchimedeanHeightPairing.LocalGeometry
open Set Filter MeasureTheory Metric Matrix
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ENNReal
namespace ArchimedeanHeightPairing.FibreAnalysis
open scoped Manifold ContDiff ComplexOrder
namespace Fibre
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
end Fibre
open Fibre
variable {X : Type*}
@[expose] def level (π : X → ℂ) (s : ℂ) : Set X := π ⁻¹' {s}
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}
/-- A holomorphic parametrization with a local left inverse. -/
@[expose] def Param (q : Space n → level π s) (z : Space n) : Prop :=
  ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z ∧
  ∃ r : X → Space n, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω r (q z).val ∧ r ∘ Subtype.val ∘ q =ᶠ[𝓝 z] id
/-- The real Laplacian on a line is four times the Hermitian quadratic form. -/
@[expose] def LeviMatrix (f : Space n → ℝ) (z : Space n) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v, levi f z v = (4 : ℕ) * matrixLength Aᵀ v.ofLp
/-- The signed trace of the complex Hessian on a fibre. -/
@[expose] def TraceEq (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (u h : level π s → ℝ) : Prop := ∀ (q : Space n → level π s) (z : Space n), Param E q z →
    ContDiffAt ℝ ∞ (u ∘ q) z ∧ ∀ V ∈ F, (q z).val ∈ V.domain → ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
        LeviMatrix (V.pot ∘ Subtype.val ∘ q) z A ∧ LeviMatrix (u ∘ q) z B ∧ (A⁻¹ * B).trace.re = h (q z)
end ArchimedeanHeightPairing.FibreAnalysis
open scoped Manifold ContDiff ComplexOrder
namespace ArchimedeanHeightPairing.FibreAnalysis
open Fibre
/-- A closed smooth real (1,1)-form, given by its local potentials. -/
structure LocalPotentials (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop where
  cover : ∀ x, ∃ V ∈ F, x ∈ V.domain
  smooth : ∀ V ∈ F, ∀ x ∈ V.domain, ContDiffAt ℝ ∞ (V.pot ∘ (chartAt E x).symm) (chartAt E x x)
  agree : ∀ V ∈ F, ∀ W ∈ F, ∀ x ∈ V.domain ∩ W.domain, ∀ v,
    levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v = levi (W.pot ∘ (chartAt E x).symm) (chartAt E x x) v
/-- A smooth Kähler form on the total space. -/
structure Background (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop
    extends LocalPotentials E F where
  positive : ∀ V ∈ F, ∀ x ∈ V.domain, ∀ v, v ≠ 0 → 0 < levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v
/-- The open unit disc is the base. -/
structure Degeneration (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) where
  coordinates : E ≃L[ℂ] (Fin (n + 1) → ℂ)
  π : X → ℂ
  holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π
  disc : ∀ x, ‖π x‖ < 1
  proper : ∀ r : ℝ, 0 < r → r < 1 → IsCompact (π ⁻¹' closedBall 0 r)
  connected : ∀ s : ℂ, ‖s‖ < 1 → IsConnected (level π s)
  submersion : ∀ x, π x ≠ 0 → Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)
  frames : Set (Frame X)
  kahler : Background E frames
/-- Maximal irreducible closed analytic subsets. -/
@[expose] def components {Y : Type*} (closedAnalytic : Set Y → Prop) : Set (Set Y) :=
  let irr := fun D : Set Y ↦ closedAnalytic D ∧ D.Nonempty ∧
    ∀ A B, closedAnalytic A → closedAnalytic B → D = A ∪ B → D = A ∨ D = B
  {D | irr D ∧ ∀ D', irr D' → D ⊆ D' → D' = D}
namespace Central
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ)
/-- Closed complex analytic subsets of the original central fiber, in X. -/
@[expose] def analytic (D : Set X) : Prop :=
  D ⊆ π ⁻¹' {0} ∧ IsClosed D ∧ ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ (r : ℕ) (f : Fin r → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) U) ∧ ∀ y ∈ U, y ∈ D ↔ ∀ i, f i y = 0
/-- Local multiplicity from a power of a submersion. -/
@[expose] def localPower (D : Set X) (d : ℕ) : Prop := 0 < d ∧ ∃ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ z : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω z U ∧ Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) z x) ∧
      ∀ y ∈ U, π y = z y ^ d ∧ (y ∈ D ↔ z y = 0)
@[expose] def multiplicity (D : Set X) : ℕ := sInf {d | localPower E π D d}
end Central
end ArchimedeanHeightPairing.FibreAnalysis
namespace ArchimedeanHeightPairing.FibreAnalysis
open Fibre
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
variable [MeasurableSpace X]
/-- The top wedge power, including the factor n!. -/
@[expose] def TopPower (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (μ : Measure (level π s)) : Prop := ∀ (q : Space n → level π s) (U : Set (Space n)), IsOpen U →
    (∀ z ∈ U, Param E q z) → ∀ V ∈ F, (∀ z ∈ U, (q z).val ∈ V.domain) → ∃ H : Space n → Matrix (Fin n) (Fin n) ℂ,
      (∀ z ∈ U, (H z).PosDef ∧ LeviMatrix (V.pot ∘ Subtype.val ∘ q) z (H z)) ∧
      ∀ K, MeasurableSet K → K ⊆ U → InjOn q K → μ (q '' K) =
          ∫⁻ z in K, ENNReal.ofReal ((↑(2 : ℕ) : ℝ) ^ n * n.factorial * (H z).det.re)
end
end ArchimedeanHeightPairing.FibreAnalysis
end

/-! ## Smooth forms, fibre metrics and heights -/
open ArchimedeanHeightPairing.FibreAnalysis TopologicalSpace ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold ContDiff ComplexOrder
open scoped Matrix Classical
namespace ArchimedeanHeightPairing
abbrev Line := EuclideanSpace ℂ (Fin 1)
abbrev Plane := ℂ × ℂ
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
/-- A real (1,1)-form, encoded by its Hermitian quadratic form on tangent vectors. -/
structure Form (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] where
  eval : TangentBundle 𝓘(ℂ, E) X → ℝ
  continuous : Continuous eval
  homogeneous : ∀ x (v : TangentSpace 𝓘(ℂ, E) x) (c : ℂ), eval ⟨x, c • v⟩ = ‖c‖ ^ 2 * eval ⟨x, v⟩
  quadratic : ∀ x (u v : TangentSpace 𝓘(ℂ, E) x), eval ⟨x, u + v⟩ + eval ⟨x, u - v⟩ = 2 * eval ⟨x, u⟩ + 2 * eval ⟨x, v⟩
  smooth : ∀ x : X, ∀ v : E, ContDiffAt ℝ ∞
    (fun p : E × E => eval ⟨(chartAt E x).symm p.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm p.1 p.2⟩) (chartAt E x x, v)
namespace Form
variable (α : Form E X) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
@[expose] def pull (f : A → X) (z v : A) : ℝ := α.eval ⟨f z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) f z v⟩
end Form
@[expose] def minusDDC {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (u : A → ℝ) (z v : A) : ℝ := -(levi u z v) / (4 * Real.pi)
/-- Compare a form with the background area in every regular fibre chart. -/
@[expose] def IsDensity (α : Form E X) (D : Degeneration E X 1) (s : ℂ)
    (a : level D.π s → ℝ) : Prop := ∀ (q : Line → level D.π s) (z : Line), Param E q z →
    ∀ V ∈ D.frames, (q z).val ∈ V.domain → ∀ v,
      α.pull (Subtype.val ∘ q) z v = a (q z) * (levi (V.pot ∘ Subtype.val ∘ q) z v / (↑(2 : ℕ) : ℝ))
@[expose] def ell (s : ℂ) := Real.log (‖s‖ ^ 2)
namespace Fibre
variable (D : Degeneration E X 1) (α : Form E X)
@[expose] def density (s : ℂ) := Classical.epsilon (IsDensity α D s)
@[expose] def test (H : X → ℝ) (s : ℂ) (x : level D.π s) := H x.val * density D α s x
variable [MeasurableSpace X]
@[expose] def μ (s : ℂ) := Classical.epsilon (TopPower E 1 D.π D.frames s)
@[expose] def integral (H : X → ℝ) (s : ℂ) := ∫ x, test D α H s x ∂μ D s
end Fibre
variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
@[expose] def FibreTrivial (D : Degeneration E X 1) (α : Form E X) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ μ, TopPower E 1 D.π D.frames s μ → ∀ a, IsDensity α D s a → (∫ x, a x ∂μ) = 0
/-- On each smooth fibre, pair a solution of −ddᶜu = α with β. -/
@[expose] def Height (D : Degeneration E X 1) (α β : Form E X) (h : ℂ → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ μ, TopPower E 1 D.π D.frames s μ → ∀ a b, IsDensity α D s a → IsDensity β D s b →
      ∀ u, TraceEq E 1 D.π D.frames s u (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * a x) → h s = ∫ x, u x * b x ∂μ
@[expose] def Extends (h : ℂ → ℝ) (c : ℝ) : Prop := ∃ f : ℂ → ℝ, ContinuousOn f (ball 0 1) ∧
    ∀ s, s ≠ 0 → ‖s‖ < 1 → h s = c * ell s + f s
section
variable {D : Degeneration E X 1} {s : ℂ} {α β : Form E X} {h k : ℂ → ℝ}
theorem height_exists (hβ : FibreTrivial D β) : ∃ h, Height D α β h := by sorry
theorem Height.unique (hh : Height D α β h) (hk : Height D α β k)
    (hα : FibreTrivial D α) (hs : s ≠ 0) (ht : ‖s‖ < 1) : h s = k s := by sorry
theorem Height.symmetric (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β) : Height D β α h := by sorry
end
section
variable {D : Degeneration E X 1} {α β : Form E X} {h k : ℂ → ℝ} {s : ℂ}
namespace Height
theorem positive (hh : Height D α α h) (hα : FibreTrivial D α)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : 0 ≤ h s ∧ (h s = 0 ↔ IsDensity α D s 0) := by sorry
theorem cauchy (hh : Height D α β h) (haa : Height D α α k) {l : ℂ → ℝ}
    (hbb : Height D β β l) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : h s ^ 2 ≤ k s * l s := by sorry
end Height
end
variable {D : Degeneration E X 1} {α β : Form E X} {h : ℂ → ℝ}
/-- The mean-zero solution exists and is unique for each smooth fibre. -/
theorem normalized_potential (hα : FibreTrivial D α) (s : ℂ) (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∃! u : level D.π s → ℝ, TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * Fibre.density D α s x) ∧
      (∫ x, u x ∂Fibre.μ D s) = 0 := by sorry
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
variable {D : Degeneration E X 1} {s : ℂ} {α β : Form E X}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {h : ℂ → ℝ}
theorem smooth_potential (hα : FibreTrivial D α) :
    ∃ U : X → ℝ, (∀ x, D.π x ≠ 0 → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ U x) ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
        TraceEq E 1 D.π D.frames t (U ∘ Subtype.val) (fun x => -(2 * Real.pi) * Fibre.density D α t x) ∧
        (∫ x : level D.π t, U x.val ∂Fibre.μ D t) = 0 := by sorry
theorem Height.smooth {h : ℂ → ℝ} (hh : Height D α β h) (hα : FibreTrivial D α)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : ContDiffAt ℝ ∞ h s := by sorry
namespace Height
variable (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
include hh hα hβ
theorem extension : ∃! c : ℝ, Extends h c := by sorry
/-- The boundedness test is local at the origin. The open disc has no boundary hypotheses. -/
theorem removable_iff : Extends h 0 ↔ ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |h s| ≤ C := by sorry
end Height
end ArchimedeanHeightPairing

/-! ## Intrinsic component integrals and the intersection matrix -/
namespace ArchimedeanHeightPairing
open ArchimedeanHeightPairing.FibreAnalysis.Central
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
abbrev Irreducible (D : Degeneration E X 1) := ↥(components (analytic E D.π))
@[expose] def orders (D : Degeneration E X 1) (C : Irreducible D) := (Central.multiplicity E D.π C.val : ℝ)
@[expose] def Reduced (D : Degeneration E X 1) : Prop := ∀ C : Irreducible D, Central.multiplicity E D.π C.val = 1
theorem finite_components (D : Degeneration E X 1) : Finite (Irreducible D) := by sorry
variable {D : Degeneration E X 1}
namespace Irreducible
variable (C : Irreducible D)
@[expose] def others : Set X := ⋃ T : {T : Irreducible D // T ≠ C}, T.val.val
@[expose] def Separates (χ : ℕ → X → ℝ) : Prop := (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ n)) ∧
  (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧ (∀ n x, x ∈ others C → χ n x = 0) ∧ ∀ x ∈ C.val, x ∉ others C → ∀ᶠ n in atTop, χ n x = 1
end Irreducible
variable {C : Irreducible D} {H : X → ℝ}
@[expose] def AppendixA.Regularized [MeasurableSpace X] (D : Degeneration E X 1) (α : Form E X) (H : X → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (Fibre.test D α H s) (Fibre.μ D s)) ∧
  ∃ (f : ℂ → ℝ) (r p K : ℝ), 0 < r ∧ 0 < p ∧ 0 ≤ K ∧ (∀ s : ℂ, s ≠ 0 → f s = Fibre.integral D α H s - d * ell s) ∧
    ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, |f s - f t| ≤ K * ‖s - t‖ ^ p
variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
/-- First specialize the smooth fibres, then exhaust one component off the others. -/
@[expose] def IsDegree (D : Degeneration E X 1) (α : Form E X) (C : Irreducible D) (r : ℝ) : Prop :=
  ∃ χ : ℕ → X → ℝ, Irreducible.Separates C χ ∧ ∃ l : ℕ → ℝ,
    (∀ n, Tendsto (Fibre.integral D α (χ n)) (𝓝[≠] (0 : ℂ)) (𝓝 (l n))) ∧ Tendsto l atTop (𝓝 (orders D C * r))
namespace AppendixA
/-- The local equations g, d define the component and the residual divisor. -/
@[expose] def Section (D : Degeneration E X 1) (C : Irreducible D) (m : ℕ) (H : X → ℝ) : Prop :=
  ∀ x, D.π x = 0 → ∃ (g d : X → ℂ) (w : X → ℝ), ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω g x ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω d x ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ w y) ∧ ∀ᶠ y in 𝓝 x, D.π y = g y ^ m * d y ∧ (g y = 0 ↔ y ∈ C.val) ∧
      (d y = 0 ↔ y ∈ Irreducible.others C) ∧ (D.π y ≠ 0 → H y = ell (g y) + w y)
variable {α : Form E X} {d : ℝ}
theorem vertical_log (h : Section D C (Central.multiplicity E D.π C.val) H)
    (hd : IsDegree D α C d) : Regularized D α H d := by sorry
theorem reduced_log (hr : Reduced D) (h : Section D C 1 H) (hd : IsDegree D α C d) : Regularized D α H d := by sorry
end AppendixA
@[expose] def CurvatureBound (D : Degeneration E X 1) (γ : Form E X) (H : X → ℝ)
    (L M : ℝ) (s : ℂ) : Prop := (∀ x : level D.π s, |H x.val| ≤ M * L) ∧
  ∃ k : level D.π s → ℝ, TraceEq E 1 D.π D.frames s (H ∘ Subtype.val) (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * k x) ∧
    (∫ x, |k x - Fibre.density D γ s x| ∂Fibre.μ D s) ≤ M / L
/-- The order of a logarithmic weight as a current, with curvature controlled in mass. -/
@[expose] def VerticalOrder (D : Degeneration E X 1) (C : Irreducible D)
    (γ : Form E X) : Prop := ∃ (H : X → ℝ) (M : ℝ), 0 ≤ M ∧
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), CurvatureBound D γ H (logLength s) M s) ∧ ∀ (α : Form E X) (r : ℝ), IsDegree D α C r →
      Tendsto (fun s => Fibre.integral D α H s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 r)
/-- Read column C by taking all component degrees of a curvature form of order C. -/
@[expose] def IsIntersection (D : Degeneration E X 1) (M : Matrix (Irreducible D) (Irreducible D) ℝ) : Prop :=
  ∀ C, ∃ γ, VerticalOrder D C γ ∧ ∀ T, IsDegree D γ T (M T C)
theorem intrinsic_degrees (D : Degeneration E X 1) (α : Form E X) :
    ∃! v : Irreducible D → ℝ, ∀ C, IsDegree D α C (v C) := by sorry
theorem intrinsic_matrix (D : Degeneration E X 1) : ∃! M, IsIntersection D M := by sorry
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {D : Degeneration E X 1} {α β : Form E X} {h : ℂ → ℝ}
@[expose] def Penrose {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) : Prop :=
  M * N * M = M ∧ N * M * N = N ∧ (M * N).IsHermitian ∧ (N * M).IsHermitian
theorem penrose_unique {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ∃! N, Penrose M N := by sorry
variable [SecondCountableTopology X]
/-- Negativity and the precise nullspace, including the multiplicities. -/
theorem intersection_properties [I : Fintype (Irreducible D)]
    {M : Matrix (Irreducible D) (Irreducible D) ℝ} (hM : IsIntersection D M) :
    M.IsSymm ∧ (∀ v, v ⬝ᵥ (M *ᵥ v) ≤ 0) ∧ (∀ v, M *ᵥ v = 0 ↔ ∃ r : ℝ, v = r • orders D) ∧
    (Reduced D → ∀ v, M *ᵥ v = 0 ↔ ∃ r : ℝ, ∀ C, v C = r) := by sorry
namespace Height
/-- The formula holds also for nonreduced fibres. -/
theorem matrix_formula [I : Fintype (Irreducible D)] (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    {v w : Irreducible D → ℝ} (hv : ∀ C, IsDegree D α C (v C)) (hw : ∀ C, IsDegree D β C (w C))
    {M N : Matrix (Irreducible D) (Irreducible D) ℝ} (hM : IsIntersection D M)
    (hN : Penrose M N) : Extends h ((N *ᵥ v) ⬝ᵥ w) := by sorry
/-- The component-neutral limit, proved by splitting the preferred solution into low and high modes. -/
theorem spectral_limit (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    (ha : ∀ C, IsDegree D α C 0) (hb : ∀ C, IsDegree D β C 0) : ∃ b : ℝ, Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 b) := by sorry
theorem continuous_extension (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) (ha : ∀ C, IsDegree D α C 0) (hb : ∀ C, IsDegree D β C 0) :
    ∃ f : ℂ → ℝ, ContinuousOn f (ball 0 1) ∧ ∀ s, s ≠ 0 → ‖s‖ < 1 → h s = f s := by sorry
/-- Equality in the sign estimate detects vanishing on each irreducible component. -/
theorem self_coefficient {c : ℝ} (hh : Height D α α h) (hα : FibreTrivial D α)
    (hc : Extends h c) : c ≤ 0 ∧ (c = 0 ↔ ∀ C, IsDegree D α C 0) := by sorry
end Height
end ArchimedeanHeightPairing

/-! ## Regular charts, central compactness and the high spectral projection -/
namespace ArchimedeanHeightPairing.FibreAnalysis
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
open _root_.ArchimedeanHeightPairing.FibreAnalysis.Fibre
structure Box (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ) (n : ℕ) where
  chart : OpenPartialHomeomorph X (ℂ × Space n)
  forward : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × Space n) ω chart chart.source
  backward : ContMDiffOn 𝓘(ℂ, ℂ × Space n) 𝓘(ℂ, E) ω chart.symm chart.target
  base : ∀ x ∈ chart.source, (chart x).1 = π x
namespace Box
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ} (B : Box E π n)
@[expose] def domain (s : ℂ) : Set (Space n) := {z | (s, z) ∈ B.chart.target}
@[expose] def point (s : ℂ) (z : Space n) : X := B.chart.symm (s, z)
end Box
end ArchimedeanHeightPairing.FibreAnalysis
namespace ArchimedeanHeightPairing
@[expose] def toLine : ℂ ≃ₗᵢ[ℂ] Line where
  toFun z := WithLp.toLp _ (fun _ => z)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp
    rfl
@[expose] def axis : Line := toLine 1
@[expose] def Lelong.dir {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (v : A) (f : A → ℝ) (z : A) := fderiv ℝ f z v
namespace Interior
@[expose] def axis (i : Fin 2) : ℂ := ![1,Complex.I] i
@[expose] def D (i : Fin 2) (f : ℂ → ℝ) := Lelong.dir (axis i) f
@[expose] def Seminorm (a : ℝ) (K : Set ℂ) (u : ℂ → ℝ) (C : ℝ) : Prop := ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ C * dist x y ^ a
@[expose] def Solves (K : Set ℂ) (u v : ℂ → ℝ) (p : ℝ) : Prop := ∃ H : Fin 2 → Fin 2 → ℂ → ℝ,
    (∀ i j, MemLp (H i j) (ENNReal.ofReal p) (volume.restrict K) ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        (∫ z, H i j z * ψ z) = -∫ z, D i u z * D j ψ z) ∧ ∀ᵐ z ∂volume.restrict K, H 0 0 z + H 1 1 z = v z
structure Convergence (a : ℝ) (K : Set ℂ) (f : ℕ → ℂ → ℝ) (u : ℂ → ℝ) : Prop where
  value : TendstoUniformlyOn f u atTop K
  der : ∀ i, TendstoUniformlyOn (fun n => D i (f n)) (D i u) atTop K
  holder : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ Seminorm a K (D i u) C
  error : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, Seminorm a K (D i (f n) - D i u) ε
end Interior
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {D : Degeneration E X 1} {α β : Form E X} {U T : X → ℝ}
namespace Regular
abbrev ProductSpace := ℂ × Line
@[expose] def vertical : ProductSpace := (0, axis)
variable (C : Box E D.π 1)
@[expose] def areaValue (V : Frame X) (w : ProductSpace) := levi (V.pot ∘ C.chart.symm) w vertical / (↑(2 : ℕ) : ℝ)
end Regular
namespace Central
attribute [local instance 2000] NormedField.toNormedCommRing in
@[expose] def reg (D : Degeneration E X 1) : Set X := {x | D.π x = 0 ∧ ∃ C : Box E D.π 1, x ∈ C.chart.source}
@[expose] def p (C : Box E D.π 1) (s z : ℂ) := C.point s (toLine z)
@[expose] def area (C : Box E D.π 1) (V : Frame X) (s z : ℂ) := Regular.areaValue C V (s,toLine z)
@[expose] def slice (C : Box E D.π 1) (U : X → ℝ) (s : ℂ) := U ∘ p C s
@[expose] def Valid (C : Box E D.π 1) (V : Frame X) (s z : ℂ) : Prop := toLine z ∈ C.domain s ∧ p C s z ∈ V.domain
@[expose] def rhs (C : Box E D.π 1) (V : Frame X) (T : X → ℝ) (s z : ℂ) :=
  -((↑(4 : ℕ) : ℝ) * Real.pi) * (area C V s z * slice C T s z)
@[expose] def grad (f : ℂ → ℝ) (z : ℂ) :=
  (Interior.D ⟨0,Nat.zero_lt_succ 1⟩ f z) ^ 2 + (Interior.D ⟨1,Nat.one_lt_two⟩ f z) ^ 2
@[expose] def OnFibre (D : Degeneration E X 1) (U T : X → ℝ) (s : ℂ) : Prop :=
  TraceEq E 1 D.π D.frames s (U ∘ Subtype.val) (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * T x.val)
@[expose] def moving (D : Degeneration E X 1) (b : ℕ → ℂ) (x : X) := (atTop ×ˢ 𝓝 x) ⊓ 𝓟 {w : ℕ × X | D.π w.2 = b w.1}
@[expose] def Joint (D : Degeneration E X 1) (b : ℕ → ℂ) (U u : X → ℝ) : Prop :=
  ∀ x ∈ reg D, Tendsto (U ∘ Prod.snd) (moving D b x) (𝓝 (u x))
@[expose] def samples (C : Box E D.π 1) (U : X → ℝ) (b : ℕ → ℂ) := slice C U ∘ b
@[expose] def LocalLimit (D : Degeneration E X 1) (b : ℕ → ℂ) (U T u : X → ℝ) : Prop :=
  ∀ (C : Box E D.π 1) (V : Frame X), V ∈ D.frames → ∀ c, Valid C V 0 c →
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ closedBall c r, Valid C V 0 z) ∧
      (∀ z ∈ closedBall c r, ContDiffAt ℝ 1 (slice C u 0) z) ∧ (∀ a : ℝ, 0 < a → a < 1 →
        Interior.Convergence a (closedBall c r) (samples C U b) (slice C u 0)) ∧
      ∀ q : ℝ, 1 < q → Interior.Solves (closedBall c r) (slice C u 0) (rhs C V T 0) q
@[expose] def Differential (D : Degeneration E X 1) (u e : X → ℝ) : Prop :=
  ∀ (C : Box E D.π 1) (V : Frame X), V ∈ D.frames → ∀ z, Valid C V 0 z → area C V 0 z * e (p C 0 z) = grad (slice C u 0) z
@[expose] def onTotal (D : Degeneration E X 1) (f : ∀ s, level D.π s → ℝ) (x : X) := f (D.π x) ⟨x,rfl⟩
@[expose] def datum (D : Degeneration E X 1) (α : Form E X) := onTotal D (Fibre.density D α)
@[expose] def trace (D : Degeneration E X 1) (α : Form E X) (x : X) := limUnder (𝓝[{y | D.π y ≠ 0}] x) (datum D α)
structure Good (D : Degeneration E X 1) (U T : X → ℝ) (s : ℂ) (L : ℝ) : Prop where
  ne : s ≠ 0
  lt : ‖s‖ < 1
  eqn : OnFibre D U T s
  value : (∫ x : level D.π s, (U x.val) ^ 2 ∂Fibre.μ D s) ≤ L
  deriv : 4 * Real.pi * (∫ x : level D.π s, U x.val * T x.val ∂Fibre.μ D s) ≤ L
structure Hypotheses (D : Degeneration E X 1) (U T : X → ℝ) : Prop where
  trace : ∀ x ∈ reg D, ContinuousAt T x
  bounds : ∃ L : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℂ), Good D U T s L
@[expose] def mean (D : Degeneration E X 1) (U : X → ℝ) (s : ℂ) := ∫ x : level D.π s, U x.val ∂Fibre.μ D s
structure Volume (D : Degeneration E X 1) (ν : Measure X) : Prop where
  finite : IsFiniteMeasure ν
  regular : ∀ᵐ x ∂ν, x ∈ reg D
  smooth : ∀ χ : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ χ → Tendsto (mean D χ) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, χ x ∂ν))
@[expose] def FiniteEnergy (D : Degeneration E X 1) (ν : Measure X) (u : X → ℝ) :=
  MemLp u (↑(2 : ℕ) : ENNReal) ν ∧ ∃ e : X → ℝ, Differential D u e ∧ Integrable e ν
@[expose] def Tests (D : Degeneration E X 1) (ν : Measure X) (b : ℕ → ℂ) (U u : X → ℝ) :=
  ∀ α : Form E X, Integrable (u * trace D α) ν ∧ Tendsto (Fibre.integral D α U ∘ b) atTop (𝓝 (∫ x, u x * trace D α x ∂ν))
structure Limit (D : Degeneration E X 1) (ν : Measure X) (b : ℕ → ℂ) (U T u : X → ℝ) : Prop where
  base : Tendsto b atTop (𝓝[≠] 0)
  joint : Joint D b U u
  charts : LocalLimit D b U T u
  energy : FiniteEnergy D ν u
  integrals : Tests D ν b U u
@[expose] def inner (D : Degeneration E X 1) (s : ℂ) (f g : level D.π s → ℝ) := ∫ x, f x * g x ∂Fibre.μ D s
@[expose] def Tail (D : Degeneration E X 1) (α : Form E X) (H : X → ℝ) (s : ℂ) : Prop :=
  ∃ (v : level D.π s → ℝ) (a : ℕ → ℝ) (e : ℕ → level D.π s → ℝ),
    TraceEq E 1 D.π D.frames s v (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * Fibre.density D α s x) ∧
    (∫ x, v x ∂Fibre.μ D s) = 0 ∧ Monotone a ∧ Tendsto a atTop atTop ∧
    (∀ i, 0 ≤ a i ∧ TraceEq E 1 D.π D.frames s (e i) (fun x => -a i * e i x)) ∧
    (∀ i j, inner D s (e i) (e j) = if i = j then 1 else 0) ∧
    (∀ f g, MemLp f (↑(2 : ℕ) : ENNReal) (Fibre.μ D s) → MemLp g (↑(2 : ℕ) : ENNReal) (Fibre.μ D s) →
      HasSum (fun i => inner D s f (e i) * inner D s (e i) g) (inner D s f g)) ∧ ∀ x : level D.π s, H x.val = v x -
      ∑ i ∈ Finset.range (Nat.card (Irreducible D)), inner D s v (e i) * e i x
end Central
open Central
theorem central_volume (hr : Reduced D) : ∃! ν, Volume D ν := by sorry
theorem fiber_integral_of_Lp_bound {ν : Measure X} {b : ℕ → ℂ} {u : X → ℝ} {p K : ENNReal}
    (hr : Reduced D) (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X))) (hp : 1 < p) (hk : K ≠ ⊤)
    (hl : ∀ᶠ n in atTop, eLpNorm (U ∘ Subtype.val) p (Fibre.μ D (b n)) ≤ K) : Tests D ν b U u := by sorry
/-- One subsequence for every chart, exponent and test form. -/
theorem central_convergence_compactness (hr : Reduced D) (h : Hypotheses D U T) :
    ∃ ν : Measure X, Volume D ν ∧ (∀ b : ℕ → ℂ, Tendsto b atTop (𝓝[≠] 0) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Limit D ν (b ∘ σ) U T u) ∧
      (∀ b u, Tendsto b atTop (𝓝[≠] 0) → Joint D b U u → Limit D ν b U T u) ∧
      ∀ b b' u v, Limit D ν b U T u → Limit D ν b' U T v → (∀ x ∈ reg D, ∀ᶠ y in 𝓝[reg D] x, u y - v y = u x - v x) ∧
        (∀ C : Irreducible D, ∃ k : ℝ, ∀ x ∈ reg D, x ∈ C.val → u x - v x = k) := by sorry
theorem fiber_integral_continuity_central_convergence (hr : Reduced D)
    (h : Hypotheses D U T) : ∃ ν : Measure X, Volume D ν ∧ (∃ b u, Limit D ν b U T u) ∧
      ∀ b u, Limit D ν b U T u → ∀ α : Form E X, (∀ C, IsDegree D α C 0) →
        Tendsto (Fibre.integral D α U) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D α x ∂ν)) := by sorry
/-- The high projection and the original pairing have the same central integral. -/
theorem Height.reduced_limit (hr : Reduced D) (hα : FibreTrivial D α)
    (ha : ∀ C, IsDegree D α C 0) : ∃ ν H T b u, Volume D ν ∧ Hypotheses D H T ∧ Limit D ν b H T u ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ), Tail D α H s) ∧ (∀ x ∈ reg D, T x = trace D α x) ∧ ∀ β : Form E X, (∀ C, IsDegree D β C 0) →
        Tendsto (Fibre.integral D β H) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D β x ∂ν)) ∧
        ∀ h, Height D α β h → FibreTrivial D β → Tendsto h (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D β x ∂ν)) := by sorry

/-! ## Logarithmic norms and disjoint horizontal cycles -/
namespace Holder
@[expose] def Local (f : ℂ → ℝ) : Prop := ∀ z : ℂ, ‖z‖ < 1 → ∃ r p C : ℝ, 0 < r ∧ 0 < p ∧ 0 ≤ C ∧
    ∀ s ∈ ball z r, ∀ t ∈ ball z r, |f s - f t| ≤ C * ‖s - t‖ ^ p
end Holder
namespace Fibre
variable (D : Degeneration E X 1) (α : Form E X)
theorem extend : ∃ f, Holder.Local f ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → integral D α (fun _ => 1) s = f s := by sorry
theorem smooth {p : X → ℝ} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) :
    ∃ f, Holder.Local f ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → integral D α p s = f s := by sorry
end Fibre
namespace Horizontal
universe u v
variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
structure Equation (D : Degeneration E X 1) (H : X → ℝ) where
  U : Opens X
  g : X → ℂ
  hol : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g x
  germ : ∀ x ∈ U, ¬∀ᶠ y in 𝓝 x, g y = 0
  finite : ∀ t, {x | x ∈ U ∧ D.π x = t ∧ g x = 0}.Finite
  w : X → ℝ
  smooth : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ w x
  eq : ∀ x ∈ U, g x ≠ 0 → H x = ell (g x) + w x
@[expose] def Section (D : Degeneration E X 1) (H : X → ℝ) : Prop := ∀ x : X, ∃ Q : Equation D H, x ∈ Q.U
end Horizontal
variable {H : X → ℝ}
/-- Hölder extension after integration of a logarithm with horizontal zeros. -/
theorem horizontal_log (h : Horizontal.Section D H) (α : Form E X) :
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (Fibre.test D α H s) (Fibre.μ D s)) ∧
    ∃ (f : ℂ → ℝ) (r p C : ℝ), 0 < r ∧ 0 < p ∧ 0 ≤ C ∧ (∀ s : ℂ, s ≠ 0 → f s = Fibre.integral D α H s) ∧
      ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, |f s - f t| ≤ C * ‖s - t‖ ^ p := by sorry
@[expose] def Disc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {π : X → ℂ} {s : ℂ} (q : ℂ → level π s) (z : ℂ) : Prop :=
  ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z ∧ ∃ r : X → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω r (q z).val ∧
      r ∘ Subtype.val ∘ q =ᶠ[𝓝 z] id
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing
section
variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y]
@[expose] def SmoothNear (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (f : Y → ℝ) (x : Y) : Prop := ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ) ∞ f y
end
abbrev Cycle (M : Type*) := M →₀ ℤ
namespace Cycle
variable {M ι : Type*}
@[expose] def eval (Z : Cycle M) (f : M → ℝ) := ∑ x ∈ Z.support, (Z x : ℝ) * f x
@[expose] def degree (Z : Cycle M) := eval Z (fun _ => 1)
end Cycle
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {D : Degeneration E X 1}
/-- Local meromorphic presentations specify the curvature and the fibrewise orders. -/
structure Cartier (D : Degeneration E X 1) where
  S : Set X
  closed : IsClosed S
  finite : ∀ s, {x : level D.π s | x.val ∈ S}.Finite
  H : X → ℝ
  θ : Form E X
  Z : ∀ s : ℂ, Cycle (level D.π s)
  presentation : ∀ x : X, ∃ (a b : X → ℂ) (w : X → ℝ), SmoothNear E w x ∧ (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω a y ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω b y ∧ (y ∈ S ↔ a y = 0 ∨ b y = 0) ∧ (y ∉ S → H y = w y + (ell (a y) - ell (b y))) ∧
      ∀ (p : ℂ → X) (z : ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z → p z = y → θ.pull p z 1 = minusDDC (w ∘ p) z 1) ∧
    ∀ (s : ℂ), s ≠ 0 → ∀ q : ℂ → level D.π s, Disc E q 0 → (q 0).val = x →
      Z s (q 0) = (analyticOrderNatAt (a ∘ Subtype.val ∘ q) 0 : ℤ) - analyticOrderNatAt (b ∘ Subtype.val ∘ q) 0
namespace Cartier
variable (C : Cartier D)
@[expose] def DegreeZero : Prop := ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → (C.Z s).degree = 0
@[expose] def logNorm (s : ℂ) : level D.π s → ℝ := C.H ∘ Subtype.val
end Cartier
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {D : Degeneration E X 1} [MeasurableSpace X]
namespace Cartier
variable (C B : Cartier D)
@[expose] def correction (s : ℂ) := Fibre.integral D C.θ B.H s + (B.Z s).eval (C.logNorm s)
end Cartier
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {D : Degeneration E X 1}
namespace Cartier
variable (C B : Cartier D)
@[expose] def CycleHeight (d : ℂ → ℝ) : Prop := ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∃ f : level D.π s → ℝ,
    (∀ a u : level D.π s → ℝ, TraceEq E 1 D.π D.frames s u (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * a x) →
      Integrable (fun z => f z * a z) (Fibre.μ D s) ∧ (∫ z, f z * a z ∂Fibre.μ D s) = -((C.Z s).eval u) / (↑(2 : ℕ) : ℝ)) ∧
    (∀ x ∈ (B.Z s).support, ∀ᶠ z in 𝓝 x, ContinuousAt f z) ∧ d s = (B.Z s).eval f
variable {h d : ℂ → ℝ} (hc : C.DegreeZero) (hb : B.DegreeZero) (hd : Disjoint C.S B.S)
include hc hb hd
theorem pairings : ∃ h d : ℂ → ℝ, ArchimedeanHeightPairing.Height D C.θ B.θ h ∧ C.CycleHeight B d := by sorry
/-- Comparison with the height of cycles in the log-norm convention. -/
theorem height_formula (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) (he : C.CycleHeight B d) :
    ∃ H, Holder.Local H ∧ (∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → H s = C.correction B s ∧ h s = -2 * d s + H s) ∧
    (∀ c : ℝ, Extends h c → Extends d (-c / 2)) ∧ (∃! c, Extends d c) := by sorry
end Cartier
end ArchimedeanHeightPairing

/-! ## Fibrewise automorphisms and K3 markings -/
namespace ArchimedeanHeightPairing
variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
variable {π : X → B}
namespace Form
@[expose] def ddEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (f : X → ℝ) (w : TangentBundle 𝓘(ℂ, E) X) : ℝ := let e := chartAt E w.proj
  minusDDC (f ∘ e.symm) (e w.proj) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e w.proj w.2 : E)
@[expose] def Closed (α : Form E X) : Prop := ∀ x, ∃ g : X → ℝ, ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g y ∧ ∀ (p : ℂ → X) z, p z = y → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z →
      α.pull p z 1 = minusDDC (g ∘ p) z 1
@[expose] def Positive (α : Form E X) : Prop := ∀ x (v : TangentSpace 𝓘(ℂ, E) x), v ≠ 0 → 0 < α.eval ⟨x,v⟩
@[expose] def Kahler (α : Form E X) : Prop := Closed α ∧ Positive α
end Form
/-- We represent the push-forward by pullback along the inverse automorphism. -/
structure Over (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] (π : X → B) where
  e : X ≃ₜ X
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω e
  inv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm
  base : ∀ x, π (e x) = π x
namespace Over
variable (P : Over E π)
omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem base_inv (x : X) : π (P.e.symm x) = π x := (P.base _).symm.trans (congrArg π (P.e.apply_symm_apply x))
@[expose] def flip : Over E π := ⟨P.e.symm, P.inv, P.hol, P.base_inv⟩
omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem ext {P Q : Over E π} (h : ∀ x, P.e x = Q.e x) : P = Q := by
  cases P
  cases Q
  congr
  exact Homeomorph.ext h
@[expose] def prod (Q : Over E π) : Over E π where
  e := P.e.trans Q.e
  hol := Q.hol.comp P.hol
  inv := P.inv.comp Q.inv
  base x := (Q.base _).trans (P.base x)
@[expose] def unit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] (π : X → B) : Over E π where
  e := Homeomorph.refl _
  hol := contMDiff_id
  inv := contMDiff_id
  base _ := rfl
instance : Group (Over E π) where
  mul := prod
  one := unit E π
  inv := flip
  mul_assoc _ _ _ := ext (fun _ => rfl)
  one_mul _ := ext (fun _ => rfl)
  mul_one _ := ext (fun _ => rfl)
  inv_mul_cancel g := ext (fun x => g.e.apply_symm_apply x)
@[expose] def remainder (f : X → ℝ) (c : ℝ) (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, (f (P.e^[i] x) - c)
end Over
variable [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
structure Fibration (E X B : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B] where
  coordinates : E ≃L[ℂ] (Fin 2 → ℂ)
  π : X → B
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π
  connected : ∀ b, IsConnected (π ⁻¹' {b})
  bad : Set B
  finite : bad.Finite
  regular : ∀ x, π x ∉ bad → Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)
  frames : Set (Frame X)
  kahler : Background E frames
namespace Fibration
@[expose] def Stable (F : Fibration E X B) (P : Over E F.π) (f : X → ℝ) (b : B) (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x, F.π x = b → ∀ n : ℕ, |P.remainder f c n x| ≤ K
@[expose] def BasePotential (F : Fibration E X B) (P : Over E F.π) (f : X → ℝ) (k : B → ℝ) :
    Prop := Continuous k ∧ ∀ b ∉ F.bad, F.Stable P f b (k b)
end Fibration
namespace Current
structure Test (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] where
  p : Plane → X
  χ : Plane → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  hol : ∀ z ∈ tsupport χ, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p z
  neighbourhood : ∀ z ∈ tsupport χ, Filter.map p (𝓝 z) = 𝓝 (p z)
  v : Plane
structure BaseTest (B : Type*) [TopologicalSpace B] [ChartedSpace ℂ B] where
  q : ℂ → B
  continuous : Continuous q
  χ : ℂ → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  hol : ∀ z ∈ tsupport χ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω q z
end Current
namespace Hodge
open scoped RealInnerProductSpace
abbrev Negative := EuclideanSpace ℝ (Fin 18)
abbrev Period := EuclideanSpace ℝ (Fin 2)
abbrev Primitive := Negative × Period
abbrev Space := ℝ × ℝ × Primitive
@[expose] def fibre : Space := (1,0,0)
@[expose] def dual : Space := (0,1,0)
@[expose] def lift (v : Primitive) : Space := (0,0,v)
@[expose] def degree (x : Space) := x.2.1
@[expose] def middle (x : Space) := x.2.2
@[expose] def type11 (x : Space) : Prop := x.2.2.2 = 0
@[expose] def pairing (v w : Primitive) := ⟪v.2, w.2⟫ - ⟪v.1, w.1⟫
@[expose] def cup (x y : Space) := x.1 * degree y + degree x * y.1 + pairing (middle x) (middle y)
end Hodge
end ArchimedeanHeightPairing
namespace ArchimedeanHeightPairing.Hodge
variable {G : Type*} [Group G]
structure Action (G : Type*) [Group G] where
  R : G →* (Space ≃ₗ[ℝ] Space)
  fixed : ∀ g, R g fibre = fibre
  isometry : ∀ g x y, cup (R g x) (R g y) = cup x y
  hodge : ∀ g x, type11 x → type11 (R g x)
  lattice : Module.Basis (Fin 20) ℝ Primitive
  integral : ∀ g i, middle (R g (lift (lattice i))) ∈ Submodule.span ℤ (range lattice)
end ArchimedeanHeightPairing.Hodge
namespace ArchimedeanHeightPairing
namespace Hodge
variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] [MeasurableSpace X] [BorelSpace X] {F : Fibration E X B}
/-- The first two real coordinates correspond to the fibre and its isotropic dual. -/
structure Coordinates (F : Fibration E X B) where
  action : Action (Over E F.π)
  cl : Form E X → Space
  sub : ∀ {α β γ : Form E X}, α.Closed → β.Closed → (∀ w, γ.eval w = α.eval w - β.eval w) → cl γ = cl α - cl β
  scale : ∀ {α β : Form E X}, α.Closed → ∀ r : ℝ, (∀ w, β.eval w = r * α.eval w) → cl β = r • cl α
  range : ∀ x, type11 x ↔ ∃ α, Form.Closed α ∧ cl α = x
  kernel : ∀ {α}, Form.Closed α → (cl α = 0 ↔ ∃ g : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ α.eval = Form.ddEval E g)
  equivariant : ∀ P : Over E F.π, ∀ {α β : Form E X}, α.Closed →
    β.eval = α.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e → cl β = action.R P (cl α)
  base : Form ℂ B
  positive : base.Kahler
  normalized : ∀ {β : Form E X}, β.eval = base.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π → cl β = fibre
  integral : ∀ {α : Form E X}, α.Closed → ∀ (U : Opens X) (D : Degeneration E U 1)
    (b : B), b ∉ F.bad → ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Subtype.val '' level D.π s = F.π ⁻¹' {b} → ∀ β : Form E U,
    β.eval = α.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) Subtype.val → (∫ x, Fibre.density D β s x ∂Fibre.μ D s) = degree (cl α)
namespace Coordinates
open Current
variable (M : Coordinates F) (P : Over E F.π)
@[expose] def coefficient (x : Space) := (M.action.R P x).1 - x.1
@[expose] def represents (x : Space) (u : B → ℝ) : Prop :=
  ∃ (α : Form E X) (f : X → ℝ), α.Closed ∧ M.cl α = x ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f ∧ F.BasePotential P f u ∧
    ∀ w, α.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e w) - α.eval w =
      M.coefficient P x * M.base.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π w) - Form.ddEval E f w
@[expose] def pairing (x : Space) (u : B → ℝ) (T : BaseTest B) :=
  (∫ z, T.χ z * (M.coefficient P x * M.base.pull T.q z 1)) - ∫ z, minusDDC T.χ z 1 * u (T.q z)
@[expose] def hasCurrent (x : Space) (η : BaseTest B → ℝ) : Prop :=
  ∃ u, Continuous u ∧ M.represents P x u ∧ M.pairing P x u = η
@[expose] def difference (Ω : Form E X) := M.action.R P (M.cl Ω) - M.cl Ω
@[expose] def mass (Ω : Form E X) := M.coefficient P (M.difference P Ω) / (↑(2 : ℕ) : ℝ)
@[expose] def cone := {x : Space | ∃ Ω, Form.Kahler Ω ∧ M.cl Ω = x}
@[expose] def transport (n : ℕ) (Ω : Form E X) (w : TangentBundle 𝓘(ℂ,E) X) := Ω.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e^[n] w)
@[expose] def value (Q : Test E X) (a : TangentBundle 𝓘(ℂ,E) X → ℝ) :=
  ∫ z, Q.χ z * a ⟨Q.p z,mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) Q.p z Q.v⟩
@[expose] def pullCurrent (x : Space) (u : B → ℝ) (Q : Test E X) :=
  value Q (fun w => M.coefficient P x * M.base.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π w)) -
    ∫ z, minusDDC Q.χ z Q.v * u (F.π (Q.p z))
/-- Weak convergence in local test charts, positivity and the boundary class. -/
@[expose] def converges (Ω : Form E X) : Prop := let x := M.difference P Ω
  ∃ u : B → ℝ, Continuous u ∧ M.represents P x u ∧ (∀ Q : Test E X, Tendsto (fun n => value Q (transport P n Ω) / (n:ℝ)^2)
      atTop (𝓝 (M.pullCurrent P x u Q / (↑(2 : ℕ) : ℝ)))) ∧
    (∀ Q : Test E X, 0 ≤ Q.χ → 0 ≤ M.pullCurrent P x u Q / (↑(2 : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹ • M.action.R (P^n) (M.cl Ω)) atTop
      (𝓝 (M.mass P Ω • fibre)) ∧ M.mass P Ω • fibre ∈ frontier M.cone
@[expose] def admissible (H : Subgroup (Over E F.π)) : Prop :=
  H.FiniteIndex ∧ (∀ P, P ^ H.index.factorial ∈ H) ∧ ∀ P ∈ H, (∀ x, type11 x → degree x = 0 →
      M.action.R P x - x = M.coefficient P x • fibre ∧ ∃! η, M.hasCurrent P x η) ∧ ∀ Ω, Form.Kahler Ω → M.converges P Ω
variable [CompactSpace X] [T2Space X] [T2Space B] [PreconnectedSpace X] [SecondCountableTopology X] [Nonempty B]
/-- A finite index subgroup with a continuous potential for each pairing and weak convergence of the iterates. -/
theorem dynamics : ∃ H, M.admissible H := by sorry
end Coordinates
end Hodge
end ArchimedeanHeightPairing

/-! ## Nonconvergence and the Ricci-flat sequence -/
namespace ArchimedeanHeightPairing.Elliptic
open Hodge Hodge.Coordinates
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
abbrev Base := OnePoint ℂ
abbrev Surface (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] := Fibration E X Base
variable {F : Surface E X} {P : Over E F.π} {Ω : Form E X}
/-- A local relative uniformization with periods 1 and τ. -/
structure Patch (F : Surface E X) where
  U : Set ℂ
  isOpen : IsOpen U
  regular : ∀ s ∈ U, (s : Base) ∉ F.bad
  τ : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ τ U
  upper : ∀ s ∈ U, 0 < (τ s).im
  p : Plane → X
  hol : ∀ s ∈ U, ∀ z, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p (s,z)
  base : ∀ s ∈ U, ∀ z, F.π (p (s,z)) = (s : Base)
  onto : ∀ s ∈ U, ∀ x, F.π x = (s : Base) → ∃ z, p (s,z) = x
  periods : ∀ s ∈ U, ∀ z w, p (s,z) = p (s,w) ↔ ∃ m n : ℤ, z - w = m + n * τ s
  localInverse : ∀ s ∈ U, ∀ z, ∃ q : X → Plane, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω q (p (s,z)) ∧
      q ∘ p =ᶠ[𝓝 (s,z)] id ∧ p ∘ q =ᶠ[𝓝 (p (s,z))] id
@[expose] def punctures (F : Surface E X) : Set ℂ := {s : ℂ | (s : Base) ∈ F.bad}
@[expose] def locus (F : Surface E X) := (punctures F)ᶜ
@[expose] def Uniformized (F : Surface E X) : Prop := ∀ s ∈ locus F, ∃ C : Patch F, s ∈ C.U
namespace Two
@[expose] def jac (g : Plane → Plane) (w : Plane) := (fderiv ℂ g w).det
end Two
structure Coordinate (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] where
  e : OpenPartialHomeomorph X Plane
  hol : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω e x
  inv : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω e.symm z
/-- Holomorphic Darboux coordinates for the nonvanishing two-form. -/
structure Symplectic (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] where
  c : X → Coordinate E X
  cover : ∀ x, x ∈ (c x).e.source
  area : ∀ x y w, w ∈ (c x).e.source → w ∈ (c y).e.source → Two.jac ((c y).e ∘ (c x).e.symm) ((c x).e w) = 1
structure Branch (F : Surface E X) (s : ℂ) (m : ℕ) where
  d : Coordinate E X
  pos : 0 < m
  mem : (0:Plane) ∈ d.e.target
  power : ∀ᶠ v in 𝓝 (0:Plane), F.π (d.e.symm v) = (s + v.1^m : ℂ)
@[expose] def NoMultiple (F : Surface E X) : Prop :=
  ∀ s ∈ punctures F, ∀ k : ℕ, 1 < k → ∃ m, Nonempty (Branch F s m) ∧ ¬ k ∣ m
@[expose] def Discriminant (F : Surface E X) : Prop :=
  ∀ s ∈ punctures F, ∃ x, F.π x = (s:Base) ∧ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π x = 0
namespace Gram
@[expose] def det (g : Plane → ℝ) := g (1,0) * g (0,1) - ((g (1,1) - g (1,0) - g (0,1)) / (↑(2 : ℕ) : ℝ))^2 -
    ((g (1,Complex.I) - g (1,0) - g (0,1)) / (↑(2 : ℕ) : ℝ))^2
end Gram
namespace Symplectic
variable (S : Symplectic E X)
@[expose] def jac (p : Plane → X) (v : Plane) := Two.jac ((S.c (p v)).e ∘ p) v
@[expose] def RicciFlat (Ω : Form E X) (c : ℝ) : Prop := Ω.Kahler ∧ 0 < c ∧ ∀ (q : Plane → X) (v : Plane),
    ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω q v → Gram.det (Ω.pull q v) = c * ‖S.jac q v‖^2
end Symplectic
@[expose] def uniformLimit (P : Over E F.π) (Ω : Form E X) (k : ℕ → ℕ) (V : Set X) : Prop :=
  let U := {w : TangentBundle 𝓘(ℂ,E) X | w.proj ∈ V}
  ∃ l, ContinuousOn l U ∧ TendstoLocallyUniformlyOn
    (fun i w => transport P (k i) Ω w / (k i:ℝ)^2) l atTop U
variable [CompactSpace X] [T2Space X] [PreconnectedSpace X] (S : Symplectic E X)
    (hu : Uniformized F) (hd : Discriminant F) (hn : NoMultiple F)
include S hu hd hn
/-- No subsequence converges locally uniformly on an open set meeting W. -/
theorem local_obstruction (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Positive) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ (∀ x ∈ W, F.π x ∉ F.bad) ∧ ∀ V : Set X, IsOpen V → (V ∩ W).Nonempty →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit P Ω k V := by sorry
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (M : Coordinates F)
theorem twists : ∃ H : Subgroup (Over E F.π), M.admissible H ∧ ∀ P ∈ H, ¬ IsOfFinOrder P → ∀ Ω, Form.Kahler Ω →
        0 < M.mass P Ω ∧ (∀ V : Set X, IsOpen V → Dense V → ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit P Ω k V) ∧
        (∀ c, S.RicciFlat Ω c → ∀ n : ℕ, 0 < n → ∃ θ : Form E X, (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport P n Ω w) ∧
          S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) := by sorry
/-- A single power of the automorphism gives the required sequence for Ricci-flat data. -/
theorem ricci_sequence (hp : ¬ IsOfFinOrder P) {c : ℝ} (hΩ : S.RicciFlat Ω c) :
    ∃ m : ℕ, 0 < m ∧ M.converges (P^m) Ω ∧ 0 < M.mass (P^m) Ω ∧ (∀ n : ℕ, 0 < n → ∃ θ : Form E X,
        (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport (P^m) n Ω w) ∧
        S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) ∧ ∀ V : Set X, IsOpen V → Dense V →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit (P^m) Ω k V := by sorry
/-- Construct the initial Ricci-flat form in the background class. -/
theorem calabi_sequence (hp : ¬ IsOfFinOrder P) :
    ∃ (Ω : Form E X) (c : ℝ) (m : ℕ), S.RicciFlat Ω c ∧ 0 < m ∧ M.converges (P^m) Ω ∧ 0 < M.mass (P^m) Ω ∧
      (∀ n : ℕ, 0 < n → ∃ θ : Form E X, (∀ w, θ.eval w = ((n:ℝ)^2)⁻¹ * transport (P^m) n Ω w) ∧
        S.RicciFlat θ (c / (n:ℝ)^4) ∧ M.cl θ ∈ M.cone) ∧ ∀ V : Set X, IsOpen V → Dense V →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ uniformLimit (P^m) Ω k V := by sorry
end ArchimedeanHeightPairing.Elliptic

/-! ## Projective examples -/
namespace ArchimedeanHeightPairing.K3
universe u_2 u_3
/-- A single global function corrects all smooth local representatives with
holomorphic differences. This suffices on every point-neighborhood cover. -/
@[expose] def Cousin (E : Type u_2) (X : Type u_3) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  ∀ G : X → X → ℂ, (∀ x, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (G x) y ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (G y - G x) y) →
    ∃ u : X → ℂ, ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (G x - u) x
end ArchimedeanHeightPairing.K3
namespace ArchimedeanHeightPairing.Appendices
open Elliptic Hodge.Coordinates

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℂ,Plane) ω X]

/-- A projective embedding in local homogeneous coordinates. -/
@[expose] def Projective (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  ∃ f : X → Projectivization ℂ (Fin 36 → ℂ), Function.Injective f ∧ ∀ x, ∃ u : X → Fin 36 → ℂ,
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 36 → ℂ) ω u x ∧ (∀ᶠ y in 𝓝 x, ∃ h : u y ≠ 0, f y = Projectivization.mk ℂ (u y) h) ∧
    ∀ v, (∃ a : ℂ, mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 36 → ℂ) u x v = a • u x) → v = 0
/-- A continuous logarithmic modulus and failure of every positive Hölder exponent. -/
@[expose] def Obstruction (h : ℂ → ℝ) (r : ℝ) : Prop := ContinuousOn h (ball 0 r) ∧ (∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧
    ∀ s ∈ ball (0:ℂ) δ, ∀ t ∈ ball (0:ℂ) δ, |h s - h t| ≤ C *
      (if 0 < ‖s-t‖ ∧ ‖s-t‖ < 1 then 1 / Real.log ‖s-t‖⁻¹ else 0)) ∧
  ¬ ∃ δ C γ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < γ ∧ ∀ s ∈ ball (0:ℂ) δ, |h s - h 0| ≤ C * ‖s‖ ^ γ
variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
@[expose] def Neutral (D : Degeneration Plane X 1) (α : Form Plane X) : Prop := FibreTrivial D α ∧ ∀ C, IsDegree D α C 0
@[expose] def Normalized {U : Opens X} (D : Degeneration Plane U 1) (Ω : Form Plane X) : Prop :=
  Ω.Kahler ∧ ∃ ω' : Form Plane U, ω'.eval = Ω.eval ∘ tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) Subtype.val ∧
    ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → (∫ x, Fibre.density D ω' s x ∂Fibre.μ D s) = 1
@[expose] def Difference {F : Surface Plane X} {U : Opens X} (P : Over Plane F.π)
    (Ω : Form Plane X) (α : Form Plane U) : Prop :=
  ∃ A : Form Plane X, A.Closed ∧ α.eval = A.eval ∘ tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) Subtype.val ∧
    ∀ w, A.eval w = Ω.eval (tangentMap 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) P.e w) - Ω.eval w
/-- The pair and the test-current limit come from the same global form. -/
@[expose] def Dynamics {F : Surface Plane X} {U : Opens X} (D : Degeneration Plane U 1)
    (T : Over Plane F.π) (m : ℕ) (μ q : ℂ → ℂ) (Ω : Form Plane X) : Prop :=
  let P := (T ^ m)⁻¹
  (∃ (α β : Form Plane U) (h : ℂ → ℝ), Difference (F := F) P Ω α ∧ Difference (F := F) (P.flip) Ω β ∧
    Neutral D α ∧ Neutral D β ∧ Height D α β h ∧ Obstruction h 1) ∧
  ∃ (r : ℝ) (g : ℂ → ℝ), 0 < r ∧ InnerProductSpace.HarmonicOnNhd g (ball 0 r) ∧
    (let v := fun s => g s + if s = 0 then 0 else (m:ℝ)^2 * Real.log ‖μ s‖ ^ 2 / Real.log ‖q s‖⁻¹
     Obstruction v r ∧ ∀ Q : Current.Test Plane X, (∀ z ∈ tsupport Q.χ, F.π (Q.p z) ∈ ((↑) : ℂ → Base) '' ball 0 r) →
       Tendsto (fun k => value Q (transport P k Ω) / (k:ℝ)^2) atTop
         (𝓝 (-(∫ z, minusDDC Q.χ z Q.v * v (Sphere.affineChart (F.π (Q.p z)))))))
@[expose] def TateChart {F : Surface Plane X} (T : Over Plane F.π) (μ q : ℂ → ℂ) : Prop :=
  ∃ p : Plane → X, ∀ᶠ s in 𝓝 (0:ℂ), (∀ z : ℂ, z ≠ 0 → ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p (s,z) ∧ F.π (p (s,z)) = ↑s ∧
      T.e (p (s,z)) = p (s,μ s*z)) ∧ (s ≠ 0 → 0 < ‖q s‖ ∧ ‖q s‖ < 1 ∧ (∀ x, F.π x = ↑s → ∃ z : ℂ, z ≠ 0 ∧ p (s,z) = x) ∧
      ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (p (s,z) = p (s,w) ↔ ∃ k : ℤ, q s ^ k * z = w))
/-- Both constructions use one surface, one local family and one Tate parameter. -/
@[expose] def Examples (n : ℕ) : Prop := ∃ (X : Type) (_t : TopologicalSpace X) (_c : ChartedSpace Plane X)
    (_m : IsManifold 𝓘(ℂ,Plane) ω X) (_k : CompactSpace X) (_h : T2Space X)
    (_s : SecondCountableTopology X) (_b : MeasurableSpace X) (_a : BorelSpace X)
    (F : Surface Plane X) (T : Over Plane F.π) (U : Opens X) (D : Degeneration Plane U 1) (δ : ℝ) (μ ψ : ℂ → ℂ),
    ConnectedSpace X ∧ Projective X ∧ Nonempty (Symplectic Plane X) ∧ K3.Cousin Plane X ∧
    Uniformized F ∧ ¬IsOfFinOrder T ∧ 0 < δ ∧ Reduced D ∧ Nat.card (Irreducible D) = n ∧
    Nat.card ↥(⋃ B : Box Plane D.π 1, B.chart.source)ᶜ = n ∧
    (∀ s : ℂ, ‖s‖ < 1 → Subtype.val '' level D.π s = F.π ⁻¹' {↑((δ:ℂ)*s)}) ∧
    AnalyticAt ℂ μ 0 ∧ μ 0 = ((2:ℕ):ℂ) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = -((2:ℕ):ℂ) ∧ (let q := fun s => s^n * ψ s
     TateChart (F := F) T μ q ∧ (∃ (η : Form Plane U) (h : ℂ → ℝ) (a b : ℝ), 0 < a ∧ η.Closed ∧ Neutral D η ∧
       Height D η η h ∧ (∀ s, h s = b - a / Real.log ‖q ((δ:ℂ)*s)‖⁻¹) ∧ Obstruction h 1) ∧
     (∃ Ω, Normalized D Ω) ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∀ Ω, Normalized D Ω → Dynamics (F := F) D T m μ q Ω)
theorem examples {n : ℕ} (hn : n = 1 ∨ n = 2) : Examples n := by sorry
end ArchimedeanHeightPairing.Appendices
