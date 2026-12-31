module

public import ArchimedeanHeightPairing.Dynamics.Obstruction
public import ArchimedeanHeightPairing.Dynamics.Ricci
public import ArchimedeanHeightPairing.Hodge.Pairing
import Mathlib.Tactic

/-!
# Dynamics of twists on a marked elliptic K3

P is the inverse automorphism, so transport is pushforward. The
statement uses a K3 Hodge marking, a holomorphic symplectic atlas,
ordinary local torus charts on the regular base, and absence of
multiple fibres. The finite index, Betti variation, singular-fibre
obstruction, class limit and continuous potential are conclusions.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

open Hodge Current

namespace Elliptic

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {F : Surface E X} {P : Over E F.π}

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] in
theorem positive_current {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B} {u : B → ℝ} (hΩ : Ω.Kahler)
    (h : Weak F P Ω γ u) (Q : Test E X) (hχ : 0 ≤ Q.χ) :
    0 ≤ Q.limit F γ u / 2 := by
  refine ge_of_tendsto (h Q) (Eventually.of_forall fun n =>
    div_nonneg (integral_nonneg fun z => mul_nonneg (hχ z) ?_) (sq_nonneg _))
  let v := mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) Q.p z Q.v
  by_cases hv : v = 0
  · have he := (P.transport n Ω).homogeneous (Q.p z) 0 0
    simp at he
    change 0 ≤ (P.transport n Ω).eval ⟨Q.p z,v⟩
    rw [hv,he]
  exact ((hΩ.transport P n).2 _ _ hv).le

variable (M : Marking F) (S : Symplectic E X) (hu : Uniformized F)
    (hd : Discriminant F) (hn : NoMultiple F)

omit [PreconnectedSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem subgroup :
    M.action.subgroup.FiniteIndex ∧
    ∀ P : Over E F.π, P ^ M.action.subgroup.index.factorial ∈ M.action.subgroup :=
  ⟨M.action.finite_index,M.action.factorial⟩

theorem convergence (hP : P ∈ M.action.subgroup) (hΩ : Ω.Kahler) :
    let ξ := P.push Ω - Ω
    let γ := M.γ P ξ
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (u : Base → ℝ),
      F.Split P ξ γ hf ∧ F.BasePotential P f u ∧ Continuous u ∧
      M.Pairing P (M.cl ξ) (Current.η γ u) ∧
      (∀ η, M.Pairing P (M.cl ξ) η → η = Current.η γ u) ∧
      Weak F P Ω γ u ∧ (∀ Q : Test E X, 0 ≤ Q.χ → 0 ≤ Q.limit F γ u / 2) ∧
      M.cl ((1/2:ℝ) • Form.pullback F.hol γ) = M.mass P Ω • fibre ∧
      Tendsto (M.sequence P Ω) atTop (𝓝 (M.mass P Ω • fibre)) ∧
      M.mass P Ω • fibre ∈ frontier M.cone := by
  obtain ⟨f,hf,he,u,⟨hu,hw⟩,_⟩ := M.dynamics hP hΩ.1
  have h : M.Pairing P (M.cl (P.push Ω - Ω)) (Current.η (M.γ P (P.push Ω - Ω)) u) :=
    ⟨_,(hΩ.1.push P).sub hΩ.1,rfl,f,hf,u,he,hu,rfl⟩
  exact ⟨f,hf,u,he,hu,hu.1,h,fun _ h' => h'.unique h,hw,positive_current hΩ hw,
    M.limit_class P hΩ.1,M.class_limit hP hΩ.1,M.boundary hP hΩ⟩

include S hu hd hn in
omit [SecondCountableTopology X] in
theorem infinite (hP : P ∈ M.action.subgroup) (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Kahler) :
    0 < M.mass P Ω ∧ ¬ F.C0Loc P Ω ∧ ∀ V : Set X, IsOpen V → Dense V →
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ¬ ∃ l, LocalOn P Ω k V l :=
  ⟨mass_pos S hu M hP hp hΩ,not_locally_uniform S hu hd hn hp hΩ.2,
    fun _ hv hv' _ hk => no_subsequence S hu hd hn hp hΩ.2 hv hv' hk⟩

include hu in
omit [SecondCountableTopology X] [BorelSpace X] in
theorem ricci (P : Over E F.π) {c : ℝ} (hΩ : S.RicciFlat Ω c) :
    ∀ n : ℕ, 0 < n → S.RicciFlat (P.transport n Ω) c ∧
      S.RicciFlat (((n:ℝ)^2)⁻¹ • P.transport n Ω) (c / (n:ℝ)^4) ∧ M.sequence P Ω n ∈ M.cone := by
  obtain ⟨s,hs⟩ := (connected_locus F).1
  obtain ⟨C,hc⟩ := hu s hs
  exact fun n h => ⟨hΩ.transport hc P n,hΩ.normalized hc P n h,M.in_cone _ hΩ.1 n h⟩

end Elliptic
end ArchimedeanHeightPairing
