module

public import ArchimedeanHeightPairing.Hodge.Cone
public import ArchimedeanHeightPairing.Hodge.Orbit
import Mathlib.Tactic

/-!
# The normalized Ricci-flat classes approach the boundary

The Kähler cone consists of classes of smooth closed positive forms.
The normalized orbit belongs to it for every positive index. The
limiting class is the one given by the smooth part of the limit current.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Hodge

variable [CompactSpace X] [T2Space B] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {F : Fibration E X B} {P : Over E F.π}

namespace Marking

variable (M : Marking F)

@[expose] def mass (P : Over E F.π) (Ω : Form E X) :=
  M.action.slope P (M.cl Ω) / 2

@[expose] def sequence (P : Over E F.π) (Ω : Form E X) (n : ℕ) :=
  M.cl (((n:ℝ)^2)⁻¹ • P.transport n Ω)

omit [BorelSpace X] in
theorem class_change (P : Over E F.π) (hΩ : Ω.Closed) :
    M.cl (P.push Ω - Ω) = M.action.change P (M.cl Ω) := by
  rw [M.sub (hΩ.push _) hΩ,M.equivariant P hΩ]
  rfl

omit [BorelSpace X] in
theorem limit_class (P : Over E F.π) (hΩ : Ω.Closed) :
    M.cl ((1/2:ℝ) • Form.pullback F.hol (M.γ P (P.push Ω - Ω))) = M.mass P Ω • fibre := by
  have h : Form.pullback F.hol (M.γ P (P.push Ω - Ω)) =
      M.action.coefficient P (M.cl (P.push Ω - Ω)) • Form.pullback F.hol M.base :=
    Form.ext_eval rfl
  rw [M.scale (M.closed_base _ _) _, h, M.scale (M.positive.1.pullback F.hol),
    M.normalized,M.class_change P hΩ,smul_smul]
  unfold mass Action.slope
  ring_nf

omit [BorelSpace X] in
theorem class_limit (hP : P ∈ M.action.subgroup) (hΩ : Ω.Closed) :
    Tendsto (M.sequence P Ω) atTop (𝓝 (M.mass P Ω • fibre)) := by
  apply (M.action.limit hP (M.hodge hΩ)).congr'
  refine Eventually.of_forall fun n => ?_
  rw [sequence,← P.push_pow,M.scale (hΩ.push _), M.equivariant _ hΩ]

omit [BorelSpace X] in
theorem in_cone (P : Over E F.π) (hΩ : Ω.Kahler) (n : ℕ) (hn : 0 < n) :
    M.sequence P Ω n ∈ M.cone :=
  ⟨_,(hΩ.transport P n).scale (by positivity : 0 < ((n:ℝ)^2)⁻¹),rfl⟩

theorem boundary [Nonempty B] (hP : P ∈ M.action.subgroup) (hΩ : Ω.Kahler) :
    M.mass P Ω • fibre ∈ frontier M.cone := by
  refine ⟨mem_closure_of_tendsto (M.class_limit hP hΩ.1) ?_,fun h =>
    M.outside _ (interior_subset h)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact M.in_cone _ hΩ _ hn

theorem exact_of_zero [Nonempty B] (hP : P ∈ M.action.subgroup) (hΩ : Ω.Kahler)
    (hz : M.mass P Ω = 0) :
    ∃ (g : X → ℝ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g), P.push Ω - Ω = Form.dd hg := by
  apply (M.kernel ((hΩ.1.push _).sub hΩ.1)).mp
  rw [M.class_change P hΩ.1]
  apply M.action.fixed_of_zero hP (M.hodge hΩ.1) (M.degree_positive hΩ)
  unfold mass at hz
  linarith

end Marking
end Hodge
end ArchimedeanHeightPairing
