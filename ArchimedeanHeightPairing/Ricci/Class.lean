module

public import ArchimedeanHeightPairing.Ricci.Existence
public import ArchimedeanHeightPairing.Statements.Elliptic
import Mathlib.Tactic

/-!
# Uniqueness in a marked Kähler class

The kernel condition on the marking converts cohomological equality
into exactly the equation used in the potential theorem.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}

open Hodge Hodge.Coordinates Symplectic

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Surface E X}
    (S : Symplectic E X) (M : Coordinates F)

omit [PreconnectedSpace X] in
theorem class_deform (hΩ : Ω.Closed) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    M.cl (deform Ω hf) = M.cl Ω := by
  change M.marking.cl _ = M.marking.cl Ω
  have hz : M.marking.cl (Form.dd hf) = 0 :=
    (M.marking.kernel (Form.closed_dd hf)).mpr ⟨f,hf,rfl⟩
  rw [deform,M.marking.sub hΩ ((Form.closed_dd hf).scale _),
    M.marking.scale (Form.closed_dd hf),hz,smul_zero,sub_zero]

omit [PreconnectedSpace X] in
theorem class_potential (hΩ : Ω.Closed) (ha : α.Closed)
    (he : M.cl α = M.cl Ω) :
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f), α = deform Ω hf := by
  let r := (2 * Real.pi)⁻¹
  have hz : M.marking.cl (r • (Ω-α)) = 0 := by
    rw [M.marking.scale (hΩ.sub ha),M.marking.sub hΩ ha]
    change r • (M.cl Ω - M.cl α) = 0
    rw [he,sub_self,smul_zero]
  obtain ⟨f,hf,h⟩ := (M.marking.kernel ((hΩ.sub ha).scale _)).mp hz
  refine ⟨f,hf,Form.ext_eval ?_⟩
  funext w
  rw [deform,← h,Form.sub_eval,Form.smul_eval,Form.smul_eval,Form.sub_eval]
  unfold r
  have := Real.pi_pos
  field_simp
  ring

theorem ricci_in_class (hΩ : Ω.Kahler) :
    ∃ (θ : Form E X) (c : ℝ), M.cl θ = M.cl Ω ∧ S.RicciFlat θ c ∧
      ∀ (η : Form E X) (d : ℝ), M.cl η = M.cl Ω → S.RicciFlat η d →
        η = θ ∧ d = c := by
  obtain ⟨p,_⟩ := (F.connected ((0 : ℂ) : Base)).nonempty
  let : ConnectedSpace X := ⟨⟨p⟩⟩
  obtain ⟨φ,hφ,c,hc,hu⟩ := S.solve hΩ
  refine ⟨_,c,class_deform M hΩ.1 hφ,hc,fun η d he hd => ?_⟩
  obtain ⟨ψ,hψ,rfl⟩ := class_potential M hΩ.1 hd.1.1 he
  obtain ⟨he,hη,-⟩ := hu ψ hψ d hd
  exact ⟨hη,he⟩

end ArchimedeanHeightPairing.Elliptic
