module

public import ArchimedeanHeightPairing.Hodge.Index
public import ArchimedeanHeightPairing.Hodge.Closed
public import ArchimedeanHeightPairing.Current.Weak
import Mathlib.Tactic

/-!
# Marked Bott–Chern cohomology and the current-valued pairing

The input marking is an equivariant identification of smooth closed
forms modulo global ddᶜ with the real (1,1)-space. It records the fibre
class and integration on the fibre. It is independent of any choice
of automorphism, of its order, and of the potential to be extended.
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

structure Marking (F : Fibration E X B) where
  action : Action (Over E F.π)
  cl : Form E X → Space
  sub : ∀ {α β}, Form.Closed α → Form.Closed β → cl (α - β) = cl α - cl β
  scale : ∀ {α}, Form.Closed α → ∀ r : ℝ, cl (r • α) = r • cl α
  range : ∀ x, type11 x ↔ ∃ α, Form.Closed α ∧ cl α = x
  kernel : ∀ {α}, Form.Closed α → (cl α = 0 ↔
    ∃ (g : X → ℝ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g), α = Form.dd hg)
  equivariant : ∀ P : Over E F.π, ∀ {α}, Form.Closed α → cl (P.push α) = action.R P (cl α)
  base : Form ℂ B
  positive : base.Kahler
  normalized : cl (Form.pullback F.hol base) = fibre
  integral : ∀ {α}, Form.Closed α → ∀ {b} (c : F.Chart b) s, s ≠ 0 → ‖s‖ < 1 →
    ∀ G : MetricFibre c.family s, ∀ a, IsDensity (c.restrict α) c.family s a →
      (∫ x, a x ∂G.volume) = degree (cl α)

namespace Marking

variable (M : Marking F)

omit [BorelSpace X] in
theorem hodge (ha : α.Closed) : type11 (M.cl α) := (M.range _).mpr ⟨_,ha,rfl⟩

theorem orthogonal [Nonempty B] (ha : α.Closed) (ht : F.Trivial α) :
    degree (M.cl α) = 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c⟩ := F.chart b
  have hs : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hb : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  obtain ⟨G⟩ := c.family.metric hs hb
  have h := Fibre.represents c.family (c.restrict α) G
  exact (M.integral ha c _ hs hb G _ h).symm.trans
    (ht _ c _ hs hb _ (volume_top G) _ h)

@[expose] def γ (P : Over E F.π) (α : Form E X) : Form ℂ B :=
  M.action.coefficient P (M.cl α) • M.base

omit [BorelSpace X] in
theorem closed_base (P : Over E F.π) (α : Form E X) :
    (Form.pullback F.hol (M.γ P α)).Closed :=
  (M.positive.1.scale _).pullback _

theorem cohomology [Nonempty B] (hP : P ∈ M.action.subgroup) (ha : α.Closed)
    (ht : F.Trivial α) :
    M.cl (P.push α - α) = M.cl (Form.pullback F.hol (M.γ P α)) := by
  rw [M.sub (ha.push P) ha, M.equivariant _ ha, M.action.formula hP (M.hodge ha)
    (M.orthogonal ha ht)]
  have e : Form.pullback F.hol (M.γ P α) =
      M.action.coefficient P (M.cl α) • Form.pullback F.hol M.base :=
    Form.ext_eval rfl
  rw [e, M.scale (M.positive.1.pullback F.hol), M.normalized]

theorem split [Nonempty B] (hP : P ∈ M.action.subgroup) (ha : α.Closed) (ht : F.Trivial α) :
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f), F.Split P α (M.γ P α) hf := by
  have hb := M.closed_base P α
  have hc := (ha.push P).sub ha
  obtain ⟨g,hg,he⟩ := (M.kernel (hb.sub hc)).mp
    (by rw [M.sub hb hc, M.cohomology hP ha ht, sub_self])
  refine ⟨g,hg,Form.ext_eval ?_⟩
  rw [← he]
  funext x
  simp only [Form.sub_eval, sub_sub_cancel]

variable [SecondCountableTopology X] [Nonempty B]

theorem potential (hP : P ∈ M.action.subgroup) (ha : α.Closed) (ht : F.Trivial α) :
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
      F.Split P α (M.γ P α) hf ∧ ∃! u, F.BasePotential P f u := by
  obtain ⟨f,hf,he⟩ := M.split hP ha ht
  exact ⟨f,hf,he,Fibration.pairing he ht⟩

theorem dynamics (hP : P ∈ M.action.subgroup) (hΩ : Ω.Closed) :
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
      F.Split P (P.push Ω - Ω) (M.γ P (P.push Ω - Ω)) hf ∧
      ∃! u, F.BasePotential P f u ∧ Current.Weak F P Ω (M.γ P (P.push Ω - Ω)) u := by
  obtain ⟨f,hf,he⟩ := M.split hP ((hΩ.push P).sub hΩ) (Fibration.difference P Ω)
  exact ⟨f,hf,he,Current.convergence he⟩

end Marking
end Hodge
end ArchimedeanHeightPairing
