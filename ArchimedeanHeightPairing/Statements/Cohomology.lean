module

public import ArchimedeanHeightPairing.Dynamics.Theorem
import Mathlib.Tactic

/-!
# K3 marking in coordinates

The public interface records the cup product, the integral structure
on the primitive quotient, the equivariant Bott–Chern identification
and the fibre class. All identities of forms are written on the tangent
bundle. The degree is tested by integrating on regular levels in open
subsets, without an auxiliary spectral or metric realization.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [MeasurableSpace X] [BorelSpace X] {F : Fibration E X B}

namespace Hodge

structure Coordinates (F : Fibration E X B) where
  action : Action (Over E F.π)
  cl : Form E X → Space
  sub : ∀ {α β γ : Form E X}, α.Closed → β.Closed →
    (∀ w, γ.eval w = α.eval w - β.eval w) → cl γ = cl α - cl β
  scale : ∀ {α β : Form E X}, α.Closed → ∀ r : ℝ,
    (∀ w, β.eval w = r * α.eval w) → cl β = r • cl α
  range : ∀ x, type11 x ↔ ∃ α, Form.Closed α ∧ cl α = x
  kernel : ∀ {α}, Form.Closed α → (cl α = 0 ↔
    ∃ g : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ α.eval = Form.ddEval E g)
  equivariant : ∀ P : Over E F.π, ∀ {α β : Form E X}, α.Closed →
    β.eval = α.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) P.e → cl β = action.R P (cl α)
  base : Form ℂ B
  positive : base.Kahler
  normalized : ∀ {β : Form E X}, β.eval = base.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π →
    cl β = fibre
  integral : ∀ {α : Form E X}, α.Closed → ∀ (U : Opens X) (D : Degeneration E U 1)
    (b : B), b ∉ F.bad → ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
    Subtype.val '' level D.π s = F.π ⁻¹' {b} → ∀ β : Form E U,
    β.eval = α.eval ∘ tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) Subtype.val →
    (∫ x, Fibre.density D β s x ∂Fibre.μ D s) = degree (cl α)

namespace Coordinates

variable (M : Coordinates F) [CompactSpace X] [T2Space X] [T2Space B]

@[expose] def marking : Marking F where
  action := M.action
  cl := M.cl
  sub h h' := M.sub h h' (Form.sub_eval _ _)
  scale h r := M.scale h r (Form.smul_eval _ _)
  range := M.range
  kernel h := (M.kernel h).trans <| by
    constructor
    · rintro ⟨g,hg,e⟩
      exact ⟨g,hg,Form.ext_eval e⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g,hg,rfl⟩
  equivariant P _ h := M.equivariant P h rfl
  base := M.base
  positive := M.positive
  normalized := M.normalized rfl
  integral := by
    intro α ha b c s hs ht G a h
    have hr : Subtype.val '' level c.family.π s = F.π ⁻¹' {c.x s} := by
      simpa only [image_singleton] using! c.range_eq (S := {s}) (by rintro _ rfl; exact ht)
    have hn : c.x s ≠ b := by
      intro he
      exact hs ((c.right s ht).symm.trans ((congrArg c.z he).trans c.center))
    have hi := M.integral ha _ _ _ (c.good _ (c.mem _ ht) hn) s hs ht hr (c.restrict α) rfl
    rwa [Fibre.μ_eq _ G hs, (Fibre.represents _ _ G).unique G h] at hi

end Coordinates
end Hodge
end ArchimedeanHeightPairing
