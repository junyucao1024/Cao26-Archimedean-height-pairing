module

public import ArchimedeanHeightPairing.Symplectic.Unit
public import ArchimedeanHeightPairing.Hodge.Kahler
import Mathlib.Tactic

/-!
# Ricci-flat metrics under the normalized iterates

Polarization recovers the determinant from the tangent quadratic form.
Ricci flatness is expressed by the volume equation in every holomorphic
parameter, using the fixed holomorphic volume form. We track the same
volume constant through the unnormalized iterates.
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

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}


namespace Gram

/-- Determinant in a pair of complex directions. -/
@[expose] def det (g : Plane → ℝ) :=
  g (1,0) * g (0,1) - ((g (1,1) - g (1,0) - g (0,1)) / (↑(2 : ℕ) : ℝ))^2 -
    ((g (1,Complex.I) - g (1,0) - g (0,1)) / (↑(2 : ℕ) : ℝ))^2

theorem scale (Ω : Form E X) (r : ℝ) (q : Plane → X) (v : Plane) :
    det ((r • Ω).pull q v) = r^2 * det (Ω.pull q v) := by
  simp only [det,Form.pull,Form.smul_eval]
  ring

end Gram

namespace Symplectic

variable (S : Symplectic E X) {c : ℝ} {C : Patch F}

@[expose] def RicciFlat (Ω : Form E X) (c : ℝ) : Prop :=
  Ω.Kahler ∧ 0 < c ∧ ∀ (q : Plane → X) (v : Plane),
    ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω q v →
    Gram.det (Ω.pull q v) = c * ‖S.jac q v‖^2

variable {S}

theorem RicciFlat.scale (h : S.RicciFlat Ω c) {r : ℝ} (hr : 0 < r) :
    S.RicciFlat (r • Ω) (r^2 * c) := by
  refine ⟨h.1.scale hr,mul_pos (pow_pos hr _) h.2.1,fun q v hq => ?_⟩
  rw [Gram.scale,h.2.2 q v hq,mul_assoc]

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X]

theorem RicciFlat.transport (h : S.RicciFlat Ω c) (hs : s ∈ C.U) (P : Over E F.π) (n : ℕ) :
    S.RicciFlat (P.transport n Ω) c := by
  refine ⟨h.1.transport _ _,h.2.1,fun q v hq => ?_⟩
  rw [funext (P.transport_pull (α := Ω) n hq),h.2.2 _ _ (((P.iter_hol n) _).comp _ hq),
    S.iteration P hq,norm_mul,norm_pow,S.unit P hs,one_pow,one_mul]

theorem RicciFlat.normalized (h : S.RicciFlat Ω c) (hs : s ∈ C.U) (P : Over E F.π)
    (n : ℕ) (hn : 0 < n) :
    S.RicciFlat (((n:ℝ)^2)⁻¹ • P.transport n Ω) (c / (n:ℝ)^4) := by
  have he : c / (n:ℝ)^4 = (((n:ℝ)^2)⁻¹)^2 * c := by
    rw [inv_pow,← pow_mul,div_eq_mul_inv,mul_comm]
  rw [he]
  exact (h.transport hs P n).scale (by positivity)

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
