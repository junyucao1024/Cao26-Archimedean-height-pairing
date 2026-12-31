module

public import ArchimedeanHeightPairing.Ricci.Solve
import Mathlib.Tactic

/-!
# The Ricci-flat representative in any given Kähler class

The equation is tested on all holomorphic maps from an open
bidisc, without any rank condition. Conversely, evaluation in one
Darboux chart determines the global volume ratio at its centre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A : FormField V X 2} {c : ℝ}

namespace Symplectic

theorem Presents.injective (h : S.Presents α A) (k : S.Presents β A) : α = β := by
  apply Form.ext_eval
  funext w
  obtain ⟨x,v⟩ := w
  rw [(S.c x).eval_inverse (S.cover x) α, (S.c x).eval_inverse (S.cover x) β]
  exact ((h x).2 _).trans ((k x).2 _).symm

theorem RicciFlat.density_eq (h : S.RicciFlat α c) (x : X) :
    S.density α x = c / 4 := by
  rw [density,h.2.2 _ _ ((S.c x).inv _ ((S.c x).e.map_source (S.cover x))),
    jac,(S.c x).e.left_inv (S.cover x),S.area x x x (S.cover x) (S.cover x)]
  simp

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem solve (S : Symplectic E X) (hΩ : Ω.Kahler) :
    ∃ (φ : X → ℝ) (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) (c : ℝ),
      S.RicciFlat (deform Ω hφ) c ∧
      ∀ (ψ : X → ℝ) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ ψ) (d : ℝ),
        S.RicciFlat (deform Ω hψ) d →
        d = c ∧ deform Ω hψ = deform Ω hφ ∧ ∃ a : ℝ, ∀ x, ψ x = φ x + a := by
  obtain ⟨c,i,h⟩ := S.atlas
  obtain ⟨G,hh⟩ := h.metric hΩ
  have hp := hh.positive_density hΩ.2
  obtain ⟨b,hb,φ,hφ,he,hu⟩ := prescribed G (fun x => h.to_solver (hh.smooth x)) hp
  have hφ' : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ := fun x => h.from_solver (hφ.1 x)
  have ht (x : X) : S.density (deform Ω hφ') x = b :=
    (div_left_inj₀ (hp x).ne').mp ((h.ratio hh hφ' x).symm.trans (he x))
  refine ⟨φ,hφ',4 * b,⟨(h.kahler hh hΩ.1 hφ').mpr hφ,by positivity,fun q v hq => ?_⟩,?_⟩
  · rw [(h.deform_rep hh hφ').jacobian hq,ht]
  intro ψ hψ d hd
  obtain ⟨hd',a,ha⟩ := hu (d/4) ψ ((h.kahler hh hΩ.1 hψ).mp hd.1)
    (fun x => by rw [h.ratio hh hψ,hd.density_eq])
  have hdd : mddbar 2 ψ = mddbar 2 φ := by
    rw [funext ha]
    exact mddbar_add_const a
  refine ⟨by linarith,?_,a,ha⟩
  exact (h.deform_rep hh hψ).injective (by rw [hdd]; exact h.deform_rep hh hφ')

end Symplectic

end ArchimedeanHeightPairing.Elliptic
