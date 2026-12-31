module

public import ArchimedeanHeightPairing.Hodge.Closed
import Mathlib.Tactic

/-!
# Positivity under transport and scaling

This also gives the Kähler form attached to the background of a
fibration, with the same Levi and metric normalization as on its fibres.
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


open ArchimedeanHeightPairing.LocalGeometry.TestFunction

theorem MetricForm.kahler {S : Set (Frame X)} (a : Background E S) :
    (ambient a.toLocalPotentials).Kahler := by
  refine ⟨closed _,?_⟩
  intro x v hv
  have hx : frame a.toLocalPotentials x ∈ S ∧ x ∈ (frame a.toLocalPotentials x).domain :=
    (a.cover x).choose_spec
  let w : E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) x v
  have h : w ≠ 0 := by
    intro he
    apply hv
    apply (isInvertible_mfderiv_extChartAt (I := 𝓘(ℂ, E)) (mem_extChartAt_source x)).injective
    rw [map_zero]
    exact he
  have hp := a.positive _ hx.1 x hx.2 w h
  change 0 < -(2*Real.pi) * minusDDC ((frame a.toLocalPotentials x).pot ∘
    (chartAt E x).symm) (chartAt E x x) w
  exact mul_pos_of_neg_of_neg (by have := Real.pi_pos; linarith)
    (by unfold minusDDC; have := Real.pi_pos; apply div_neg_of_neg_of_pos <;> linarith)

namespace Form

theorem Kahler.scale (h : Ω.Kahler) {r : ℝ} (hr : 0 < r) : (r • Ω).Kahler :=
  ⟨h.1.scale r,fun x v hv => by rw [smul_eval]; exact mul_pos hr (h.2 _ _ hv)⟩

theorem Kahler.push {B : Type*} {π : X → B} (h : Ω.Kahler) (P : Over E π) :
    (P.push Ω).Kahler := by
  refine ⟨h.1.push P,?_⟩
  intro x v hv
  have hi : Function.LeftInverse (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) P.e.symm)
      (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) P.e) := by
    rw [Function.leftInverse_iff_comp,← tangentMap_comp (P.inv.mdifferentiable (by simp))
      (P.hol.mdifferentiable (by simp)),show P.e.symm ∘ P.e = id from funext P.e.symm_apply_apply,
      tangentMap_id]
  apply h.2 (P.e x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) P.e x v)
  intro hz
  apply hv
  apply (Bundle.TotalSpace.mk_inj (F := E) (E := TangentSpace 𝓘(ℂ, E)) (b := x)).mp
  apply hi.injective
  exact Bundle.TotalSpace.mk_inj.mpr (hz.trans (map_zero _).symm)

theorem Kahler.transport {B : Type*} {π : X → B} (h : Ω.Kahler) (P : Over E π) (n : ℕ) :
    (P.transport n Ω).Kahler := by
  rw [← P.push_pow]
  exact h.push _

end Form
end ArchimedeanHeightPairing
