module

public import ArchimedeanHeightPairing.Ricci.Atlas
import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.Tactic

/-!
# Testing the tangent quadratic form in a Darboux chart
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}

namespace Coordinate

variable (d : Coordinate E X)

theorem eval_inverse (hx : x ∈ d.e.source) (α : Form E X)
    (v : TangentSpace 𝓘(ℂ,E) x) :
    α.eval ⟨x,v⟩ = α.pull d.e.symm (d.e x) (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,Plane) d.e x v) := by
  have he : id =ᶠ[𝓝 x] d.e.symm ∘ d.e := by
    filter_upwards [d.e.open_source.eventually_mem hx] with y hy
    exact (d.e.left_inv hy).symm
  have h : α.eval ⟨x,v⟩ = α.eval ⟨(d.e.symm ∘ d.e) x,
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (d.e.symm ∘ d.e) x v⟩ := by
    symm
    apply TauCeti.apply_eq_of_tangentSpaceCast (fun y w => α.eval ⟨y,w⟩) he.eq_of_nhds.symm
    have hd := he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
    rw [mfderiv_id] at hd
    exact congrArg (fun L => L v) hd.symm
  rw [mfderiv_comp _ ((d.inv _ (d.e.map_source hx)).mdifferentiableAt (by simp))
    ((d.hol _ hx).mdifferentiableAt (by simp))] at h
  exact h

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem vector_ne (hx : x ∈ d.e.source) {v : TangentSpace 𝓘(ℂ,E) x} (hv : v ≠ 0) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,Plane) d.e x v ≠ 0 := by
  have he : id =ᶠ[𝓝 x] d.e.symm ∘ d.e := by
    filter_upwards [d.e.open_source.eventually_mem hx] with y hy
    exact (d.e.left_inv hy).symm
  have hd := he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
  intro hz
  apply hv
  rw [mfderiv_comp _ ((d.inv _ (d.e.map_source hx)).mdifferentiableAt (by simp))
    ((d.hol _ hx).mdifferentiableAt (by simp)),mfderiv_id] at hd
  have h := congrArg (fun L => L v) hd
  simpa [hz] using h

theorem pull_euclidean (hx : x ∈ d.e.source) (α : Form E X) (v : Plane) :
    α.pull d.euclidean.symm (d.euclidean x) (basis v) =
      α.pull d.e.symm (d.e x) v := by
  change α.pull (d.e.symm ∘ basis.symm) (basis (d.e x)) _ = _
  have h := d.inv _ (d.e.map_source hx)
  have h' : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω d.e.symm (basis.symm (basis (d.e x))) :=
    by rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [α.pull_comp inverse_hol.contDiffAt h',
    basis.symm.hasFDerivAt.fderiv]
  simp

end Coordinate

theorem test_vector {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p : A → X} {z : A} (hp : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,E) ω p z)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f (p z))
    (he : ∀ (q : ℂ → X) w, q w = p z → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω q w →
      α.pull q w 1 = minusDDC (f ∘ q) w 1) (v : A) :
    α.pull p z v = minusDDC (f ∘ p) z v := by
  let l := fun w : ℂ => z + w • v
  have hl : ContDiffAt ℂ ω l 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h₀ : l 0 = z := by simp [l]
  have hd : fderiv ℂ l 0 1 = v := by
    change fderiv ℂ (fun x => z + id x • v) 0 1 = v
    rw [(((hasFDerivAt_id (𝕜 := ℂ) (0:ℂ)).smul_const v).const_add z).fderiv]
    simp
  have hp' : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,E) ω p (l 0) := h₀.symm ▸ hp
  have h := he (p ∘ l) 0 (congrArg p h₀) (hp'.comp _ hl.contMDiffAt)
  change _ = minusDDC ((f ∘ p) ∘ l) 0 1 at h
  have hs : ContDiffAt ℝ ∞ (f ∘ p) (l 0) := by
    rw [h₀]
    exact (hf.comp z (hol_smooth hp)).contDiffAt
  rw [α.pull_comp hl hp',minusDDC_comp hs hl,hd,h₀] at h
  exact h

end ArchimedeanHeightPairing.Elliptic
