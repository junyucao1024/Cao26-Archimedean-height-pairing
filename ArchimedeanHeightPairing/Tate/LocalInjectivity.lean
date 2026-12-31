module

public import ArchimedeanHeightPairing.Tate.Immersion
import Mathlib.Tactic

/-!
# Local injectivity on each fibre of a multiplicative quotient
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


theorem small_annulus {q : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ z ∈ annulus r R ∧ ‖q‖ < r / R := by
  have h := norm_pos_iff.mpr hz
  have hh : ‖q‖ * ‖z‖ < ‖z‖ := by simpa using mul_lt_mul_of_pos_right hq h
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  have hp := (mul_nonneg (norm_nonneg q) h.le).trans_lt hr
  have hb : ∀ᶠ R in 𝓝[>] ‖z‖, ‖z‖ < R := self_mem_nhdsWithin
  obtain ⟨R,hR,hR'⟩ := (hb.and
    ((show ContinuousAt (fun t => ‖q‖ * t) ‖z‖ by fun_prop).eventually (gt_mem_nhds hr)
      |>.filter_mono (nhdsWithin_le_nhds (s := Ioi ‖z‖)))).exists
  exact ⟨r,R,hp,hr'.trans hR,⟨hr',hR⟩,(lt_div_iff₀ (h.trans hR)).mpr hR'⟩

theorem local_inj {Y : Type*} {f : ℂ → Y} {q : ℂ} (hq : q ≠ 0) (ht : ‖q‖ < 1)
    (hz : z ≠ 0) (hd : ∀ u v, u ≠ 0 → v ≠ 0 → f u = f v → ∃ k : ℤ, q ^ k * u = v) :
    ∃ U ∈ 𝓝 z, InjOn f U := by
  obtain ⟨r,R,hr,hR,h,h'⟩ := small_annulus ht hz
  refine ⟨annulus r R,(annulus_open _ _).mem_nhds h,?_⟩
  intro u hu v hv he
  obtain ⟨k,rfl⟩ := hd u v (annulus_ne hr hu) (annulus_ne hr hv) he
  have hi := mem_shell hr hR hq h'
  have h₀ : q ^ (0:ℤ) * u ∈ domain r q := by simpa using hi hu
  rw [(representative hr hq ht (annulus_ne hr hu)).unique (hi hv) h₀,zpow_zero,one_mul]

theorem relative_chart (F : Surface E X) {p : Plane → X}
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z))
    (he : ∀ᶠ y in 𝓝 (s,z), F.π (p y) = ↑y.1)
    (hi : ∃ U ∈ 𝓝 z, InjOn (fun w => p (s,w)) U) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z) := by
  apply chart_of_injective F.coordinates hp
    ((SemiFlat.affine s).comp_of_eq (F.hol (p (s,z))) he.self_of_nhds) _ hi
  filter_upwards [he] with y hy
  rw [Function.comp_apply,Function.comp_apply,hy,Sphere.affineChart_coe]

end ArchimedeanHeightPairing.Tate
