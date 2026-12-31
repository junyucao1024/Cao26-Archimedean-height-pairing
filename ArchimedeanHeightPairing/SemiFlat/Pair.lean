module

public import ArchimedeanHeightPairing.SemiFlat.Motion
import Mathlib.Tactic

/-!
# The height of the dynamical differences and the Hölder error
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixC InnerProductSpace

variable {n m : ℕ} {ε δ : ℝ} {μ ψ : ℂ → ℂ}
    {γ : Form ℂ Base} {k g : Base → ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {d : F.Chart (↑(0 : ℂ))}


theorem affine (s : ℂ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Sphere.affineChart (s : Base) := by
  rw [← Sphere.chartAt_coe s]
  exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ (s : Base)).open_source.mem_nhds
    (mem_chart_source ℂ _))

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem parameter (hd : ∀ z ∈ openDisk ε, (z : Base) ∈ d.U) :
    DifferentiableOn ℂ (fun s : ℂ => d.z s) (openDisk ε) ∧
      deriv (fun s : ℂ => d.z s) 0 ≠ 0 := by
  let z := fun s : ℂ => d.z s
  let x := Sphere.affineChart ∘ d.x
  have hz (s : ℂ) (hs : (s : Base) ∈ d.U) : DifferentiableAt ℂ z s :=
    ((d.forward s hs).comp s (Sphere.contMDiff_coe s)).contDiffAt.differentiableAt (by simp)
  refine ⟨fun s hs => (hz _ (hd s hs)).differentiableWithinAt,?_⟩
  have hx : DifferentiableAt ℂ x (z 0) := by
    rw [show z 0 = 0 from d.center]
    exact ((affine 0).comp_of_eq (d.backward 0 (by simp)) d.zero).contDiffAt.differentiableAt
      (by simp)
  have hid : x ∘ z =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [OnePoint.continuous_coe.continuousAt.tendsto.eventually
      (d.U.isOpen.eventually_mem d.here)] with s hs
    simp only [x,z,Function.comp_apply,d.left _ hs,Sphere.affineChart_coe,id_eq]
  have he := hid.deriv_eq
  rw [deriv_comp _ hx (hz 0 d.here),deriv_id] at he
  exact right_ne_zero_of_mul_eq_one he

theorem holder {i : ℂ → ℝ} (hi : Holder.Local i) : IsHolderNearZero i := by
  obtain ⟨r,p,C,hr,hp,hC,ha⟩ := hi 0 (by simp)
  exact ⟨r,hr,C,p,hC,hp,fun s t hs ht => ha s hs t ht⟩

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

/-- The smooth error uses the actual fibre integral of the potential in the
second-difference identity. This also determines the continuous central value. -/
theorem pair (hΩ : UnitMass c.family (c.restrict Ω))
    (he : F.Split P (P.push Ω - Ω) γ hf) (hk : F.BasePotential P f k) :
    ∃ i : ℂ → ℝ, Holder.Local i ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        Fibre.integral c.family (c.restrict Ω) (fun x => f x.val) z = i z) ∧
      Height c.family (c.restrict (P.push Ω - Ω)) (c.restrict (P.flip.push Ω - Ω))
        (fun z => k (c.x z) - i z) ∧
      ContinuousOn (fun z => k (c.x z) - i z) (openDisk 1) := by
  have hα := F.difference P Ω b c
  obtain ⟨i,hi,hi'⟩ := Fibre.smooth c.family (c.restrict Ω) (c.smooth hf)
  obtain ⟨h,hh⟩ := height_exists (α := c.restrict (P.push Ω - Ω))
    ((c.action P).flip.difference (c.restrict Ω))
  obtain ⟨j,_,hj⟩ := (c.equation he).continuous (c.smooth hf) hα hΩ hh
  refine ⟨i,hi,hi',?_,(hk.1.comp_continuousOn (f := c.x) (fun z hz =>
    (c.backward z (mem_ball_zero_iff.mp hz)).continuousAt.continuousWithinAt)).sub hi.continuous⟩
  rw [c.restrict_sub (P.flip.push Ω), c.restrict_push]
  intro z hz ht
  have hy : c.x z ≠ b := fun hy => hz ((c.right z ht).symm.trans
    ((congrArg c.z hy).trans c.center))
  have ha := (hk.2 _ (c.good _ (c.mem _ ht) hy)).unique
    (c.stable ht (hj _ hz ht).1)
  dsimp only
  rw [ha,(hj _ hz ht).2,hi' z hz ht,add_sub_cancel_left]
  exact hh _ hz ht

end ArchimedeanHeightPairing.SemiFlat
