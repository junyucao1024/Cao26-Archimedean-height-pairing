module

public import ArchimedeanHeightPairing.Period.Invariant
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
# The local system of periods

Regard the periods as a subspace of the trivial complex line over
the affine base. In torus coordinates a continuous varying period
has locally constant integral coordinates. This gives a covering over
every chart and makes the local period data independent of the chart.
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

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

namespace Symplectic

variable (S : Symplectic E X) (F)

@[expose] def lattice : Set Plane :=
  {v | ∃ C : Patch F, v.1 ∈ C.U ∧ Period (C.τ v.1) (v.2 / S.first C v.1)}

@[expose] def proj (v : S.lattice F) := v.val.1

variable {F} [T2Space X]

theorem membership (hs : s ∈ C.U) :
    (s,z) ∈ S.lattice F ↔ Period (C.τ s) (z / S.first C s) := by
  refine ⟨?_, fun h => ⟨C,hs,h⟩⟩
  rintro ⟨D,hd,h⟩
  obtain ⟨c,b,he,hc,hl⟩ := Patch.transition hs hd
  apply (hl _).mp
  have e : c * (z / S.first C s) = z / S.first D s := by
    rw [S.ratio hs hd he]
    have := S.first_ne hd
    field_simp
  rw [e]
  exact h

@[expose] def basis (C : Patch F) (s : ℂ) (i : ℤ × ℤ) :=
  S.first C s * point (C.τ s) i.1 i.2

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem basis_injective (hs : s ∈ C.U) : Function.Injective (S.basis C s) := by
  intro i j h
  obtain ⟨hu,hv⟩ := point_injective (C.upper _ hs) (mul_left_cancel₀ (S.first_ne hs) h)
  exact Prod.ext (by exact_mod_cast hu) (by exact_mod_cast hv)

theorem mem_basis (hs : s ∈ C.U) (i : ℤ × ℤ) : (s,S.basis C s i) ∈ S.lattice F := by
  rw [S.membership hs, basis, mul_div_cancel_left₀ _ (S.first_ne hs)]
  exact ⟨i.1,i.2,by simp [point]⟩

theorem basis_exists (hs : s ∈ C.U) (h : (s,z) ∈ S.lattice F) :
    ∃ i, S.basis C s i = z := by
  obtain ⟨m,n,e⟩ := (S.membership hs).mp h
  refine ⟨(m,n),?_⟩
  rw [basis, point]
  push_cast
  rw [← e, mul_div_cancel₀ _ (S.first_ne hs)]

omit [T2Space X] in
theorem hol_basis (hs : s ∈ C.U) (i : ℤ × ℤ) : AnalyticAt ℂ (fun w => S.basis C w i) s :=
  (S.hol_first hs).mul (analyticAt_const.add (analyticAt_const.mul (C.analytic s hs)))

omit [T2Space X] in
theorem continuous_indices {Y : Type*} [TopologicalSpace Y] {p q : Y → ℂ}
    (hp : Continuous p) (hq : Continuous q) (hu : ∀ y, p y ∈ C.U)
    (i : Y → ℤ × ℤ) (he : ∀ y, S.basis C (p y) (i y) = q y) : Continuous i := by
  have ht : Continuous (fun y => C.τ (p y)) :=
    (C.analytic.continuousOn.comp_continuous hp hu)
  have hh : Continuous (fun y => S.first C (p y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (S.hol_first (hu y)).continuousAt.comp hp.continuousAt
  let d (y) := q y / S.first C (p y)
  have hd : Continuous d := hq.div hh fun _ => S.first_ne (hu _)
  have e (y : Y) : d y = point (C.τ (p y)) (i y).1 (i y).2 := by
    unfold d
    rw [← he y, basis, mul_div_cancel_left₀ _ (S.first_ne (hu y))]
  have hi : Continuous (fun y => ((i y).2 : ℝ)) := by
    have h := (Complex.continuous_im.comp hd).div (Complex.continuous_im.comp ht)
      (fun y => (C.upper _ (hu y)).ne')
    apply h.congr
    intro y
    simp [e y,point,(C.upper _ (hu y)).ne']
  have hr : Continuous (fun y => ((i y).1 : ℝ)) := by
    apply ((Complex.continuous_re.comp hd).sub (hi.mul (Complex.continuous_re.comp ht))).congr
    intro y
    simp [e y,point]
  exact (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hr).prodMk
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hi)

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
