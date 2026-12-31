module

public import ArchimedeanHeightPairing.Betti.Local
public import ArchimedeanHeightPairing.Betti.Phase
import Mathlib.Tactic

/-!
# Holomorphic torus charts

The covering parameter is normalized by its first period. No section of
the elliptic surface is needed. The origin used by a chart is local.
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

abbrev Base := OnePoint ℂ
abbrev Surface (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] := Fibration E X Base

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

structure Patch (F : Surface E X) where
  U : Set ℂ
  isOpen : IsOpen U
  regular : ∀ s ∈ U, (s : Base) ∉ F.bad
  τ : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ τ U
  upper : ∀ s ∈ U, 0 < (τ s).im
  p : Plane → X
  hol : ∀ s ∈ U, ∀ z, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p (s,z)
  base : ∀ s ∈ U, ∀ z, F.π (p (s,z)) = (s : Base)
  onto : ∀ s ∈ U, ∀ x, F.π x = (s : Base) → ∃ z, p (s,z) = x
  periods : ∀ s ∈ U, ∀ z w, p (s,z) = p (s,w) ↔ ∃ m n : ℤ, z - w = m + n * τ s
  localInverse : ∀ s ∈ U, ∀ z, ∃ q : X → Plane,
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω q (p (s,z)) ∧
      q ∘ p =ᶠ[𝓝 (s,z)] id ∧ p ∘ q =ᶠ[𝓝 (p (s,z))] id

namespace Patch

open Betti

variable (C : Patch F)

@[expose] def vertical (Ω : Form E X) (s z : ℂ) : ℝ := Ω.pull C.p (s,z) (0,1)

@[expose] def Flat (Ω : Form E X) (s : ℂ) : Prop :=
  ∀ z w, C.vertical Ω s z = C.vertical Ω s w

@[expose] def line (z : ℂ) (s : ℂ) := C.p (s,z)

@[expose] def Translation (P : Over E F.π) (t : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ t C.U ∧ ∀ s ∈ C.U, ∀ z, P.e (C.p (s,z)) = C.p (s,z+t s)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem line_hol (hs : s ∈ C.U) (z : ℂ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (C.line z) s :=
  (C.hol _ hs z).comp (f := fun v => (v,z)) s
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt

theorem vertical_cont (Ω : Form E X) (hs : s ∈ C.U) (z : ℂ) :
    ContinuousAt (fun r => C.vertical Ω r z) s :=
  (Ω.pull_fixed (C.hol s hs z) (0,1)).continuousAt.comp
    (f := fun r => (r,z)) (continuousAt_id.prodMk_nhds continuousAt_const)

theorem nonflat_open (Ω : Form E X) :
    IsOpen {s | s ∈ C.U ∧ ¬ C.Flat Ω s} := by
  refine isOpen_iff_mem_nhds.mpr fun s ⟨hs,hn⟩ => ?_
  unfold Flat at hn
  push Not at hn
  obtain ⟨z,w,h⟩ := hn
  have ht := ((C.vertical_cont Ω hs z).sub (C.vertical_cont Ω hs w)).eventually_ne
    (sub_ne_zero.mpr h)
  filter_upwards [C.isOpen.eventually_mem hs, ht] with u hu h'
  exact ⟨hu,fun he => h' (sub_eq_zero.mpr (he z w))⟩

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem integer (hs : s ∈ C.U) (z : ℂ) (m n : ℤ) :
    C.p (s, z - m - n * C.τ s) = C.p (s,z) := by
  apply (C.periods s hs _ _).mpr
  exact ⟨-m,-n,by push_cast; ring⟩

variable {C}

theorem Translation.iter (h : C.Translation P t) (hs : s ∈ C.U) (z : ℂ) (n : ℕ) :
    P.e^[n] (C.p (s,z)) = C.p (s,z+n*t s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,h.2 _ hs,Nat.cast_succ]
    congr 2
    ring

@[expose] def moveLine (C : Patch F) (t : ℂ → ℂ) (s z : ℂ) (n : ℕ) (w : ℂ) : Plane :=
  (w,z + shift C.τ t s n w)

theorem Translation.lift (h : C.Translation P t) (hw : w ∈ C.U) (s z : ℂ) (n : ℕ) :
    P.e^[n] ∘ C.line z =ᶠ[𝓝 w] C.p ∘ C.moveLine t s z n := by
  filter_upwards [C.isOpen.eventually_mem hw] with r hr
  simp only [Function.comp_apply, line, moveLine, h.iter hr, Betti.shift, ← add_sub_assoc]
  exact (C.integer hr _ _ _).symm

theorem Translation.analytic (h : C.Translation P t) (hw : w ∈ C.U) (s z : ℂ) (n : ℕ) :
    ContDiffAt ℂ ω (C.moveLine t s z n) w := by
  have ht := (h.1 w hw).contDiffAt (n := ω)
  have ha := (C.analytic w hw).contDiffAt (n := ω)
  exact contDiffAt_id.prodMk (contDiffAt_const.add
    (((contDiffAt_const.mul ht).sub contDiffAt_const).sub (contDiffAt_const.mul ha)))

end Patch
end Elliptic
end ArchimedeanHeightPairing
