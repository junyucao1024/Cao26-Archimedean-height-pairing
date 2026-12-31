module

public import ArchimedeanHeightPairing.Symplectic.Period
public import ArchimedeanHeightPairing.Elliptic.Change
import Mathlib.Tactic

/-!
# Translation in the time coordinate of the holomorphic symplectic form
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology ContDiff Manifold Classical

namespace ArchimedeanHeightPairing.Plumbing
open Elliptic

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] [T2Space X]
    {F : Surface Plane X} {C : Patch F} {x y : X} {s z w a b : ℂ}
    {S : Symplectic Plane X}

/-- Time is measured in units of the relative holomorphic differential.
The expression on any torus chart is independent of the origin and the basis. -/
@[expose] def move (S : Symplectic Plane X) (F : Surface Plane X) (s t : ℂ) (x : X) : X :=
  if h : ∃ A : Patch F, s ∈ A.U then
    if h' : ∃ u, h.choose.fibre s u = x then
      h.choose.fibre s (h'.choose + t / S.first h.choose s)
    else x
  else x

theorem move_fibre (S : Symplectic Plane X) (hs : s ∈ C.U) (z w : ℂ) :
    move S F s w (C.fibre s z) = C.fibre s (z + w / S.first C s) := by
  have h : ∃ A : Patch F, s ∈ A.U := ⟨C,hs⟩
  have hd := h.choose_spec
  obtain ⟨a,b,he,ha,_⟩ := Patch.transition hs hd
  have h' : ∃ u, h.choose.fibre s u = C.fibre s z := ⟨_,(he z).symm⟩
  rw [move,dite_eq_left h,dite_eq_left h',he (z + _),S.ratio hs hd he,
    mul_add,←add_assoc,←mul_div_assoc,mul_div_mul_left _ _ ha]
  exact h.choose.change hd (h'.choose_spec.trans (he z)) _

/-- A useful form of the translation rule for regular parameters. -/
@[expose] def Good (F : Surface Plane X) (s : ℂ) := ∃ A : Patch F, s ∈ A.U

namespace Good

variable (S) (g : Good F s)

include g

theorem base (hx : F.π x = ↑s) (w : ℂ) : F.π (move S F s w x) = ↑s := by
  obtain ⟨C,hc⟩ := g
  obtain ⟨z,rfl⟩ := C.onto _ hc _ hx
  rw [show C.p (s,z) = C.fibre s z from rfl,move_fibre S hc]
  exact C.base _ hc _

theorem zero (hx : F.π x = ↑s) : move S F s 0 x = x := by
  obtain ⟨C,hc⟩ := g
  obtain ⟨z,rfl⟩ := C.onto _ hc _ hx
  rw [show C.p (s,z) = C.fibre s z from rfl,move_fibre S hc,zero_div,add_zero]

theorem add (hx : F.π x = ↑s) (a b : ℂ) :
    move S F s b (move S F s a x) = move S F s (a + b) x := by
  obtain ⟨C,hc⟩ := g
  obtain ⟨z,rfl⟩ := C.onto _ hc _ hx
  rw [show C.p (s,z) = C.fibre s z from rfl,move_fibre S hc,move_fibre S hc,
    move_fibre S hc,add_div,add_assoc]

theorem reach (hx : F.π x = ↑s) (hy : F.π y = ↑s) : ∃ w, move S F s w x = y := by
  obtain ⟨C,hc⟩ := g
  obtain ⟨z,rfl⟩ := C.onto _ hc _ hx
  obtain ⟨t,rfl⟩ := C.onto _ hc _ hy
  refine ⟨(t-z) * S.first C s,?_⟩
  rw [show C.p (s,z) = C.fibre s z from rfl,move_fibre S hc,mul_div_cancel_right₀ _
    (S.first_ne hc),add_sub_cancel]
  rfl

theorem fixed (hx : F.π x = ↑s) (hy : F.π y = ↑s)
    (h : move S F s a x = move S F s b x) : move S F s a y = move S F s b y := by
  obtain ⟨w,rfl⟩ := g.reach S hx hy
  rw [g.add S hx,g.add S hx,add_comm w,add_comm w,←g.add S hx,←g.add S hx,h]

end Good

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem near (hu : Uniformized F) : ∀ᶠ s in 𝓝[≠] (0:ℂ), Good F s := by
  have h := (finite_punctures F).sdiff (t := {(0:ℂ)})
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isClosed.isOpen_compl.mem_nhds
    (show (0:ℂ) ∈ (punctures F \ {0})ᶜ by simp)),self_mem_nhdsWithin] with t ht hn
  exact hu t (fun h' => ht ⟨h',hn⟩)

end ArchimedeanHeightPairing.Plumbing
