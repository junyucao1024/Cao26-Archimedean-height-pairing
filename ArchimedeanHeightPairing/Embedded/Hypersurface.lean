module

public import ArchimedeanHeightPairing.Embedded.Inclusion
public import ArchimedeanHeightPairing.Cubic.Implicit
public import ArchimedeanHeightPairing.Surface.Chart
import Mathlib.Tactic

/-!
# Cyclic coordinates on a smooth hypersurface in three variables
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Hypersurface

open Embedded


abbrev Three := ℂ × ℂ × ℂ
abbrev Eqn := Three → ℂ

/-- Cyclic order keeps the sign in the residue formula uniform. -/
@[expose] def drop (i : Fin 3) (p : Three) : Plane :=
  ![(p.2.1,p.2.2),(p.2.2,p.1),(p.1,p.2.1)] i

@[expose] def read (i : Fin 3) (p : Three) : ℂ := ![p.1,p.2.1,p.2.2] i

@[expose] def put (i : Fin 3) (q : Plane) (t : ℂ) : Three :=
  ![(t,q.1,q.2),(q.2,t,q.1),(q.1,q.2,t)] i

@[expose] def partialAt (f : Eqn) (i : Fin 3) (p : Three) :=
  deriv (fun t => f (put i (drop i p) t)) (read i p)

@[expose] def zeroes (f : Eqn) := {p | f p = 0}

variable {f : Eqn} {i : Fin 3} {p : Three}

@[simp] theorem drop_put (i : Fin 3) (q : Plane) (z : ℂ) :
    drop i (put i q z) = q := by fin_cases i <;> rfl

@[simp] theorem read_put (i : Fin 3) (q : Plane) (z : ℂ) :
    read i (put i q z) = z := by fin_cases i <;> rfl

@[simp] theorem put_drop (i : Fin 3) (p : Three) : put i (drop i p) (read i p) = p := by
  fin_cases i <;> rfl

theorem drop_hol (i : Fin 3) : AnalyticAt ℂ (drop i) p := by
  apply ContDiffAt.analyticAt
  unfold drop
  fin_cases i <;> simp <;> fun_prop

theorem read_hol (i : Fin 3) : AnalyticAt ℂ (read i) p := by
  apply ContDiffAt.analyticAt
  unfold read
  fin_cases i <;> simp <;> fun_prop

theorem put_hol (i : Fin 3) (w : Plane × ℂ) :
    AnalyticAt ℂ (fun q : Plane × ℂ => put i q.1 q.2) w := by
  apply ContDiffAt.analyticAt
  fin_cases i <;> simp [put] <;> fun_prop

theorem graph (hf : AnalyticAt ℂ f p) (he : f p = 0) (hi : partialAt f i p ≠ 0) :
    ∃ g : Plane → Three, Germ 𝓘(ℂ,Three) 𝓘(ℂ,Plane) (zeroes f) univ p (drop i) g := by
  let F := fun z : Plane × ℂ => f (put i z.1 z.2)
  let z := (drop i p,read i p)
  have hF : AnalyticAt ℂ F z := hf.comp_of_eq (put_hol i z) (put_drop i p)
  have h' : AnalyticAt ℂ (fun t => F (drop i p,t)) (read i p) :=
    hF.comp (f := fun t => (drop i p,t)) (analyticAt_const.prod analyticAt_id)
  have hv : F z = 0 := by simp only [F,z,put_drop,he]
  obtain ⟨g,hg,_,he',hu⟩ := Cubic.implicit_value hF h'.differentiableAt.hasDerivAt hi hv
  let G := fun w : Plane => put i w (g w)
  refine ⟨G,he,(drop_hol i).contDiffAt.contMDiffAt,?_,?_,?_⟩
  · exact ((put_hol i (drop i p,g (drop i p))).comp (f := fun w => (w,g w))
      (analyticAt_id.prod hg)).contDiffAt.contMDiffAt
  · have hc := ((drop_hol (p := p) i).prod (read_hol i)).continuousAt
    filter_upwards [hc.eventually hu] with a ha h
    have ht : g (drop i a) = read i a := ha.mp (by simpa only [F,put_drop] using
      (show f a = 0 from h))
    exact ⟨trivial,by rw [show G (drop i a) = put i (drop i a) (g (drop i a)) from rfl,
      ht,put_drop]⟩
  filter_upwards [he'] with a ha _
  exact ⟨ha,drop_put i a (g a)⟩

theorem regular (hf : AnalyticAt ℂ f p) (he : f p = 0)
    (hd : ∃ i, partialAt f i p ≠ 0) :
    Regular 𝓘(ℂ,Three) Plane (zeroes f) p := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨g,hg⟩ := graph hf he hi
  exact ⟨_,_,hg⟩

end ArchimedeanHeightPairing.Hypersurface
