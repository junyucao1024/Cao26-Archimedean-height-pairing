module

public import ArchimedeanHeightPairing.Kodaira.Normalize
import Mathlib.Tactic

/-!
# The cyclic gluing law on the normalization
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic
variable [CompactSpace (Surface hn)]


/-- The index after i in cyclic order. -/
@[expose] def after (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The point at zero on a component is glued to infinity on the next one. -/
@[expose] def Linked (i : Fin n) (a : Base) (j : Fin n) (b : Base) : Prop :=
  (i = j ∧ a = b) ∨
  (after i = j ∧ a = (↑(0:ℂ)) ∧ b = OnePoint.infty) ∨
  (after j = i ∧ b = (↑(0:ℂ)) ∧ a = OnePoint.infty)

theorem linked_symm {i j : Fin n} : Linked i a j c' ↔ Linked j c' i a := by
  unfold Linked
  grind

theorem relabel_eq (i : Fin n) : relabel i a = relabel i c' ↔ a = c' :=
  (relabel_bijective i).injective.eq_iff

theorem relabel_eq_zero (i : Fin n) : relabel i a = (↑(0:ℂ)) ↔ a = (↑(0:ℂ)) := by
  simpa only [relabel_zero] using (relabel_eq (a := a) (c' := ↑(0:ℂ)) i)

theorem relabel_eq_minus {i : Fin n} (h : i.val = 0) :
    relabel i a = (↑(-1:ℂ)) ↔ a = OnePoint.infty := by
  simpa only [relabel_infty,ite_eq_left h] using (relabel_eq (a := a) (c' := OnePoint.infty) i)

theorem relabel_eq_infty {i : Fin n} (h : i.val ≠ 0) :
    relabel i a = OnePoint.infty ↔ a = OnePoint.infty := by
  simpa only [relabel_infty,ite_eq_right h] using (relabel_eq (a := a) (c' := OnePoint.infty) i)

theorem relabel_ends (i : Fin n) : ends i (relabel i a) ↔
    a = (↑(0:ℂ)) ∨ a = OnePoint.infty := by
  unfold ends
  split <;> rename_i h
  · rw [relabel_eq_zero,relabel_eq_minus h]
  rw [relabel_eq_zero,relabel_eq_infty h]

theorem link_left : branch (0:Fin 2) (relabel (0:Fin 2) a) = branch (1:Fin 2) (relabel (1:Fin 2) c') ↔
    Linked (0:Fin 2) a (1:Fin 2) c' := by
  change main 2 (relabel (0:Fin 2) a) = exc (relabel (1:Fin 2) c') ↔ _
  rw [meet,relabel_eq_zero,relabel_eq_zero,relabel_eq_minus rfl,relabel_eq_infty (by decide)]
  simp only [Linked,show after (0:Fin 2) = 1 by rfl,show after (1:Fin 2) = 0 by rfl,
    zero_ne_one,false_and,false_or,true_and]
  tauto

theorem link_iff (hn : n = 1 ∨ n = 2) (i j : Fin n) :
    branch i (relabel i a) = branch j (relabel j c') ↔ Linked i a j c' := by
  rcases hn with rfl|rfl
  · fin_cases i
    fin_cases j
    change main 1 (relabel (0:Fin 1) a) = main 1 (relabel (0:Fin 1) c') ↔ Linked (0:Fin 1) a 0 c'
    rw [main_equiv,relabel_eq,relabel_eq_zero,relabel_eq_zero,
      relabel_eq_minus rfl,relabel_eq_minus rfl]
    unfold Linked
    simp only [show after (0:Fin 1) = 0 from rfl,true_and]
    grind
  fin_cases i <;> fin_cases j
  · change main 2 (relabel (0:Fin 2) a) = main 2 (relabel (0:Fin 2) c') ↔ Linked (0:Fin 2) a 0 c'
    rw [main_injective.eq_iff,relabel_eq]
    simp [Linked,show after (0:Fin 2) = 1 from rfl]
  · exact link_left
  · rw [eq_comm,linked_symm]
    exact link_left
  change exc (relabel (1:Fin 2) a) = exc (relabel (1:Fin 2) c') ↔ Linked (1:Fin 2) a 1 c'
  rw [exc_injective.eq_iff,relabel_eq]
  simp [Linked,show after (1:Fin 2) = 0 from rfl]

@[expose] def lineMap (i : Fin n) : Base → c.region := curve H c i ∘ relabel i

omit [CompactSpace (Surface hn)] in
theorem line_hol (i : Fin n) : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω (lineMap H c i) :=
  (curve_hol H c i).comp (relabel_hol i)

theorem line_immersion (i : Fin n) (a : Base) :
    Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,Plane) (lineMap H c i) a) := by
  rw [lineMap,mfderiv_comp a ((curve_hol H c i _).mdifferentiableAt (by simp))
    ((relabel_hol i a).mdifferentiableAt (by simp))]
  exact (immersion H c i _).comp (relabel_immersion i a)

omit [CompactSpace (Surface hn)] in
theorem line_eq {i j : Fin n} : lineMap H c i a = lineMap H c j c' ↔ Linked i a j c' :=
  (curve_eq H c).trans (link_iff hn i j)

theorem line_range (i : Fin n) : range (lineMap H c i) = (component H c i).val := by
  rw [lineMap,range_comp,(relabel_bijective i).surjective.range_eq,image_univ]
  rfl

theorem line_critical {i : Fin n} : lineMap H c i a ∈ ArchimedeanHeightPairing.Central.critical c.family ↔
    a = (↑(0:ℂ)) ∨ a = OnePoint.infty :=
  (critical_iff H c).trans (relabel_ends _)

end ArchimedeanHeightPairing.Kodaira
