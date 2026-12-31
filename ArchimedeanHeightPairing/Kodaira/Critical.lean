module

public import ArchimedeanHeightPairing.Kodaira.Immersion
import Mathlib.Tactic

/-!
# Critical points and immersion of the normalized components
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


theorem locally_injective (hn : n = 1 ∨ n = 2) (i : Fin n) (a : Base) :
    ∃ U ∈ 𝓝 a, InjOn (branch i) U := by
  rcases hn with rfl|rfl
  · fin_cases i
    change ∃ U ∈ 𝓝 a, InjOn (main 1) U
    by_cases h : a = (↑(0:ℂ))
    · refine ⟨{(↑(-1:ℂ) : Base)}ᶜ,isClosed_singleton.isOpen_compl.mem_nhds
        (by simp [h]),?_⟩
      intro y hy z hz he
      rcases main_equiv.mp he with h'|⟨h₁,h₂⟩
      · exact h'
      exact (h₁.resolve_right hy).trans (h₂.resolve_right hz).symm
    refine ⟨{(↑(0:ℂ) : Base)}ᶜ,isClosed_singleton.isOpen_compl.mem_nhds h,?_⟩
    intro y hy z hz he
    rcases main_equiv.mp he with h'|⟨h₁,h₂⟩
    · exact h'
    exact (h₁.resolve_left hy).trans (h₂.resolve_left hz).symm
  fin_cases i
  · exact ⟨_,univ_mem,main_injective.injOn⟩
  exact ⟨_,univ_mem,exc_injective.injOn⟩

theorem ordinary_of_box {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
    [IsManifold 𝓘(ℂ,Plane) ω Y] {D : Degeneration Plane Y 1} {y : Y} (hy : D.π y = 0)
    (h : y ∉ ArchimedeanHeightPairing.Central.critical D) :
    ∃ d : Cross Plane D.π, d.centre = y ∧ d.m = 1 ∧ d.n = 0 := by
  rw [ArchimedeanHeightPairing.Central.critical,mem_compl_iff,not_not,mem_iUnion] at h
  obtain ⟨B,hB⟩ := h
  exact Cross.of_root (D := D) (g := D.π) ⟨by decide,hy,B,hB,fun _ _ => (pow_one _).symm⟩

theorem critical_iff {i : Fin n} :
    curve H c i a ∈ ArchimedeanHeightPairing.Central.critical c.family ↔ ends i a := by
  constructor
  · intro h
    by_contra he
    obtain ⟨B,hB⟩ := Box.of_surjective (n := 1) c.family.coordinates (c.family.holomorphic _)
      (regular H c he)
    exact h (mem_iUnion.mpr ⟨B,hB⟩)
  intro h
  by_contra hn'
  obtain ⟨d,hd,_,hd'⟩ := ordinary_of_box (curve_base H c i a) hn'
  exact d.simple_left (hd ▸ d.mem) (Or.inr hd') (crossing H c h).node

theorem normal {y : c.region} (hy : c.family.π y = 0) :
    ∃ d : Cross Plane c.family.π, d.centre = y ∧ d.m = 1 ∧ d.n ≤ 1 := by
  obtain ⟨i,a,rfl⟩ := curve_onto H c hy
  by_cases he : ends i a
  · obtain ⟨d,hd,_,hm,hd'⟩ := crossing H c he
    exact ⟨d,hd,hm,hd'.le⟩
  obtain ⟨d,hd,hm,hd'⟩ := ordinary_of_box hy (mt (critical_iff H c).mp he)
  exact ⟨d,hd,hm,hd' ▸ Nat.zero_le 1⟩

theorem immersion (i : Fin n) (a : Base) :
    Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,Plane) (curve H c i) a) := by
  obtain ⟨d,hd,_,_⟩ := normal H c (curve_base H c i a)
  obtain ⟨U,hU,hi⟩ := locally_injective hn i a
  exact injective_mfderiv d (hd ▸ d.mem) (curve_hol H c i) (curve_base H c i)
    ⟨U,hU,fun _ h _ h' he => hi h h' ((curve_eq H c).mp he)⟩

theorem critical_nodes {y : c.region} (hy : y ∈ ArchimedeanHeightPairing.Central.critical c.family) :
    Crossing c.family.π y := by
  obtain ⟨i,a,rfl⟩ := curve_onto H c (ArchimedeanHeightPairing.Central.critical_base hy)
  exact crossing H c ((critical_iff H c).mp hy)

end ArchimedeanHeightPairing.Kodaira
