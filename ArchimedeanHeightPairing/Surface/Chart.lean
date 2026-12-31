module

public import ArchimedeanHeightPairing.Fibre.Param
public import ArchimedeanHeightPairing.LocalGeometry.Reduction.Atlas
import Mathlib.Tactic

/-!
# Normal crossings on a surface

A coordinate chart on the smooth modification has equation
π = a xᵐ yⁿ. The exponent m is positive and n may be zero. The
coordinate domain can be shrunk freely around its centre.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

abbrev Plane := ℂ × ℂ

structure Cross (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (π : Y → ℂ) where
  e : OpenPartialHomeomorph Y Plane
  zero : (0 : Plane) ∈ e.target
  forward : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, Plane) ω e e.source
  backward : ContMDiffOn 𝓘(ℂ, Plane) 𝓘(ℂ, B) ω e.symm e.target
  a : ℂ
  m : ℕ
  n : ℕ
  unit : a ≠ 0
  pos : 0 < m
  formula : ∀ z ∈ e.target, π (e.symm z) = a * z.1 ^ m * z.2 ^ n

namespace Cross

variable (c : Cross B π) {z : Plane}

@[expose] def centre := c.e.symm 0
@[expose] def left (w : ℂ) := c.e.symm (0, w)
@[expose] def right (w : ℂ) := c.e.symm (w, 0)

theorem mem : c.centre ∈ c.e.source := c.e.map_target c.zero

@[simp] theorem at_centre : c.e c.centre = 0 := c.e.right_inv c.zero

@[simp] theorem left_zero : c.left 0 = c.centre := rfl

@[simp] theorem right_zero : c.right 0 = c.centre := rfl

theorem chart (hx : x ∈ c.e.source) : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, Plane) ω c.e x :=
  c.forward.contMDiffAt (c.e.open_source.mem_nhds hx)

theorem param (hz : z ∈ c.e.target) : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, B) ω c.e.symm z :=
  c.backward.contMDiffAt (c.e.open_target.mem_nhds hz)

theorem germ (hx : x ∈ c.e.source) : c.e.symm ∘ c.e =ᶠ[𝓝 x] id :=
  (c.e.open_source.eventually_mem hx).mono fun _ h => c.e.left_inv h

theorem germ_symm (hz : z ∈ c.e.target) : c.e ∘ c.e.symm =ᶠ[𝓝 z] id :=
  (c.e.open_target.eventually_mem hz).mono fun _ h => c.e.right_inv h

theorem source : ∀ᶠ y in 𝓝 c.centre, y ∈ c.e.source := c.e.open_source.eventually_mem c.mem

theorem target : ∀ᶠ z in 𝓝 (0 : Plane), z ∈ c.e.target := c.e.open_target.eventually_mem c.zero

theorem eq (hx : x ∈ c.e.source) :
    π x = c.a * (c.e x).1 ^ c.m * (c.e x).2 ^ c.n := by
  simpa only [c.e.left_inv hx] using c.formula _ (c.e.map_source hx)

theorem central (hx : x ∈ c.e.source) :
    π x = 0 ↔ (c.e x).1 = 0 ∨ (c.e x).2 = 0 ∧ c.n ≠ 0 := by
  rw [c.eq hx]
  simp [mul_eq_zero, c.unit, pow_eq_zero_iff, c.pos.ne']

theorem base_centre : π c.centre = 0 := (c.central c.mem).mpr (Or.inl (by simp))

theorem left_base {w : ℂ} (hw : (0, w) ∈ c.e.target) : π (c.left w) = 0 := by
  simp [left, c.formula _ hw, zero_pow c.pos.ne']

theorem right_base (hn : c.n ≠ 0) {w : ℂ} (hw : (w, 0) ∈ c.e.target) :
    π (c.right w) = 0 := by
  simp [right, c.formula _ hw, zero_pow hn]

theorem left_hol {w : ℂ} (hw : (0, w) ∈ c.e.target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω c.left w :=
  (c.param hw).comp (f := fun t : ℂ => ((0 : ℂ), t)) w
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt

theorem right_hol {w : ℂ} (hw : (w, 0) ∈ c.e.target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω c.right w :=
  (c.param hw).comp (f := fun t : ℂ => (t, (0 : ℂ))) w
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt

theorem left_chart {w : ℂ} (hw : (0, w) ∈ c.e.target) : c.e (c.left w) = (0, w) :=
  c.e.right_inv hw

theorem right_chart {w : ℂ} (hw : (w, 0) ∈ c.e.target) : c.e (c.right w) = (w, 0) :=
  c.e.right_inv hw

theorem left_near : ∀ᶠ w in 𝓝 (0 : ℂ), (0, w) ∈ c.e.target :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually c.target

theorem right_near : ∀ᶠ w in 𝓝 (0 : ℂ), (w, 0) ∈ c.e.target :=
  (continuous_id.prodMk continuous_const).continuousAt.eventually c.target

theorem left_rep (hx : x ∈ c.e.source) (h : (c.e x).1 = 0) :
    c.left (c.e x).2 = x := by
  rw [left, ← h, Prod.mk.eta, c.e.left_inv hx]

theorem right_rep (hx : x ∈ c.e.source) (h : (c.e x).2 = 0) :
    c.right (c.e x).1 = x := by
  rw [right, ← h, Prod.mk.eta, c.e.left_inv hx]

/-- Interchange the two branches at a crossing. -/
@[expose] def flip (hn : c.n ≠ 0) : Cross B π where
  e := c.e.transHomeomorph (Homeomorph.prodComm _ _)
  zero := c.zero
  forward := by
    intro y hy
    exact ((contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt.comp y
      (c.chart hy)).contMDiffWithinAt
  backward := by
    intro z hz
    exact ((c.param hz).comp (f := Prod.swap) z
      (contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt).contMDiffWithinAt
  a := c.a
  m := c.n
  n := c.m
  unit := c.unit
  pos := Nat.pos_of_ne_zero hn
  formula := by
    intro z hz
    exact (c.formula (Prod.swap z) hz).trans (mul_right_comm _ _ _)

end Cross
end ArchimedeanHeightPairing
