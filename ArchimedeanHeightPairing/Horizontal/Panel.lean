module

public import ArchimedeanHeightPairing.Horizontal.Model
public import ArchimedeanHeightPairing.Fibre.Measurable
import Mathlib.Tactic

/-!
# A chart adapted to the base and the horizontal divisor

The pullback equation is u xᵃ yᵇ with u holomorphic and nonvanishing.
If a is positive, the entire axis x = 0 maps into the finite intersection
of the divisor with the fibre at t. Hence all ambient forms restrict to
zero on this axis.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}
variable {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc
variable [IsManifold 𝓘(ℂ, E) ω X]
namespace Model

variable (R : Model Q t Y) {α : Form E X} {r : ℝ} {V : Frame X}

@[expose] def ambient (α : Form E X) : DiscForm Y := DiscForm.pull R.f (DiscForm.ofForm α)

theorem ambient_smooth (α : Form E X) (y : Y) :
    DiscForm.SmoothAt E (R.ambient α) y :=
  (DiscForm.ofForm_smooth α _).pull (R.analytic y)

structure Panel (c : Cross E R.π) (r : ℝ) (α : Form E X) where
  pos : 0 < r
  small : r ≤ 1
  target : closedBall (0 : Plane) r ⊆ c.e.target
  V : Frame X
  frame : V ∈ D.frames
  inside : ∀ z ∈ closedBall (0 : Plane) r, R.f (c.e.symm z) ∈ V.domain
  J : c.Jet (R.ambient α) r
  a : ℕ
  b : ℕ
  u : Plane → ℂ
  unit : ∀ z ∈ closedBall (0 : Plane) r, AnalyticAt ℂ u z ∧ u z ≠ 0
  eq : ∀ z ∈ closedBall (0 : Plane) r, Q.g (R.f (c.e.symm z)) = u z * z.1 ^ a * z.2 ^ b

theorem panel_near {c : Cross E R.π} (α : Form E X)
    {a b : ℕ} (h : Monomial ((Q.g ∘ R.f) ∘ c.e.symm) a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (R.Panel c r α) := by
  obtain ⟨u, hu, hu0, he⟩ := h
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (R.f c.centre)
  have hV := ((R.analytic _).comp (f := c.e.symm) 0 (c.param c.zero)).continuousAt.eventually
    (V.isOpen.eventually_mem hx)
  obtain ⟨d, hd, hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.target.and (hV.and ((hu.eventually_analyticAt.and
      (hu.continuousAt.eventually_ne hu0)).and he)))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one),
    c.jet_near (R.ambient_smooth α _)] with r hr hr' hr₁ hJ
  have h' := (closedBall_subset_closedBall hr'.le).trans hh
  exact ⟨⟨hr, hr₁.le, fun _ hz => (h' hz).1, V, hv, fun _ hz => (h' hz).2.1,
    hJ.some, a, b, u, fun _ hz => (h' hz).2.2.1, fun _ hz => (h' hz).2.2.2⟩⟩

variable {R} {c : Cross E R.π}

namespace Panel

variable (P : R.Panel c r α) {y : ℂ}

theorem vanishes [T2Space X] (ha : P.a ≠ 0)
    (hy : y ∈ ball (0 : ℂ) r) : R.ambient α c.left y = 0 := by
  let S := {x | x ∈ Q.U ∧ D.π x = t ∧ Q.g x = 0}
  let f := R.f ∘ c.left
  have h (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : (0, z) ∈ closedBall (0 : Plane) r :=
    ball_subset_closedBall (plane_ball.mpr ⟨by simpa using P.pos, mem_ball_zero_iff.mp hz⟩)
  have hf : ContinuousAt f y := (R.analytic _).continuousAt.comp
    (c.left_hol (P.target (h y hy))).continuousAt
  have hs : IsClosed (S \ {f y}) := ((Q.finite t).sdiff).isClosed
  have hh : f =ᶠ[𝓝 y] fun _ => f y := by
    filter_upwards [isOpen_ball.eventually_mem hy,
      hf.eventually (hs.isOpen_compl.eventually_mem (show f y ∉ S \ {f y} by simp))]
      with z hz hz'
    have hm : f z ∈ S := by
      refine ⟨(R.p _).property, sub_eq_zero.mp (c.left_base (P.target (h z hz))), ?_⟩
      rw [show f z = R.f (c.e.symm (0, z)) from rfl, P.eq _ (h z hz)]
      simp [zero_pow ha]
    exact by_contra fun hn => hz' ⟨hm, hn⟩
  exact (α.pull_congr hh 1).trans (α.pull_const _ _ _)

include P in
theorem weight {w : Y → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) :
    c.Weight r w := fun z hz =>
  ((hw _).comp z (hol_smooth (c.param (P.target hz)))).contDiffAt

@[expose] def order : ℝ := P.a / c.m
@[expose] def transverse : ℝ := P.b - P.order * c.n
@[expose] def regular (x : Y) :=
  ell (P.u (c.e x)) + Q.w (R.f x) - P.order * ell c.a

theorem regular_weight : c.Weight r P.regular := by
  intro z hz
  have hu := P.unit z hz
  have h1 := (ell_smooth hu.2).comp z ((hu.1.contDiffAt (n := ∞)).restrict_scalars ℝ)
  have h2 := ((Q.smooth (R.f (c.e.symm z)) (R.p (c.e.symm z)).property).comp z (hol_smooth
    ((R.analytic _).comp z (c.param (P.target hz))))).contDiffAt
  apply ((h1.add h2).sub (contDiffAt_const (c := P.order * ell c.a))).congr_of_eventuallyEq
  filter_upwards [c.germ_symm (P.target hz)] with x hx
  change c.e (c.e.symm x) = x at hx
  simp only [regular, Function.comp_apply, hx]

theorem log_eq {z : Plane} (hz : z ∈ closedBall (0 : Plane) r)
    (hs : R.π (c.e.symm z) ≠ 0) (hg : Q.g (R.f (c.e.symm z)) ≠ 0) :
    H (R.f (c.e.symm z)) =
      P.order * ell (R.π (c.e.symm z)) + P.regular (c.e.symm z) + P.transverse * ell z.2 := by
  have he := c.log_eq (c.e.map_target (P.target hz)) hs
  rw [c.e.right_inv (P.target hz)] at he
  have hh := hg
  rw [P.eq _ hz] at hh
  rw [Q.eq (R.f (c.e.symm z)) (R.p _).property hg, P.eq z hz, ell_mul (left_ne_zero_of_mul hh)
    (right_ne_zero_of_mul hh), ell_mul (P.unit _ hz).2
    (right_ne_zero_of_mul (left_ne_zero_of_mul hh)), ell_pow, ell_pow, he, regular,
    c.e.right_inv (P.target hz), transverse, order]
  have h : (c.m : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
  field_simp
  ring

end Panel
end Model
end ArchimedeanHeightPairing.Horizontal
