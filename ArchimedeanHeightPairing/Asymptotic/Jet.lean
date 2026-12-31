module

public import ArchimedeanHeightPairing.Asymptotic.Sectors
import Mathlib.Tactic

/-!
# Uniform first-jet estimates on a closed sector

Restricting to bounded slopes makes the set of first jets compact.
A single neighbourhood of the centre works for all slopes and for all
subsequent smooth cutoffs. Taking absolute values preserves the bound.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}
variable {r : ℝ} {j : Bool} {F : DiscForm Y} {w : Y → ℝ}

abbrev Profile := Plane × ℂ → ℝ

@[expose] def box (r : ℝ) :=
  closedBall (0 : Plane) r ×ˢ closedBall (0 : ℂ) c.speed

theorem box_compact (r : ℝ) : IsCompact (c.box r) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

@[expose] def Controlled (r : ℝ) (P : Profile) : Prop := ∃ K, LipschitzOnWith K P (c.box r)

variable {c}

theorem Controlled.continuous {P : Profile} (h : c.Controlled r P) : ContinuousOn P (c.box r) :=
  h.choose_spec.continuousOn

theorem Controlled.abs {P : Profile} (h : c.Controlled r P) :
    c.Controlled r (fun z => |P z|) :=
  ⟨_, h.choose_spec.norm⟩

theorem Controlled.bound {P : Profile} (h : c.Controlled r P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ c.box r, |P z| ≤ C := by
  obtain ⟨C, hC⟩ := (c.box_compact r).exists_bound_of_continuousOn h.continuous
  exact ⟨|C|, abs_nonneg _, fun z hz => (hC _ hz).trans (le_abs_self _)⟩

variable (c)

structure Jet (F : DiscForm Y) (r : ℝ) where
  coeff : Profile
  smooth : ∀ z ∈ c.box r, ContDiffAt ℝ 1 coeff z
  eval : ∀ (u : ℂ → Plane) (a : ℂ), u a ∈ closedBall (0 : Plane) r →
    ContDiffAt ℂ ω u a → (fderiv ℂ u a 1).2 = 1 →
    F (c.e.symm ∘ u) a = coeff (u a, (fderiv ℂ u a 1).1)

theorem jet_near (h : DiscForm.SmoothAt B F c.centre) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (c.Jet F r) := by
  obtain ⟨H, hH, he⟩ := h.plane rfl (c.param c.zero)
  let P : Profile := fun z => H (z.1, z.2, 1)
  have hp (u : ℂ) : ContDiffAt ℝ 1 P (0, u) :=
    ((hH (u, 1)).of_le (by simp)).comp (f := fun z : Plane × ℂ => (z.1, z.2, (1 : ℂ)))
      (0, u) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  let U := {z | ContDiffAt ℝ 1 P z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 P z from hz).eventually (by simp)
  obtain ⟨u, v, hu, _, hu₀, hv₀, Huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Plane))) (isCompact_closedBall (0 : ℂ) c.speed) ho
    (by rintro ⟨x, y⟩ ⟨hx, _⟩; rw [show x = 0 from hx]; exact hp y)
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hu.mem_nhds (hu₀ (mem_singleton _))) he)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with r hr
  refine ⟨P, fun z hz => Huv ⟨(hsub (closedBall_subset_closedBall hr.le hz.1)).1,
    hv₀ hz.2⟩, ?_⟩
  intro u a ha hd h1
  rw [(hsub (closedBall_subset_closedBall hr.le ha)).2 u a rfl hd]
  exact congrArg (fun v => H (u a, v)) (Prod.ext rfl h1)

@[expose] def jetWeight (w : Y → ℝ) (P : Profile) : Profile :=
  fun z => w (c.e.symm z.1) * P z

@[expose] def Weight (r : ℝ) (w : Y → ℝ) : Prop :=
  ∀ z ∈ closedBall (0 : Plane) r, ContDiffAt ℝ ∞ (w ∘ c.e.symm) z

variable {c}

theorem Weight.mul {w' : Y → ℝ} (h : c.Weight r w) (h' : c.Weight r w') :
    c.Weight r (fun y => w y * w' y) := fun z hz => (h z hz).mul (h' z hz)

theorem Jet.controlled (J : c.Jet F r) (hw : c.Weight r w) :
    c.Controlled r (c.jetWeight w J.coeff) := by
  have H : ContDiffOn ℝ 1 (c.jetWeight w J.coeff) (c.box r) := by
    intro z hz
    exact ((((hw _ hz.1).of_le (m := 1) (by simp)).comp (f := Prod.fst) z
      contDiffAt_fst).mul (J.smooth z hz)).contDiffWithinAt
  exact H.exists_lipschitzOnWith (by simp) ((convex_closedBall _ _).prod (convex_closedBall _ _))
    (c.box_compact r)

@[expose] def axisPoint (y : ℂ) : Plane × ℂ := ((0, y), 0)

theorem Jet.axis (J : c.Jet F r) (hy : y ∈ ball (0 : ℂ) r) :
    F c.left y = J.coeff (axisPoint y) := by
  let u : ℂ → Plane := fun z => (0, z)
  have hu : ContDiffAt ℂ ω u y := contDiffAt_const.prodMk contDiffAt_id
  have hd : fderiv ℂ u y 1 = (0, 1) := by
    have hd := (hasDerivAt_const y (0 : ℂ)).prodMk (hasDerivAt_id' y)
    exact hd.deriv
  have hz : u y ∈ ball (0 : Plane) r :=
    plane_ball.mpr ⟨by simpa only [norm_zero] using pos_of_mem_ball hy,
      mem_ball_zero_iff.mp hy⟩
  have he := J.eval u y (ball_subset_closedBall hz) hu (by rw [hd])
  rw [hd] at he
  exact he

variable (c)

@[expose] def sample (s : ℂ) (d : Bool) (b y : ℂ) : Plane × ℂ :=
  (c.graph s d b y, deriv (c.sheet s d b) y)

theorem axis_mem (hy : y ∈ ball (0 : ℂ) r) : axisPoint y ∈ c.box r := by
  exact ⟨ball_subset_closedBall (plane_ball.mpr ⟨by simpa only [norm_zero] using pos_of_mem_ball hy,
    mem_ball_zero_iff.mp hy⟩), mem_closedBall_self c.speed_nonneg⟩

theorem sample_mem (hs : s ≠ 0) (hr : c.scale s < r) (hb : b ∈ c.roots)
    (hy : y ∈ c.domain r j s d) : c.sample s d b y ∈ c.box r :=
  ⟨ball_subset_closedBall (c.graph_mem hs hr hb hy).1,
    mem_closedBall_zero_iff.mpr (c.slope hs hb hy)⟩

theorem graph_hol (s b : ℂ) (hy : y ∈ c.domain r j s d) :
    ContDiffAt ℂ ω (c.graph s d b) y :=
  (c.sheet_hol s b hy.1.2 (c.valid hy)).prodMk contDiffAt_id

variable {c}

theorem Jet.sample (J : c.Jet F r) (hs : s ≠ 0) (hr : c.scale s < r) (hb : b ∈ c.roots)
    (hy : y ∈ c.domain r j s d) :
    F (c.e.symm ∘ c.graph s d b) y = J.coeff (c.sample s d b y) := by
  have hf := ((c.sheet_hol s b hy.1.2 (c.valid hy)).differentiableAt (by simp)).hasDerivAt
  have hd : fderiv ℂ (c.graph s d b) y 1 = (deriv (c.sheet s d b) y, 1) :=
    (hf.prodMk (hasDerivAt_id' y)).deriv
  have he := J.eval (c.graph s d b) y (c.sample_mem hs hr hb hy).1
    (c.graph_hol s b hy) (by rw [hd])
  rw [hd] at he
  exact he

end Cross
end ArchimedeanHeightPairing
