module

public import ArchimedeanHeightPairing.Asymptotic.Window
import Mathlib.Tactic

/-!
# Rewriting the transverse logarithm on the opposite branch

The factor a in π = a xᵐ yⁿ contributes to the finite part. Exchanging
x and y changes the leading coefficient by the jump in the values at
the two points of the normalization.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

theorem weight_near (c : Cross B R.π) (hp : SmoothNear B p c.centre) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c.Weight r p := by
  obtain ⟨R', hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem c.target ((c.param c.zero).continuousAt.eventually hp))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with r h' z hz
  have hh := h (closedBall_subset_closedBall h'.le hz)
  exact (hh.2.comp z (hol_smooth (c.param hh.1))).contDiffAt

structure Representation (z : A.Point) (v : A.Point → ℝ) (H : Y → ℝ) (r : ℝ) : Prop where
  exists_formula : ∃ p q k, Formula z.cross r H p q k ∧
    ∀ y ∈ ball (0 : ℂ) r, p (z.cross.left y) = v (z.param y)

theorem represent (z : A.Point) (k : ℝ)
    (hp : SmoothNear B p z.cross.centre) (hq : SmoothNear B q z.cross.centre)
    (he : ∀ᶠ u in 𝓝 z.cross.centre, R.π u ≠ 0 →
      H u = p u * ell (R.π u) + q u + k * ell (z.cross.e u).2)
    (hl : ∀ᶠ y in 𝓝 (0 : ℂ), p (z.cross.left y) = v (z.param y)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Representation z v H r := by
  obtain ⟨R₁, h₁, h₁'⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem z.cross.target ((z.cross.param z.cross.zero).continuousAt.eventually he))
  obtain ⟨R₂, h₂, h₂'⟩ := nhds_basis_ball.mem_iff.mp hl
  filter_upwards [weight_near z.cross hp, weight_near z.cross hq,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₁),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₂)] with r hp' hq' hr₁ hr₂
  refine ⟨p, q, k, ⟨hp', hq', ?_⟩, fun _ hy => h₂' (ball_subset_ball hr₂.le hy)⟩
  intro u hu hn
  have hu' := h₁' (ball_subset_ball hr₁.le hu)
  simpa only [z.cross.e.right_inv hu'.1] using hu'.2 hn

namespace Presentation

variable (h : A.Presentation v i H p q)
include h

theorem primary : ∀ᶠ r in 𝓝[>] (0 : ℝ), Representation (A.primary i) v H r := by
  apply represent (p := p) (q := q) _ (A.factor v i)
  · rw [primary_cross, centre_at]; exact h.first
  · rw [primary_cross, centre_at]; exact h.second
  · rw [primary_cross, centre_at]; exact h.eq
  · exact h.left

theorem right_eq : ∀ᶠ y in 𝓝 i.val, R.π y ≠ 0 →
    H y = (p y + A.jump v i) * ell (R.π y) + (q y - A.jump v i * ell (A.atCentre i).a) +
      (-(A.jump v i) * (A.atCentre i).m) * ell ((A.atCentre i).e y).1 := by
  filter_upwards [h.eq, (A.atCentre i).e.open_source.eventually_mem
    (A.chart_source i.property)] with y hy hy' hn
  rw [hy hn, factor, (A.atCentre i).log_eq hy' hn]
  ring

theorem alternate (hn : (A.atCentre i).n ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Representation (A.alternate i) v H r := by
  apply represent (p := fun y => p y + A.jump v i)
    (q := fun y => q y - A.jump v i * ell (A.atCentre i).a) _
      (-(A.jump v i) * (A.atCentre i).m)
  · rw [alternate_cross _ _ hn, show ((A.atCentre i).flip hn).centre = i.val from A.centre_at i]
    exact h.first.add (.const _)
  · rw [alternate_cross _ _ hn, show ((A.atCentre i).flip hn).centre = i.val from A.centre_at i]
    exact h.second.sub (.const _)
  · rw [alternate_cross _ _ hn, show ((A.atCentre i).flip hn).centre = i.val from A.centre_at i]
    exact h.right_eq
  · rw [alternate_cross _ _ hn]
    exact h.right hn

end Presentation

structure SectorData (F : DiscForm Y) (v : A.Point → ℝ) (H : Y → ℝ) (z : A.Point) (r : ℝ) :
    Prop where
  fits : ∃ V, R.Fits z.cross r V
  jet : Nonempty (z.cross.Jet F r)
  axis : z.Radius r
  rep : Representation z v H r

theorem sector_near (hF : ∀ y, DiscForm.SmoothAt B F y) (z : A.Point)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Representation z v H r) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), SectorData F v H z r := by
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (R.f z.cross.centre)
  filter_upwards [h, R.fits_near z.cross hv hx, z.cross.jet_near (hF _),
    z.radius_near] with r h₁ h₂ h₃ h₄
  exact ⟨⟨_, h₂⟩, h₃, h₄, h₁⟩

structure LocalData (F : DiscForm Y) (v : A.Point → ℝ) (H : Y → ℝ)
    (i : level R.π 0) (r : ℝ) : Prop where
  primary : SectorData F v H (A.primary i) r
  alternate : SectorData F v H (A.alternate i) r

theorem local_data (hF : ∀ y, DiscForm.SmoothAt B F y) (L : A.Bridge v) (i : level R.π 0) :
    ∃ r, LocalData F v L.H i r := by
  have h := sector_near hF _ (L.data i).primary
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), SectorData F v L.H (A.alternate i) r := by
    by_cases hn : (A.atCentre i).n = 0
    · rw [alternate, dite_eq_right (not_not.mpr hn)]
      exact h
    exact sector_near hF _ ((L.data i).alternate hn)
  exact (h.and h').exists.imp fun _ hh => ⟨hh.1, hh.2⟩

end Branches
end ArchimedeanHeightPairing
