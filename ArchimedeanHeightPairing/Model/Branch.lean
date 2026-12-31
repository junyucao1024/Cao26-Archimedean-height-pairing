module

public import ArchimedeanHeightPairing.Model.Sector
public import ArchimedeanHeightPairing.Asymptotic.Specialization
import Mathlib.Tactic

/-!
# Reading the component value in both orientations of a crossing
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

variable {z : A.Point} {d : ℕ}

structure Flat (a : A.Index → ℝ) (H : Y → ℝ) (z : A.Point) (r : ℝ) : Prop where
  formula : ∃ q k, Formula z.cross r H (fun _ => a (A.label z)) q k
  label : ∀ y ∈ ball (0 : ℂ) r, A.label (z.param y) = A.label z

theorem flat_near (a : A.Index → ℝ) (z : A.Point) (k : ℝ)
    (hq : SmoothNear B q z.cross.centre)
    (he : ∀ᶠ u in 𝓝 z.cross.centre, R.π u ≠ 0 →
      H u = a (A.label z) * ell (R.π u) + q u + k * ell (z.cross.e u).2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Flat a H z r := by
  obtain ⟨R₁, h₁, h₁'⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem z.cross.target ((z.cross.param z.cross.zero).continuousAt.eventually he))
  obtain ⟨R₂, h₂, h₂'⟩ := nhds_basis_ball.mem_iff.mp (A.label_param z)
  filter_upwards [weight_near z.cross hq,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₁),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h₂)] with r hq' hr₁ hr₂
  refine ⟨⟨q, k, fun _ _ => contDiffAt_const, hq', ?_⟩, fun _ hy => h₂' (ball_subset_ball hr₂.le hy)⟩
  intro u hu hn
  have hu' := h₁' (ball_subset_ball hr₁.le hu)
  simpa only [z.cross.e.right_inv hu'.1] using hu'.2 hn

theorem Presentation.flat_left (h : A.Presentation (a ∘ A.label) i H p q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Flat a H (A.primary i) r := by
  apply flat_near (q := q) _ _ (A.factor (a ∘ A.label) i)
  · rw [primary_cross, centre_at]; exact h.second
  rw [primary_cross, centre_at]
  filter_upwards [h.eq, h.constant a rfl] with y hy he hn
  rw [hy hn, he]
  rfl

theorem Presentation.flat_right (h : A.Presentation (a ∘ A.label) i H p q)
    (hn : (A.atCentre i).n ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Flat a H (A.alternate i) r := by
  let b := A.jump (a ∘ A.label) i
  apply flat_near (q := fun y => q y - b * ell (A.atCentre i).a) _ _ (-b * (A.atCentre i).m)
  · rw [alternate_cross _ _ hn, show ((A.atCentre i).flip hn).centre = i.val from A.centre_at i]
    exact h.second.sub (.const _)
  rw [alternate_cross _ _ hn, show ((A.atCentre i).flip hn).centre = i.val from A.centre_at i]
  filter_upwards [h.right_eq, h.constant a rfl] with y hy he hne
  rw [hy hne, he]
  simp only [b, jump, Function.comp_apply, add_sub_cancel]
  rfl

structure FlatData (F : DiscForm Y) (a : A.Index → ℝ) (H : Y → ℝ)
    (i : level R.π 0) (r : ℝ) : Prop extends LocalData F (a ∘ A.label) H i r where
  left : Flat a H (A.primary i) r
  right : Flat a H (A.alternate i) r

theorem flat_data (hF : ∀ y, DiscForm.SmoothAt B F y) (L : A.Bridge (a ∘ A.label))
    (i : level R.π 0) : ∃ r, FlatData F a L.H i r := by
  have h := (sector_near hF _ (L.data i).primary).and (L.data i).flat_left
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), SectorData F (a ∘ A.label) L.H (A.alternate i) r ∧
      Flat a L.H (A.alternate i) r := by
    by_cases hn : (A.atCentre i).n = 0
    · rw [alternate, dite_eq_right (not_not.mpr hn)]
      exact h
    exact (sector_near hF _ ((L.data i).alternate hn)).and ((L.data i).flat_right hn)
  exact (h.and h').exists.imp fun _ hh => ⟨⟨hh.1.1, hh.2.1⟩, hh.1.2, hh.2.2⟩

end Branches
end ArchimedeanHeightPairing
