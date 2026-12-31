module

public import ArchimedeanHeightPairing.Vertical.Jump
import Mathlib.Tactic

/-!
# Connectedness of the incidence graph

The diagonal of a crossing chart meets every sufficiently small
nearby fibre. If the components split into two groups with no
crossings between them, their images would have disjoint neighbourhoods
covering a nearby connected fibre, each meeting it.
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

theorem Cross.meets {π : Y → ℂ} (c : Cross B π) {U : Set Y} (hU : U ∈ 𝓝 c.centre) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ y ∈ U, π y = s := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem c.target ((c.param c.zero).continuousAt hU))
  have hm : c.m + c.n ≠ 0 := (Nat.add_pos_left c.pos _).ne'
  filter_upwards [self_mem_nhdsWithin, c.scale_rapid.tendsto.eventually (gt_mem_nhds hr)] with s hs he
  let w := (s / c.a) ^ ((c.m + c.n : ℕ) : ℂ)⁻¹
  have hw : w ^ (c.m + c.n) = s / c.a := Complex.cpow_nat_inv_pow _ hm
  have hn : ‖w‖ = c.scale s := by
    apply (pow_left_inj₀ (norm_nonneg _) (c.scale_pos s).le hm).mp
    rw [← norm_pow, hw, c.scale_pow hs]
  have hh := h (Cross.plane_ball.mpr (show ‖w‖ < r ∧ ‖w‖ < r by rw [hn]; exact ⟨he, he⟩))
  exact ⟨c.e.symm (w, w), hh.2, by
    rw [c.formula _ hh.1, mul_assoc, ← pow_add, hw, mul_div_cancel₀ _ c.unit]⟩

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {a : A.Index → ℝ}

theorem same_value (h : ∀ i, A.jump (a ∘ A.label) i = 0)
    {z z' : A.Point} (he : z.val = z'.val) :
    a (A.label z) = a (A.label z') := by
  let i : level R.π 0 := ⟨z'.val, z'.central⟩
  have hh : ∀ p : A.Point, p.val = i.val → a (A.label p) = a (A.label (A.primary i)) := by
    refine A.over_point i.property (P := fun p => a (A.label p) = a (A.label (A.primary i)))
      rfl (fun hn => ?_)
    have e : A.alternate i = A.second i.val i.property hn := by
      rw [alternate, dite_eq_left (show (A.atCentre i).n ≠ 0 from hn)]
    rw [← e]
    exact sub_eq_zero.mp (h i)
  exact (hh z he).trans (hh z' rfl).symm

theorem graph_connected [T2Space Y] (h : ∀ i, A.jump (a ∘ A.label) i = 0) (j l : A.Index) :
    a j = a l := by
  classical
  by_contra hne
  let K := {k | a k = a j}
  let P := A.label ⁻¹' K
  have hp : IsCompact P := ((isClosed_discrete K).preimage A.label_continuous).isCompact
  have hq : IsCompact Pᶜ := ((isOpen_discrete K).preimage A.label_continuous).isClosed_compl.isCompact
  have hd : Disjoint (Point.val '' P) (Point.val '' Pᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact hz' ((same_value h he).trans hz)
  obtain ⟨U, V, hu, hv, hU, hV, hd'⟩ := SeparatedNhds.of_isCompact_isCompact
    (hp.image Point.continuous_val) (hq.image Point.continuous_val) hd
  have hs := R.eventually_in (hu.union hv) (by
    intro x hx
    by_cases hh : A.first x hx ∈ P
    · exact Or.inl (hU ⟨_, hh, rfl⟩)
    exact Or.inr (hV ⟨_, hh, rfl⟩))
  obtain ⟨z, hz⟩ := A.label_surjective j
  obtain ⟨p, hp'⟩ := A.label_surjective l
  have h₁ : z.cross.centre ∈ U := by
    rw [Point.centre]
    exact hU ⟨z, congrArg a hz, rfl⟩
  have h₂ : p.cross.centre ∈ V := by
    rw [Point.centre]
    exact hV ⟨p, fun hy => hne (hy.symm.trans (congrArg a hp')), rfl⟩
  obtain ⟨s, ha, hs', ⟨x, hx, he⟩, y, hy, hf⟩ :=
    ((admissible_near R.inside).and ((hs.filter_mono nhdsWithin_le_nhds).and
      ((z.cross.meets (hu.mem_nhds h₁)).and (p.cross.meets (hv.mem_nhds h₂))))).exists
  have hc := (R.connected ha.1 ha.2.2).2
  obtain ⟨_, _, hu', hv'⟩ := hc U V hu hv hs' ⟨x, he, hx⟩ ⟨y, hf, hy⟩
  exact disjoint_left.mp hd' hu' hv'

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem Vertical.radical (U : Vertical a) (h : (A.total fun j => a j * A.deg U.γ j) = 0)
    (j l : A.Index) : a j = a l :=
  graph_connected (U.no_jump h) j l

end Branches
end ArchimedeanHeightPairing
