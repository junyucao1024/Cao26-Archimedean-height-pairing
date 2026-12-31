module

public import ArchimedeanHeightPairing.Surface.Chart
import ArchimedeanHeightPairing.FibreAnalysis.Regular.Box
import Mathlib.Tactic

/-!
# Reduction to two variables

Specialize the monomial charts supplied by embedded resolution to a
surface. At a regular value, translated submersion charts have m = 1,
n = 0. This treats continuity there in the same coordinates.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Cross

private def simple : Ambient 0 1 ≃L[ℂ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 none, z.2 0)
      invFun := fun z => (fun _ => z.1, fun _ => z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        intro z
        apply Prod.ext
        · funext i
          cases i with
          | none => rfl
          | some i => exact Fin.elim0 i
        · funext i
          fin_cases i
          rfl
      right_inv := fun _ => rfl }

private def double : Ambient 1 0 ≃L[ℂ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 none, z.1 (some 0))
      invFun := fun z => (fun i => Option.elim i z.1 fun _ => z.2, fun i => Fin.elim0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        intro z
        apply Prod.ext
        · funext i
          cases i with
          | none => rfl
          | some i => fin_cases i; rfl
        · funext i
          exact Fin.elim0 i
      right_inv := fun _ => rfl }

theorem translate {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (e : OpenPartialHomeomorph Y A) (hx : x ∈ e.source)
    (hf : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, A) ω e e.source)
    (hb : ContMDiffOn 𝓘(ℂ, A) 𝓘(ℂ, B) ω e.symm e.target)
    (L : A ≃L[ℂ] Plane) {a : ℂ} {m n : ℕ} (ha : a ≠ 0) (hm : 0 < m)
    (he : ∀ z ∈ e.target, π (e.symm z) =
      a * ((L z).1 - (L (e x)).1) ^ m * ((L z).2 - (L (e x)).2) ^ n) :
    ∃ c : Cross B π, c.centre = x ∧ c.m = m ∧ c.n = n := by
  let T := L.toHomeomorph.trans (Homeomorph.addRight (-(L (e x))))
  have hT : ContDiff ℂ ω T := L.contDiff.add contDiff_const
  have hS : ContDiff ℂ ω T.symm := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 : T (e x) = 0 := add_neg_cancel _
  have he0 : T.symm 0 = e x := by rw [← h0, T.symm_apply_apply]
  refine ⟨⟨e.transHomeomorph T, show T.symm 0 ∈ e.target by rw [he0]; exact e.map_source hx,
    ?_, ?_, a, m, n, ha, hm, ?_⟩, ?_, rfl, rfl⟩
  · intro y hy
    exact (hT.contDiffAt.contMDiffAt.comp y (hf.contMDiffAt
      (e.open_source.mem_nhds hy))).contMDiffWithinAt
  · intro z hz
    exact ((hb.contMDiffAt (e.open_target.mem_nhds hz)).comp z
      hS.contDiffAt.contMDiffAt).contMDiffWithinAt
  · intro z hz
    have hi : L (T.symm z) - L (e x) = z :=
      (sub_eq_add_neg _ _).trans (T.apply_symm_apply z)
    change π (e.symm (T.symm z)) = _
    rw [he (T.symm z) hz]
    have h₁ : (L (T.symm z)).1 - (L (e x)).1 = z.1 := congrArg Prod.fst hi
    have h₂ : (L (T.symm z)).2 - (L (e x)).2 = z.2 := congrArg Prod.snd hi
    rw [h₁, h₂]
  · change e.symm (T.symm 0) = _
    rw [he0, e.left_inv hx]

theorem of_monomial (h : MonomialAt B 2 π x) : ∃ c : Cross B π, c.centre = x := by
  obtain ⟨p, q, he, e, hx, he0, ht, hf, hb, a, m, ha, hm, h⟩ := h
  rw [← ht] at h
  rcases (show p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨c, hc, _⟩ := translate (π := π) (n := 0) e hx hf hb simple ha (hm none) (by
      intro z hz
      rw [h z hz, Fintype.prod_option, he0, map_zero]
      simp
      exact Or.inl rfl)
    exact ⟨c, hc⟩
  · obtain ⟨c, hc, _⟩ := translate (π := π) (n := m (some 0)) e hx hf hb double ha (hm none) (by
      intro z hz
      rw [h z hz, Fintype.prod_option, he0, map_zero]
      simp [mul_assoc]
      exact Or.inl rfl)
    exact ⟨c, hc⟩

theorem of_regular [IsManifold 𝓘(ℂ, B) ω Y] (D : Degeneration B Y 1)
    {s : ℂ} (hs : s ≠ 0) (hx : D.π x = s) :
    ∃ c : Cross B (fun y => D.π y - s), c.centre = x ∧ c.m = 1 ∧ c.n = 0 := by
  obtain ⟨P, hp⟩ := D.regular x (by rwa [hx])
  let L := (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr toLine.symm.toContinuousLinearEquiv
  refine translate P.chart hp P.forward P.backward L one_ne_zero one_pos ?_
  intro z hz
  have h := P.base _ (P.chart.map_target hz)
  rw [P.chart.right_inv hz] at h
  change D.π (P.chart.symm z) - s =
    1 * (z.1 - (P.chart x).1) ^ (1 : ℕ) * _ ^ (0 : ℕ)
  rw [P.base x hp, hx, ← h, pow_zero, mul_one, pow_one, one_mul]

end Cross
end ArchimedeanHeightPairing
