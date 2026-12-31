module

public import ArchimedeanHeightPairing.AppendixA.Factor
import Mathlib.Tactic

/-!
# Orders on the normalization of a normal-crossings fibre
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.AppendixA

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {H : Y → ℝ}
    {A : Branches B π} {c : Cross B π} {x : Y} {a b : ℝ}


/-- A local expression for a hermitian log norm. The second order is zero
at the smooth points of the support of the special fibre. -/
structure Model (c : Cross B π) (H : Y → ℝ) where
  i : ℕ
  j : ℕ
  off : c.n = 0 → j = 0
  q : Y → ℝ
  smooth : SmoothNear B q c.centre
  eq : ∀ᶠ y in 𝓝 c.centre, π y ≠ 0 →
    H y = q y + i * ell (c.e y).1 + j * ell (c.e y).2

@[expose] def Model.flip (M : Model c H) (h : c.n ≠ 0) : Model (c.flip h) H where
  i := M.j
  j := M.i
  off hn := (c.pos.ne' hn).elim
  q := M.q
  smooth := M.smooth
  eq := M.eq.mono fun _ hy hn => (hy hn).trans (add_right_comm _ _ _)

@[expose] def Slope (π : Y → ℂ) (H : Y → ℝ) (x : Y) (a : ℝ) : Prop :=
  ∃ g : Y → ℝ, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, π y ≠ 0 → H y = g y + a * ell (π y)

theorem Slope.unique (ha : Slope π H x a) (hb : Slope π H x b) (A : Branches B π)
    (hx : π x = 0) (hc : Continuous π) : a = b := by
  let c := A.chart x hx
  let p := fun w : ℂ => c.e.symm (w,w)
  have ht : Tendsto (fun w : ℂ => (w,w)) (𝓝[≠] 0) (𝓝 (0 : Plane)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh : Tendsto p (𝓝[≠] 0) (𝓝 x) := by
    have e : c.e.symm 0 = x := A.centre _ _
    exact ((c.param c.zero).continuousAt.tendsto.comp ht).trans_eq (congrArg _ e)
  have hn : ∀ᶠ w in 𝓝[≠] (0:ℂ), π (p w) ≠ 0 := by
    filter_upwards [ht.eventually c.target,self_mem_nhdsWithin] with w hw hv
    rw [show p w = _ from rfl,c.formula _ hw]
    exact mul_ne_zero (mul_ne_zero c.unit (pow_ne_zero _ hv)) (pow_ne_zero _ hv)
  have hl : Tendsto (π ∘ p) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt.tendsto.comp hh).trans_eq
      (congrArg _ hx),hn⟩
  have hd := ell_tendsto.comp hl
  have lim {r : ℝ} (h : Slope π H x r) :
      Tendsto (fun w => H (p w) / ell (π (p w))) (𝓝[≠] 0) (𝓝 r) := by
    obtain ⟨g,hg,he⟩ := h
    have h₀ := ((hg.tendsto.comp hh).mul hd.inv_tendsto_atBot).add_const r
    rw [mul_zero,zero_add] at h₀
    refine h₀.congr' ?_
    filter_upwards [hn,hh.eventually he,hd.eventually (eventually_lt_atBot 0)] with w hw he' hl'
    have hn' : ell (π (p w)) ≠ 0 := ne_of_lt hl'
    change g (p w) * (ell (π (p w)))⁻¹ + r = H (p w) / ell (π (p w))
    rw [he' hw,add_div,mul_div_cancel_right₀ _ hn',div_eq_mul_inv]
  exact tendsto_nhds_unique (lim ha) (lim hb)

theorem Model.near (M : Model c H) :
    ∀ᶠ x in 𝓝 c.centre, (c.e x).2 ≠ 0 ∨ c.n = 0 → Slope π H x (M.i / (c.m : ℝ)) := by
  let r := M.i / (c.m : ℝ)
  filter_upwards [c.source,M.smooth.nearby,eventually_eventually_nhds.mpr M.eq] with x hx hq he hx'
  let q := fun y => M.q y - r * ell c.a + (M.j - r * c.n) * ell (c.e y).2
  have hh : ContinuousAt q x := by
    rcases hx' with hx'|hn
    · exact (hq.self.continuousAt.sub continuousAt_const).add
        (continuousAt_const.mul (c.smooth_snd hx hx').self.continuousAt)
    simpa only [q,M.off hn,hn,Nat.cast_zero,mul_zero,sub_zero,zero_mul,add_zero]
      using (show ContinuousAt (fun y => M.q y - r * ell c.a) x from
        hq.self.continuousAt.sub continuousAt_const)
  refine ⟨q,hh,?_⟩
  filter_upwards [he,c.e.open_source.eventually_mem hx] with y hy hm hn
  have h : r * c.m = M.i := div_mul_cancel₀ _ (by exact_mod_cast c.pos.ne')
  change H y = q y + r * ell (π y)
  rw [hy hn,c.log_eq hm hn]
  unfold q
  linear_combination -ell (c.e y).1 * h

theorem Model.equal (M N : Model c H) (A : Branches B π) (hc : Continuous π) :
    M.i = N.i := by
  have ht := (c.left_hol c.zero).continuousAt.tendsto
  obtain ⟨w,⟨hw,h₁,h₂⟩,hn⟩ :=
    (((ht.eventually M.near).and ((ht.eventually N.near).and c.left_near)).filter_mono
      (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)) |>.and self_mem_nhdsWithin).exists
  have hs : (c.e (c.left w)).2 ≠ 0 := by rw [c.left_chart h₂]; exact hn
  have he := (hw (Or.inl hs)).unique (h₁ (Or.inl hs)) A (c.left_base h₂) hc
  exact_mod_cast (div_left_inj₀ (by exact_mod_cast c.pos.ne' : (c.m:ℝ) ≠ 0)).mp he

end ArchimedeanHeightPairing.AppendixA
