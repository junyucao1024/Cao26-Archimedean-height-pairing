module

public import ArchimedeanHeightPairing.Pairing.Continuity
public import ArchimedeanHeightPairing.Fibre.Weight
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-!
# Checking the scope of the boundedness assertion

In every family satisfying the hypotheses, an exact form gives a
self-pairing which vanishes near zero and is essentially unbounded on
the open punctured disc. All the growth comes from the outer boundary.
This test explains the local statement of Height.removable_iff.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff
open ArchimedeanHeightPairing.FibreAnalysis.Spectral

namespace ArchimedeanHeightPairing.Boundary

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] {D : Degeneration E X 1} {s : ℂ}

private def depth (s : ℂ) := (1 - ‖s‖)⁻¹

private theorem slice (n : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ depth s = n + 3 := by
  let r : ℝ := (n:ℝ) + 3
  have hr : 1 < r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr' : 0 < r := one_pos.trans hr
  have hp : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  refine ⟨((1-r⁻¹:ℝ) : ℂ), by exact_mod_cast hp.ne', ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact sub_lt_self _ (inv_pos.mpr hr')
  rw [depth, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, sub_sub_cancel, inv_inv]

private theorem depth_cont {s : ℂ} (hs : ‖s‖ < 1) : ContinuousAt depth s :=
  (continuousAt_const.sub continuousAt_id.norm).inv₀ (sub_ne_zero.mpr hs.ne')

private def strip (D : Degeneration E X 1) (n : ℕ) :=
  {x : X | (n:ℝ) + 2 < depth (D.π x) ∧ depth (D.π x) < n + 4}

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
private theorem depth_map (D : Degeneration E X 1) : Continuous (depth ∘ D.π) :=
  continuous_iff_continuousAt.mpr fun x =>
    (depth_cont (D.disc x)).comp D.holomorphic.continuous.continuousAt

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
private theorem finite_strips (D : Degeneration E X 1) : LocallyFinite (strip D) := by
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt (depth (D.π x))
  refine ⟨{y | depth (D.π y) < N}, (depth_map D).continuousAt (gt_mem_nhds hN),
    (Set.finite_Iio N).subset ?_⟩
  rintro n ⟨y,hy,hy'⟩
  have h : (n:ℝ) < N := lt_trans ((lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 2)).trans hy.1) hy'
  exact_mod_cast h

private theorem distinct (hs : s ≠ 0) (ht : ‖s‖ < 1) (D : Degeneration E X 1) :
    ∃ p q : level D.π s, p ≠ q := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  obtain ⟨x,hx⟩ := (D.connected s ht).1
  let p : level D.π s := ⟨x,hx⟩
  let e := chartAt Line p
  have hp : p ∈ e.source := mem_chart_source _ _
  have h : e.target ∈ 𝓝[≠] (e p) :=
    nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨y,hy,hne⟩ := (show ∀ᶠ y in 𝓝[≠] (e p), y ∈ e.target ∧ y ≠ e p from
    Filter.inter_mem h self_mem_nhdsWithin).exists
  exact ⟨p,e.symm y,fun he => hne ((e.right_inv hy).symm.trans (congrArg e he.symm))⟩

variable [SecondCountableTopology X]

private theorem bump (D : Degeneration E X 1) (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (n : ℕ) (hn : depth s = n + 3) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ Function.support f ⊆ strip D n ∧
      ∃ p q : level D.π s, f p.val ≠ f q.val := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : SigmaCompactSpace X := inferInstance
  let : IsManifold 𝓘(ℝ, E) ∞ X :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω X)).of_le (by simp)
  obtain ⟨p,q,hpq⟩ := distinct hs ht D
  have hp : p.val ∈ strip D n := by
    change (n:ℝ)+2 < depth (D.π p.val) ∧ depth (D.π p.val) < n+4
    rw [show D.π p.val = s from p.property,hn]
    constructor <;> linarith
  have ho : IsOpen (strip D n) := isOpen_Ioo.preimage (depth_map D)
  let S := (strip D n)ᶜ ∪ {q.val}
  have he : p.val ∉ S := by
    rintro (h|h)
    · exact h hp
    exact hpq (Subtype.ext h)
  obtain ⟨f,hz,hp',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E) (n := ⊤)
    (ho.isClosed_compl.union (isClosed_singleton (X := X) (x := q.val)))
    (isClosed_singleton (X := X) (x := p.val)) (disjoint_singleton_right.mpr he)
  have h0 (x : X) (hx : x ∈ S) : f x = 0 :=
    (hz.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  refine ⟨f,f.contMDiff,fun x hx => by_contra fun h => hx (h0 x (Or.inl h)),p,q,?_⟩
  rw [h0 _ (Or.inr rfl), (hp'.filter_mono (nhds_le_nhdsSet (mem_singleton p.val))).self_of_nhds]
  exact one_ne_zero
variable [MeasurableSpace X] [BorelSpace X] {f g : X → ℝ} {h k : ℂ → ℝ}

omit [SecondCountableTopology X] in
private theorem exact_form (D : Degeneration E X 1)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) : FibreTrivial D (Form.dd hf) := by
  apply FibreTrivial.of_potential
  intro t _ _ G
  exact ⟨_,_,Fibre.represents D (Form.dd hf) G, Form.dd_restriction hf G⟩

omit [SecondCountableTopology X] in
private theorem scalar {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ g}
    (hh : Height D (Form.dd hf) (Form.dd hf) h) (hk : Height D (Form.dd hg) (Form.dd hg) k)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) (a : ℝ)
    (he : ∀ x : level D.π s, f x.val = a * g x.val) : h s = a^2 * k s := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hu := Form.dd_restriction hf G
  have hv := Form.dd_restriction hg G
  have h₁ := Fibre.represents D (Form.dd hf) G
  have h₂ := Fibre.represents D (Form.dd hg) G
  have he' : f ∘ (Subtype.val : level D.π s → X) = a • (g ∘ Subtype.val) := funext he
  rw [hh.value hs ht G h₁ h₁ hu, hk.value hs ht G h₂ h₂ hv,
    he',pair_smul_left, hv.symmetry hu,he',pair_smul_left,pow_two,mul_assoc]

omit [SecondCountableTopology X] in
private theorem pos {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    (hh : Height D (Form.dd hf) (Form.dd hf) h)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) (p q : level D.π s) (hne : f p.val ≠ f q.val) :
    0 < h s := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hu := Form.dd_restriction hf G
  have ha := Fibre.represents D (Form.dd hf) G
  rw [hh.value hs ht G ha ha hu]
  refine lt_of_le_of_ne hu.nonneg fun he => ?_
  have hz := hu.zero_iff.mp he.symm
  have hv := hu.smul 0
  rw [zero_smul, zero_smul] at hv
  rw [hz] at hu
  obtain ⟨c,hc⟩ := hu.constant hv
  exact hne (by simpa only [Function.comp_apply, Pi.zero_apply, sub_zero] using
    (hc p).trans (hc q).symm)

private theorem unit_test (D : Degeneration E X 1) (n : ℕ) :
    ∃ (s : ℂ) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (h : ℂ → ℝ),
      s ≠ 0 ∧ ‖s‖ < 1 ∧ depth s = n + 3 ∧ Function.support f ⊆ strip D n ∧
      Height D (Form.dd hf) (Form.dd hf) h ∧ 0 < h s := by
  obtain ⟨s,hs,ht,he⟩ := slice n
  obtain ⟨f,hf,hu,p,q,hne⟩ := bump D hs ht n he
  obtain ⟨h,hh⟩ := height_exists (α := Form.dd hf) (exact_form D hf)
  exact ⟨s,f,hf,h,hs,ht,he,hu,hh,pos hh hs ht p q hne⟩

omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ,E) ω X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] in
private theorem assemble (D : Degeneration E X 1) (s : ℕ → ℂ)
    (hs : ∀ n, depth (s n) = n + 3) (u : ℕ → X → ℝ)
    (hu : ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (u n))
    (hv : ∀ n, Function.support (u n) ⊆ strip D n) (c : ℕ → ℝ) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f ∧
      (∀ n, ∀ x : level D.π (s n), f x.val = c n * u n x.val) ∧
      ∀ t, depth t < 2 → ∀ x : level D.π t, f x.val = 0 := by
  let v (n : ℕ) := c n • u n
  have hsub (n : ℕ) : Function.support (v n) ⊆ strip D n := by
    intro x hx
    apply hv n
    exact fun he => hx (by simp [v, show u n x = 0 from he])
  have hw (n : ℕ) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (v n) :=
    (contMDiff_const (c := c n)).mul (hu n)
  refine ⟨fun x => ∑ᶠ n, v n x,contMDiff_finsum hw
    ((finite_strips D).subset hsub),?_,?_⟩
  · intro n x
    refine (finsum_eq_single _ n ?_).trans rfl
    intro m hmn
    by_contra h
    obtain ⟨hl,hr⟩ := hsub m h
    rw [show D.π x.val = s n from x.property,hs] at hl hr
    rcases hmn.lt_or_gt with h' | h'
    · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast h'
      linarith
    have : (n:ℝ) + 1 ≤ m := by exact_mod_cast h'
    linarith
  intro t ht x
  have hz (n) : v n x.val = 0 := by
    by_contra h
    have hh := (hsub n h).1
    rw [show D.π x.val = t from x.property] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simp [hz]

private theorem not_mem (h : ℂ → ℝ) (hc : ∀ s, s ≠ 0 → ‖s‖ < 1 → ContinuousAt h s)
    (hu : ∀ C : ℝ, ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ C < h s) :
    ¬ MemLp h ⊤ (volume.restrict {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1}) := by
  intro hh
  let U := {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1}
  have ho : IsOpen U :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  let C := lpNorm h ⊤ (volume.restrict U)
  obtain ⟨s,hs,ht,he⟩ := hu C
  have hn : {t : ℂ | t ∈ U ∧ C < h t} ∈ 𝓝 s :=
    inter_mem (ho.mem_nhds ⟨hs,ht⟩) ((hc s hs ht) (lt_mem_nhds he))
  have hb : ∀ᵐ t ∂volume, t ∈ U → ‖h t‖ ≤ C :=
    (ae_restrict_iff' ho.measurableSet).mp (ae_le_lpNorm_exponent_top hh)
  apply (Measure.measure_pos_of_mem_nhds volume hn).ne'
  apply measure_mono_null _ (ae_iff.mp hb)
  intro t h' hh'
  exact (not_le.mpr h'.2) ((le_abs_self _).trans (hh' h'.1))

/-- The global L-infinity equivalence would fail even for an exact form.
The example works in every degeneration in the statement. -/
theorem outer_boundary (D : Degeneration E X 1) :
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (h : ℂ → ℝ),
      FibreTrivial D (Form.dd hf) ∧ Height D (Form.dd hf) (Form.dd hf) h ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), h s = 0) ∧ Extends h 0 ∧
      ¬ MemLp h ⊤ (volume.restrict {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1}) := by
  choose s u hu k hs ht he hsub hk hp using unit_test D
  let c (n : ℕ) := Real.sqrt (((n:ℝ)+1) / k n (s n))
  obtain ⟨f,hf,h1,h2⟩ := assemble D s he u hu hsub c
  have hα := exact_form D hf
  obtain ⟨h,hh⟩ := height_exists (α := Form.dd hf) hα
  have hz : ∀ᶠ t in 𝓝[≠] (0 : ℂ), h t = 0 := by
    have hb := depth_cont (s := 0) (by simp)
    have hd : depth 0 < 2 := by norm_num [depth]
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hb (gt_mem_nhds hd)),
      eventually_nhdsWithin_of_eventually_nhds
        (continuousAt_id.norm (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))] with t hn hlt ht'
    have hw := scalar hh hh hn ht' 0 (fun x => by rw [h2 t hlt x,zero_mul])
    simpa using hw
  refine ⟨f,hf,h,hα,hh,hz,(hh.removable_iff hα hα).mpr
    ⟨0,hz.mono fun _ hz => by rw [hz,abs_zero]⟩,not_mem h (fun _ => hh.regular hα hα) ?_⟩
  intro C
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨s n,hs n,ht n,?_⟩
  rw [scalar hh (hk n) (hs n) (ht n) (c n) (h1 n)]
  have hk' := hp n
  dsimp only [c]
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hk'.ne']
  linarith

#print axioms ArchimedeanHeightPairing.Boundary.outer_boundary

end ArchimedeanHeightPairing.Boundary
