module

public import ArchimedeanHeightPairing.BaseChange.Pullback
import Mathlib.Tactic

/-!
# Power base change

The only properties of a semistable reduction needed for functoriality
are the power map on the base, the bijection of smooth fibres and the
local analytic inverses away from the central level.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {D' : Degeneration B Y 1}

structure PowerChange (D : Degeneration E X 1) (D' : Degeneration B Y 1) (d : ℕ) where
  pos : 0 < d
  f : X → Y
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, B) ω f
  base : ∀ x, D'.π (f x) = D.π x ^ d
  bij : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → BijOn f (level D.π s) (level D'.π (s ^ d))
  inverse : ∀ x, D.π x ≠ 0 → ∃ v : Y → X,
    ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω v (f x) ∧ v ∘ f =ᶠ[𝓝 x] id

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, B) ω Y]
    [T2Space X] [T2Space Y] {d : ℕ}

namespace PowerChange

variable (p : PowerChange D D' d)

omit [IsManifold 𝓘(ℂ, B) ω Y] in
theorem chart (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∃ e : FibreMap D D' s (s ^ d), ∀ x, (e.e x).val = p.f x.val := by
  let f : level D.π s → level D'.π (s ^ d) := fun x => ⟨_, (p.bij _ hs ht).mapsTo x.property⟩
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext ((p.bij _ hs ht).injOn x.property y.property
      (congrArg Subtype.val h)), fun z => ?_⟩
    obtain ⟨x, hx, he⟩ := (p.bij _ hs ht).surjOn z.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  obtain ⟨G⟩ := D.metric hs ht
  let := G.compact
  have hc : Continuous (Equiv.ofBijective f hb) :=
    (p.hol.continuous.comp continuous_subtypeVal).subtype_mk _
  let e := hc.homeoOfEquivCompactToT2
  refine ⟨⟨e, ?_⟩, fun _ => rfl⟩
  rintro q z ⟨hq, r, hr, he⟩
  refine ⟨(p.hol _).comp _ hq, ?_⟩
  obtain ⟨v, hv, hi⟩ := p.inverse (q z).val (by rw [show D.π (q z).val = s from (q z).property]; exact hs)
  have hv' : v (p.f (q z).val) = (q z).val := hi.eq_of_nhds
  refine ⟨r ∘ v, hr.comp_of_eq hv hv', ?_⟩
  filter_upwards [hq.continuousAt.eventually hi, he] with w hw hw'
  exact (congrArg r hw).trans hw'

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {α β : Form B Y} {h : ℂ → ℝ}

theorem trivial (ha : FibreTrivial D' α) : FibreTrivial D (Form.pullback p.hol α) := by
  apply FibreTrivial.of_potential
  intro s hs ht G
  have hz := pow_ne_zero d hs
  have hr : ‖s ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht p.pos.ne'
  obtain ⟨G'⟩ := D'.metric hz hr
  obtain ⟨a, ha'⟩ := density_exists G' α
  obtain ⟨b, hb⟩ := density_exists G (Form.pullback p.hol α)
  obtain ⟨u, hu, _⟩ := ha.preferred hz hr G' ha'
  obtain ⟨e, he⟩ := p.chart hs ht
  exact ⟨_, _, hb, (e.pulls p.hol he α).potential ha' hb G G' hu.1⟩

theorem height (ha : FibreTrivial D' α) (hb : FibreTrivial D' β) (hh : Height D' α β h) :
    Height D (Form.pullback p.hol α) (Form.pullback p.hol β) (fun s => h (s ^ d)) := by
  refine (height_iff (p.trivial ha) (p.trivial hb)).mpr ?_
  intro s hs ht G
  have hz := pow_ne_zero d hs
  have hr : ‖s ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht p.pos.ne'
  obtain ⟨G'⟩ := D'.metric hz hr
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G'.atlas
  let := G'.manifold
  let := G'.compact
  dsimp only
  intro a b ha' hb' v hv
  obtain ⟨a', ha''⟩ := density_exists G' α
  obtain ⟨b', hb''⟩ := density_exists G' β
  obtain ⟨u, hu, _⟩ := ha.preferred hz hr G' ha''
  obtain ⟨e, he⟩ := p.chart hs ht
  have hp := (e.pulls p.hol he α).potential ha'' ha' G G' hu.1
  exact (hh.value hz hr G' ha'' hb'' hu.1).trans <|
    ((e.pulls p.hol he β).integral hb'' hb' G G' hu.1.smooth.continuous).symm.trans
      (hp.symmetry hv.1)

end PowerChange
end ArchimedeanHeightPairing
