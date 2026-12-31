module

public import ArchimedeanHeightPairing.Fibre.Linear
import Mathlib.Tactic

/-!
# Basic identities for the Archimedean height

Positive definiteness refers to fibrewise restrictions. Adding any
form with zero restriction to all smooth fibres does not change the
height. Linear combinations retain the same domain of definition.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X]

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {D : Degeneration E X 1} {α β γ : Form E X} {h k : ℂ → ℝ} {s : ℂ}

namespace Height

theorem add_left (hh : Height D α β h) (hk : Height D γ β k)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (hγ : FibreTrivial D γ) :
    Height D (α + γ) β (h + k) := by
  refine (height_iff (hα.add hγ) hβ).mpr ?_
  intro s hs ht G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro z b hz hb v hv
  obtain ⟨a, ha⟩ := density_exists G α
  obtain ⟨c, hc⟩ := density_exists G γ
  rw [hz.unique G (ha.add hc), Pi.add_apply, (height_iff hα hβ).mp hh s hs ht G a b ha hb v hv,
    (height_iff hγ hβ).mp hk s hs ht G c b hc hb v hv, Spectral.pair_comm G.g v (a + c),
    pair_add_left _ (ha.smooth G) (hc.smooth G) hv.1.1,
    Spectral.pair_comm _ a v, Spectral.pair_comm _ c v]

theorem add_right (hh : Height D α β h) (hk : Height D α γ k)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (hγ : FibreTrivial D γ) :
    Height D α (β + γ) (h + k) :=
  ((hh.symmetric hα hβ).add_left (hk.symmetric hα hγ) hβ hα hγ).symmetric (hβ.add hγ) hα

theorem scale_left (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) (r : ℝ) : Height D (r • α) β (r • h) := by
  refine (height_iff (hα.smul r) hβ).mpr ?_
  intro s hs ht G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro z b hz hb v hv
  obtain ⟨a, ha⟩ := density_exists G α
  rw [hz.unique G (ha.smul r), Pi.smul_apply, smul_eq_mul,
    (height_iff hα hβ).mp hh s hs ht G a b ha hb v hv, pair_smul_right]

theorem scale_right (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) (r : ℝ) : Height D α (r • β) (r • h) :=
  ((hh.symmetric hα hβ).scale_left hβ hα r).symmetric (hβ.smul r) hα

theorem sub_left (hh : Height D α β h) (hk : Height D γ β k)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (hγ : FibreTrivial D γ) :
    Height D (α - γ) β (h - k) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ k]
  exact hh.add_left (hk.scale_left hγ hβ (-1)) hα hβ (hγ.smul (-1))

theorem sub_right (hh : Height D α β h) (hk : Height D α γ k)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (hγ : FibreTrivial D γ) :
    Height D α (β - γ) (h - k) :=
  ((hh.symmetric hα hβ).sub_left (hk.symmetric hα hγ) hβ hα hγ).symmetric (hβ.sub hγ) hα

theorem positive (hh : Height D α α h) (hα : FibreTrivial D α)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    0 ≤ h s ∧ (h s = 0 ↔ IsDensity α D s 0) := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨a, ha⟩ := density_exists G α
  obtain ⟨u, hu, _⟩ := hα.preferred hs ht G ha
  rw [hh.value hs ht G ha ha hu.1]
  exact ⟨hu.1.nonneg, hu.1.zero_iff.trans ⟨fun he => he ▸ ha, fun h₀ => ha.unique G h₀⟩⟩

theorem cauchy (hh : Height D α β h) (haa : Height D α α k) {l : ℂ → ℝ}
    (hbb : Height D β β l) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : h s ^ 2 ≤ k s * l s := by
  have ht' (r : ℝ) : 0 ≤ k s + r * h s + (r * h s + r * (r * l s)) := by
    have hp := haa.add_right (hh.scale_right hα hβ r) hα hα (hβ.smul r)
    have hq := ((hh.symmetric hα hβ).scale_left hβ hα r).add_right
      ((hbb.scale_right hβ hβ r).scale_left hβ (hβ.smul r) r) (hβ.smul r) hα (hβ.smul r)
    exact ((hp.add_left hq hα (hα.add (hβ.smul r)) (hβ.smul r)).positive
      (hα.add (hβ.smul r)) hs ht).1
  rcases (hbb.positive hβ hs ht).1.eq_or_lt with he|he
  · have hz := (hbb.positive hβ hs ht).2.mp he.symm
    obtain ⟨G⟩ := D.metric hs ht
    let := G.atlas
    let := G.manifold
    let := G.compact
    obtain ⟨a, ha⟩ := density_exists G α
    obtain ⟨u, hu, _⟩ := hα.preferred hs ht G ha
    rw [hh.value hs ht G ha hz hu.1, pair_zero_right, ← he, mul_zero]
    norm_num
  have hh' := ht' (-h s / l s)
  field_simp at hh'
  nlinarith

end Height
end ArchimedeanHeightPairing
