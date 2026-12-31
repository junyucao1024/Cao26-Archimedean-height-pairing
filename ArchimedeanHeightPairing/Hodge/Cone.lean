module

public import ArchimedeanHeightPairing.Hodge.Marking
public import ArchimedeanHeightPairing.Hodge.Kahler
import Mathlib.Tactic

/-!
# The Kähler cone and the fibre degree

The marking records degree as the integral of a smooth representative
on a regular fibre. Positivity of this degree follows pointwise by
comparing the two Hermitian forms in a regular parameter.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Hodge

variable [CompactSpace X] [T2Space B] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {F : Fibration E X B} {P : Over E F.π}

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

omit [IsManifold 𝓘(ℂ) ω B] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem positive_density (c : F.Chart b) (G : MetricFibre c.family s) (h : Ω.Positive)
    (x : level c.family.π s) : 0 < Fibre.density c.family (c.restrict Ω) s x := by
  obtain ⟨p,z,hp,rfl,_⟩ := through G x
  obtain ⟨V,hv,hx⟩ := F.kahler.cover (p z).val.val
  have hv' : Restrict.frame c.region V ∈ c.family.frames := mem_image_of_mem _ hv
  have hx' : (p z).val ∈ (Restrict.frame c.region V).domain := hx
  let q := Subtype.val ∘ Subtype.val ∘ p
  have hq : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, E) ω q z :=
    (contMDiff_subtypeVal _).comp _ hp.1
  have hd := param_positive c.family hp hv' hx'
  have hd' : 0 < levi (V.pot ∘ q) z axis / 2 := half_pos hd
  have hn : mfderiv 𝓘(ℂ, Line) 𝓘(ℂ, E) q z axis ≠ 0 := by
    intro he
    have h₁ := MetricForm.param F.kahler.toLocalPotentials hq hv hx axis
    have h₂ := (MetricForm.ambient F.kahler.toLocalPotentials).homogeneous (q z) 0 0
    simp at h₂
    rw [he] at h₁
    exact hd'.ne (h₂.symm.trans h₁)
  have he := Fibre.represents c.family (c.restrict Ω) G p z hp _ hv' hx' axis
  rw [Fibration.Chart.restrict,Form.pullback_apply _ _ hp.1] at he
  have ht : 0 < Ω.pull q z axis := h _ _ hn
  exact pos_of_mul_pos_left (he ▸ ht) (half_pos hd).le

namespace Marking

variable (M : Marking F)

@[expose] def cone := {x : Space | ∃ Ω, Form.Kahler Ω ∧ M.cl Ω = x}

theorem degree_positive [Nonempty B] (h : Ω.Kahler) : 0 < degree (M.cl Ω) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c⟩ := F.chart b
  have hs : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hb : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  obtain ⟨G⟩ := c.family.metric hs hb
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨x⟩ := G.connected.toNonempty
  have hc := Fibre.continuous c.family (c.restrict Ω) G
  have hp := positive_density c G h.2
  rw [← M.integral h.1 c _ hs hb G _ (Fibre.represents c.family _ G)]
  exact integral_pos_of_integrable_nonneg_ne_zero (μ := G.g.volume) hc (Poisson.integrable G.g hc)
    (fun y => (hp y).le) (hp x).ne'

theorem outside [Nonempty B] (a : ℝ) : a • fibre ∉ M.cone := by
  rintro ⟨Ω,h,he⟩
  have hd := M.degree_positive h
  rw [he] at hd
  simp [degree,fibre] at hd

end Marking
end Hodge
end ArchimedeanHeightPairing
