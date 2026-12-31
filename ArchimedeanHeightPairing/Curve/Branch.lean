module

public import ArchimedeanHeightPairing.Curve.Target
import ArchimedeanHeightPairing.LocalGeometry.Reduction.Analytic
import Mathlib.Tactic

/-!
# Analyticity of one branch of a nonconstant curve

There is a local equation around the target point whose zeros belong
to the image and which vanishes along the parametrization near the
chosen source point. Several source points may lie over the same point.
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]
    {f : M → X} {π : X → ℂ} {S : Set X}


variable [T2Space X] [ConnectedSpace M]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem branch_equation (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial) (z : M) (c : Target E (f z)) :
    ∃ G : X → ℂ, (∀ᶠ y in 𝓝 (f z), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω G y) ∧
      (∀ᶠ w in 𝓝 z, G (f w) = 0) ∧ (∀ᶠ y in 𝓝 (f z), G y = 0 → y ∈ range f) := by
  obtain ⟨Q, hq⟩ := nonconstant_coordinate hf hn z c
  let a := chart z z
  let p := f ∘ (chart z).symm
  have hp : p a = f z := congrArg f ((chart z).left_inv (source z))
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p a := (hf _).comp _ (backward (target z))
  have hb : ContDiffAt ℂ ω (Q.q ∘ p) a :=
    (Q.hol.self_of_nhds.comp_of_eq ha hp).contDiffAt
  have h0 : Q.q (p a) = 0 := hp.symm ▸ Q.zero
  obtain ⟨m, e, hm, hs, he, _, hi, h₁, h₂⟩ := ramification_normal_form hb.fst.analyticAt
    (congrArg Prod.fst h0) hq
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  let g := fun w : ℂ => (Q.q (p (e.symm w))).2
  have he0 : e.symm 0 = a := by rw [← he, e.left_inv hs]
  have hg : AnalyticAt ℂ g 0 := hb.snd.analyticAt.comp_of_eq hi he0
  let H := Orbit.equation hm g
  have hh : AnalyticAt ℂ H 0 := Orbit.analytic_equation hm hg
  refine ⟨H ∘ Q.q, ?_, ?_, ?_⟩
  · filter_upwards [Q.hol, Q.tends.eventually hh.eventually_analyticAt] with y hy hy'
    exact hy'.contDiffAt.contMDiffAt.comp y hy
  · apply chart_transfer
    filter_upwards [h₁, e.open_source.eventually_mem hs] with w hw hw'
    have hwg : g (e w) = (Q.q (p w)).2 := by simp [g, e.left_inv hw']
    change H (Q.q (p w)) = 0
    rw [← show (e w ^ m, g (e w)) = Q.q (p w) from Prod.ext hw.symm hwg]
    exact Orbit.zero_of_param hm g _
  · have ht : Tendsto (p ∘ e.symm) (𝓝 0) (𝓝 (f z)) := by
      have hv := ha.continuousAt.comp_of_eq hi.continuousAt he0
      simpa only [Function.comp_apply, he0, hp] using! hv.tendsto
    have hu : ∀ᶠ w in 𝓝 (0 : ℂ), Q.q (p (e.symm w)) = (w ^ m, g w) ∧
        Q.r (Q.q (p (e.symm w))) = p (e.symm w) :=
      (h₂.and (ht.eventually Q.left)).mono fun _ h => ⟨Prod.ext h.1 rfl, h.2⟩
    filter_upwards [Q.tends.eventually (Orbit.param_of_zero hm g hu), Q.left] with y hy hy' hz
    obtain ⟨w, ⟨hw, hw'⟩, hwy⟩ := hy hz
    exact ⟨(chart z).symm (e.symm w), hw'.symm.trans
      ((congrArg Q.r (hw.trans hwy)).trans hy')⟩

end ArchimedeanHeightPairing.Curve
