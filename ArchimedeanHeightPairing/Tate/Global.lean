module

public import ArchimedeanHeightPairing.Tate.Scale
public import ArchimedeanHeightPairing.Primitive.Overlap
import Mathlib.Tactic

/-!
# Globalization over the projective line
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Surface E X} {b : Base} {c : F.Chart b} {α : Form E X} {s : ℂ}


theorem global_trivial (hb : b ∈ F.bad) (ha : FibreTrivial c.family (c.restrict α))
    (hz : ∀ x ∉ c.region, ∀ v, α.eval ⟨x,v⟩ = 0) : F.Trivial α := by
  intro b' d s hs ht μ hμ a h
  obtain ⟨G⟩ := d.family.metric hs ht
  rw [G.topPower_unique hs hμ (volume_top G)]
  by_cases hy : d.x s ∈ c.U
  · have h₀ : d.x s ≠ b' := by
      intro he
      exact hs ((d.right s ht).symm.trans ((congrArg d.z he).trans d.center))
    have h₁ : c.z (d.x s) ≠ 0 := by
      intro he
      exact d.good _ (d.mem s ht) h₀ (((c.eq_zero hy).mp he).symm ▸ hb)
    have h₂ := c.bound _ hy
    obtain ⟨p,hp⟩ := Overlap.compare d c ht h₂ (c.left _ hy).symm
    obtain ⟨G'⟩ := c.family.metric h₁ h₂
    obtain ⟨a',ha'⟩ := density_exists G' (c.restrict α)
    have he := (Overlap.pulls d c p hp α).integral ha' h G G' (continuous_const (y := (1 : ℝ)))
    simpa only [one_mul,ha _ h₁ h₂ _ (volume_top G') a' ha'] using he
  · have hz' : IsDensity (d.restrict α) d.family s 0 := by
      intro q z hq V hv hx v
      rw [Pi.zero_apply,zero_mul,Fibration.Chart.restrict,Form.pullback_apply _ _ hq.1]
      apply hz (q z).val.val
      change F.π (q z).val.val ∉ c.U
      rwa [d.map_base]
    rw [h.unique G hz']
    simp

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The cutoff is chosen on the base, so the new height is the old height
times the square of the cutoff. The extended form is smooth globally. -/
theorem cutoff (c : F.Chart b) (η : Form E c.region) :
    ∃ (α : Form E X) (χ : Base → ℝ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ χ ∧
      (∀ᶠ y in 𝓝 b, χ y = 1) ∧
      (∀ x ∉ c.region, ∀ v, α.eval ⟨x,v⟩ = 0) ∧
      (∀ w, (c.restrict α).eval w = χ (F.π w.proj.val) * η.eval w) ∧
      Scales c.family η (c.restrict α) (χ ∘ c.x) := by
  let : SecondCountableTopology Base := ChartedSpace.secondCountable_of_sigmaCompact ℂ Base
  have hd : Disjoint (c.U : Set Base)ᶜ {b} := by simp [c.here]
  obtain ⟨χ,hχ,hz,ho⟩ := smooth_separation ℂ c.U.isOpen.isClosed_compl isClosed_singleton hd
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (χ ∘ F.π) := hχ.comp (fun x => hol_smooth (F.hol x))
  obtain ⟨y,hy⟩ := (F.connected b).1
  have hy' : F.π y = b := hy
  obtain ⟨α,hα,hout⟩ := extend_weight (U := c.region)
    ⟨y,show F.π y ∈ c.U by rw [hy']; exact c.here⟩ η hf
    (fun x hx => (F.hol x).continuousAt.eventually (hz _ hx))
  refine ⟨α,χ,hχ,ho _ rfl,hout,?_,?_⟩
  · intro w
    rw [Fibration.Chart.restrict,hα]
    rfl
  · intro s _ _ a ha
    rw [Fibration.Chart.restrict,hα]
    convert Form.weight_density _ ha using 1
    funext x
    change χ (c.x s) * a x = χ (F.π x.val.val) * a x
    rw [c.map_base]

variable [SecondCountableTopology X] {n : ℕ} {r R : ℝ}

theorem Family.global_obstruction (A : Family c.family n r R) (hb : b ∈ F.bad) :
    ∃ (η : Form E c.region) (α : Form E X) (χ : Base → ℝ) (h : ℂ → ℝ),
      η.Closed ∧ (∀ᶠ y in 𝓝 b, χ y = 1) ∧
      (∀ w, (c.restrict α).eval w = χ (F.π w.proj.val) * η.eval w) ∧
      (∀ x ∉ c.region, ∀ v, α.eval ⟨x,v⟩ = 0) ∧ F.Trivial α ∧
      (∀ C, IsDegree c.family (c.restrict α) C 0) ∧
      Height c.family (c.restrict α) (c.restrict α) h ∧
      ContinuousOn h (ball 0 1) ∧ IsLogHolderNearZero h ∧ ¬ IsHolderAtZero h := by
  obtain ⟨η,h,_,_,_,hcl,ha,_,hh,_,hc,hl,hn⟩ := A.obstruction
  obtain ⟨α,χ,hχ,ho,hz,hw,hs⟩ := cutoff c η
  have hα := hs.trivial ha
  have hβ := hs.height ha hh
  let g (s : ℂ) := (χ (c.x s)) ^ 2 * h s
  have hg : ContinuousOn g (ball 0 1) :=
    ((hχ.continuous.comp_continuousOn (f := c.x)
      (fun w hw => (c.backward w (mem_ball_zero_iff.mp hw)).continuousAt.continuousWithinAt)).pow
      2).mul hc
  have he : h =ᶠ[𝓝 0] g := by
    have hx := (c.backward 0 (by simp)).continuousAt.tendsto
    rw [c.zero] at hx
    filter_upwards [hx.eventually ho] with s hs'
    simp [g,hs']
  have ht : Extends g 0 := ⟨_,hg,fun _ _ _ => by rw [zero_mul,zero_add]⟩
  exact ⟨η,α,χ,g,hcl,ho,hw,hz,global_trivial hb hα hz,
    (hβ.self_coefficient hα ht).2.mp rfl,hβ,hg,same_modulus he hl hn⟩

end ArchimedeanHeightPairing.Tate
