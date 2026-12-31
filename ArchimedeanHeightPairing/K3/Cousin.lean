module

public import ArchimedeanHeightPairing.K3.Pluri
import Mathlib.Tactic

/-!
# The common holomorphic correction on a compact Kähler surface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex ContinuousAlternatingMap Elliptic.Two
open ArchimedeanHeightPairing.FibreAnalysis.Fibre

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℂ,V) ω M]
    {x y : M} {z : V} {G : M → M → ℂ}


@[expose] def NoForms (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  ∀ (A : Differential E X) (x : X), A.Vanishes x

/-- A single global function corrects all smooth local representatives with
holomorphic differences. This suffices on every point-neighborhood cover. -/
@[expose] def Cousin (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  ∀ G : X → X → ℂ, (∀ x, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (G x) y ∧
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (G y - G x) y) →
    ∃ u : X → ℂ, ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (G x - u) x

theorem holomorphic (h : Compatible G) (hg : Pluriharmonic G) (hn : NoForms V M)
    (x : M) : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ) ω (G x) x := by
  let e := chartAt V x
  have hx : x ∈ e.source := mem_chart_source V x
  have hz := e.map_source hx
  have hi := h.agrees (inv_hol hz)
  rw [e.left_inv hx] at hi
  have hd : ∀ᶠ w in 𝓝 (e x), DifferentiableAt ℂ (G x ∘ e.symm) w := by
    filter_upwards [hi,h.regular_chart x,e.open_target.eventually_mem hz] with w hw hu hv
    apply complex_of_CR (hu.differentiableAt (by simp))
    intro v
    have he : form G e.symm w = 0 := hn (h.differential hg) _ V rfl (inv_hol hv)
    rw [← linear_re,← hw,he]
    rfl
  obtain ⟨U,hU,ho,hm⟩ := _root_.eventually_nhds_iff.mp hd
  have hh : DifferentiableOn ℂ (G x ∘ e.symm) U :=
    fun w hw => (hU w hw).differentiableWithinAt
  have ha := hh.analyticAt_of_finiteDimensional (ho.mem_nhds hm)
  apply contMDiffAt_iff_source.mpr
  exact ha.contDiffAt.contMDiffAt.contMDiffWithinAt

theorem euclidean_cousin [T2Space M] [CompactSpace M] (ω₀ : KahlerForm 2 M)
    (hn : NoForms V M) : Cousin V M := by
  intro G h
  obtain ⟨u,hu,hp⟩ := Compatible.correct h ω₀
  exact ⟨u,holomorphic (Compatible.sub_global h hu) hp hn⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
    {S : Elliptic.Symplectic E M}

namespace Change

variable (h : S.Adapted)
include h

omit [IsManifold 𝓘(ℂ,V) ω M] [IsManifold 𝓘(ℂ,E) ω M] in
theorem forward : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,V) ω (@id M) :=
  fun x => contMDiffAt_iff_target.mpr ⟨continuousAt_id,h.hol x⟩

omit [IsManifold 𝓘(ℂ,V) ω M] [IsManifold 𝓘(ℂ,E) ω M] in
theorem backward : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,E) ω (@id M) :=
  fun x => contMDiffAt_iff_source.mpr (h.inv x).contMDiffWithinAt

omit [IsManifold 𝓘(ℂ,V) ω M] [IsManifold 𝓘(ℂ,E) ω M] in
theorem transfer (hn : NoForms E M) : NoForms V M := by
  intro A x
  let A' : Differential E M :=
    { pull := A.pull
      congr := A.congr
      analytic := fun hp => A.analytic ((forward h _).comp _ hp)
      chain := fun hq hp => A.chain hq ((forward h _).comp _ hp) }
  intro B _ _ _ p z he hp
  exact hn A' x B he ((backward h _).comp z hp)

theorem cousin [T2Space M] [CompactSpace M] {Ω : Form E M} (hΩ : Ω.Kahler)
    (hn : NoForms E M) : Cousin E M := by
  obtain ⟨ω₀,_⟩ := h.metric hΩ
  intro G hG
  have hc : Compatible G := by
    intro x
    filter_upwards [hG x] with y hy
    exact ⟨hy.1.comp y (hol_smooth (backward h y)),hy.2.comp y (backward h y)⟩
  obtain ⟨u,hu⟩ := euclidean_cousin ω₀ (transfer h hn) G hc
  exact ⟨u,fun x => (hu x).comp x (forward h x)⟩

end Change

theorem cousin {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ω X] [T2Space X] [CompactSpace X] {Ω : Form E X}
    (S : Elliptic.Symplectic E X) (hΩ : Ω.Kahler) (hn : NoForms E X) : Cousin E X := by
  obtain ⟨_,_,h⟩ := S.atlas
  exact Change.cousin h hΩ hn

end ArchimedeanHeightPairing.K3
