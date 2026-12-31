module

public import ArchimedeanHeightPairing.Tate.Logarithm
public import ArchimedeanHeightPairing.SemiFlat.Dynamical
import Mathlib.Tactic

/-!
# From a relative multiplicative quotient to a marked period patch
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

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


/-- The regular-fibre requirements of the multiplicative construction.
The local isomorphism condition is on the two-dimensional spaces. -/
structure QuotientAt (F : Surface E X) (p : Plane → X) (s q : ℂ) : Prop where
  small : ‖q‖ < 1
  base : ∀ z : ℂ, z ≠ 0 → F.π (p (s,z)) = (s : Base)
  localIso : ∀ z : ℂ, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p (s,z)
  onto : ∀ x, F.π x = (s : Base) → ∃ z : ℂ, z ≠ 0 ∧ p (s,z) = x
  deck : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (p (s,z) = p (s,w) ↔ ∃ k : ℤ, q ^ k * z = w)

variable {p : Plane → X} {τ Q : ℂ → ℂ} {U : Set ℂ} {q : ℂ}

omit [IsManifold 𝓘(ℂ,E) ω X]

theorem Cusp.regular (A : Cusp F n ε ψ) (hs : s ∈ puncturedDisk ε) :
    QuotientAt F A.p s (s^n * ψ s) :=
  ⟨A.small s hs,A.base _ hs.1,A.localIso _ hs.1,A.onto _ hs,A.deck _ hs⟩

theorem QuotientAt.inverse (h : QuotientAt F p s q) (z : ℂ) :
    ∃ g : X → Plane, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω g ((p ∘ cylinder) (s,z)) ∧
      g ∘ p ∘ cylinder =ᶠ[𝓝 (s,z)] id ∧
      (p ∘ cylinder) ∘ g =ᶠ[𝓝 ((p ∘ cylinder) (s,z))] id := by
  obtain ⟨f,hf,hl,hr⟩ := cylinder_inverse (s,z)
  have hi := h.localIso _ (nome_ne z)
  have he : hi.localInverse (p (cylinder (s,z))) = cylinder (s,z) :=
    hi.localInverse_left_inv hi.localInverse_mem_target
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Plane) ω hi.localInverse (p (cylinder (s,z))) :=
    hi.contMDiffAt_localInverse
  refine ⟨f ∘ hi.localInverse,hf.contMDiffAt.comp_of_eq hg he,?_,?_⟩
  · filter_upwards [hl,(hol_cylinder (s,z)).continuousAt.eventually
      (hi.localInverse.open_target.eventually_mem hi.localInverse_mem_target)] with y hy hm
    simp only [Function.comp_apply,hi.localInverse_left_inv hm]
    exact hy
  have ht := hg.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually hr,hi.localInverse_open_source.eventually_mem
    hi.localInverse_mem_source] with y hy hm
  exact (congrArg p hy).trans (hi.localInverse_right_inv hm)

@[expose] def patch (ho : IsOpen U) (hu : U ⊆ locus F) (ha : AnalyticOnNhd ℂ τ U)
    (hq : ∀ s ∈ U, QuotientAt F p s (nome (τ s))) : Patch F where
  U := U
  isOpen := ho
  regular := fun _ hs => hu hs
  τ := τ
  analytic := ha
  upper := fun s hs => (nome_upper _).mp (hq s hs).small
  p := p ∘ cylinder
  hol := fun s hs z => ((hq s hs).localIso _ (nome_ne z)).contMDiffAt.comp
    (s,z) (hol_cylinder (s,z)).contMDiffAt
  base := fun s hs z => (hq s hs).base _ (nome_ne z)
  onto := by
    intro s hs x hx
    obtain ⟨z,hz,rfl⟩ := (hq _ hs).onto x hx
    exact ⟨Function.Periodic.invQParam 1 z,
      congrArg (fun t => p (s,t)) (Function.Periodic.qParam_right_inv one_ne_zero hz)⟩
  periods := fun s hs z w =>
    ((hq s hs).deck _ _ (nome_ne z) (nome_ne w)).trans (nome_lattice (τ s) z w)
  localInverse := fun s hs z => (hq s hs).inverse z

theorem patch_near (hs : s ∈ locus F) (ha : AnalyticAt ℂ Q s) (hn : Q s ≠ 0)
    (hq : ∀ᶠ w in 𝓝 s, QuotientAt F p w (Q w)) :
    ∃ C : Patch F, s ∈ C.U ∧ C.p = p ∘ cylinder ∧ ∀ w ∈ C.U, Q w = nome (C.τ w) := by
  obtain ⟨τ,hτ⟩ := branch ha hn
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp (hτ.and (hq.and ((open_locus F).eventually_mem hs)))
  exact ⟨patch (p := p) (τ := τ) (F := F) ho (fun _ hw => (hU hw).2.2)
    (fun _ hw => (hU hw).1.1) (fun _ hw => (hU hw).1.2 ▸ (hU hw).2.1),
    hu,rfl,fun _ hw => (hU hw).1.2⟩

theorem patch_motion (hs : s ∈ locus F) (ha : AnalyticAt ℂ Q s) (hn : Q s ≠ 0)
    (hq : ∀ᶠ w in 𝓝 s, QuotientAt F p w (Q w)) (hm : AnalyticAt ℂ μ s) (hm' : μ s ≠ 0)
    (hp : ∀ᶠ w in 𝓝 s, ∀ z : ℂ, z ≠ 0 → P.e (p (w,z)) = p (w,μ w * z)) :
    ∃ (C : Patch F) (t : ℂ → ℂ), s ∈ C.U ∧ C.Translation P t ∧
      ∀ᶠ w in 𝓝 s, Q w = nome (C.τ w) ∧ μ w = nome (t w) := by
  obtain ⟨τ,hτ⟩ := branch ha hn
  obtain ⟨t,ht⟩ := branch hm hm'
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp (hτ.and (hq.and (ht.and
    (hp.and ((open_locus F).eventually_mem hs)))))
  let C := patch (p := p) (τ := τ) (F := F) ho (fun _ hw => (hU hw).2.2.2.2)
    (fun _ hw => (hU hw).1.1) (fun _ hw => (hU hw).1.2 ▸ (hU hw).2.1)
  refine ⟨C,t,hu,⟨fun _ hw => (hU hw).2.2.1.1,?_⟩,?_⟩
  · intro w hw z
    change P.e (p (w,nome z)) = p (w,nome (z + t w))
    rw [(hU hw).2.2.2.1 _ (nome_ne z),nome_add,← (hU hw).2.2.1.2,mul_comm]
  exact (hτ.and ht).mono fun _ hw => ⟨hw.1.2,hw.2.2⟩

theorem Cusp.motion (A : Cusp F n ε ψ) (hm : IsHolomorphicUnitOn (openDisk ε) μ)
    (h₀ : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹)
    (hp : ∀ s ∈ puncturedDisk ε, ∀ z : ℂ, z ≠ 0 → P.e (A.p (s,z)) = A.p (s,μ s * z)) :
    ∃ δ : ℝ, δ ≤ ε ∧ SemiFlat.Motion P n 1 δ μ ψ := by
  obtain ⟨δ,hd,hg,ht⟩ := A.select (r := 1) (R := 2) one_pos one_lt_two
  have he : δ ≤ ε := by
    by_contra! h
    have := (ht ε (by rw [openDisk,mem_ball_zero_iff,Complex.norm_real,
      Real.norm_of_nonneg A.pos.le]; exact h)).1
    rw [openDisk,mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg A.pos.le] at this
    exact lt_irrefl _ this
  have hi := openDisk_mono he
  have hj := puncturedDisk_mono he
  refine ⟨δ,he,A.order,le_rfl,hd,⟨hm.1.mono hi,fun _ hs => hm.2 _ (hi hs)⟩,
    ⟨A.unit.1.mono hi,fun _ hs => A.unit.2 _ (hi hs)⟩,h₀,
    fun s hs => ⟨norm_pos_iff.mpr (A.nz (hj hs)),A.small s (hj hs)⟩,?_⟩
  intro s hs
  have hu := (isOpen_ball.sdiff isClosed_singleton).eventually_mem (hj hs)
  have ho : IsOpen (openDisk ε) := isOpen_ball
  have ha : AnalyticAt ℂ (fun w => w ^ n * ψ w) s :=
    (analyticAt_id.pow n).mul (A.unit.1.analyticOnNhd ho s (hj hs).1)
  obtain ⟨C,t,hsC,hC,heq⟩ := patch_motion (F := F) (P := P) (p := A.p) (μ := μ)
    (hg s hs) ha (A.nz (hj hs)) (hu.mono fun _ hw => A.regular hw)
    (hm.1.analyticOnNhd ho s (hj hs).1) (hm.2 _ (hj hs).1) (hu.mono hp)
  refine ⟨C,t,hsC,by simpa using hC,?_⟩
  simpa only [nome_eq] using heq

end ArchimedeanHeightPairing.Tate
