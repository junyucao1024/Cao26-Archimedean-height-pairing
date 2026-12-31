module

public import ArchimedeanHeightPairing.Period.Invariant
import Mathlib.Tactic

/-!
# A single-valued holomorphic period on the regular affine line

Gluing uses the actual affine change of charts. The common zero set
of the detected coefficients is open and closed, so a single choice
of linear functional suffices on the entire base.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

variable (S : Symplectic E X) (χ : Detector)

structure Atlas (P : Over E F.π) where
  c : ℂ → Patch F
  a : ℂ → ℝ
  b : ℂ → ℝ
  mem : ∀ s ∈ locus F, s ∈ (c s).U
  fixed : ∀ s ∈ locus F, (c s).FixedBetti P (a s) (b s)

namespace Atlas

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem exists_atlas (h : locus F ⊆ Patch.stationary P) : Nonempty (Atlas P) := by
  obtain ⟨s,hs⟩ := (connected_locus F).1
  obtain ⟨C,a,b,_⟩ := h hs
  have he (r : ℂ) : ∃ D : Patch F, ∃ u v : ℝ, r ∈ locus F →
      r ∈ D.U ∧ D.FixedBetti P u v := by
    by_cases hr : r ∈ locus F
    · obtain ⟨D,u,v,h₁,h₂⟩ := h hr
      exact ⟨D,u,v,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨C,a,b,fun e => (hr e).elim⟩
  choose c u v hc using he
  exact ⟨⟨c,u,v,fun r hr => (hc _ hr).1,fun r hr => (hc _ hr).2⟩⟩

variable (A : Atlas P)

@[expose] def p (s : ℂ) := S.period χ (A.c s) (A.a s) (A.b s) s
@[expose] def area (s : ℂ) := S.covolume (A.c s) s
@[expose] def height (s : ℂ) := A.area S s / ‖A.p S χ s‖^2

variable [T2Space X]

theorem local_p (hs : s ∈ locus F) (hw : w ∈ (A.c s).U) :
    A.p S χ w = S.period χ (A.c s) (A.a s) (A.b s) w := by
  have h : w ∈ locus F := (A.c s).regular _ hw
  exact S.period_eq χ (A.mem _ h) hw (A.fixed _ h _ (A.mem _ h)) (A.fixed _ hs _ hw)

theorem local_area (hs : s ∈ C.U) : A.area S s = S.covolume C s :=
  S.area_eq (A.mem s (C.regular _ hs)) hs

theorem hol : AnalyticOnNhd ℂ (A.p S χ) (locus F) := by
  intro s hs
  have hm := A.mem s hs
  apply (S.hol_period χ hm (A.a s) (A.b s)).congr
  filter_upwards [(A.c s).isOpen.eventually_mem hm] with r hr
  exact (A.local_p S χ hs hr).symm

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem zero (hs : s ∈ C.U) :
    S.period χ C a b s = 0 ↔ χ.map a = 0 ∧ χ.map b = 0 := by
  constructor
  · intro he
    by_contra hn
    exact mul_ne_zero (S.first_ne hs) (point_ne (C.upper _ hs) hn) he
  · rintro ⟨h,h'⟩
    simp [Symplectic.period, point,h,h']

theorem zero_iff (hs : s ∈ locus F) (hw : w ∈ locus F) :
    A.p S χ s = 0 ↔ A.p S χ w = 0 := by
  apply (connected_locus F).2.induction₂
    (fun r t => A.p S χ r = 0 ↔ A.p S χ t = 0) _ _ _ hs hw
  · intro r hr
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((A.c r).isOpen.mem_nhds (A.mem _ hr))] with t ht
    rw [A.local_p S χ hr (A.mem r hr),A.local_p S χ hr ht,zero _ _ (A.mem r hr),zero _ _ ht]
  · exact fun _ _ _ _ _ _ => Iff.trans
  · exact fun _ _ _ _ => Iff.symm

theorem detect [CompactSpace X] [PreconnectedSpace X] (hp : ¬ IsOfFinOrder P) :
    ∃ χ : Detector, ∀ s ∈ locus F, A.p S χ s ≠ 0 := by
  obtain ⟨s,hs⟩ := (connected_locus F).1
  obtain ⟨χ,hχ⟩ := Detector.exists_of_translation (A.fixed _ hs) (A.mem _ hs) hp
  exact ⟨χ,fun _ hw he => hχ ((zero _ _ (A.mem _ hs)).mp ((A.zero_iff S χ hw hs).mp he))⟩

end Atlas
end Elliptic
end ArchimedeanHeightPairing
