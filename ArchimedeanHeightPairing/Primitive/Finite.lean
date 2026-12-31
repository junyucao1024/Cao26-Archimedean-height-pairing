module

public import ArchimedeanHeightPairing.Primitive.Character
import Mathlib.Tactic

/-!
# A geometric finite index subgroup

Intersect the permutation kernels at the finitely many exceptional
values with the kernel of the holomorphic character. The character
takes values in a compact subset of one discrete period lattice.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


open Betti

theorem finite_kernel {G H : Type*} [Group G] [Group H] (φ : G →* H) (h : Finite φ.range) :
    φ.ker.FiniteIndex := by
  let : Finite (G ⧸ φ.ker) :=
    Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).symm
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finite_lattice {ι : Type*} (w : ι → ℂ) (hi : Function.Injective w)
    {τ : ℂ} (ht : 0 < τ.im) (ha : ∀ i, Period τ (w i)) (hb : ∀ i, ‖w i‖ = 1) :
    Finite ι := by
  by_contra h
  let : Infinite ι := not_finite_iff_infinite.mp h
  let e := Infinite.natEmbedding ι
  have hm (n : ℕ) : w (e n) ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (hb _).le
  obtain ⟨l,_,k,hk,hl⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  have hh : Tendsto (fun i => w (e (k (i+1))) - w (e (k i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  obtain ⟨i,hu⟩ := (hh.eventually (ball_mem_nhds _ (lt_min one_pos ht))).exists
  rw [dist_zero_right] at hu
  have hn : w (e (k (i+1))) - w (e (k i)) ≠ 0 := sub_ne_zero.mpr
    (fun he => (hk (Nat.lt_succ_self i)).ne' (e.injective (hi he)))
  exact not_lt.mpr (((ha _).sub (ha _)).separate ht hn) hu

variable {F : Surface E X} {P : Over E F.π}

namespace Symplectic

variable (S : Symplectic E X) [PreconnectedSpace X] [CompactSpace X]

@[expose] def character (F : Surface E X) (x : X) : Over E F.π →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun P => S.multiplier P x
      map_one' := S.coord ((S.c x).e.map_source (S.cover x))
      map_mul' P Q := by
        have hh := S.action Q ((P.hol _).comp _ ((S.c x).inv _ ((S.c x).e.map_source (S.cover x))))
        rw [S.same Q _ x,mul_comm] at hh
        exact hh }

variable [T2Space X]

theorem finite_character (hu : Uniformized F) (x : X) :
    (S.character F x).ker.FiniteIndex := by
  obtain ⟨s,hs⟩ := (dense_locus F).nonempty
  obtain ⟨C,hc⟩ := hu _ hs
  apply finite_kernel
  apply finite_lattice (fun r => (r.val : ℂ)) (fun _ _ h => Subtype.ext (Units.ext h)) (C.upper _ hc)
  · rintro ⟨_,P,rfl⟩
    obtain ⟨_,h⟩ := S.linear P hc x
    have hh := (Patch.period_map hc hc h 1).mpr (Period.one _)
    rw [mul_one] at hh
    exact hh
  · rintro ⟨_,P,rfl⟩
    exact S.unit P hc x

end Symplectic

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

theorem geometric_index (S : Symplectic E X) (hu : Uniformized F) :
    ∃ H : Subgroup (Over E F.π), H.FiniteIndex ∧ (∀ P, P ^ H.index.factorial ∈ H) ∧
      ∀ P ∈ H, (∀ x, S.multiplier P x = 1) ∧ ∀ b ∈ F.bad, ∃ c : F.Chart b,
        Components.action c P = 1 := by
  let := F.finite.fintype
  let c := fun b : F.bad => Classical.choice (F.chart b.val)
  obtain ⟨x,_⟩ := (F.connected (0:ℂ)).nonempty
  let K := ⨅ b : F.bad, (Components.action (c b)).ker
  let H := (S.character F x).ker ⊓ K
  let : K.FiniteIndex := Subgroup.finiteIndex_iInf (fun b =>
    finite_kernel (Components.action (c b)) inferInstance)
  let := S.finite_character hu x
  let : H.FiniteIndex := inferInstanceAs ((S.character F x).ker ⊓ K).FiniteIndex
  refine ⟨H,inferInstance,?_,?_⟩
  · intro P
    obtain ⟨k,hk⟩ := H.index_normalCore_dvd_factorial_index
    rw [hk,pow_mul]
    exact H.normalCore_le (H.normalCore.pow_mem (H.normalCore.pow_index_mem P) k)
  intro P hp
  refine ⟨fun y => (S.same P y x).trans ?_,fun b hb =>
    ⟨c ⟨b,hb⟩,MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hp.2 ⟨b,hb⟩)⟩⟩
  exact congrArg Units.val (MonoidHom.mem_ker.mp hp.1)

end ArchimedeanHeightPairing.Elliptic
