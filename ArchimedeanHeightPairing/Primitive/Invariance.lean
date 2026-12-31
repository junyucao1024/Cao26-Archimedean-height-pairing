module

public import ArchimedeanHeightPairing.Primitive.Components
import Mathlib.Tactic

/-!
# A component fixed by the action has invariant degree

Transport the separating functions and change variables on the
nearby smooth fibres. The two successive limits defining the
component degree are unchanged.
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


open ArchimedeanHeightPairing.FibreAnalysis.Spectral

namespace Components

variable {D : Degeneration E X 1} {T : Over E D.π} {t : ℂ}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem fixed (h : permutation T = 1) (C : Irreducible D) (x : X) :
    T.e x ∈ C.val ↔ x ∈ C.val := by
  have he : T.e ⁻¹' C.val = C.val := congrArg Subtype.val (DFunLike.congr_fun h C)
  exact Set.ext_iff.mp he x

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem others (h : permutation T = 1) (C : Irreducible D) (x : X) :
    T.e x ∈ Irreducible.others C ↔ x ∈ Irreducible.others C := by
  simp only [Irreducible.others, mem_iUnion, fixed h]

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem separates (h : permutation T = 1) {C : Irreducible D} {χ : ℕ → X → ℝ}
    (hc : Irreducible.Separates C χ) :
    Irreducible.Separates C (fun i => χ i ∘ T.e) :=
  ⟨fun i x => (hc.1 i _).comp x (hol_smooth (T.hol x)),fun i x => hc.2.1 i (T.e x),
    fun i x hx => hc.2.2.1 i (T.e x) ((others h C x).mpr hx),
    fun x hx hx' => hc.2.2.2 (T.e x) ((fixed h C x).mpr hx)
      (mt (others h C x).mp hx')⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem integral (T : Over E D.π) (ht : t ≠ 0) (hb : ‖t‖ < 1) (hu : Continuous f) :
    Fibre.integral D (T.push α) (f ∘ T.e) t = Fibre.integral D α f t := by
  obtain ⟨G⟩ := D.metric ht hb
  rw [Fibre.equiv _ _ G ht _ (Fibre.represents _ _ G),
    Fibre.equiv _ _ G ht _ (Fibre.represents _ _ G)]
  exact (T.pulls α).integral (Fibre.represents D _ G) (Fibre.represents D _ G)
    G G (hu.comp continuous_subtypeVal)

theorem invariant (h : permutation T = 1) {C : Irreducible D} {r : ℝ}
    (hd : IsDegree D α C r) : IsDegree D (T.push α) C r := by
  obtain ⟨χ,hχ,l,hl,hh⟩ := hd
  refine ⟨_,separates h hχ,l,fun n => (hl n).congr' ?_,hh⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) one_pos)] with t ht hb
  exact (integral T ht (mem_ball_zero_iff.mp hb) (hχ.1 n).continuous).symm

end Components

end ArchimedeanHeightPairing.Elliptic
