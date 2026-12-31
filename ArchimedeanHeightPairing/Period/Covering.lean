module

public import ArchimedeanHeightPairing.Period.Lattice
import Mathlib.Tactic

/-!
# Choosing one period over a simply connected regular base

The topology is the ordinary subtype topology inside the product
of the affine line and the period coordinate.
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

namespace Symplectic

variable (S : Symplectic E X) [T2Space X]

theorem evenly (hs : s ∈ C.U) : IsEvenlyCovered (S.proj F) s (ℤ × ℤ) := by
  have hp : Continuous (S.proj F) := continuous_subtypeVal.fst
  refine ⟨inferInstance,C.U,hs,C.isOpen,C.isOpen.preimage hp,?_⟩
  let Y := (S.proj F) ⁻¹' C.U
  let base (v : Y) := v.val.val.1
  let val (v : Y) := v.val.val.2
  have hb : Continuous base := (continuous_subtypeVal.comp continuous_subtypeVal).fst
  have hv : Continuous val := (continuous_subtypeVal.comp continuous_subtypeVal).snd
  have hU (v : Y) : base v ∈ C.U := v.property
  choose i hi using fun v : Y => S.basis_exists (hU v) (z := val v) v.val.property
  have hc := S.continuous_indices hb hv hU i hi
  let f (v : Y) : C.U × (ℤ × ℤ) := (⟨base v,hU v⟩,i v)
  let g (w : C.U × (ℤ × ℤ)) : Y :=
    ⟨⟨(w.1.val,S.basis C w.1.val w.2),S.mem_basis w.1.property w.2⟩,w.1.property⟩
  have hl : Function.LeftInverse g f :=
    fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hi v)))
  have hr : Function.RightInverse g f := by
    intro w
    exact Prod.ext rfl (S.basis_injective w.1.property (hi (g w)))
  have hg : Continuous g := by
    have ha : Continuous (fun w : C.U × (ℤ × ℤ) => S.basis C w.1.val w.2) := by
      refine continuous_iff_continuousAt.mpr fun w => ?_
      have h' := (S.hol_basis w.1.property w.2).continuousAt.comp (x := w)
        (continuous_subtypeVal.comp continuous_fst).continuousAt
      apply h'.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually
        (show ∀ᶠ t in 𝓝 w.2, t = w.2 by simp [nhds_discrete])] with v hv
      simp only [Function.comp_apply,hv]
    exact (((continuous_subtypeVal.comp continuous_fst).prodMk ha).subtype_mk
      (fun w => S.mem_basis w.1.property w.2)).subtype_mk (fun w => w.1.property)
  exact ⟨⟨⟨f,g,hl,hr⟩,(hb.subtype_mk hU).prodMk hc,hg⟩,fun _ => rfl⟩

@[expose] def Full (F : Surface E X) := ∀ s : ℂ, ∃ C : Patch F, s ∈ C.U

theorem covering (hu : Full F) : IsCoveringMap (S.proj F) := by
  intro s
  obtain ⟨C,hs⟩ := hu s
  exact (S.evenly hs).to_isEvenlyCovered_preimage

theorem section_exists (hu : Full F) :
    ∃ p : ℂ → ℂ, Continuous p ∧ p 0 ≠ 0 ∧ ∀ s, (s,p s) ∈ S.lattice F := by
  obtain ⟨C,h₀⟩ := hu 0
  let a := S.first C 0
  have ha : (0,a) ∈ S.lattice F :=
    (S.membership h₀).mpr (by unfold a; rw [div_self (S.first_ne h₀)]; exact Period.one _)
  obtain ⟨f,⟨hf,he⟩,_⟩ := (S.covering hu).existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) 0 ⟨(0,a),ha⟩ rfl
  refine ⟨fun s => (f s).val.2, (continuous_subtypeVal.comp f.continuous).snd,
    by dsimp only;rw [hf]; exact S.first_ne h₀,fun s => ?_⟩
  have e : (f s).val.1 = s := congrFun he s
  exact (show ((f s).val.1,(f s).val.2) ∈ S.lattice F from (f s).property)
    |> fun h => (congrArg (fun z => (z,(f s).val.2) ∈ S.lattice F) e).mp h

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
