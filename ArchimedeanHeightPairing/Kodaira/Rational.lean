module

public import ArchimedeanHeightPairing.Kodaira.Fibre
import Mathlib.Tactic

/-!
# Irreducibility of the rational images in local surface coordinates
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))


open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

theorem rational {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] [T2Space X] {f : Base → X} {π : X → ℂ}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω f) (hs : (range f).Nontrivial)
    (hπ : ∀ z, π (f z) = 0) : Irred (analytic Plane π) (range f) := by
  let U : Set Base := univ
  let e : ℂ ≃L[ℂ] Line := ContinuousLinearEquiv.ofFinrankEq (by simp [Line])
  have hr (a : Base) (_ : a ∈ U) : Regular 𝓘(ℂ) Line U a := by
    obtain ⟨u,v,h⟩ := Regular.of_open (A := ℂ) (show U ∈ 𝓝 a from univ_mem)
    have he : Germ 𝓘(ℂ) 𝓘(ℂ,Line) univ univ (u a) e e.symm :=
      ⟨trivial,e.contDiff.contMDiff _,e.symm.contDiff.contMDiff _,
        Eventually.of_forall (fun _ _ => ⟨trivial,e.symm_apply_apply _⟩),
        Eventually.of_forall (fun _ _ => ⟨trivial,e.apply_symm_apply _⟩)⟩
    exact ⟨_,_,h.trans he⟩
  obtain ⟨c,m,H⟩ := Embedded.atlas hr
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_univ
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_univ
  let g : U → X := f ∘ Subtype.val
  have he : range g = range f :=
    (show range (f ∘ (Subtype.val : U → Base)) = range f by rw [range_comp,Subtype.range_val,
      show U = univ from rfl,image_univ])
  rw [←he]
  exact Curve.irred_range (ContinuousLinearEquiv.refl ℂ Plane) (hf.comp H.hol)
    (show (range g).Nontrivial by rwa [he]) (fun a => hπ a)

theorem away (hn : n = 1 ∨ n = 2) {i j : Fin n}
    (h : branch i (↑(1:ℂ)) = branch j a) : i = j := by
  rcases hn with rfl|rfl
  · exact Subsingleton.elim _ _
  fin_cases i <;> fin_cases j
  · rfl
  · have hh := (meet (a := (↑(1:ℂ))) (c' := a)).mp h
    norm_num at hh
  · have hh := (meet (a := a) (c' := (↑(1:ℂ)))).mp h.symm
    norm_num at hh
  rfl

theorem distinct (hn : n = 1 ∨ n = 2) (i : Fin n) :
    branch i (↑(1:ℂ)) ≠ branch i OnePoint.infty := by
  intro he
  rcases hn with rfl|rfl
  · fin_cases i
    have hh := (main_equiv (a := (↑(1:ℂ))) (c' := OnePoint.infty)).mp he
    simp at hh
  fin_cases i
  · exact OnePoint.coe_ne_infty (1:ℂ) (main_injective he)
  exact OnePoint.coe_ne_infty (1:ℂ) (exc_injective he)

theorem included (hn : n = 1 ∨ n = 2) (i : Fin n) (a : Base) :
    branch i a ∈ (data hn).patch 0 := branch_mem hn i a

@[expose] def mark (hn : n = 1 ∨ n = 2) (i : Fin n) (a : Base) : Surface hn :=
  (data hn).point 0 (branch i a) (included hn i a)

theorem mark_base (hn : n = 1 ∨ n = 2) (i : Fin n) (a : Base) :
    (data hn).π (mark hn i a) = ↑(0:ℂ) := by
  rw [mark,Data.π_point,branch_base]
  rfl

@[expose] def curve (i : Fin n) (a : Base) : c.region :=
  ⟨mark hn i a,show (data hn).π (mark hn i a) ∈ c.U by rw [mark_base]; exact c.here⟩

theorem curve_eq {i j : Fin n} : curve H c i a = curve H c j c' ↔
    branch i a = branch j c' :=
  Subtype.ext_iff.trans ((data hn).point_inj (h := included hn i a) (h' := included hn j c'))

theorem curve_hol (i : Fin n) : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω (curve H c i) := by
  intro a
  suffices ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,Plane) ω (Subtype.val ∘ curve H c i) a from
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp this
  exact H.test ((chart_hol _ _ _).comp _ (branch_hol i a))

theorem exclusive {i j : Fin n} (h : curve H c i (↑(1:ℂ)) ∈ range (curve H c j)) :
    i = j := by
  obtain ⟨a,ha⟩ := h
  exact away hn ((curve_eq H c).mp ha.symm)

variable [CompactSpace (Surface hn)]

theorem curve_base (i : Fin n) (a : Base) : c.family.π (curve H c i a) = 0 := by
  change c.z ((data hn).π (mark hn i a)) = 0
  rw [mark_base]
  exact c.center

theorem curve_irred (i : Fin n) :
    Irred (analytic Plane c.family.π) (range (curve H c i)) := by
  exact rational (curve_hol H c i) ⟨_,mem_range_self (↑(1:ℂ)),_,mem_range_self OnePoint.infty,
    mt (curve_eq H c).mp (distinct hn i)⟩ (curve_base H c i)

theorem curve_onto {y : c.region} (hy : c.family.π y = 0) :
    ∃ i, ∃ a, curve H c i a = y := by
  have he : (data hn).π y.val = (↑(0:ℂ)) := (c.eq_zero y.property).mp hy
  obtain ⟨p,e,h,h'⟩ := (data hn).finite he
  obtain ⟨i,a,ha⟩ := branch_onto hn h
  exact ⟨i,a,Subtype.ext ((((data hn).point_inj (h := included hn i a)).mpr ha).trans h')⟩

end ArchimedeanHeightPairing.Kodaira
