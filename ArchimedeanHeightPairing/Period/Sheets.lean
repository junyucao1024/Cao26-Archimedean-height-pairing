module

public import ArchimedeanHeightPairing.Period.Cell
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-!
# Disjoint sheets and their Jacobian integrals

Take a countable family of torus charts on disjoint Borel pieces of
the regular base. In one Darboux coordinate, the sums of the resulting
Jacobian integrals are bounded by the volume of the coordinate image.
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

variable (S : Symplectic E X)

open scoped ENNReal


structure Sheets (F : Surface E X) where
  c : ℕ → Patch F
  V : ℕ → Set ℂ
  sub : ∀ i, V i ⊆ (c i).U
  measurable : ∀ i, MeasurableSet (V i)
  disjoint : Pairwise (Function.onFun Disjoint V)
  cover : ⋃ i, V i = locus F

namespace Sheets

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem exists_sheets (A : Atlas P) : Nonempty (Sheets F) := by
  let U (s : ℂ) := (A.c s).U
  obtain ⟨W,hc,hW⟩ := (HereditarilyLindelofSpace.isLindelof (locus F)).elim_countable_subcover
    U (fun _ => (A.c _).isOpen) (fun s hs => mem_iUnion.mpr ⟨s,A.mem _ hs⟩)
  obtain ⟨s,hs⟩ := (connected_locus F).1
  obtain ⟨w,hw,_⟩ := mem_iUnion₂.mp (hW hs)
  obtain ⟨k,rfl⟩ := hc.exists_eq_range ⟨w,hw⟩
  refine ⟨⟨A.c ∘ k,disjointed (U ∘ k), disjointed_subset _,
    MeasurableSet.disjointed (fun n => (A.c (k n)).isOpen.measurableSet),
    disjoint_disjointed _,?_⟩⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun n s hs => (A.c (k n)).regular _ hs) ?_
  intro x hx
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := mem_iUnion₂.mp (hW hx)
  exact mem_iUnion.mpr ⟨n,hn⟩

variable (A : Sheets F)

@[expose] def part (K : Set X) (i : ℕ) :=
  (A.c i).sheet (A.V i) ∩ (A.c i).p ⁻¹' K

@[expose] def mass (K : Set X) :=
  ∑' i, ∫⁻ u in A.part K i, ENNReal.ofReal (‖S.jac (A.c i).p u‖^2)

@[expose] def image (d : Coordinate E X) (K : Set X) (i : ℕ) :=
  (d.e ∘ (A.c i).p) '' (A.part K i)

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem hol {K : Set X} {i : ℕ} {u : Plane} (h : u ∈ A.part K i) :
    ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω (A.c i).p u :=
  (A.c i).hol _ (A.sub i h.1.1) _

theorem measurable_part {K : Set X} (ho : IsOpen K) (i : ℕ) :
    MeasurableSet (A.part K i) := by
  have h : A.part K i = (A.c i).sheet (A.V i) ∩ interior ((A.c i).p ⁻¹' K) := by
    exact Subset.antisymm (fun _ hu =>
      ⟨hu.1, mem_interior_iff_mem_nhds.mpr ((A.hol hu).continuousAt (ho.mem_nhds hu.2))⟩)
      (fun _ hu => ⟨hu.1,interior_subset hu.2⟩)
  rw [h]
  exact (Patch.sheet_measurable (A.measurable i) (A.sub i)).inter isOpen_interior.measurableSet

theorem inj {d : Coordinate E X} {K : Set X} (hk : K ⊆ d.e.source) (i : ℕ) :
    InjOn (d.e ∘ (A.c i).p) (A.part K i) :=
  fun _ hu _ hv e => Patch.sheet_inj (A.sub i) hu.1 hv.1
    (d.e.injOn (hk hu.2) (hk hv.2) e)

theorem measurable_image {d : Coordinate E X} {K : Set X} (ho : IsOpen K) (hk : K ⊆ d.e.source)
    (i : ℕ) : MeasurableSet (A.image d K i) :=
  (A.measurable_part ho i).image_of_continuousOn_injOn
    (fun _ hu => (d.rep (hk hu.2) (A.hol hu)).continuousAt.continuousWithinAt) (A.inj hk i)

theorem disjoint_image {d : Coordinate E X} {K : Set X} (hk : K ⊆ d.e.source) :
    Pairwise (Function.onFun Disjoint (A.image d K)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  have h : (A.c j).p v = (A.c i).p u := d.e.injOn (hk hv.2) (hk hu.2) e
  have he : v.1 = u.1 := OnePoint.coe_injective
    (((A.c j).base _ (A.sub j hv.1.1) v.2).symm.trans
      ((congrArg F.π h).trans ((A.c i).base _ (A.sub i hu.1.1) u.2)))
  exact Set.disjoint_left.mp (A.disjoint hij) hu.1.1 (he ▸ hv.1.1)

theorem jacobian {x : X} {K : Set X} (ho : IsOpen K) (hk : K ⊆ (S.c x).e.source) (i : ℕ) :
    (∫⁻ u in A.part K i, ENNReal.ofReal (‖S.jac (A.c i).p u‖^2)) =
      volume (A.image (S.c x) K i) := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℂ)
  let q := (S.c x).e ∘ (A.c i).p
  have hd (u) (hu : u ∈ A.part K i) : DifferentiableAt ℂ q u :=
    ((S.c x).rep (hk hu.2) (A.hol hu)).differentiableAt (by simp)
  have hf (u) (hu : u ∈ A.part K i) :
      HasFDerivWithinAt q (fderiv ℝ q u) (A.part K i) u :=
    ((hd _ hu).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  refine Eq.trans (setLIntegral_congr_fun (A.measurable_part ho i) ?_)
    (lintegral_abs_det_fderiv_eq_addHaar_image volume (A.measurable_part ho i) hf (A.inj hk i))
  intro u hu
  simp only [Two.real (hd _ hu),S.jac_chart (A.hol hu) (hk hu.2)]
  rfl

theorem chart_bound {x : X} {K : Set X} (ho : IsOpen K) (hk : K ⊆ (S.c x).e.source) :
    A.mass S K ≤ volume ((S.c x).e '' K) := by
  unfold mass
  simp_rw [A.jacobian S ho hk]
  rw [← measure_iUnion (A.disjoint_image hk) (A.measurable_image ho hk)]
  refine measure_mono (iUnion_subset fun i => ?_)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,hu.2,rfl⟩

end Sheets
end Elliptic
end ArchimedeanHeightPairing
