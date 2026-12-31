module

public import ArchimedeanHeightPairing.Betti.Patch
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic

/-!
# Analytic continuation and aperiodic points

The vector-valued identity theorem of Tau Ceti applies after restricting
the target to a single chart. Baire category then gives a dense set of
aperiodic points for an infinite-order holomorphic automorphism.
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

variable [T2Space X]

theorem identity {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace Y] [ChartedSpace A Y] [IsManifold 𝓘(ℂ, A) ω Y] [PreconnectedSpace Y]
    {f g : Y → X} (hf : ContMDiff 𝓘(ℂ, A) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, A) 𝓘(ℂ, E) ω g) {a : Y} (he : f =ᶠ[𝓝 a] g) : f = g := by
  let S := {y | f =ᶠ[𝓝 y] g}
  suffices hh : closure S ∩ univ ⊆ S from funext fun y =>
    (isPreconnected_univ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨a,mem_univ _,he⟩ hh (mem_univ y)).self_of_nhds
  rintro y ⟨hy,_⟩
  have heq : f y = g y :=
    closure_minimal (show S ⊆ {w | f w = g w} from fun _ e =>
      Filter.EventuallyEq.eq_of_nhds e) (isClosed_eq hf.continuous hg.continuous) hy
  let c := chartAt E (f y)
  have h₁ : f ⁻¹' c.source ∈ 𝓝 y :=
    (hf y).continuousAt (c.open_source.mem_nhds (mem_chart_source E _))
  have h₂ : g ⁻¹' c.source ∈ 𝓝 y :=
    (hg y).continuousAt (c.open_source.mem_nhds (heq ▸ mem_chart_source E _))
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace A Y
  obtain ⟨V,⟨ho,hy',hc⟩,hv⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (inter_mem h₁ h₂)
  have ha (v) (h : v ∈ c.source) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c v :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds h)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy V (ho.mem_nhds hy')
  have h := TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt
    (fun r hr => (ha _ (hv hr).1).comp r (hf r))
    (fun r hr => (ha _ (hv hr).2).comp r (hg r)) hc.isPreconnected hz
    ((show f =ᶠ[𝓝 z] g from hz').fun_comp c)
  change f =ᶠ[𝓝 y] g
  filter_upwards [ho.eventually_mem hy'] with v h'
  exact c.injOn (hv h').1 (hv h').2 (h h')

@[expose] def Aperiodic (P : Over E F.π) (x : X) : Prop :=
  ∀ n : ℕ, 0 < n → P.e^[n] x ≠ x

variable [PreconnectedSpace X]

theorem aperiodic_dense [CompactSpace X] (hp : ¬ IsOfFinOrder P) :
    Dense {x | Aperiodic P x} := by
  let S (n : ℕ) := {x | P.e^[n+1] x ≠ x}
  have ho (n) : IsOpen (S n) :=
    isOpen_ne_fun (P.e.continuous.iterate _) continuous_id
  have hd (n) : Dense (S n) := by
    intro x
    rw [mem_closure_iff_nhds]
    intro V hv
    by_contra hn
    have he : P.e^[n+1] =ᶠ[𝓝 x] id := by
      filter_upwards [hv] with y hy
      exact Classical.byContradiction fun e => hn ⟨y,hy,e⟩
    have h := identity (P.iter_hol _) contMDiff_id he
    obtain ⟨y,hy⟩ := P.infinite hp (n+1) (by omega)
    exact hy (congrFun h y)
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mem_iInter.mp hx k

end Elliptic
end ArchimedeanHeightPairing
