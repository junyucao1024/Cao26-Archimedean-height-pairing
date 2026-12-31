module

public import ArchimedeanHeightPairing.Central.Joint
public import ArchimedeanHeightPairing.Surface.Partition
import Mathlib.Tactic

/-!
# Smooth approximation from below on varying fibres

Regular points admit uniform lower bounds on small tubes by joint
convergence. Near the singular set we use zero. A finite partition
on the central level makes both estimates uniform in the fibre index.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem reg_local [T2Space X] (D : Degeneration E X 1) : IsLocallyClosed (reg D) := by
  have he : reg D = level D.π 0 ∩ ⋃ C : Box E D.π 1, C.chart.source := by
    ext y
    simp [reg,level]
  rw [he]
  exact (D.compact (by simp)).isClosed.isLocallyClosed.inter
    (isOpen_iUnion fun C => C.chart.open_source).isLocallyClosed

variable [T2Space X] [SecondCountableTopology X]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem exhaustion (D : Degeneration E X 1) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n) ∧ K n ⊆ reg D) ∧
      ∀ x ∈ reg D, ∀ᶠ n in atTop, x ∈ K n := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let := (reg_local D).locallyCompactSpace
  let K := CompactExhaustion.choice (reg D)
  refine ⟨fun n => Subtype.val '' K n,fun n =>
    ⟨(K.isCompact _).image continuous_subtypeVal,?_⟩,fun x hx => ?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  obtain ⟨m,hm⟩ := K.exists_mem ⟨x,hx⟩
  exact (eventually_ge_atTop m).mono fun n hn => mem_image_of_mem _ (K.subset hn hm)

variable {K : Set X} {ε : ℝ} (hb : Tendsto b atTop (𝓝[≠] 0))
    (hu : Joint D b U u) (hn : ∀ᶠ n in atTop, ∀ y, D.π y = b n → 0 ≤ U y)
include hb hu hn

omit [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X] in
theorem local_lower (hk : IsCompact K) (hs : K ⊆ reg D) (he : 0 < ε) (x : X) :
    ∃ S ∈ 𝓝 x, ∃ l : ℝ, 0 ≤ l ∧ (∀ y ∈ S, y ∈ K → |l - u y| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ y ∈ S, D.π y = b n → l ≤ U y := by
  by_cases hx : x ∈ reg D
  · have he' := half_pos he
    obtain ⟨S,hS,hT⟩ := moving_rect (P := fun y => u x - ε/2 < U y)
      ((hu x hx).eventually (lt_mem_nhds (sub_lt_self _ he')))
    have hc := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp
      (hu.continuous hb x hx) _ he')
    refine ⟨S ∩ {y | y ∈ reg D → dist (u y) (u x) < ε/2},inter_mem hS hc,
      max 0 (u x - ε/2),le_max_left ..,?_,?_⟩
    · intro y hy hky
      have hd := hy.2 (hs hky)
      rw [Real.dist_eq,abs_lt] at hd
      have h0 := hu.nonneg hb hn (hs hky)
      rw [abs_le]
      constructor
      · linarith [le_max_right 0 (u x - ε/2)]
      rw [sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith
    filter_upwards [hT,hn] with n h' hn' y hy hπ
    exact max_le (hn' _ hπ) (h' y hy.1 hπ).le
  exact ⟨Kᶜ,hk.isClosed.isOpen_compl.mem_nhds (mt (@hs x) hx),0,le_rfl,
    fun _ hy h => (hy h).elim, hn.mono fun _ h y _ => h y⟩

theorem smooth_lower (hk : IsCompact K) (hs : K ⊆ reg D) (he : 0 < ε) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ K, |f x - u x| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ y, D.π y = b n → f y ≤ U y := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  choose S ho l hl hm ht using fun x : level D.π 0 => local_lower hb hu hn hk hs he x.val
  obtain ⟨P⟩ := Partition.exists_near E (D.compact (by simp)) ho
  refine ⟨fun x => ∑ i, P.χ i x * l i.val,ContMDiff.sum fun i _ =>
    (P.smooth i).mul contMDiff_const,
    fun x => Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i x) (hl _),?_,?_⟩
  · intro x hx
    have hh := (P.sum x (hs hx).1).self_of_nhds
    have H : (∑ i, P.χ i x * l i.val) - u x = ∑ i, P.χ i x * (l i.val - u x) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hh,one_mul]
    rw [H]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ i, P.χ i x * ε := Finset.sum_le_sum fun i _ => by
        by_cases hi : P.χ i x = 0
        · simp [hi]
        rw [abs_mul, abs_of_nonneg (P.nonneg i x)]
        exact mul_le_mul_of_nonneg_left (hm _ x (P.support i (subset_tsupport _ hi)) hx)
          (P.nonneg i x)
      _ = ε := by rw [← Finset.sum_mul,hh,one_mul]
  have hp := D.eventually_in (U := interior {x | ∑ i, P.χ i x = 1}) (by simp : ‖(0:ℂ)‖ < 1)
    isOpen_interior (fun x hx => mem_interior_iff_mem_nhds.mpr (P.sum x hx))
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).1.eventually hp,
    eventually_all.mpr (fun i : P.centres => ht i.val)] with n h' ht' x hx
  have hh : ∑ i, P.χ i x = 1 := interior_subset (h' (show x ∈ level D.π (b n) from hx))
  calc
    _ ≤ ∑ i, P.χ i x * U x := Finset.sum_le_sum fun i _ => by
      by_cases hi : P.χ i x = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (ht' i x (P.support i (subset_tsupport _ hi)) hx)
        (P.nonneg i x)
    _ = _ := by rw [← Finset.sum_mul,hh,one_mul]

end ArchimedeanHeightPairing.Central
