module

public import ArchimedeanHeightPairing.Tate.Global
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import Mathlib.Tactic

/-!
# From the multiplicative uniformization to a single annular chart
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


/-- A relative multiplicative uniformization over a disc. At the centre
we only ask for a local isomorphism around each nonzero parameter.
Injectivity on the central fibre will follow from the deck relation. -/
structure Cusp (F : Surface E X) (n : ℕ) (ε : ℝ) (ψ : ℂ → ℂ) where
  order : 1 ≤ n
  pos : 0 < ε
  unit : IsHolomorphicUnitOn (openDisk ε) ψ
  small : ∀ s ∈ puncturedDisk ε, ‖s ^ n * ψ s‖ < 1
  p : Plane → X
  base : ∀ s ∈ openDisk ε, ∀ z : ℂ, z ≠ 0 → F.π (p (s,z)) = (s : Base)
  localIso : ∀ s ∈ openDisk ε, ∀ z : ℂ, z ≠ 0 →
    IsLocalDiffeomorphAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p (s,z)
  onto : ∀ s ∈ puncturedDisk ε, ∀ x, F.π x = (s : Base) → ∃ z : ℂ, z ≠ 0 ∧ p (s,z) = x
  deck : ∀ s ∈ puncturedDisk ε, ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
    (p (s,z) = p (s,w) ↔ ∃ k : ℤ, (s ^ n * ψ s) ^ k * z = w)

theorem annulus_open (r R : ℝ) : IsOpen (annulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_ne (hr : 0 < r) (hz : z ∈ annulus r R) : z ≠ 0 :=
  norm_pos_iff.mp (hr.trans hz.1)

namespace Cusp

variable (A : Cusp F n ε ψ)

omit [IsManifold 𝓘(ℂ,E) ω X]

include A

theorem parameter : HasOrder (fun s => s ^ n * ψ s) n :=
  ⟨A.order,ε,ψ,A.pos,A.unit,fun _ _ => rfl⟩

theorem nz (hs : s ∈ puncturedDisk ε) : s ^ n * ψ s ≠ 0 :=
  mul_ne_zero (pow_ne_zero n (show s ≠ 0 from hs.2)) (A.unit.2 _ hs.1)

theorem thin (hr : 0 < r) (hR : r < R) :
    ∀ᶠ s in 𝓝 (0:ℂ), s ∈ openDisk ε ∧ ‖s ^ n * ψ s‖ < r / R := by
  have hp := A.parameter
  have hq := hp.continuous.norm.eventually (gt_mem_nhds
    (show ‖(0:ℂ) ^ n * ψ 0‖ < r / R by
      rw [hp.zero, norm_zero]; exact div_pos hr (hr.trans hR)))
  exact (isOpen_ball.eventually_mem (zero_mem_openDisk A.pos)).and hq

theorem separate (hs : s ∈ puncturedDisk ε) (hr : 0 < r) (hR : r < R)
    (ht : ‖s ^ n * ψ s‖ < r / R) (hz : z ∈ annulus r R) (hw : w ∈ annulus r R)
    (he : A.p (s,z) = A.p (s,w)) : z = w := by
  have h := mem_shell hr hR (A.nz hs) ht
  have hu := representative hr (A.nz hs) (A.small _ hs) (annulus_ne hr hz)
  obtain ⟨k,rfl⟩ := (A.deck _ hs z w (annulus_ne hr hz) (annulus_ne hr hw)).mp he
  rw [hu.unique (show (s ^ n * ψ s) ^ (0:ℤ) * z ∈ domain r (s ^ n * ψ s) by
    simpa using h hz) (h hw) |>.symm, zpow_zero,one_mul]

/-- In a fixed annulus the deck action separates points uniformly as the
parameter goes to zero. A local inverse at a putative second preimage
would therefore agree with the first one off the centre. -/
theorem central (hz : z ≠ 0) (hw : w ≠ 0) (he : A.p (0,z) = A.p (0,w)) : z = w := by
  let r := min ‖z‖ ‖w‖ / 2
  let R := max ‖z‖ ‖w‖ + 1
  have hr : 0 < r := half_pos (lt_min (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))
  have h₁ := half_lt_self (lt_min (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))
  have h₂ : max ‖z‖ ‖w‖ < R := lt_add_one _
  have hz' : z ∈ annulus r R := ⟨lt_of_lt_of_le h₁ (min_le_left _ _),
    lt_of_le_of_lt (le_max_left _ _) h₂⟩
  have hw' : w ∈ annulus r R := ⟨lt_of_lt_of_le h₁ (min_le_right _ _),
    lt_of_le_of_lt (le_max_right _ _) h₂⟩
  have hR := hz'.1.trans hz'.2
  have h₀ := zero_mem_openDisk A.pos
  have hi := A.localIso _ h₀ _ hw
  let f := fun s => A.p (s,z)
  have hf : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (A.p (0,w))) := by
    rw [← he]
    exact (A.localIso _ h₀ _ hz).contMDiffAt.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  let g := fun s => hi.localInverse (f s)
  have hg : Tendsto g (𝓝 (0 : ℂ)) (𝓝 (0,w)) := by
    have h := hi.continuousAt_localInverse.tendsto.comp hf
    rw [hi.localInverse_left_inv hi.localInverse_mem_target] at h
    exact h
  have hh : (fun s => (g s).2) =ᶠ[𝓝[≠] (0:ℂ)] fun _ => z := by
    have hmg := hg.eventually ((isOpen_ball.prod (annulus_open r R)).eventually_mem
      (show ((0:ℂ),w) ∈ openDisk ε ×ˢ annulus r R from ⟨h₀,hw'⟩))
    have hmf := hf.eventually (hi.localInverse_open_source.eventually_mem
      hi.localInverse_mem_source)
    filter_upwards [self_mem_nhdsWithin, (A.thin hr hR).filter_mono nhdsWithin_le_nhds,
      hmg.filter_mono nhdsWithin_le_nhds,hmf.filter_mono nhdsWithin_le_nhds] with s hn hs hgs hfs
    have h : A.p (g s) = A.p (s,z) := hi.localInverse_right_inv hfs
    have hb : (g s).1 = s := OnePoint.coe_injective (by
      rw [← A.base _ hgs.1 _ (annulus_ne hr hgs.2),← A.base _ hs.1 _ hz]
      exact congrArg F.π h)
    change A.p ((g s).1,(g s).2) = _ at h
    rw [hb] at h
    exact A.separate ⟨hs.1,hn⟩ hr hR hs.2 hgs.2 hz' h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hh.symm)
    ((continuous_snd.continuousAt.tendsto.comp hg).mono_left nhdsWithin_le_nhds)

theorem injective (hr : 0 < r) (hR : r < R)
    (hδ : ∀ s ∈ openDisk δ, s ∈ openDisk ε ∧ ‖s ^ n * ψ s‖ < r / R) :
    InjOn A.p (openDisk δ ×ˢ annulus r R) := by
  rintro ⟨s,z⟩ ⟨hs,hz⟩ ⟨t,w⟩ ⟨ht,hw⟩ he
  have hz' := annulus_ne hr hz
  have hw' := annulus_ne hr hw
  have h : s = t := OnePoint.coe_injective (by
    rw [← A.base _ (hδ _ hs).1 _ hz',← A.base _ (hδ _ ht).1 _ hw',he])
  subst t
  refine Prod.ext rfl ?_
  by_cases hn : s = 0
  · subst s; exact A.central hz' hw' he
  exact A.separate ⟨(hδ _ hs).1,hn⟩ hr hR (hδ _ hs).2 hz hw he

/-- Lemma B.1(3) on a complex surface. The image is open even across
the singular fibre, and the inverse recovers both coordinates. -/
theorem annular (hr : 0 < r) (hR : r < R)
    (hδ : ∀ s ∈ openDisk δ, s ∈ openDisk ε ∧ ‖s ^ n * ψ s‖ < r / R) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ, Plane) 𝓘(ℂ, E) Plane X ω,
      e.source = openDisk δ ×ˢ annulus r R ∧ e.toPartialEquiv.toFun = A.p := by
  have h : IsLocalDiffeomorphOn 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω A.p (openDisk δ ×ˢ annulus r R) :=
    fun x => A.localIso _ (hδ _ x.property.1).1 _ (annulus_ne hr x.property.2)
  exact ⟨h.partialDiffeomorphOfInjOn (isOpen_ball.prod (annulus_open r R))
    (A.injective hr hR hδ),IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..⟩

end Cusp
end ArchimedeanHeightPairing.Tate
