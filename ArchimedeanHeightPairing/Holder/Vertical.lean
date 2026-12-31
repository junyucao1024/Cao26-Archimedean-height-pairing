module

public import ArchimedeanHeightPairing.Vertical.Independent
public import ArchimedeanHeightPairing.Strict.Degree
import Mathlib.Tactic

/-!
# Appendix A for arbitrary vertical orders

Two logarithms with the same orders differ by a smooth function
near the special fibre. This gives the formula for arbitrary local
smooth metric weights from the canonical bridge calculation.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

open scoped Classical Matrix

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, E) ω X]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [T2Space X] [T2Space Y] in
theorem smooth_continuous (h : ∀ y, R.π y = 0 → SmoothNear B H y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s) := by
  filter_upwards [self_mem_nhdsWithin, (R.nearby (ContinuousAt H)
    fun y hy => (h y hy).mono (fun _ e => e.continuousAt)).filter_mono nhdsWithin_le_nhds]
      with s hs hc
  exact continuous_iff_continuousAt.mpr fun x =>
    (hc _ (R.up_base hs x)).comp (R.up_continuous hs).continuousAt

include A in
theorem smooth_integral (hF : ∀ y, DiscForm.SmoothAt B F y)
    (h : ∀ y, R.π y = 0 → SmoothNear B H y) :
    Holder.Expansion (R.integral F H) 0 := by
  let u := fun _ : A.Point => (0 : ℝ)
  have hl (z : A.Point) : ∀ᶠ r in 𝓝[>] (0 : ℝ), SectorData F u H z r := by
    refine sector_near hF z (represent (p := fun _ => 0) (q := H) z 0
      (SmoothNear.const _) (h _ z.cross.base_centre) ?_ ?_)
    · simp
    · exact Eventually.of_forall fun _ => rfl
  have hd (i : level R.π 0) : ∃ r, LocalData F u H i r :=
    ((hl (A.primary i)).and (hl (A.alternate i))).exists.imp fun _ e => ⟨e.1, e.2⟩
  choose r hr using hd
  let U (i : level R.π 0) := A.window i (r i)
  obtain ⟨S⟩ := Partition.exists_near B A.compact (U := U)
    (fun i => window_mem (hr i).primary.axis (hr i).alternate.axis)
  have hc := smooth_continuous h
  refine (Holder.Expansion.sum (Finset.univ : Finset S.centres)
    (fun i s => ∫ x, S.χ i (R.up s x) * R.lifted H s x * R.den s F x
      ∂vol (D := D) (t := t) s)
    (fun _ => 0) ?_).congr (sum_logarithmic S hF hc) (by simp)
  intro i _
  have hw : A.Cutoff i.val (r i.val) (S.χ i) := ⟨S.smooth i, S.nonneg i, S.support i⟩
  have he : weighted (S.χ i) u = fun _ => 0 := by ext z; simp [weighted, u]
  have hh := (hr i.val).logarithmic hw hF (continuous_const (y := (0 : ℝ))) hc
  rw [he, show (fun _ : A.Point => (0 : ℝ)) = (fun _ => 0) ∘ A.label from rfl, A.value_const] at hh
  simpa [total] using hh

theorem vertical_log (hb : ∀ i, ∃ q, A.Weight b H i q)
    (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Holder.Expansion (R.integral F H) (b ⬝ᵥ A.deg F) := by
  let L := (A.divisor b).L
  choose u hu using hb
  choose v hv using L.weight
  obtain ⟨f, hf⟩ := A.extend_smooth (u := fun i => u i - v i) (H := H - L.H)
    (fun i => (hu i).smooth.sub (hv i).smooth) (by
      intro i
      filter_upwards [(hu i).formula, (hv i).formula] with y hy hy' hn
      rw [Pi.sub_apply, Pi.sub_apply, hy hn, hy' hn, add_sub_add_right_eq_sub])
  have hs (y : Y) (hy : R.π y = 0) : SmoothNear B f y :=
    ((hu ⟨y, hy⟩).smooth.sub (hv ⟨y, hy⟩).smooth).congr (hf ⟨y, hy⟩).symm
  have he : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y, R.π y = s → R.π y ≠ 0 → L.H y + f y = H y := by
    refine R.nearby _ ?_
    intro y hy
    let i : level R.π 0 := ⟨y, hy⟩
    filter_upwards [hf i, (hu i).formula, (hv i).formula] with z hz hz' hz'' hn
    rw [hz, hz' hn, hz'' hn, Pi.sub_apply]
    ring
  have hc := lift_continuous L (A.constants_smooth _)
  have hh := bridge_expansion hF L (A.constants_smooth _).continuous hc
  rw [A.value_const, A.weighted_dot] at hh
  refine (hh.add (smooth_integral (A := A) hF hs)).congr ?_ (add_zero _)
  filter_upwards [admissible_near R.inside, hc, smooth_continuous hs,
    he.filter_mono nhdsWithin_le_nhds] with s ha hl hf' he'
  have hd := R.den_continuous ha hF
  unfold Resolution.integral
  erw [← integral_add (integrable ha (hl.mul hd)) (integrable ha (hf'.mul hd))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hd' := R.up_base ha.1 x
  simp only [lifted, Pi.mul_apply, Function.comp_apply, ← add_mul, he' _ hd' (hd'.trans_ne ha.1)]

theorem component_log {R₀ : Resolution B Y D 0} {A₀ : Branches B R₀.π}
    {u : A₀.Index → ℝ} {C : Irreducible D} (hu : A₀.restrict u = Pi.single C 1)
    (h : ∀ i, ∃ q, A₀.Weight u H i q) (α : Form E X) :
    Holder.Expansion (R₀.integral (R₀.ambient α) H) (A₀.degree α C) := by
  have hh := vertical_log h (R₀.ambient_smooth α)
  rw [(A₀.supported α).dot, hu, single_dotProduct, one_mul] at hh
  exact hh

end Branches
end ArchimedeanHeightPairing
