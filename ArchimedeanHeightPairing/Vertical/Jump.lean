module

public import ArchimedeanHeightPairing.Vertical.Potential
import Mathlib.Tactic

/-!
# A bounded Dirichlet integral forces all jumps to vanish

One closed sector suffices. A nonzero jump forces its contribution
to grow like log(1/|s|), whereas a vanishing leading coefficient
gives a finite limit for the total Dirichlet integral.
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

namespace Resolution

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {j d : Bool}
    {b y : ℂ} {i : Bool × ℂ} {V : Frame X}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

open ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral

namespace Fits

variable {H : Y → ℝ} {k d₀ : ℝ} (h : R.Fits c r V) (hs : Admissible t s)
    (he : c.scale s < r)
include h hs he

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem log_germ
    (hH : ∀ z ∈ ball (0 : Plane) r, R.π (c.e.symm z) ≠ 0 →
      H (c.e.symm z) = d₀ * ell (R.π (c.e.symm z)) + k * ell z.2)
    (hi : i ∈ c.labels) (hy : y ∈ c.domain r false s i.1) :
    R.lifted H s ∘ R.sheetDisc c hs i =ᶠ[𝓝 y] fun w => d₀ * ell s + k * ell w := by
  have hb := (c.graph_mem hs.1 he (c.label_mem.mp hi) hy).1
  filter_upwards [h.germ hs he hi hy,
    (c.graph_hol s i.2 hy).continuousAt.eventually (isOpen_ball.eventually_mem hb)] with w hw hw'
  have hf : R.π (c.e.symm (c.graph s i.1 i.2 w)) = s :=
    (congrArg R.π hw.symm).trans (R.up_base hs.1 _)
  have hq := hH _ hw' (hf.trans_ne hs.1)
  rw [hf] at hq
  exact (congrArg H hw).trans hq

theorem lower (hn : c.n ≠ 0)
    (hH : ∀ z ∈ ball (0 : Plane) r, R.π (c.e.symm z) ≠ 0 →
      H (c.e.symm z) = d₀ * ell (R.π (c.e.symm z)) + k * ell z.2)
    {F : DiscForm Y} (G : MetricFibre D (s + t))
    (hu : let := G.atlas
          let := G.manifold
          Potential G.g (R.den s F) (R.lifted H s)) :
    (c.m : ℝ) * (2 * volume.real (ball (0 : ℂ) 1) * (4 * k ^ 2) *
      Real.log (r / c.scale s)) ≤ 4 * Real.pi * R.integral F H s := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have ht := h.area hs he hu.energy_continuous false (fun _ y => 4 * k ^ 2 / ‖y‖ ^ 2)
    (fun i hi y hy => (energy_disc G hu (h.disc hs he hi hy) h.frame (h.frame_mem hs he hi hy)).trans
      (log_energy ((c.valid hy).resolve_left hn) _ _ (h.log_germ hs he hH hi hy)))
  rw [c.band_sum hn he, vol_eq hs G] at ht
  rw [← ht.2, Resolution.integral, vol_eq hs G]
  change _ ≤ 4 * Real.pi * pair G.g (R.lifted H s) (R.den s F)
  rw [← hu.energy_integral]
  exact setIntegral_le_integral (Poisson.integrable G.g hu.energy_continuous)
    (Eventually.of_forall (energy_nonneg G hu))

end Fits
end Resolution

namespace Branches

open Resolution

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {a : A.Index → ℝ}

namespace Vertical

variable (U : Vertical a)

theorem log_at_node (hn : (A.atCentre i).n ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : Plane), R.π ((A.atCentre i).e.symm z) ≠ 0 →
      U.L.H ((A.atCentre i).e.symm z) =
        a (A.label (A.primary i)) * ell (R.π ((A.atCentre i).e.symm z)) +
          A.factor (a ∘ A.label) i * ell z.2 := by
  let c := A.atCentre i
  have h : Tendsto c.e.symm (𝓝 0) (𝓝 i.val) := by
    rw [← A.centre_at i]
    exact (c.param c.zero).continuousAt
  have hL := U.L.data i
  filter_upwards [h.eventually hL.eq, h.eventually (hL.constant a rfl),
    h.eventually (hL.node hn), c.target] with z hz hp hq ht hπ
  rw [hz hπ, hp, hq, add_zero, c.e.right_inv ht]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem growth (hn : (A.atCentre i).n ≠ 0) (hj : A.jump (a ∘ A.label) i ≠ 0) :
    Tendsto (fun s => 4 * Real.pi * R.integral U.γ U.L.H s) (𝓝[≠] (0 : ℂ)) atTop := by
  let c := A.atCentre i
  let k := A.factor (a ∘ A.label) i
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (R.f c.centre)
  obtain ⟨R', hr, hsub⟩ := nhds_basis_ball.mem_iff.mp (U.log_at_node hn)
  obtain ⟨r, h, hr'⟩ := ((R.fits_near c hv hx).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))).exists
  have h0 : Tendsto (fun s => r / c.scale s) (𝓝[≠] (0 : ℂ)) atTop :=
    by
      simp only [div_eq_mul_inv]
      exact (tendsto_inv_nhdsGT_zero.comp (show Tendsto c.scale (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) from
        tendsto_nhdsWithin_iff.mpr ⟨c.scale_rapid.tendsto,
          Eventually.of_forall fun s => c.scale_pos s⟩)).const_mul_atTop h.pos
  have hk : k ≠ 0 := mul_ne_zero hj (by exact_mod_cast hn)
  have hp : 0 < volume.real (ball (0 : ℂ) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hm := c.pos
  have h' := ((Real.tendsto_log_atTop.comp h0).const_mul_atTop
    (show 0 < 2 * volume.real (ball (0 : ℂ) 1) * (4 * k ^ 2) by positivity)).const_mul_atTop
    (show 0 < (c.m : ℝ) by positivity)
  refine tendsto_atTop_mono' _ ?_ h'
  filter_upwards [admissible_near R.inside, U.potential,
    c.scale_rapid.tendsto.eventually (gt_mem_nhds h.pos)] with s hs hu he
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  exact h.lower hs he hn (fun _ hz => hsub (ball_subset_ball hr'.le hz)) G (hu G)

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

include U in
theorem no_jump (h : (A.total fun j => a j * A.deg U.γ j) = 0) (i : level R.π 0) :
    A.jump (a ∘ A.label) i = 0 := by
  by_cases hn : (A.atCentre i).n = 0
  · exact A.jump_zero _ _ hn
  by_contra hj
  have he := U.expansion U.smooth
  rw [h] at he
  obtain ⟨b, hb⟩ := he.finite
  exact not_tendsto_nhds_of_tendsto_atTop (U.growth hn hj) _ (hb.tendsto.const_mul _)

end Vertical
end Branches
end ArchimedeanHeightPairing
