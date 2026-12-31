module

public import ArchimedeanHeightPairing.Surface.Restrict
import Mathlib.Tactic

/-!
# Fibre integrals and lifted potentials

The measure is characterized by the top exterior power, so it may be
used independently of choices of the metric realization. Coefficients
are computed after lifting to the modification.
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

variable (R : Resolution B Y D t)

@[expose] def lifted (H : Y → ℝ) (s : ℂ) := H ∘ R.up s

variable [MeasurableSpace X]

@[expose] def vol (s : ℂ) : Measure (level D.π (s + t)) :=
  Classical.epsilon (TopPower E 1 D.π D.frames (s + t))

@[expose] def integral (F : DiscForm Y) (f : Y → ℝ) (s : ℂ) :=
  ∫ x, f (R.up s x) * R.den s F x ∂vol (D := D) (t := t) s

@[expose] def total (F : DiscForm Y) (s : ℂ) :=
  ∫ x, R.den s F x ∂vol (D := D) (t := t) s

@[expose] def mass (F : DiscForm Y) (s : ℂ) :=
  ∫ x, |R.den s F x| ∂vol (D := D) (t := t) s

theorem integral_one (F : DiscForm Y) : R.integral F (fun _ => 1) = R.total F := by
  funext s
  simp [integral, total]

theorem mass_nonneg (F : DiscForm Y) (s : ℂ) : 0 ≤ R.mass F s :=
  integral_nonneg fun _ => abs_nonneg _

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [BorelSpace X]

theorem vol_eq (hs : Admissible t s) (G : MetricFibre D (s + t)) :
    vol (D := D) (t := t) s = G.volume :=
  G.topPower_unique hs.2.1 (Classical.epsilon_spec ⟨G.volume, volume_top G⟩) (volume_top G)

theorem total_ambient {α : Form E X} (h : FibreTrivial D α) (hs : Admissible t s) :
    R.total (R.ambient α) s = 0 := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  obtain ⟨a, ha⟩ := density_exists G α
  rw [total, vol_eq hs G, (R.from_density hs.1 ha).den_eq G]
  exact h _ hs.2.1 hs.2.2 _ (volume_top G) _ ha

variable {R} {F J : DiscForm Y} {H : Y → ℝ}

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
theorem potential_of_disc (G : MetricFibre D (s + t)) {u a : level D.π (s + t) → ℝ}
    (hu : ∀ q z, Disc E q z → ContDiffAt ℝ ∞ (u ∘ q) z)
    (he : ∀ q z, Disc E q z → ∀ V ∈ D.frames, (q z).val ∈ V.domain →
      areaFactor V q z * a (q z) = minusDDC (u ∘ q) z 1) :
    let := G.atlas
    let := G.manifold
    Potential G.g a u := by
  let := G.atlas
  let := G.manifold
  have h := potential_curvature G.g (smooth_of_disc G hu)
  have ha : a = curvature G.g u := by
    funext x
    obtain ⟨q, z, hq, rfl, _⟩ := disc_through G x
    obtain ⟨V, hv, hx⟩ := D.kahler.cover (q z).val
    exact mul_left_cancel₀ (area_positive hq hv hx).ne' ((he q z hq V hv hx).trans
      (disc_curvature (G.trace_iff.mpr h) hq hv hx).symm)
  rwa [ha]

omit [MeasurableSpace X] [BorelSpace X] in
theorem potential_split (R : Resolution B Y D t)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (hJ : ∀ y, DiscForm.SmoothAt B J y)
    (hs : Admissible t s)
    (hh : ∀ y, R.π y = s → SplitAt B R.π H F J y) (G : MetricFibre D (s + t)) :
    let := G.atlas
    let := G.manifold
    Potential G.g (ell s • R.den s F + R.den s J) (R.lifted H s) := by
  have h {q : ℂ → level D.π (s + t)} {z : ℂ} (hq : Disc E q z) :=
    hh _ (R.up_base hs.1 (q z)) (R.up s ∘ q) z rfl (R.up_hol hs.1 hq.1)
      (Eventually.of_forall fun w =>
        (R.up_base hs.1 _).trans (R.up_base hs.1 _).symm)
  refine potential_of_disc G (fun _ _ hq => (h hq).1) ?_
  intro q z hq V hv hx
  have he := (h hq).2
  rw [R.up_base hs.1] at he
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
    R.traces hs hF q z hq V hv hx, R.traces hs hJ q z hq V hv hx]
  exact he.symm

omit [MeasurableSpace X] [BorelSpace X] in
theorem eventually_potential (R : Resolution B Y D t)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (hJ : ∀ y, DiscForm.SmoothAt B J y)
    (hh : ∀ x, R.π x = 0 → ∀ᶠ y in 𝓝 x, R.π y ≠ 0 → SplitAt B R.π H F J y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s + t),
      let := G.atlas
      let := G.manifold
      Potential G.g (ell s • R.den s F + R.den s J) (R.lifted H s) := by
  filter_upwards [admissible_near R.inside,
    (R.nearby _ hh).filter_mono nhdsWithin_le_nhds] with s hs h G
  exact R.potential_split hF hJ hs (fun y hy => h y hy (hy.trans_ne hs.1)) G

theorem total_split (R : Resolution B Y D t) (hs : Admissible t s)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (hJ : ∀ y, DiscForm.SmoothAt B J y)
    (G : MetricFibre D (s + t))
    (hu : let := G.atlas
          let := G.manifold
          Potential G.g (ell s • R.den s F + R.den s J) (R.lifted H s)) :
    ell s * R.total F s + R.total J s = 0 := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have h := hu.degree
  have hi (L : DiscForm Y) (hl : ∀ y, DiscForm.SmoothAt B L y) :
      Integrable (R.den s L) G.g.volume :=
    (R.den_continuous hs hl).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [integral_add ((hi F hF).const_mul _) (hi J hJ), integral_const_mul] at h
  rw [total, total, vol_eq hs G]
  exact h

end Resolution
end ArchimedeanHeightPairing
