module

public import ArchimedeanHeightPairing.Central.Compactness
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-!
# Subtracting two limit equations

Use the weak partials supplied by the interior estimate as actual
weak derivatives in Tau Ceti. Weyl's lemma then turns the difference
of two solutions into a classical harmonic function.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

open TauCeti InnerProductSpace
open scoped InnerProductSpace Laplacian

variable {f g v : ℂ → ℝ} {Ω : TopologicalSpace.Opens ℂ}
    {K : Set ℂ} {c : ℂ} {r : ℝ}

theorem axis_eq (i : Fin 2) : Complex.orthonormalBasisOneI i = Interior.axis i := by
  fin_cases i <;> simp [Interior.axis]

theorem weak_identity (hk : IsCompact K) (ho : (Ω : Set ℂ) ⊆ K)
    (hf : ContDiffOn ℝ 1 f Ω) (hs : Interior.Solves K f v 2)
    (φ : _root_.TestFunction Ω ℝ ⊤) :
    (∫ x, Δ (φ : ℂ → ℝ) x • f x) = ∫ x, φ x • v x := by
  obtain ⟨H,hH,he⟩ := hs
  have hw := hf.hasWeakFDerivOn_fderiv (μ := volume)
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hm (i) : HasWeakLineDerivOn volume Ω
      (fun x => fderiv ℝ f x (Complex.orthonormalBasisOneI i))
      (H i i) (Complex.orthonormalBasisOneI i) := by
    have hi : IntegrableOn (H i i) K := (hH i i).1.integrable (by norm_num)
    rw [axis_eq,hasWeakLineDerivOn_iff
      (hw.hasWeakLineDerivOn (Interior.axis i)).locallyIntegrableOn_deriv
      (hi.mono_set ho).locallyIntegrableOn]
    intro ψ hψ hψc hψs
    have hh := (hH i i).2 _ hψ hψc (hψs.trans ho)
    have hd : ∀ x, lineDeriv ℝ ψ x (Interior.axis i) = Interior.D i ψ x :=
      fun x => (hψ.differentiable (by simp) x).lineDeriv_eq_fderiv
    simp_rw [hd,smul_eq_mul,mul_comm (ψ _),mul_comm (Interior.D i ψ _),hh,neg_neg]
    rfl
  rw [hw.integral_laplacian_smul_eq_integral_smul_sum Complex.orthonormalBasisOneI
    (g := fun i => H i i) hm]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hk.measurableSet).mp he] with z hz
  by_cases h : φ z = 0
  · simp [h]
  rw [Fin.sum_univ_two,hz (ho (φ.tsupport_subset (subset_tsupport _ h)))]

theorem weyl (hk : IsCompact K) (ho : (Ω : Set ℂ) ⊆ K)
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hs : Interior.Solves K f v 2) (ht : Interior.Solves K g v 2) :
    HarmonicOnNhd (f-g) Ω := by
  apply (harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume)
    (hf.continuousOn.sub hg.continuousOn)).mpr
  exact weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq
    (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
    (fun φ => (weak_identity hk ho hf hs φ).trans (weak_identity hk ho hg ht φ).symm)

theorem harmonic_difference {s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hf : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 f z)
    (hg : ∀ z ∈ closedBall c s, ContDiffAt ℝ 1 g z)
    (hu : Interior.Solves (closedBall c r) f v 2)
    (hw : Interior.Solves (closedBall c s) g v 2) : HarmonicAt (f-g) c := by
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball c (min r s),isOpen_ball⟩
  have h₁ := closedBall_subset_closedBall (x := c) (min_le_left r s)
  have h₂ := closedBall_subset_closedBall (x := c) (min_le_right r s)
  have h := weyl (Ω := Ω) (isCompact_closedBall c (min r s)) ball_subset_closedBall
    (f := f) (g := g)
    (fun _ hz => (hf _ (h₁ (ball_subset_closedBall hz))).contDiffWithinAt)
    (fun _ hz => (hg _ (h₂ (ball_subset_closedBall hz))).contDiffWithinAt)
    (hu.restrict h₁ measurableSet_closedBall (fun _ _ => EventuallyEq.rfl) (fun _ _ => rfl))
    (hw.restrict h₂ measurableSet_closedBall (fun _ _ => EventuallyEq.rfl) (fun _ _ => rfl))
  exact h _ (mem_ball_self (lt_min hr hs))

theorem harmonic_comp {q : ℂ → ℂ} (hf : HarmonicAt f (q c))
    (hq : AnalyticAt ℂ q c) : HarmonicAt (f ∘ q) c := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((isOpen_setOfPred_harmonicAt f).mem_nhds hf)
  have hh : HarmonicOnNhd f (ball (q c) r) := fun _ h => hs h
  obtain ⟨F,hF,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  apply (harmonicAt_congr_nhds _).mp ((hF _ (mem_ball_self hr)).comp hq).harmonicAt_re
  filter_upwards [hq.continuousAt.eventually (ball_mem_nhds _ hr)] with z hz
  exact he hz

end ArchimedeanHeightPairing.Central
