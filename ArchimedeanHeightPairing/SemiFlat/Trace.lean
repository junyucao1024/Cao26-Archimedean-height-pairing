module

public import ArchimedeanHeightPairing.SemiFlat.Horizontal
public import ArchimedeanHeightPairing.Primitive.Character
import Mathlib.Tactic

/-!
# The trace of the self-pairing along every smooth elliptic fibre
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti

variable {T : Plane → Plane → ℝ} {p : Plane} {u v : Plane → ℝ}

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {U : X → ℝ} {w : ℂ} {γ : Form ℂ Base} {r : ℝ}
    {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f} {k : Base → ℝ}

variable [SecondCountableTopology X]


omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem invariant_lift (hs : s ∈ C.U) (f : X → ℝ) : Invariant C.τ (f ∘ C.p) s :=
  fun _ _ => congrArg f (deck_equal hs _ _)

theorem trace (hs : s ∈ C.U) (ht : C.Translation P t) (ha : α.Closed)
    (hα : F.Trivial α) (hγ : γ.Closed)
    (hk : ∀ b ∉ F.bad, Overlap.Value F (Defect.form P α γ r hf) b (k b)) :
    ContDiffAt ℝ ∞ (fun s : ℂ => k s) s ∧
      dd (fun s : ℂ => k s) s =
        cylinder C.τ (fun p => 2 * Gram.det ((Defect.form P α γ r hf).pull C.p p)) s := by
  obtain ⟨a,c,hm,hn⟩ := F.cover (C.regular _ hs)
  obtain ⟨U,hU⟩ := lift_family hα c
  let β := Defect.form P α γ r hf
  let g := variation P U f ∘ C.p
  let Q := β.pull C.p
  let T := Q + Q - minusDDC g
  have hm' := near_match hs hm hn
  have hβ : β.Closed := Defect.closed ha hγ
  have hg : ∀ᶠ t in 𝓝 s, ∀ z, Reg g (t,z) := hm'.mono fun _ h => variation_reg h ht hU hf
  have hp : ∀ᶠ t in 𝓝 s, Invariant C.τ g t :=
    (C.isOpen.eventually_mem hs).mono fun _ h => invariant_lift h _
  have hq : ∀ᶠ t in 𝓝 s, ∀ z, Local Q (t,z) :=
    (C.isOpen.eventually_mem hs).mono fun _ h => closed_lift h hβ
  have hT : ∀ᶠ t in 𝓝 s, ∀ z, Local T (t,z) := by
    filter_upwards [hq,hg] with t h h'
    exact fun z => ((h z).add (h z)).sub (Local.derived (h' z))
  have hd : ∀ᶠ t in 𝓝 s, Descends C.τ T t := by
    filter_upwards [C.isOpen.eventually_mem hs,hg,eventually_eventually_nhds.mpr hp]
      with t h h' hp'
    have hQ := descends h β
    exact (hQ.add hQ).sub (descends_dd (C.analytic _ h) h' hp')
  have he : ∀ᶠ t in 𝓝 s, ∀ z, Vt T (t,z) = Vt Q (t,z) ∧
      mixed (minusDDC g (t,z)) (T (t,z)) = 2 * Gram.det (Q (t,z)) := by
    filter_upwards [hm'] with t h
    exact fun z => (horizontal_defect h ht ha hU γ r hf z).comparison
  have he' : (fun t : ℂ => k t) =ᶠ[𝓝 s] cylinder C.τ (fun p => g p * Vt T p) := by
    filter_upwards [hm',he] with t h h'
    refine (h.self_pair (k := k) hU (hk _ (C.regular _ h.mem))).trans ?_
    unfold cylinder
    exact congrArg ((C.τ t).im * ·) (congrArg mean (funext fun z =>
      congrArg (_ * ·) (h' _).1.symm))
  obtain ⟨hc,hv⟩ := curvature (C.analytic _ hs) (C.upper _ hs) hg hp hT hd
  refine ⟨hc.congr_of_eventuallyEq he',?_⟩
  rw [dd,minusDDC_congr he',← dd,hv]
  unfold cylinder
  exact congrArg ((C.τ s).im * ·) (congrArg mean (funext fun z => (he.self_of_nhds _).2))

/-- A non-positive continuous periodic density vanishes if its mean is zero. -/
theorem mean_zero {g : ℂ → ℝ} (hg : Continuous g) (hn : ∀ z, g z ≤ 0)
    (hp : ∀ (w : ℂ) (m n : ℤ), g (m + n * Complex.I + w) = g w)
    (hz : mean g = 0) (w : ℂ) : g w = 0 := by
  let b : ℂ := ⟨1/2,1/2⟩
  let f := fun z => -g (w - b + z)
  have hf : Continuous f := (hg.comp (continuous_const.add continuous_id)).neg
  have ha : ∫ z in tile, f z = 0 := by
    rw [show (∫ z in tile, f z) = -mean (fun z => g (w-b+z)) from integral_neg _,
      mean_shift g hp,hz,neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (show ∀ z, 0 ≤ f z from fun z => neg_nonneg.mpr (hn _))) (integrable hf)).mp ha
  let U : Set ℂ := Complex.re ⁻¹' Ioo 0 1 ∩ Complex.im ⁻¹' Ioo 0 1
  have ho : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hU : U ⊆ tile := fun z h =>
    tile_mem.mpr ⟨Ioo_subset_Ico_self h.1,Ioo_subset_Ico_self h.2⟩
  have hb : b ∈ U := by norm_num [b,U]
  have he : f b = 0 := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hU hae) ho hf.continuousOn continuousOn_const hb
  simpa [f] using he

end ArchimedeanHeightPairing.SemiFlat
