module

public import ArchimedeanHeightPairing.Dynamics.Nonconvergence
public import ArchimedeanHeightPairing.Current.Invariance
import Mathlib.Tactic

/-!
# Pointwise energy on transverse lines

Away from the zero set of the Betti differential, normalized energy
in the horizontal direction cannot tend to zero on any subsequence.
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

namespace Patch

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem local_open (hs : s ∈ C.U) (z : ℂ) :
    Filter.map C.p (𝓝 (s,z)) = 𝓝 (C.p (s,z)) := by
  obtain ⟨q,hq,he,he'⟩ := C.localInverse _ hs z
  have ht := hq.continuousAt.tendsto
  have e : q (C.p (s,z)) = (s,z) := he.eq_of_nhds
  rw [e] at ht
  exact le_antisymm (C.hol _ hs z).continuousAt.tendsto
    ((show 𝓝 (C.p (s,z)) ≤ Filter.map C.p (Filter.map q (𝓝 (C.p (s,z)))) from by
      rw [Filter.map_map,Filter.map_congr he',map_id]).trans (Filter.map_mono ht))

theorem vertical_pos (hs : s ∈ C.U) (hΩ : Ω.Positive) (z : ℂ) :
    0 < C.vertical Ω s z := by
  obtain ⟨q,hq,he,_⟩ := C.localInverse _ hs z
  apply hΩ
  intro hz
  have e : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) (q ∘ C.p) (s,z) =
      ContinuousLinearMap.id ℂ Plane := by
    rw [mfderiv_eq_fderiv,he.fderiv_eq,fderiv_id]
    rfl
  rw [mfderiv_comp _ (hq.mdifferentiableAt (by simp))
    ((C.hol _ hs z).mdifferentiableAt (by simp))] at e
  have h := congrArg (fun L => L (0,1)) e
  let L := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Plane) q (C.p (s,z))
  have h' : (0:Plane) = (0,1) := (map_zero L).symm.trans
    ((congrArg L hz.symm).trans h)
  exact zero_ne_one (congrArg Prod.snd h' : (0:ℂ) = 1)

theorem horizontal (hs : s ∈ C.U) (Ω : Form E X) (z : ℂ) :
    Ω.pull C.p (s,z) (1,0) = Ω.pull (C.line z) s 1 := by
  let q := fun w : ℂ => (w,z)
  have hq : ContDiffAt ℂ ω q s := contDiffAt_id.prodMk contDiffAt_const
  have hd := (hasDerivAt_id' s).prodMk (hasDerivAt_const s z)
  have h : fderiv ℂ q s 1 = ((1,0):Plane) := by rw [fderiv_apply_one_eq_deriv];exact hd.deriv
  exact ((Ω.pull_comp hq (C.hol _ hs _) 1).trans (by rw [h])).symm

theorem Translation.energy (ht : C.Translation P t) (hs : s ∈ C.U) (hΩ : Ω.Positive)
    (hn : shear C.τ t s ≠ 0) (z : ℂ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ¬ Tendsto (fun i => (P.transport (k i) Ω).pull C.p (s,z) (1,0) / (k i:ℝ)^2)
      atTop (𝓝 0) := by
  intro h
  obtain ⟨σ,j,hj,he⟩ := cluster_along (C.upper _ hs) t k
  have hh := ht.leading Ω hs (hk.comp hj) he z 0
  simp only [drift,zero_div,add_zero,zero_mul] at hh
  simp_rw [horizontal hs] at h
  exact (mul_pos (pow_pos (norm_pos_iff.mpr hn) 2)
    (vertical_pos hs hΩ (z+σ))).ne' (tendsto_nhds_unique hh (h.comp hj))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Translation.cont_shear (ht : C.Translation P t) (hs : s ∈ C.U) :
    ContinuousAt (shear C.τ t) s := by
  have ha := C.analytic _ hs
  have hb := ht.1 _ hs
  have hy : ContinuousAt (y C.τ t) s :=
    (Complex.continuous_im.continuousAt.comp hb.continuousAt).div
      (Complex.continuous_im.continuousAt.comp ha.continuousAt) (C.upper _ hs).ne'
  exact hb.deriv.continuousAt.sub
    ((Complex.continuous_ofReal.continuousAt.comp hy).mul ha.deriv.continuousAt)

end Patch
end Elliptic
end ArchimedeanHeightPairing
