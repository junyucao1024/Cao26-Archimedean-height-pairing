module

public import ArchimedeanHeightPairing.Divisor.Height
public import ArchimedeanHeightPairing.Fibre.Weight
import Mathlib.Tactic

/-!
# The correction is the fibre integral of a smooth form

Choose W equal to the first log norm near the second divisor. Apply
Poincaré–Lelong to W there. The remaining form θ − (−ddᶜW) vanishes on
that neighbourhood, so the second logarithm in its integral can also
be replaced by a smooth function. This argument works across all
ramification points, without ordering the branches.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s : ℂ} {x : X} {q : ℂ → level D.π s}
    {z : ℂ} {v b u : level D.π s → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

namespace Cartier

variable (C B : Cartier D)

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoffs (hd : Disjoint C.S B.S) :
    ∃ W V : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ W ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ V ∧
      (∀ x ∈ B.S, W =ᶠ[𝓝 x] C.H) ∧
      (∀ x, V x = B.H x ∨ (x ∉ C.S ∧ W =ᶠ[𝓝 x] C.H)) := by
  let := Regular.finite D
  obtain ⟨W,hW,_,h⟩ := smooth_extension C.closed B.closed hd (fun _ hx => (C.smooth hx).self)
  let U := {x | x ∉ C.S ∧ W =ᶠ[𝓝 x] C.H}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (C.closed.isOpen_compl.mem_nhds hx.1) hx.2.eventuallyEq_nhds
  have hd' : Disjoint B.S Uᶜ := Set.disjoint_left.mpr fun x hx hn =>
    hn ⟨fun h => Set.disjoint_left.mp hd h hx, h x hx⟩
  obtain ⟨V,hV,_,h'⟩ := smooth_extension B.closed ho.isClosed_compl hd'
    (fun _ hx => (B.smooth hx).self)
  exact ⟨W,V,hW,hV,h,fun x => or_iff_not_imp_right.mpr fun hx => (h' x hx).eq_of_nhds⟩

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem same_density {W : X → ℝ} (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ W)
    (G : MetricFibre D s) (y : level D.π s) (hx : y.val ∉ C.S) (he : W =ᶠ[𝓝 y.val] C.H) :
    Fibre.density D C.θ s y = Fibre.density D (Form.dd hW) s y := by
  obtain ⟨p, hp, rfl, _⟩ := Lelong.centered_disc G y
  obtain ⟨U,hu,hy⟩ := D.kahler.cover (p 0).val
  apply mul_left_cancel₀ (area_positive hp hu hy).ne'
  rw [(Fibre.represents D C.θ G).disc hp hu hy, (Fibre.represents D (Form.dd hW) G).disc hp hu hy,
    C.chern hp.1 hx, Form.dd_pull hW hp.1]
  exact minusDDC_congr (he.symm.comp_tendsto hp.1.continuousAt.tendsto) 1

theorem reduce (hd : Disjoint C.S B.S) :
    ∃ γ : Form E X, ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      C.correction B s = Fibre.integral D γ (fun _ => 1) s := by
  obtain ⟨W,V,hW,hV,h,h'⟩ := C.cutoffs B hd
  refine ⟨B.θ.weight hW + (C.θ - Form.dd hW).weight hV, fun s hs ht => ?_⟩
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  let a := Fibre.density D C.θ s
  let b := Fibre.density D B.θ s
  let d := Fibre.density D (Form.dd hW) s
  let w (x : level D.π s) := W x.val * b x
  let j (x : level D.π s) := V x.val * (a x - d x)
  have ha := Fibre.represents D C.θ G
  have hb := Fibre.represents D B.θ G
  have hd := Fibre.represents D (Form.dd hW) G
  have hw : Integrable w G.volume := Poisson.integrable G.g
    ((hW.continuous.comp continuous_subtypeVal).mul (hb.smooth G).continuous)
  have hj : Integrable j G.volume := Poisson.integrable G.g
    ((hV.continuous.comp continuous_subtypeVal).mul ((ha.smooth G).continuous.sub
      (hd.smooth G).continuous))
  have he : (B.Z s).eval (C.logNorm s) = (B.Z s).eval (W ∘ Subtype.val) :=
    (B.Z s).congr fun y hy => (h _ (B.supported hs G hy)).eq_of_nhds.symm
  obtain ⟨hi,hp⟩ := B.identity hs G (Form.dd_restriction hW G)
  have hm : (fun x : level D.π s => B.H x.val * a x) = fun x => j x + B.logNorm s x * d x := by
    ext x
    change B.H x.val * a x = V x.val * (a x - d x) + B.H x.val * d x
    rcases h' x.val with hh | hh
    · rw [hh]; ring
    · rw [show a x = d x from C.same_density hW G x hh.1 hh.2, sub_self, mul_zero, zero_add]
  have hγ := (Form.weight_density hW hb).add (Form.weight_density hV (ha.sub hd))
  rw [correction, Fibre.equiv D C.θ G hs B.H ha, he,
    Fibre.equiv D _ G hs _ hγ]
  simp only [one_mul]
  change (∫ x : level D.π s, B.H x.val * a x ∂G.volume) + _ =
    ∫ x, w x + j x ∂G.volume
  rw [hm, integral_add hj hi, integral_add hw hj]
  change (∫ x, B.logNorm s x * d x ∂G.volume) = (∫ x, w x ∂G.volume) - _ at hp
  rw [hp]
  ring

end Cartier
end ArchimedeanHeightPairing
