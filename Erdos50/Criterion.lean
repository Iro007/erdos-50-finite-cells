module

public import Erdos50.Cells
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Two finite averages per integer cutoff suffice to characterize a
finite derivative at an interior point of the totient distribution. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Erdos50

variable {f : ℝ → ℝ} {x y : ℝ}

private lemma split_derivative :
    HasDerivAt f y x ↔
      Tendsto (fun t => leftInc f x t / t) (𝓝[>] 0) (𝓝 y) ∧
      Tendsto (fun t => rightInc f x t / t) (𝓝[>] 0) (𝓝 y) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using zero_right.neg, ?_⟩
    exact pos_event.mono fun _ h => neg_lt_zero.mpr h
  have hn' : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Iio (0 : ℝ)) (a := 0) tendsto_id).neg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_pos.mpr ht
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  apply and_congr
  · constructor
    · intro h
      refine (h.comp hn).congr fun t => ?_
      simp [leftInc, smul_eq_mul, sub_eq_add_neg, div_eq_mul_inv]
      ring
    · intro h
      refine (h.comp hn').congr fun t => ?_
      simp [leftInc, smul_eq_mul, sub_eq_add_neg, div_eq_mul_inv]
      ring
  · simp only [rightInc, div_eq_mul_inv, smul_eq_mul, mul_comm]

private lemma derivative_windows (h : HasDerivAt f y x) : BoundedWindows f x := by
  obtain ⟨hl,hr⟩ := split_derivative.mp h
  refine ⟨|y+y|+1, by positivity, ?_⟩
  filter_upwards [(hl.add hr).eventually_lt_const
    (show y+y < |y+y|+1 by linarith [le_abs_self (y+y)]), pos_event] with t ht ht'
  rw [← add_div] at ht
  unfold leftInc rightInc at ht
  linarith [(div_lt_iff₀ ht').mp ht]

/-- At each Y count the two half-open cells of width 1/Y immediately
beside x in the distribution restricted to the primes through Y.
Equality of their rescaled limits is both necessary and sufficient. -/
theorem derivative_iff_cells (hf : IsDistributionOfPhiRatio f) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt f y (Set.Icc 0 1) x ↔
      Tendsto (leftCell x) atTop (𝓝 y) ∧ Tendsto (rightCell x) atTop (𝓝 y) := by
  constructor
  · intro h
    have ha := h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨_,hleft,hright⟩ := track_cells hf hx (derivative_windows ha)
    obtain ⟨hl,hr⟩ := split_derivative.mp ha
    exact ⟨hleft.sample hl, hright.sample hr⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨C,hC,hc⟩ := (cells_bound hl hr).controls
    obtain ⟨_,hleft,hright⟩ := track_cells hf hx (windows_of_controls hf hx hC hc)
    apply HasDerivAt.hasDerivWithinAt
    apply split_derivative.mpr
    constructor
    · apply hleft.recover hl hx.1
      rintro t ⟨ht₁,ht₂⟩ u ⟨hu₁,hu₂⟩ htu
      exact sub_le_sub_left (hf.mono (a := x-u) (b := x-t)
        (by linarith) (by linarith) (by linarith [hx.2])) _
    · apply hright.recover hr (sub_pos.mpr hx.2)
      rintro t ⟨ht₁,ht₂⟩ u ⟨hu₁,hu₂⟩ htu
      exact sub_le_sub_right (hf.mono (a := x+t) (b := x+u)
        (by linarith [hx.1]) (by linarith) (by linarith)) _

end Erdos50
