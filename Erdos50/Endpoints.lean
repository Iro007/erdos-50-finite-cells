module

public import Erdos50.Criterion

/-! The endpoints in the relative derivative question.
We use a bounded negative moment at zero and an elementary lower
bound for the mass of the empty pattern at one. -/

@[expose] public section
noncomputable section
open Finset Nat Filter Topology
namespace Erdos50

variable {f : ℝ → ℝ} {s : Finset ℕ} {x y : ℝ}

private lemma inv_sq (hs : Primes s) :
    avg s (fun u => u⁻¹ ^ 2) ≤ Real.exp (8 * ∑ p ∈ s, (p : ℝ)⁻¹ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' := hs.subset (subset_insert p s)
    let q : ℝ := (p : ℝ)⁻¹
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q ≤ 1/2 := by
      rw [show q = 1 / (p : ℝ) by simp [q]]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
    have h₁ : (1-q)⁻¹ ^ 2 ≤ 1 + 8*q := by
      rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by nlinarith : 0 < (1-q)^2)]
      have h : 1/4 ≤ (1-q)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h hq]
    have h₂ : 1-q + q * (1-q)⁻¹ ^ 2 ≤ Real.exp (8*q^2) := by
      nlinarith [mul_le_mul_of_nonneg_left h₁ hq, Real.add_one_le_exp (8*q^2)]
    rw [avg_insert hs' hp hps, sum_insert hps, mul_add, Real.exp_add]
    simp only [mul_inv, mul_pow, avg_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul h₂ (ih hs') ?_ (Real.exp_pos _).le
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private lemma small_values (Y : ℕ) (hx : 0 < x) :
    mass Y 0 x ≤ x^2 * Real.exp 8 := by
  have h := tail_crude (show 0 < 1 by decide) Y
  simp only [tail, primesLE_one, sdiff_empty, Nat.cast_one, div_one] at h
  calc
    _ ≤ avg (primesLE Y) (fun u => x^2 * u⁻¹ ^ 2) := by
      apply avg_mono (primes_cut Y)
      intro u hu _
      unfold hit
      split
      · next h' =>
        rw [← mul_pow, ← div_eq_mul_inv]
        exact one_le_pow₀ ((one_le_div hu).mpr h'.2.le)
      · positivity
    _ ≤ _ := by
      rw [avg_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact (inv_sq (primes_cut _)).trans (Real.exp_le_exp.mpr (by linarith))

lemma IsDistributionOfPhiRatio.near_zero (hf : IsDistributionOfPhiRatio f)
    (hx : 0 < x) (hx' : x ≤ 1) : f x - f 0 ≤ (x+x)^2 * Real.exp 8 := by
  have ht := (radius_limit.div_const x).const_add ((x+x)^2 * Real.exp 8)
  rw [zero_div, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with Y hY
  exact (hf.compare le_rfl hx.le hx' hx hY).2.trans
    (add_le_add_left (small_values Y (add_pos hx hx)) _)

theorem IsDistributionOfPhiRatio.at_zero (hf : IsDistributionOfPhiRatio f)
    (hd : HasDerivWithinAt f y (Set.Icc 0 1) 0) : y ≤ 0 := by
  have ht : Tendsto radius atTop (𝓝[Set.Icc 0 1 \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨radius_limit, ?_⟩
    filter_upwards [eventually_gt_atTop 0, radius_limit.eventually_lt_const zero_lt_one]
      with Y hY hr
    exact ⟨⟨(radius_pos hY).le, hr.le⟩, (radius_pos hY).ne'⟩
  have hlim := radius_limit.const_mul (4*Real.exp 8)
  rw [mul_zero] at hlim
  apply le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht) hlim
  filter_upwards [eventually_gt_atTop 0, radius_limit.eventually_lt_const zero_lt_one]
    with Y hY hr
  rw [Function.comp_apply, slope_def_field, sub_zero, div_le_iff₀ (radius_pos hY)]
  exact (hf.near_zero (radius_pos hY) hr.le).trans_eq (by ring)

lemma IsDistributionOfPhiRatio.one (hf : IsDistributionOfPhiRatio f) : f 1 = 1 := by
  have hc : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  apply le_antisymm (hf.bounds hc).2
  have ht := radius_limit.const_sub 1
  rw [sub_zero] at ht
  apply le_of_tendsto_of_tendsto ht (frequency hf hc)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0 : ℝ) < N := by positivity
  have hl (i : ℕ) : 1 - (if i = 0 then (1 : ℝ) else 0) ≤
      (if value (i+1) < 1 then 1 else 0) := by
    by_cases hi : i = 0
    · simp [hi, value]
    · have hv : value (i+1) < 1 := (div_lt_one (by positivity : (0 : ℝ) < (i+1 : ℕ))).mpr
        (by exact_mod_cast Nat.totient_lt (i+1) (by omega))
      simp [hi, hv]
  rw [radius, le_div_iff₀ hn, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  simpa [sum_sub_distrib, hN] using sum_le_sum (s := range N) (fun i _ => hl i)

def emptyWeight (Y : ℕ) : ℝ := ∏ p ∈ primesLE Y, (1 - (p : ℝ)⁻¹)

private lemma empty_pattern (hs : Primes s) :
    avg s (hit 1 2) = ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => norm_num [avg_empty, hit]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' := hs.subset (subset_insert p s)
    have he : avg s (fun u => hit 1 2 ((1 - (p : ℝ)⁻¹) * u)) = 0 := by
      unfold avg
      rw [sum_eq_zero, zero_div]
      intro i _
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have h := (mul_le_of_le_one_right (factor_pos hp).le (ratio_bounds hs' i).2).trans_lt
        (sub_lt_self 1 (by positivity))
      simp [hit, h.not_ge]
    rw [avg_insert hs' hp hps, prod_insert hps, ih hs', he, mul_zero, add_zero]

private lemma odds_bound (Y : ℕ) :
    1 / (2 * (Y : ℝ) + 1) ≤
      (∏ k ∈ range Y, (1 - ((2*k+3 : ℕ) : ℝ)⁻¹))^2 := by
  induction Y with
  | zero => norm_num
  | succ Y ih =>
    rw [prod_range_succ, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sq_nonneg _))
    push_cast
    have hy : 0 ≤ (Y : ℝ) := by positivity
    field_simp
    nlinarith

lemma emptyWeight_bound (Y : ℕ) :
    1 / (4*(2 * (Y : ℝ) + 1)) ≤ (emptyWeight Y)^2 := by
  let t := (range Y).image fun k => 2*k+3
  have hsub : primesLE Y ⊆ insert 2 t := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_primesLE.mp hp
    rcases hp.eq_two_or_odd with h₂ | h₂
    · exact mem_insert.mpr (.inl h₂)
    · have := hp.two_le
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨(p-3)/2, mem_range.mpr (by omega), by omega⟩))
  have ht (i : ℕ) (hi : i ∈ insert 2 t) : (0 : ℝ) ≤ 1 - (i : ℝ)⁻¹ := by
    have hi' : 1 < i := by
      rcases mem_insert.mp hi with rfl | hi
      · decide
      · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
        omega
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hi'))).le
  have hle := prod_le_prod_of_subset_of_le_one₀ hsub ht
    (by intros; exact sub_le_self _ (by positivity))
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg ht) hle 2)
  rw [prod_insert (show 2 ∉ t by simp [t]), prod_image (by
    intro a _ b _ h
    dsimp at h
    omega), mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (odds_bound Y) (sq_nonneg _))
  norm_num
  exact le_of_eq (by ring)

lemma IsDistributionOfPhiRatio.near_one (hf : IsDistributionOfPhiRatio f) {Y : ℕ}
    (hr : 0 < radius Y) (hr' : 2*radius Y < 1)
    (hl : LossAt Y ((1/2)*radius Y)) :
    (1/2)*emptyWeight Y ≤ f 1 - f (1-2*radius Y) := by
  let r := radius Y
  have ht := (radius_limit.div_const r).const_add (f 1 - f (1-2*r))
  rw [zero_div, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop Y, eventually_gt_atTop 0] with Z hZ hZ'
  have hu := (hf.compare (a := 0) (b := 1-2*r) le_rfl (by unfold r; linarith)
    (by unfold r; linarith) hr hZ').2
  have ht' := transfer_lower hZ hl hr 1 2
  rw [show mass Y 1 2 = emptyWeight Y from empty_pattern (primes_cut Y)] at ht'
  have he := mass_add Z (show 0 ≤ 1-r by unfold r; linarith) (show 1-r ≤ 2 by unfold r; linarith)
  rw [show 1-2*r+radius Y = 1-r by unfold r; ring] at hu
  have h0 : f 0 = 0 := by
    have h := hf 0 ⟨le_rfl, zero_le_one⟩
    simp [show ∀ n : ℕ, ¬ (n.totient : ℝ) < 0 from fun n => not_lt.mpr (by positivity)] at h
    exact h.symm
  rw [hf.one]
  change _ ≤ 1 - f (1-2*r) + 1/(Z : ℝ)/r
  linarith [mass_le_one Z 0 2]

theorem IsDistributionOfPhiRatio.at_one (hf : IsDistributionOfPhiRatio f) :
    ¬ HasDerivWithinAt f y (Set.Icc 0 1) 1 := by
  intro hd
  have hr := radius_limit.const_mul 2
  rw [mul_zero] at hr
  have ht : Tendsto (fun Y => 1-2*radius Y) atTop (𝓝[Set.Icc 0 1 \ {1}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.const_sub 1, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hr.eventually_lt_const zero_lt_one] with Y hY hr'
    have hp := radius_pos hY
    exact ⟨⟨by linarith, by linarith⟩, (show 1-2*radius Y < 1 by linarith).ne⟩
  let K := |y|+1
  have hk : y < K := by unfold K; linarith [le_abs_self y]
  have hu := ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht).eventually_lt_const hk
  have hy : ∀ᶠ Y : ℕ in atTop, 192*K^2 < (Y : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨Y,hY,hY',hr',hl,hs⟩ := ((eventually_gt_atTop 1).and
    (hy.and ((hr.eventually_lt_const zero_lt_one).and
    ((loss_eventually (show (0 : ℝ) < 1/2 by norm_num)).and hu)))).exists
  have hY₁ : (1 : ℝ) < Y := by exact_mod_cast hY
  have hY₀ : (0 : ℝ) < Y := by positivity
  have hp := radius_pos (by omega : 0 < Y)
  rw [Function.comp_apply, slope_def_field, div_lt_iff_of_neg (by linarith :
    1 - 2*radius Y - 1 < 0)] at hs
  have he : emptyWeight Y ≤ 4*K / Y := by
    rw [show 4*K / Y = 4*K*radius Y by unfold radius; ring]
    linarith [hf.near_one hp hr' hl]
  have he' : 0 ≤ emptyWeight Y := prod_nonneg fun p h => (factor_pos (primes_cut _ _ h)).le
  have hb := (emptyWeight_bound Y).trans (pow_le_pow_left₀ he' he 2)
  field_simp at hb
  nlinarith [mul_lt_mul_of_pos_right hY' hY₀,
    mul_le_mul_of_nonneg_left hY₁.le (sq_nonneg K)]

/-- The full relative derivative question for any distribution satisfying the
natural density hypotheses is equivalent to an assertion about finite sums. -/
theorem erdos50_iff (hf : IsDistributionOfPhiRatio f) :
    (¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x) ↔
    (¬∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y > 0,
      Tendsto (leftCell x) atTop (𝓝 y) ∧ Tendsto (rightCell x) atTop (𝓝 y)) := by
  apply not_congr
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,y,hy,hd⟩
    rcases hx.eq_or_lt with rfl | hx
    · exact (hy.not_ge (hf.at_zero hd)).elim
    rcases hx'.eq_or_lt with rfl | hx'
    · exact (hf.at_one hd).elim
    exact ⟨x,⟨hx,hx'⟩,y,hy,(derivative_iff_cells hf ⟨hx,hx'⟩).mp hd⟩
  · rintro ⟨x,hx,y,hy,hl,hr⟩
    exact ⟨x,⟨hx.1.le,hx.2.le⟩,y,hy,(derivative_iff_cells hf hx).mpr ⟨hl,hr⟩⟩

end Erdos50
