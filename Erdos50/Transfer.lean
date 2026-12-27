module

public import Erdos50.Density

/-! Relative error bounds at the same scale as the prime cutoff.

For a large displacement t, the prefix must itself be in a window of
radius R+t to contribute. Averaging its conditional mass before applying
the tail estimate avoids losing a factor of 1/R in the comparison. -/

@[expose] public section
noncomputable section
open Filter Topology Nat
namespace Erdos50

def radius (Y : ℕ) : ℝ := 1 / Y

def LossAt (Y : ℕ) (e : ℝ) : Prop :=
  ∀ Z : ℕ, avg (tail Y Z) (fun z => 1 - z) ≤ e

def Control (x C : ℝ) (Y : ℕ) : Prop :=
  ∀ t : ℝ, radius Y ≤ t → mass Y (x-t) (x+t) ≤ C*t

variable {Y Z : ℕ} {a b x d R C q e : ℝ} {f : ℝ → ℝ}

lemma radius_pos (h : 0 < Y) : 0 < radius Y := by unfold radius; positivity

lemma radius_limit : Tendsto radius atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat

lemma loss_eventually (he : 0 < e) : ∀ᶠ Y : ℕ in atTop, LossAt Y (e * radius Y) :=
  tail_small he

lemma LossAt.mono (h : LossAt Y e) (he : e ≤ d) : LossAt Y d :=
  fun Z => (h Z).trans he

lemma transfer_lower (h : Y ≤ Z) (hL : LossAt Y (q*d)) (hd : 0 < d) (a b : ℝ) :
    (1-q) * mass Y a b ≤ mass Z (a-d) b := by
  let m := mass Y a b
  have hm : 0 ≤ m := mass_nonneg Y a b
  conv_rhs => rw [mass, tail_independent h]
  calc
    _ ≤ avg (tail Y Z) (fun z => avg (primesLE Y) (fun u => hit (a-d) b (z*u))) +
          (m/d) * avg (tail Y Z) (fun z => 1-z) - (m/d) * (q*d) := by
        have h₁ : avg (tail Y Z) (fun z => m) ≤
            avg (tail Y Z) (fun z =>
              avg (primesLE Y) (fun u => hit (a-d) b (z*u)) + (m/d)*(1-z)) := by
          apply avg_mono (primes_tail _ _)
          intro z _ hz
          by_cases hg : 1-z ≤ d
          · have he : m ≤ avg (primesLE Y) (fun u => hit (a-d) b (z*u)) := by
              apply avg_mono (primes_cut Y)
              intro u hu hu'
              have h₁ := mul_le_of_le_one_left hu.le hz
              have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr hz) hu'
              unfold hit
              rw [sub_mul, one_mul] at h₂
              split_ifs <;> grind
            exact he.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hz)))
          · have he : (0 : ℝ) ≤ avg (primesLE Y) (fun u => hit (a-d) b (z*u)) := by
              rw [← avg_const (primes_cut Y) 0]
              apply avg_mono (primes_cut Y)
              intros
              unfold hit
              split <;> norm_num
            have hk := mul_le_mul_of_nonneg_left (not_le.mp hg).le (div_nonneg hm hd.le)
            rw [div_mul_cancel₀ _ hd.ne'] at hk
            exact hk.trans (le_add_of_nonneg_left he)
        rw [avg_const (primes_tail Y Z), avg_add, avg_mul] at h₁
        change (1-q) * m ≤ _
        rw [show (m/d)*(q*d) = q*m by field_simp]
        linarith
    _ ≤ _ := sub_le_iff_le_add.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (hL Z) (by positivity : 0 ≤ m/d)) _)

lemma transfer_upper (h : Y ≤ Z) (hL : LossAt Y (q*d)) (hd : 0 < d)
    (hC : 0 ≤ C) (hc : Control x C Y) (hR : radius Y ≤ R)
    (ha : x-R ≤ a) (hb : b ≤ x+R) :
    mass Z a b ≤ mass Y a (b+d) + C*(R+d)*q := by
  have hr : 0 ≤ R := (by unfold radius; positivity : 0 ≤ radius Y).trans hR
  conv_lhs => rw [mass, tail_independent h]
  calc
    _ ≤ avg (tail Y Z) (fun z => mass Y a (b+d) + C*(R+d)/d * (1-z)) := by
      apply avg_mono (primes_tail _ _)
      intro z _ hz
      have hz' := sub_nonneg.mpr hz
      by_cases hg : 1-z ≤ d
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        apply avg_mono (primes_cut Y)
        intro u hu hu'
        have h₁ := mul_le_of_le_one_left hu.le hz
        have h₂ := mul_le_of_le_one_right hz' hu'
        unfold hit
        rw [sub_mul, one_mul] at h₂
        split_ifs <;> grind
      · have he := hc (R+(1-z)) (by linarith)
        refine le_trans (b := mass Y (x-(R+(1-z))) (x+(R+(1-z)))) ?_ (he.trans ?_)
        · apply avg_mono (primes_cut Y)
          intro u hu hu'
          have h₁ := mul_le_of_le_one_left hu.le hz
          have h₂ := mul_le_of_le_one_right hz' hu'
          unfold hit
          rw [sub_mul, one_mul] at h₂
          split_ifs <;> grind
        · refine le_trans ?_ (le_add_of_nonneg_left (mass_nonneg _ _ _))
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          nlinarith [mul_nonneg (mul_nonneg hC hr) (sub_nonneg.mpr (not_le.mp hg).le)]
    _ ≤ _ := by
      rw [avg_add, avg_const (primes_tail _ _), avg_mul]
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left (hL Z) (by positivity : 0 ≤ C*(R+d)/d)).trans_eq ?_
      field_simp

theorem IsDistributionOfPhiRatio.lift_lower (hf : IsDistributionOfPhiRatio f)
    (hL : LossAt Y (q*d)) (hd : 0 < d)
    (ha : 0 ≤ a-2*d) (hab : a ≤ b) (hb : b ≤ 1) :
    (1-q) * mass Y a b ≤ f b - f (a-2*d) := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const d
  rw [zero_div] at ht
  have hm := ht.const_add (f b - f (a-2*d))
  rw [add_zero] at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_ge_atTop Y, eventually_gt_atTop 0] with Z hz hz'
  have he := (hf.compare ha (by linarith : a-2*d ≤ b) hb hd hz').1
  rw [show a-2*d+d = a-d by ring] at he
  exact (transfer_lower hz hL hd a b).trans he

theorem IsDistributionOfPhiRatio.lift_upper (hf : IsDistributionOfPhiRatio f)
    (hL : LossAt Y (q*d)) (hd : 0 < d)
    (hC : 0 ≤ C) (hc : Control x C Y) (hR : radius Y ≤ R)
    (h₁ : x-R ≤ a) (h₂ : b+d ≤ x+R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    f b - f a ≤ mass Y a (b+2*d) + C*(R+d)*q := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const d
  rw [zero_div] at ht
  have hm := ht.const_add (mass Y a (b+2*d) + C*(R+d)*q)
  rw [add_zero] at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_ge_atTop Y, eventually_gt_atTop 0] with Z hz hz'
  have he := transfer_upper hz hL hd hC hc hR h₁ h₂
  rw [show b+d+d = b+2*d by ring] at he
  exact (hf.compare ha hab hb hd hz').2.trans (add_le_add_left he _)

end Erdos50
