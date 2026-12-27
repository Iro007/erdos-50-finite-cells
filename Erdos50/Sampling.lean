module

public import Erdos50.Transfer

/-! A sampling lemma. Monotonicity permits recovery of the derivative
from cells at reciprocal integer scales, even if the endpoints in the
comparison have a small relative error. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Erdos50

def Tracks (F : ℝ → ℝ) (A : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    F ((1-2*e)*radius n) ≤ (A n + K*e)*radius n ∧
    (A n - K*e)*radius n ≤ F ((1+2*e)*radius n)

variable {F : ℝ → ℝ} {A : ℕ → ℝ} {K y c : ℝ}

lemma pos_event : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

lemma zero_right : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma scaled_radius (hc : 0 < c) :
    Tendsto (fun n => c * radius n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using radius_limit.const_mul c, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_pos hc (radius_pos hn)

private lemma scaled_limit (h : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 y)) (hc : 0 < c) :
    Tendsto (fun n => F (c * radius n) / radius n) atTop (𝓝 (y*c)) := by
  refine ((h.comp (scaled_radius hc)).mul_const c).congr fun n => ?_
  simp only [Function.comp_apply, div_mul_eq_mul_div, mul_comm (F _)]
  rw [mul_div_mul_left _ _ hc.ne']

theorem Tracks.sample (h : Tracks F A K)
    (hf : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 y)) : Tendsto A atTop (𝓝 y) := by
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 := Ioo_mem_nhdsGT (by norm_num)
  rw [tendsto_order]
  constructor
  · intro a ha
    have ht : Tendsto (fun e : ℝ => y*(1-2*e)-K*e) (𝓝[>] 0) (𝓝 y) := by
      simpa using (((zero_right.const_mul 2).const_sub 1).const_mul y).sub (zero_right.const_mul K)
    obtain ⟨e,⟨_,he'⟩,hm,hl⟩ := (he.and (h.and (ht.eventually_const_lt ha))).exists
    have hs := ((scaled_limit hf (show 0 < 1-2*e by linarith)).sub_const (K*e)).eventually_const_lt hl
    filter_upwards [hs, hm, eventually_gt_atTop 0] with n hn hm hn'
    linarith [(div_le_iff₀ (radius_pos hn')).mpr hm.1]
  · intro a ha
    have ht : Tendsto (fun e : ℝ => y*(1+2*e)+K*e) (𝓝[>] 0) (𝓝 y) := by
      simpa using (((zero_right.const_mul 2).const_add 1).const_mul y).add (zero_right.const_mul K)
    obtain ⟨e,⟨he',_⟩,hm,hl⟩ := (he.and (h.and (ht.eventually_lt_const ha))).exists
    have hs := ((scaled_limit hf (show 0 < 1+2*e by positivity)).add_const (K*e)).eventually_lt_const hl
    filter_upwards [hs, hm, eventually_gt_atTop 0] with n hn hm hn'
    linarith [(le_div_iff₀ (radius_pos hn')).mpr hm.2]

private def sampleAt (c t : ℝ) : ℕ := ⌈c/t⌉₊

private lemma sample_top (hc : 0 < c) : Tendsto (sampleAt c) (𝓝[>] 0) atTop := by
  unfold sampleAt
  simpa only [Function.comp_def, div_eq_mul_inv] using
    tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)

private lemma sample_scale (hc : 0 < c) :
    Tendsto (fun t => (sampleAt c t : ℝ)*t) (𝓝[>] 0) (𝓝 c) := by
  have ht := zero_right.const_add c
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [pos_event] with t h
    exact (div_le_iff₀ h).mp (Nat.le_ceil _)
  · filter_upwards [pos_event] with t h
    have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ c/t by positivity)) h
    rw [add_mul, div_mul_cancel₀ _ h.ne', one_mul] at he
    exact he.le

theorem Tracks.recover (h : Tracks F A K) (ha : Tendsto A atTop (𝓝 y))
    {r : ℝ} (hr : 0 < r) (hm : MonotoneOn F (Set.Ioo 0 r)) :
    Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 y) := by
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 := Ioo_mem_nhdsGT (by norm_num)
  rw [tendsto_order]
  constructor
  · intro a h₀
    have ht : Tendsto (fun e : ℝ => (y-K*e)/(1+3*e)) (𝓝[>] 0) (𝓝 y) := by
      simpa [Pi.div_def] using ((zero_right.const_mul K).const_sub y).div
        ((zero_right.const_mul 3).const_add 1) (by norm_num)
    obtain ⟨e,⟨he',_⟩,hw,hl⟩ := (he.and (h.and (ht.eventually_const_lt h₀))).exists
    have hc : 0 < 1+3*e := by positivity
    have hs := sample_top hc
    have ht' := (((ha.comp hs).sub_const (K*e)).div (sample_scale hc) hc.ne').eventually_const_lt hl
    filter_upwards [ht', hs.eventually hw, hs.eventually (eventually_gt_atTop 0),
      Ioo_mem_nhdsGT hr, (sample_scale hc).eventually_const_lt (show 1+2*e < 1+3*e by linarith)]
      with t h₁ h₂ hn h₃ h₄
    let n := sampleAt (1+3*e) t
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : (1+2*e)*radius n < t := by
      rw [radius, ← mul_div_assoc, mul_one, div_lt_iff₀ hn', mul_comm t]
      exact h₄
    have hf := hm ⟨mul_pos (by positivity) (radius_pos hn), hd.trans h₃.2⟩ h₃ hd.le
    refine h₁.trans_le ?_
    change (A n - K*e) / ((n : ℝ)*t) ≤ F t / t
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by simpa [radius, div_eq_mul_inv, n] using h₂.2.trans hf) h₃.1.le
  · intro a h₀
    have ht : Tendsto (fun e : ℝ => (y+K*e)/(1-3*e)) (𝓝[>] 0) (𝓝 y) := by
      simpa [Pi.div_def] using ((zero_right.const_mul K).const_add y).div
        ((zero_right.const_mul 3).const_sub 1) (by norm_num)
    obtain ⟨e,⟨he',he''⟩,hw,hl⟩ := (he.and (h.and (ht.eventually_lt_const h₀))).exists
    have hc : 0 < 1-3*e := by linarith
    have hc' : 0 < 1-2*e := by linarith
    have hs := sample_top hc
    have ht' := (((ha.comp hs).add_const (K*e)).div (sample_scale hc) hc.ne').eventually_lt_const hl
    filter_upwards [ht', hs.eventually hw, hs.eventually (eventually_gt_atTop 0),
      Ioo_mem_nhdsGT hr, (sample_scale hc).eventually_lt_const (show 1-3*e < 1-2*e by linarith),
      hs.eventually ((scaled_radius hc').eventually (Ioo_mem_nhdsGT hr))]
      with t h₁ h₂ hn h₃ h₄ h₅
    let n := sampleAt (1-3*e) t
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : t < (1-2*e)*radius n := by
      rw [radius, ← mul_div_assoc, mul_one, lt_div_iff₀ hn', mul_comm]
      exact h₄
    have hf := hm h₃ h₅ hd.le
    refine lt_of_le_of_lt ?_ h₁
    change F t / t ≤ (A n + K*e) / ((n : ℝ)*t)
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by simpa [radius, div_eq_mul_inv, n] using hf.trans h₂.1) h₃.1.le

end Erdos50
