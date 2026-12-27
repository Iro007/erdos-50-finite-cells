module

public import Erdos50.Tail
public import Mathlib.Data.Set.Card

/-! Relating an asymptotic density on the integers to the periodic average.
No continuity of the distribution, representation by an infinite random
product, or rate of convergence in the definition of density is assumed. -/

@[expose] public section
noncomputable section
open Finset Nat Filter Topology
namespace Erdos50

/-- The natural-density definition, specialized to ℕ with the whole
ambient set as in Formal Conjectures, Erdős 50. -/
def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun N : ℕ =>
      (({n : ℕ | (n.totient : ℝ) < c * n} ∩ Set.Iio N).ncard : ℝ) / N)
      atTop (𝓝 (f c))

def hit (a b u : ℝ) : ℝ := if a ≤ u ∧ u < b then 1 else 0

def mass (Y : ℕ) (a b : ℝ) : ℝ := avg (primesLE Y) (hit a b)

def value (n : ℕ) := (n.totient : ℝ) / n

variable {Y Z N : ℕ} {a b c d x : ℝ} {f : ℝ → ℝ}

lemma hit_mono (ha : c ≤ a) (hb : b ≤ d) (u : ℝ) : hit a b u ≤ hit c d u := by
  unfold hit
  split_ifs <;> grind

lemma mass_mono (Y : ℕ) (ha : c ≤ a) (hb : b ≤ d) : mass Y a b ≤ mass Y c d :=
  avg_mono (primes_cut Y) fun u _ _ => hit_mono ha hb u

lemma mass_nonneg (Y : ℕ) (a b : ℝ) : 0 ≤ mass Y a b := by
  simpa only [mass, avg_const (primes_cut Y)] using
    (avg_mono (f := fun _ => 0) (g := hit a b) (primes_cut Y) (by
      intros; unfold hit; split <;> norm_num))

lemma mass_le_one (Y : ℕ) (a b : ℝ) : mass Y a b ≤ 1 := by
  simpa only [mass, avg_const (primes_cut Y)] using
    (avg_mono (f := hit a b) (g := fun _ => 1) (primes_cut Y) (by
      intros; unfold hit; split <;> norm_num))

lemma mass_add (Y : ℕ) (h : a ≤ b) (k : b ≤ c) :
    mass Y a b + mass Y b c = mass Y a c := by
  unfold mass
  rw [← avg_add]
  congr 1
  funext u
  unfold hit
  split_ifs <;> grind

lemma ratio_exact {n : ℕ} (hn : n ≠ 0) (h : n ≤ N) : ratio (primesLE N) n = value n := by
  have hp : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (totient_eq_mul_prod_factors n)
  have hs : (primesLE N).filter (· ∣ n) = n.primeFactors := by
    ext p
    rw [mem_filter, mem_primesLE]
    exact ⟨fun h' => mem_primeFactors.mpr ⟨h'.1.2,h'.2,hn⟩, fun h' =>
      ⟨⟨(le_of_mem_primeFactors h').trans h, (mem_primeFactors.mp h').1⟩,
        (mem_primeFactors.mp h').2.1⟩⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [value, hp, mul_div_cancel_left₀ _ hn', ratio, ← prod_filter, hs]

private lemma ratio_loss {s : Finset ℕ} (hs : Primes s) (n : ℕ) :
    1 - ratio s n ≤ ∑ p ∈ s, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [ratio]
  | @insert p s hps ih =>
    have hs' : Primes s := hs.subset (subset_insert _ _)
    rw [sum_insert hps, ratio, prod_insert hps]
    change 1 - _ * ratio s n ≤ _
    split_ifs
    · nlinarith [ih hs', mul_le_mul_of_nonneg_left (ratio_bounds hs' n).2
        (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity)]
    · simpa using ih hs'

lemma value_loss (h : Y ≤ N) {n : ℕ} (hn : n ∈ range N) :
    value (n+1) ≤ ratio (primesLE Y) (n+1) ∧
    ratio (primesLE Y) (n+1) - value (n+1) ≤
      ∑ p ∈ tail Y N, if p ∣ n+1 then (p : ℝ)⁻¹ else 0 := by
  have hv : value (n+1) = ratio (primesLE Y) (n+1) * ratio (tail Y N) (n+1) := by
    rw [← ratio_exact (Nat.succ_ne_zero n) (show n+1 ≤ N from mem_range.mp hn)]
    conv_lhs => rw [← tail_union h, ratio, prod_union disjoint_sdiff_self_right]
    rfl
  rw [hv]
  have hy := ratio_bounds (primes_cut Y) (n+1)
  have ht := ratio_bounds (primes_tail Y N) (n+1)
  refine ⟨mul_le_of_le_one_right hy.1.le ht.2, ?_⟩
  rw [← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) hy.2).trans
    (ratio_loss (primes_tail Y N) _)

lemma sum_loss (hY : 0 < Y) (h : Y ≤ N) :
    ∑ n ∈ range N, (ratio (primesLE Y) (n+1) - value (n+1)) ≤
      N * (1 / (Y : ℝ)) := by
  refine (sum_le_sum fun n hn => (value_loss h hn).2).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_crude hY N) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter, sum_const, card_multiples, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc, sq]

lemma frequency (hf : IsDistributionOfPhiRatio f) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, if value (n+1) < c then (1 : ℝ) else 0) / N)
      atTop (𝓝 (f c)) := by
  have hn : Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Nat.cast_succ, add_div, div_self (by positivity : (N : ℝ) ≠ 0)]
  have h := ((hf c hc).comp (tendsto_add_atTop_nat 1)).mul hn
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have he : {n : ℕ | (n.totient : ℝ) < c * n} ∩ Set.Iio (N+1) =
      ↑((range (N+1)).filter (fun n : ℕ => (n.totient : ℝ) < c * n)) := by
    ext n
    simp [and_comm]
  simp only [Function.comp_apply, he, Set.ncard_coe_finset]
  rw [div_mul_div_cancel₀ (by positivity : ((N+1 : ℕ) : ℝ) ≠ 0)]
  have he' (n : ℕ) : value (n+1) < c ↔ ((n+1).totient : ℝ) < c * (n+1 : ℕ) :=
    div_lt_iff₀ (by positivity)
  simp only [← sum_boole, sum_range_succ', he']
  simp

lemma IsDistributionOfPhiRatio.interval (hf : IsDistributionOfPhiRatio f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, hit a b (value (n+1))) / N)
      atTop (𝓝 (f b - f a)) := by
  refine ((frequency hf ⟨ha.trans hab, hb⟩).sub (frequency hf ⟨ha, hab.trans hb⟩)).congr ?_
  intro N
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intros
  unfold hit
  split_ifs <;> grind

private lemma period_average (Y : ℕ) (a b : ℝ) (h : 0 < N) :
    (∑ n ∈ range (N * period (primesLE Y)), hit a b (ratio (primesLE Y) (n+1))) /
      ((N * period (primesLE Y) : ℕ) : ℝ) = mass Y a b := by
  let s := primesLE Y
  let P := N * period s
  let g (n : ℕ) := hit a b (ratio s n)
  have he : g P = g 0 := by
    refine congrArg (hit a b) (prod_congr rfl fun p hp => ?_)
    have hd : p ∣ P := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
    simp [hd]
  have he' : (∑ n ∈ range P, g (n+1)) = ∑ n ∈ range P, g n := by
    have hs := sum_range_succ' g P
    rw [sum_range_succ, he] at hs
    exact (add_right_cancel hs).symm
  rw [he', sum_repeated, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (N : ℝ) ≠ 0)]
  rfl

lemma IsDistributionOfPhiRatio.bounds (hf : IsDistributionOfPhiRatio f)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f c ∧ f c ≤ 1 := by
  refine ⟨ge_of_tendsto (frequency hf hc) ?_, le_of_tendsto (frequency hf hc) ?_⟩
  · exact Eventually.of_forall fun N => div_nonneg
      (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < N), one_mul]
    exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ => by split <;> norm_num).trans_eq
      (by simp)

lemma IsDistributionOfPhiRatio.mono (hf : IsDistributionOfPhiRatio f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : f a ≤ f b := by
  apply sub_nonneg.mp
  apply ge_of_tendsto (hf.interval ha hab hb)
  exact Eventually.of_forall fun N => div_nonneg
    (sum_nonneg fun i _ => by unfold hit; split <;> norm_num) (by positivity)

private lemma compare_hit (a b : ℝ) (hd : 0 < d) {u v : ℝ} (hu : v ≤ u) :
    hit (a+d) b u ≤ hit a b v + (u-v)/d ∧
    hit a b v ≤ hit a (b+d) u + (u-v)/d := by
  have h₀ := div_nonneg (sub_nonneg.mpr hu) hd.le
  have h₁ : d ≤ u-v → 1 ≤ (u-v)/d := fun h => (le_div_iff₀ hd).mpr (by simpa)
  unfold hit
  split_ifs <;> grind

/-- A coarse comparison for a fixed cutoff. We send this cutoff to infinity
only after using the sharper bounds between two finite prime sets. -/
theorem IsDistributionOfPhiRatio.compare (hf : IsDistributionOfPhiRatio f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hd : 0 < d) (hY : 0 < Y) :
    mass Y (a+d) b ≤ f b - f a + (1 / Y) / d ∧
    f b - f a ≤ mass Y a (b+d) + (1 / Y) / d := by
  let P := period (primesLE Y)
  have hp : 0 < P := (primes_cut Y).period_pos
  have ht : Tendsto (fun n : ℕ => n*P) atTop atTop := tendsto_id.atTop_mul_const' hp
  have he := (hf.interval ha hab hb).comp ht
  have hh : ∀ᶠ n : ℕ in atTop,
      mass Y (a+d) b ≤ (∑ i ∈ range (n*P), hit a b (value (i+1))) / (n*P : ℕ) + (1/Y)/d ∧
      (∑ i ∈ range (n*P), hit a b (value (i+1))) / (n*P : ℕ) ≤
        mass Y a (b+d) + (1/Y)/d := by
    filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop Y)]
      with n hn hy
    let N := n * P
    have hn' : (0 : ℝ) < N := by exact_mod_cast Nat.mul_pos hn hp
    let loss (i : ℕ) := (ratio (primesLE Y) (i+1) - value (i+1)) / d
    have hl : (∑ i ∈ range N, loss i) / N ≤ (1/Y)/d := by
      unfold loss
      rw [← sum_div, div_right_comm, div_le_div_iff_of_pos_right hd, div_le_iff₀ hn', mul_comm]
      exact sum_loss hY hy
    have hi (i) (h : i ∈ range N) := compare_hit a b hd (value_loss hy h).1
    rw [← period_average Y (a+d) b hn, ← period_average Y a (b+d) hn]
    constructor
    · refine le_trans ?_ (add_le_add_right hl _)
      rw [← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i h => (hi i h).1) hn'.le
    · refine le_trans ?_ (add_le_add_right hl _)
      rw [← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i h => (hi i h).2) hn'.le
  exact ⟨ge_of_tendsto (he.add_const _) (hh.mono fun _ h => h.1),
    le_of_tendsto he (hh.mono fun _ h => h.2)⟩

end Erdos50
