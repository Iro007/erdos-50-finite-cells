module

public import Erdos50.Patterns
public import Mathlib.NumberTheory.Chebyshev

/-! Uniform bounds on the mean loss from the omitted primes. The limit
uses only the zero density of primes via Chebyshev's estimate. -/

@[expose] public section
noncomputable section
open Finset Nat Filter Topology
namespace Erdos50

def tail (Y Z : ℕ) := primesLE Z \ primesLE Y

variable {Y Z : ℕ}

lemma primes_tail (Y Z : ℕ) : Primes (tail Y Z) :=
  (primes_cut Z).subset sdiff_subset

lemma mem_tail {p : ℕ} : p ∈ tail Y Z ↔ Y < p ∧ p ≤ Z ∧ p.Prime := by
  rw [tail, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

lemma tail_union (h : Y ≤ Z) : primesLE Y ∪ tail Y Z = primesLE Z := by
  apply union_sdiff_of_subset
  exact fun p hp => mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans h, (mem_primesLE.mp hp).2⟩

theorem tail_independent (h : Y ≤ Z) (g : ℝ → ℝ) :
    avg (primesLE Z) g = avg (tail Y Z) (fun z => avg (primesLE Y) (fun u => g (z*u))) := by
  conv_lhs => rw [← tail_union h]
  exact avg_union (primes_cut _) (primes_tail _ _) disjoint_sdiff_self_right g

lemma tail_crude (hY : 0 < Y) (Z : ℕ) :
    ∑ p ∈ tail Y Z, (p : ℝ)⁻¹ ^ 2 ≤ 1 / (Y : ℝ) := by
  by_cases h : Y ≤ Z
  · calc
      _ ≤ ∑ p ∈ (Ico Y Z).image Nat.succ, (p : ℝ)⁻¹ ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        intro p hp
        obtain ⟨h₁,h₂,_⟩ := mem_tail.mp hp
        exact mem_image.mpr ⟨p-1, mem_Ico.mpr (by omega), by omega⟩
      _ = ∑ i ∈ Ico Y Z, ((i+1 : ℕ) : ℝ)⁻¹ ^ 2 := sum_image (Nat.succ_injective.injOn)
      _ ≤ ∑ i ∈ Ico Y Z, (-(1 / ((i+1 : ℕ) : ℝ)) - -(1 / (i : ℝ))) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : (0 : ℝ) < i := by exact_mod_cast hY.trans_le (mem_Ico.mp hi).1
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        linarith
      _ ≤ _ := by
        rw [sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ))) h]
        linarith [show (0 : ℝ) ≤ 1 / (Z : ℝ) by positivity]
  · have he : tail Y Z = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,h₂,_⟩ := mem_tail.mp hp
      omega
    rw [he, sum_empty]
    positivity

private lemma primes_sparse {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (primeCounting N : ℝ) ≤ c * N := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((Real.tendsto_log_atTop.comp ht).const_div_atTop (Real.log 4)).add
    (ht.const_div_atTop 1)
  rw [zero_add] at hl
  filter_upwards [hl.eventually_lt_const hc, eventually_gt_atTop 1] with N h hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by positivity)
  have hb := Chebyshev.pi_le_log4_mul_div hn
  rw [Nat.floor_natCast] at hb
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg N)))
  simp only [Function.comp_apply, add_mul, div_mul_eq_mul_div]
  have hroot : 1 * (N : ℝ) / Real.sqrt N = Real.sqrt N := by
    rw [one_mul, div_eq_iff hs.ne', ← sq, Real.sq_sqrt (by positivity)]
  rw [hroot]

theorem tail_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ Z : ℕ,
      avg (tail Y Z) (fun z => 1 - z) ≤ η * (1 / (Y : ℝ)) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (2 / η)
  have hA' : (0 : ℝ) < A := (by positivity : (0 : ℝ) < 2 / η).trans hA
  have ha : 0 < A := by exact_mod_cast hA'
  have ht : Tendsto (fun Y : ℕ => Y*A) atTop atTop := tendsto_id.atTop_mul_const' ha
  filter_upwards [ht.eventually (primes_sparse (show 0 < η / (2 * A) by positivity)),
    eventually_gt_atTop 0] with Y hp hY Z
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  refine (mean_loss (primes_tail Y Z)).trans ?_
  have hsub : tail Y Z ⊆ tail Y (Y*A) ∪ tail (Y*A) Z := by
    intro p hm
    obtain ⟨h₁,h₂,h₃⟩ := mem_tail.mp hm
    exact mem_union.mpr ((le_or_gt p (Y*A)).imp (fun h => mem_tail.mpr ⟨h₁,h,h₃⟩)
      (fun h => mem_tail.mpr ⟨h,h₂,h₃⟩))
  have hd : Disjoint (tail Y (Y*A)) (tail (Y*A) Z) := by
    exact disjoint_left.mpr fun _ h k => (mem_tail.mp k).1.not_ge (mem_tail.mp h).2.1
  refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
  rw [sum_union hd]
  have hf : (∑ p ∈ tail Y (Y*A), (p : ℝ)⁻¹ ^ 2) ≤ (η/2) * (1 / Y) := by
    calc
      _ ≤ ∑ _p ∈ tail Y (Y*A), (Y : ℝ)⁻¹ ^ 2 := by
        refine sum_le_sum fun p h => pow_le_pow_left₀ (by positivity) (inv_anti₀ hy ?_) _
        exact_mod_cast (mem_tail.mp h).1.le
      _ = (#(tail Y (Y*A)) : ℝ) * (Y : ℝ)⁻¹ ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (η / (2 * A) * ((Y*A : ℕ) : ℝ)) * (Y : ℝ)⁻¹ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine le_trans ?_ hp
        exact_mod_cast (card_le_card (show tail Y (Y*A) ⊆ primesLE (Y*A) from
          sdiff_subset)).trans_eq (primesLE_card_eq_primeCounting _)
      _ = _ := by rw [Nat.cast_mul]; field_simp
  have hs := tail_crude (Nat.mul_pos hY ha) Z
  rw [Nat.cast_mul] at hs
  have hs' : 1 / ((Y : ℝ) * A) ≤ η/2 * (1 / Y) := by
    field_simp
    linarith [(div_lt_iff₀ hη).mp hA]
  linarith [hs.trans hs']

end Erdos50
