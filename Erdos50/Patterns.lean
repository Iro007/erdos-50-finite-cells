module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The exact distribution of the Euler product with finitely many primes.
Separating one prime in an average over a period gives an elementary
proof of independence. -/

@[expose] public section
noncomputable section
open Finset Nat
namespace Erdos50

def Primes (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime

def period (s : Finset ℕ) := ∏ p ∈ s, p

def ratio (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, if p ∣ n then 1 - (p : ℝ)⁻¹ else 1

def avg (s : Finset ℕ) (g : ℝ → ℝ) : ℝ :=
  (∑ n ∈ range (period s), g (ratio s n)) / period s

variable {s t : Finset ℕ} {p : ℕ}

lemma primes_cut (Y : ℕ) : Primes (primesLE Y) :=
  fun _ hp => (mem_primesLE.mp hp).2

lemma Primes.subset (hs : Primes s) (ht : t ⊆ s) : Primes t :=
  fun p hp => hs p (ht hp)

lemma Primes.union (hs : Primes s) (ht : Primes t) : Primes (s ∪ t) :=
  fun p hp => (mem_union.mp hp).elim (hs p) (ht p)

lemma Primes.period_pos (hs : Primes s) : 0 < period s :=
  prod_pos fun p hp => (hs p hp).pos

lemma factor_pos (hp : p.Prime) : (0 : ℝ) < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma ratio_bounds (hs : Primes s) (n : ℕ) :
    0 < ratio s n ∧ ratio s n ≤ 1 := by
  have hf (p) (hp : p ∈ s) :
      (if p ∣ n then 1 - (p : ℝ)⁻¹ else 1) ∈ Set.Ioc (0 : ℝ) 1 := by
    split_ifs
    · exact ⟨factor_pos (hs _ hp), sub_le_self _ (by positivity)⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  exact ⟨prod_pos fun p hp => (hf p hp).1,
    prod_le_one₀ (fun p hp => (hf p hp).1.le) fun p hp => (hf p hp).2⟩

lemma avg_mono {f g : ℝ → ℝ} (hs : Primes s)
    (h : ∀ u, 0 < u → u ≤ 1 → f u ≤ g u) : avg s f ≤ avg s g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun n _ => h _ (ratio_bounds hs n).1 (ratio_bounds hs n).2

lemma avg_const (hs : Primes s) (c : ℝ) : avg s (fun _ => c) = c := by
  have h : (period s : ℝ) ≠ 0 := by exact_mod_cast hs.period_pos.ne'
  simp [avg, mul_div_cancel_left₀, h]

lemma avg_add (s : Finset ℕ) (f g : ℝ → ℝ) :
    avg s (fun u => f u + g u) = avg s f + avg s g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_mul (s : Finset ℕ) (c : ℝ) (f : ℝ → ℝ) :
    avg s (fun u => c * f u) = c * avg s f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_empty (g : ℝ → ℝ) : avg ∅ g = g 1 := by
  simp [avg, period, ratio]

lemma sum_repeated (s : Finset ℕ) (p : ℕ) (g : ℝ → ℝ) :
    ∑ n ∈ range (p * period s), g (ratio s n) =
      (p : ℝ) * ∑ n ∈ range (period s), g (ratio s n) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul, add_right_inj]
    refine sum_congr rfl fun n _ => congrArg g ?_
    refine prod_congr rfl fun q hq => ?_
    have hd : q ∣ p * period s := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) _
    simp only [Nat.dvd_add_right hd]

private lemma sum_multiples (hs : Primes s) (hp : p.Prime) (hps : p ∉ s) (g : ℝ → ℝ) :
    (∑ n ∈ range (p * period s) with p ∣ n, g (ratio s n)) =
      ∑ n ∈ range (period s), g (ratio s n) := by
  symm
  refine sum_bij' (fun n _ => p * n) (fun n _ => n / p) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      (mem_range.mp hn) hp.pos), dvd_mul_right _ _⟩
  · intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rw [mul_comm]; exact mem_range.mp (mem_filter.mp hn).1))
  · exact fun n _ => Nat.mul_div_cancel_left n hp.pos
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro n _
    refine congrArg g (prod_congr rfl fun q hq => ?_)
    have hqp : ¬q ∣ p := fun h =>
      hps (((Nat.dvd_prime hp).mp h).resolve_left (hs q hq).ne_one ▸ hq)
    simp only [(hs q hq).dvd_mul, hqp, false_or]

theorem avg_insert (hs : Primes s) (hp : p.Prime) (hps : p ∉ s) (g : ℝ → ℝ) :
    avg (insert p s) g =
      (1 - (p : ℝ)⁻¹) * avg s g +
        (p : ℝ)⁻¹ * avg s (fun u => g ((1 - (p : ℝ)⁻¹) * u)) := by
  let G (u : ℝ) := g ((1 - (p : ℝ)⁻¹) * u) - g u
  have per : period (insert p s) = p * period s := prod_insert hps
  have eq (n : ℕ) :
      g (ratio (insert p s) n) = g (ratio s n) + if p ∣ n then G (ratio s n) else 0 := by
    simp only [ratio, prod_insert hps]
    split_ifs <;> simp [G]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs' : (period s : ℝ) ≠ 0 := by exact_mod_cast hs.period_pos.ne'
  simp only [avg, per, eq, sum_add_distrib, ← sum_filter, Nat.cast_mul]
  rw [sum_repeated, sum_multiples hs hp hps G]
  simp only [G, sum_sub_distrib]
  field_simp
  ring

theorem avg_union (hs : Primes s) (ht : Primes t) (hd : Disjoint s t) (g : ℝ → ℝ) :
    avg (s ∪ t) g = avg t (fun z => avg s (fun u => g (z * u))) := by
  induction t using Finset.induction_on generalizing g with
  | empty => simp [avg_empty]
  | @insert p t hpt ih =>
    obtain ⟨hps,hst⟩ := disjoint_insert_right.mp hd
    have hp := ht p (mem_insert_self p t)
    have ht' : Primes t := ht.subset (subset_insert _ _)
    rw [union_insert, avg_insert (hs.union ht') hp (by simp [hps,hpt]),
      avg_insert ht' hp hpt, ih ht' hst, ih ht' hst]
    simp only [mul_assoc]

theorem mean_loss (ht : Primes t) :
    avg t (fun z => 1 - z) ≤ ∑ p ∈ t, (p : ℝ)⁻¹ ^ 2 := by
  induction t using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert p t hpt ih =>
    have hp := ht p (mem_insert_self p t)
    have ht' : Primes t := ht.subset (subset_insert _ _)
    have he : avg t (fun u => 1 - (1 - (p : ℝ)⁻¹) * u) ≤
        (p : ℝ)⁻¹ + avg t (fun u => 1 - u) := by
      calc
        _ ≤ avg t (fun u => (p : ℝ)⁻¹ + (1 - u)) := by
          apply avg_mono ht'
          intro u _ hu
          nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (p : ℝ)⁻¹ by positivity)]
        _ = _ := by rw [avg_add, avg_const ht']
    rw [avg_insert ht' hp hpt, sum_insert hpt]
    linarith [ih ht', mul_le_mul_of_nonneg_left he (show 0 ≤ (p : ℝ)⁻¹ by positivity)]

end Erdos50
