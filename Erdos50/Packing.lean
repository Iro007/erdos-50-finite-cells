module

public import Erdos50.Criterion

/-! A weighted binary packing bound for the divisibility patterns in
the two adjacent cells. The arithmetic input is integer separation
after cancelling every prime on which the two patterns agree. -/

@[expose] public section
noncomputable section
open Finset Nat Filter Topology
namespace Erdos50

def mark (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- Squared error of a proposed vector of prime marks, in log weights. -/
def score (Y : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primesLE Y, Real.log p * (mark n p - c p)^2

def inWindow (x : ℝ) (Y n : ℕ) : Prop :=
  ratio (primesLE Y) n ∈ Set.Ico (x-radius Y) (x+radius Y)

def gap (x : ℝ) (Y : ℕ) : ℝ := Real.log (x / (4 * radius Y))

private def multiplier (n m p : ℕ) : ℕ :=
  if p ∣ n then (if p ∣ m then 1 else p)
  else (if p ∣ m then p-1 else 1)

private def cross (Y n m : ℕ) := ∏ p ∈ primesLE Y, multiplier n m p

private lemma multiplier_pos {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    0 < multiplier n m p := by
  have := hp.one_lt
  unfold multiplier
  split_ifs <;> omega

private lemma cross_pos (Y n m : ℕ) : 0 < (cross Y n m : ℝ) := by
  exact_mod_cast (show 0 < cross Y n m from
    prod_pos fun p hp => multiplier_pos (primes_cut Y p hp) n m)

private lemma cross_eq (Y n m : ℕ) :
    ratio (primesLE Y) n * cross Y n m = ratio (primesLE Y) m * cross Y m n := by
  unfold ratio cross
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (primes_cut Y p hp).ne_zero
  have hp₁ := (primes_cut Y p hp).one_le
  unfold multiplier
  split_ifs <;> simp [Nat.cast_sub hp₁] <;> field_simp

private lemma log_cross_le (Y n m : ℕ) :
    Real.log (cross Y n m) ≤ score Y (mark m) n := by
  unfold cross score
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (multiplier_pos (primes_cut Y p hp) n m).ne')]
  refine sum_le_sum fun p hp => ?_
  have h := primes_cut Y p hp
  have h₁ : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h.one_lt
  have h₂ : ((p-1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  unfold multiplier mark
  split_ifs <;> simp [Real.log_le_log h₁ h₂]

variable {x : ℝ} {Y n m : ℕ}

/-- Inspect the largest prime on which two patterns disagree. -/
theorem mark_eq_of_ratio_eq (h : ratio (primesLE Y) n = ratio (primesLE Y) m) :
    ∀ p ∈ primesLE Y, mark n p = mark m p := by
  by_contra! hbad
  obtain ⟨p, hp, hne⟩ := hbad
  let S := (primesLE Y).filter fun q => mark n q ≠ mark m q
  have hS : S.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hne⟩⟩
  let r := S.max' hS
  obtain ⟨hr, hdiff⟩ := mem_filter.mp (S.max'_mem hS)
  change mark n r ≠ mark m r at hdiff
  have hrp : r.Prime := primes_cut Y r hr
  have hc := cross_eq Y n m
  rw [h] at hc
  have heq : cross Y n m = cross Y m n := by
    exact_mod_cast mul_left_cancel₀ (ratio_bounds (primes_cut Y) m).1.ne' hc
  have aux : ∀ i j, (∀ q ∈ primesLE Y, r < q → mark i q = mark j q) →
      r ∣ i → ¬ r ∣ j → cross Y i j = cross Y j i → False := by
    intro i j hagree hi hj he
    have hd : r ∣ cross Y i j := by
      have hu := dvd_prod_of_mem (multiplier i j) hr
      rw [show multiplier i j r = r by simp [multiplier, hi, hj]] at hu
      exact hu
    rw [he, cross, hrp.prime.dvd_finsetProd_iff] at hd
    obtain ⟨q,hq,hq'⟩ := hd
    have hl := Nat.le_of_dvd (multiplier_pos (primes_cut Y q hq) j i) hq'
    have h₁ := hrp.one_lt
    rcases lt_trichotomy q r with hlt | rfl | hgt
    · unfold multiplier at hl
      split_ifs at hl <;> omega
    · simp [multiplier, hi, hj] at hl
      omega
    · have hmark := hagree q hq hgt
      have hm : multiplier j i q = 1 := by
        unfold mark at hmark
        unfold multiplier
        split_ifs at hmark ⊢ <;> norm_num at *
      omega
  have hagree : ∀ q ∈ primesLE Y, r < q → mark n q = mark m q := by
    intro q hq hlt
    by_contra he
    exact hlt.not_ge (le_max' S q (mem_filter.mpr ⟨hq, he⟩))
  by_cases hn : r ∣ n
  · exact aux n m hagree hn (by intro hm; exact hdiff (by simp [mark, hn, hm])) heq
  · exact aux m n (fun q hq hlt => (hagree q hq hlt).symm)
      (by by_contra hm; exact hdiff (by simp [mark, hn, hm])) hn heq.symm

private lemma gap_le_ordered (hY : 0 < Y) (hx : 2 * radius Y < x)
    (hn : inWindow x Y n) (hm : inWindow x Y m)
    (hlt : ratio (primesLE Y) m < ratio (primesLE Y) n) :
    gap x Y ≤ score Y (mark m) n := by
  have hr := radius_pos hY
  have hx' : 0 < x := by linarith
  have hd := cross_pos Y n m
  have hv := (ratio_bounds (primes_cut Y) m).1
  have he := cross_eq Y n m
  have hlt' : (cross Y n m : ℝ) < cross Y m n := by
    apply lt_of_mul_lt_mul_left _ hv.le
    rw [← he]
    exact mul_lt_mul_of_pos_right hlt hd
  have hstep : (cross Y n m : ℝ) + 1 ≤ cross Y m n := by
    exact_mod_cast (Nat.succ_le_of_lt (show cross Y n m < cross Y m n by exact_mod_cast hlt'))
  have ha := mul_le_mul_of_nonneg_left hstep hv.le
  have hb := mul_le_mul_of_nonneg_right
    (show ratio (primesLE Y) n - ratio (primesLE Y) m ≤ 2 * radius Y by
      linarith [hn.2, hm.1]) hd.le
  refine le_trans (Real.log_le_log (by positivity : 0 < x / (4 * radius Y)) ?_)
    (log_cross_le Y n m)
  rw [div_le_iff₀ (by positivity)]
  linarith [hm.1]

/-- Separation is only required for distinct values, so repeated residues
in a single atom cause no injectivity assumption. -/
theorem gap_le_score (hY : 0 < Y) (hx : 2 * radius Y < x)
    (hn : inWindow x Y n) (hm : inWindow x Y m)
    (hne : ratio (primesLE Y) n ≠ ratio (primesLE Y) m) :
    gap x Y ≤ score Y (mark m) n := by
  rcases lt_or_gt_of_ne hne with h | h
  · have he : score Y (mark m) n = score Y (mark n) m := by
      exact sum_congr rfl fun p _ => by ring
    rw [he]
    exact gap_le_ordered hY hx hm hn h
  · exact gap_le_ordered hY hx hn hm h

private lemma pair_variance (A : Finset ℕ) (u : ℕ → ℝ) (a : ℝ) :
    (∑ n ∈ A, ∑ m ∈ A, (u n - u m)^2) ≤
      2 * A.card * ∑ n ∈ A, (u n - a)^2 := by
  calc
    _ = ∑ n ∈ A, ∑ m ∈ A,
        ((u n-a)^2 + (u m-a)^2 - 2 * (u n-a) * (u m-a)) := by
      exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
    _ = 2 * A.card * (∑ n ∈ A, (u n-a)^2) - 2 * (∑ n ∈ A, (u n-a))^2 := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

lemma pair_score (A : Finset ℕ) (c : ℕ → ℝ) (Y : ℕ) :
    (∑ n ∈ A, ∑ m ∈ A, score Y (mark m) n) ≤
      2 * A.card * ∑ n ∈ A, score Y c n := by
  unfold score
  simp_rw [show ∀ n, (∑ m ∈ A, ∑ p ∈ primesLE Y,
      Real.log p * (mark n p - mark m p)^2) =
        ∑ p ∈ primesLE Y, ∑ m ∈ A, Real.log p * (mark n p - mark m p)^2
      from fun n => sum_comm]
  rw [sum_comm, sum_comm (s := A) (t := primesLE Y), mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hpos := Real.log_nonneg (show (1 : ℝ) ≤ p by
    exact_mod_cast (primes_cut Y p hp).one_le)
  simp_rw [← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_variance A (fun n => mark n p) (c p)) hpos

def atomCount (Y : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ range (period (primesLE Y)), if ratio (primesLE Y) n = u then (1 : ℝ) else 0

variable {A : Finset ℕ} {c : ℕ → ℝ} {b ε : ℝ}

private lemma row_score (hY : 0 < Y) (hx : 2 * radius Y < x) (hg : 0 < gap x Y)
    (hA : A ⊆ range (period (primesLE Y))) (hw : ∀ m ∈ A, inWindow x Y m)
    (hn : n ∈ A) (hb : atomCount Y (ratio (primesLE Y) n) ≤ b) :
    (A.card - b) * gap x Y ≤ ∑ m ∈ A, score Y (mark m) n := by
  have he : (∑ m ∈ A, if ratio (primesLE Y) m = ratio (primesLE Y) n then
      (1 : ℝ) else 0) ≤ b := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hA ?_) hb
    intro m _ _
    split <;> norm_num
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he (A.card : ℝ)) hg.le) ?_
  rw [show (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) by simp, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun m hm => ?_
  split
  · rw [sub_self, zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (primes_cut Y p hp).one_le)) (sq_nonneg _)
  · rename_i hne
    rw [sub_zero, one_mul]
    exact gap_le_score hY hx (hw n hn) (hw m hm) (Ne.symm hne)

/-- The weighted Plotkin estimate, with residues counted with multiplicity.
The centering vector c need not have entries in [0,1]. -/
theorem pack (hY : 0 < Y) (hx : 2 * radius Y < x) (hg : 0 < gap x Y)
    (hA : A ⊆ range (period (primesLE Y))) (hw : ∀ n ∈ A, inWindow x Y n)
    (hs : ∀ n ∈ A, 2 * score Y c n ≤ (1-ε) * gap x Y)
    (hb : ∀ n ∈ A, atomCount Y (ratio (primesLE Y) n) ≤ b) (hb₀ : 0 ≤ b) :
    ε * A.card ≤ b := by
  by_cases h : A.card = 0
  · simpa [h] using hb₀
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have low := sum_le_sum (s := A) fun n hn => row_score hY hx hg hA hw hn (hb n hn)
  have high := sum_le_sum hs
  rw [sum_const, nsmul_eq_mul] at low
  rw [← mul_sum, sum_const, nsmul_eq_mul] at high
  have h' := low.trans (pair_score A c Y)
  rw [mul_comm 2 (A.card : ℝ), mul_assoc] at h'
  have h'' := (le_of_mul_le_mul_left h' hcard).trans high
  apply le_of_mul_le_mul_right _ hg
  linarith

variable {f : ℝ → ℝ} {y : ℝ}

private lemma atom_bound {d u : ℝ} (hd : 0 < d) :
    atomCount Y u ≤ mass Y u (u+d) * period (primesLE Y) := by
  have hQ : (period (primesLE Y) : ℝ) ≠ 0 :=
    by exact_mod_cast (primes_cut Y).period_pos.ne'
  rw [mass, avg, div_mul_cancel₀ _ hQ]
  refine sum_le_sum fun n _ => ?_
  unfold hit
  split_ifs <;> grind

private lemma small_increment (hd : HasDerivAt f y x) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ z : ℝ, |z-x| ≤ 2 * radius Y →
      |f z - f x - (z-x)*y| ≤ ε * radius Y := by
  have h := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound
    (show 0 < ε / 2 by positivity)
  obtain ⟨δ,hδ,herr⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [radius_limit.eventually_lt_const
    (show 0 < δ / 2 by positivity)] with Y hY
  intro z hz
  have ha := herr (y := z-x) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [add_sub_cancel, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at ha
  linarith [mul_le_mul_of_nonneg_left hz he.le]

/-- At a finite derivative the largest atom of the finite law in the
two cells is little-oh of their width. -/
theorem atoms_small (hf : IsDistributionOfPhiRatio f) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivWithinAt f y (Set.Icc 0 1) x) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ n, inWindow x Y n →
      atomCount Y (ratio (primesLE Y) n) ≤ ε * radius Y * period (primesLE Y) := by
  let c := min (1/4 : ℝ) (ε / (16 * (|y|+1)))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := min_le_left _ _
  have hcy := (le_div_iff₀ (by positivity : 0 < 16 * (|y|+1))).mp
    (show c ≤ ε / (16 * (|y|+1)) from min_le_right _ _)
  have hcy' : 16*c*y ≤ ε := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) hc.le]
  have ha := hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  filter_upwards [eventually_gt_atTop 0, radius_limit.eventually_lt_const
    (show 0 < x/2 by linarith [hx.1]), radius_limit.eventually_lt_const
    (show 0 < (1-x)/2 by linarith [hx.2]), small_increment ha
    (show 0 < ε/8 by positivity), loss_eventually (show 0 < 1/2*c by positivity)]
    with Y hY h₀ h₁ herr hloss
  intro n hn
  let u := ratio (primesLE Y) n
  let d := c * radius Y
  have hu : x-radius Y ≤ u ∧ u < x+radius Y := hn
  have hr := radius_pos hY
  have hd' : 0 < d := mul_pos hc hr
  have hd'' : 4*d ≤ radius Y := by unfold d; nlinarith
  rw [mul_assoc] at hloss
  have hl := hf.lift_lower hloss hd' (a := u) (b := u+d)
    (by linarith) (by linarith) (by linarith)
  have hlo := (abs_le.mp (herr (u-2*d) (by rw [abs_le]; constructor <;> linarith))).1
  have hhi := (abs_le.mp (herr (u+d) (by rw [abs_le]; constructor <;> linarith))).2
  refine (atom_bound hd').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh : 16*d*y ≤ ε * radius Y := by
    unfold d
    linarith [mul_le_mul_of_nonneg_right hcy' hr.le]
  linarith [mul_pos he hr]

/-- The mass of A in the uniform period, normalized by the cell width. -/
def scaledCount (Y : ℕ) (A : Finset ℕ) : ℝ :=
  A.card / (radius Y * period (primesLE Y) : ℝ)

private lemma gap_event (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, 2 * radius Y < x ∧ 0 < gap x Y ∧
      (1-ε) * Real.log Y ≤ (1-ε/2) * gap x Y := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, radius_limit.eventually_lt_const
    (show 0 < x / 4 by positivity),
    ht.eventually (eventually_ge_atTop (-(1-ε/2)*Real.log (x/4) / (ε/2)))]
    with Y hY hr hlog
  have hr' := radius_pos hY
  refine ⟨by linarith, Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith)), ?_⟩
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [gap, show x / (4 * radius Y) = (x/4) * Y by unfold radius; field_simp,
    Real.log_mul (by positivity) hYr.ne']
  change -(1-ε/2)*Real.log (x/4) / (ε/2) ≤ Real.log Y at hlog
  linarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hlog]

def SmallAtoms (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop, ∀ n, inWindow x Y n →
    atomCount Y (ratio (primesLE Y) n) ≤ δ * radius Y * period (primesLE Y)

def SmallScores (x ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop, ∀ (A : Finset ℕ) (v : ℕ → ℝ),
    A ⊆ range (period (primesLE Y)) →
    (∀ n ∈ A, inWindow x Y n ∧ 2 * score Y v n ≤ (1-ε) * Real.log Y) →
    scaledCount Y A < δ

def SmallMasks (x ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop, ∀ (A S : Finset ℕ) (v : ℕ → ℝ),
    A ⊆ range (period (primesLE Y)) →
    (∏ p ∈ primesLE Y with p ∈ S, (p : ℝ)) ≤ (Y : ℝ) ^ (2-ε) →
    (∀ n ∈ A, inWindow x Y n ∧ ∀ p ∈ primesLE Y, p ∉ S → mark n p = v p) →
    scaledCount Y A < δ

theorem SmallAtoms.scores (hs : SmallAtoms x) (hx : 0 < x) (he : 0 < ε) :
    SmallScores x ε := by
  intro b hb
  filter_upwards [gap_event hx he, eventually_gt_atTop 0,
    hs _ (show 0 < ε/2*(b/2) by positivity)] with Y hg hY hsmall
  intro A v ha hall
  have hr := radius_pos hY
  have hQ : 0 < (period (primesLE Y) : ℝ) := by
    exact_mod_cast (primes_cut Y).period_pos
  have hpack := pack hY hg.1 hg.2.1 ha (fun n hn => (hall n hn).1)
    (fun n hn => (hall n hn).2.trans hg.2.2)
    (fun n hn => hsmall n (hall n hn).1) (by positivity)
  refine lt_of_le_of_lt ?_ (half_lt_self hb)
  rw [scaledCount, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < ε/2)
  linarith

theorem SmallScores.masks (h : SmallScores x (ε/2)) : SmallMasks x ε := by
  intro b hb
  filter_upwards [h b hb, eventually_gt_atTop 0] with Y hscore hY
  intro A S v ha hprod hall
  apply hscore A (fun p => if p ∈ S then 1/2 else v p) ha
  intro n hn
  refine ⟨(hall n hn).1, ?_⟩
  have hp : ∀ p ∈ (primesLE Y).filter (· ∈ S), 0 < (p : ℝ) := by
    intro p hp
    exact_mod_cast (primes_cut Y p (mem_filter.mp hp).1).pos
  have hlog := Real.log_le_log (prod_pos hp) hprod
  rw [Real.log_prod (fun p hmem => (hp p hmem).ne'), Real.log_rpow (by positivity)] at hlog
  have heq : 4 * score Y (fun p => if p ∈ S then 1/2 else v p) n =
      ∑ p ∈ primesLE Y with p ∈ S, Real.log p := by
    rw [score, mul_sum, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    by_cases hs : p ∈ S
    · simp only [ite_eq_left hs, mark]
      split <;> ring
    · rw [ite_eq_right hs, ite_eq_right hs, (hall n hn).2 p hp hs]
      ring
  linarith

/-- The empty mask isolates any single atom, including all its multiplicities. -/
theorem SmallMasks.atoms (h : SmallMasks x ε) (he : ε ≤ 2) : SmallAtoms x := by
  intro b hb
  filter_upwards [h b hb, eventually_gt_atTop 0] with Y hm hY
  intro n hn
  have hl : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  let A := (range (period (primesLE Y))).filter fun m =>
    ratio (primesLE Y) m = ratio (primesLE Y) n
  have ha := hm A ∅ (mark n) (filter_subset _ _) (by
    simpa using Real.one_le_rpow hl (sub_nonneg.mpr he)) (by
      intro m hmem
      have heq := (mem_filter.mp hmem).2
      exact ⟨by unfold inWindow; rw [heq]; exact hn,
        fun p hp _ => mark_eq_of_ratio_eq heq p hp⟩)
  have hQ : 0 < (period (primesLE Y) : ℝ) := by
    exact_mod_cast (primes_cut Y).period_pos
  have hr := radius_pos hY
  rw [atomCount, sum_boole, mul_assoc]
  exact ((div_lt_iff₀ (mul_pos hr hQ)).mp ha).le

theorem masks_iff_atoms (hx : 0 < x) (he : 0 < ε) (he' : ε ≤ 2) :
    SmallMasks x ε ↔ SmallAtoms x :=
  ⟨fun h => h.atoms he', fun h => (h.scores hx (half_pos he)).masks⟩

theorem scores_iff_atoms (hx : 0 < x) (he : 0 < ε) (he' : ε ≤ 1) :
    SmallScores x ε ↔ SmallAtoms x := by
  refine ⟨fun h => ?_, fun h => h.scores hx he⟩
  have hs : SmallScores x (2*ε/2) := by simpa using h
  exact hs.masks.atoms (by linarith)

/-- The cutoff is uniform over all real templates, including moving ones. -/
theorem moving_score (hf : IsDistributionOfPhiRatio f) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivWithinAt f y (Set.Icc 0 1) x) (he : 0 < ε) : SmallScores x ε :=
  SmallAtoms.scores (fun _ => atoms_small hf hx hd) hx.1 he

/-- The free primes can change at every Y and the other bits have a common template. -/
theorem moving_mask (hf : IsDistributionOfPhiRatio f) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivWithinAt f y (Set.Icc 0 1) x) (he : 0 < ε) : SmallMasks x ε :=
  (moving_score hf hx hd (half_pos he)).masks

end Erdos50
