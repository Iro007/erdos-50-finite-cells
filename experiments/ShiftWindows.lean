import Erdos50.Endpoints

/-!
A test of a proposed argument for Erdős 50.
Even a continuous, nondecreasing distribution on [0,1] with a quadratic
remainder at 1/2 may have zero mass in all sufficiently narrow windows
obtained by undoing one prime factor. This example concerns the analytic
hypotheses alone. The totient law has additional arithmetic constraints.
-/

noncomputable section
open Filter Topology
namespace ShiftWindows

private def point (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma point_pos (n : ℕ) : 0 < point n := by unfold point; positivity

private lemma point_anti : Antitone point := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma point_le_one (n : ℕ) : point n ≤ 1 :=
  (point_anti (Nat.zero_le n)).trans (by simp [point])

private lemma gap {m n : ℕ} (h : m < n) : point m ^ 2 / 2 ≤ point m - point n := by
  have hs : point n ≤ point (m+1) := point_anti h
  refine le_trans ?_ (sub_le_sub_left hs _)
  unfold point
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private def step (n : ℕ) (t : ℝ) :=
  max (min 0 t) (min (point n) (2*t - point n + point n ^ 2 / 8))

private def envelope (t : ℝ) := ⨆ n, step n t

private lemma step_le (n : ℕ) (t : ℝ) : step n t ≤ envelope t := by
  refine le_ciSup (f := fun m => step m t) ?_ n
  refine ⟨1, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact max_le ((min_le_left _ _).trans zero_le_one)
    ((min_le_left _ _).trans (point_le_one m))

private lemma increasing : Monotone envelope := by
  intro s t h
  refine ciSup_le fun n => le_trans ?_ (step_le n t)
  exact max_le_max (min_le_min le_rfl h) (min_le_min le_rfl (by linarith))

private lemma slope_bound (s t : ℝ) : envelope s ≤ envelope t + 2*|s-t| := by
  refine ciSup_le fun n => le_trans ?_ (add_le_add_left (step_le n t) _)
  unfold step
  rw [← max_add_add_right, ← min_add_add_right, ← min_add_add_right]
  have h := le_abs_self (s-t)
  have h' := abs_nonneg (s-t)
  exact max_le_max (min_le_min (by linarith) (by linarith))
    (min_le_min (by linarith) (by linarith))

private lemma regular : LipschitzWith 2 envelope := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  norm_num
  have h := slope_bound t s
  rw [abs_sub_comm t s] at h
  constructor <;> linarith [slope_bound s t]

private lemma for_nonpos {t : ℝ} (h : t ≤ 0) : envelope t = t := by
  apply le_antisymm
  · refine ciSup_le fun n => max_le (min_le_right _ _) ((min_le_right _ _).trans ?_)
    nlinarith [point_pos n, point_le_one n]
  · exact le_trans (le_max_of_le_left (le_min h le_rfl)) (step_le 0 t)

private lemma quadratic (t : ℝ) : |envelope t - t| ≤ t^2 := by
  rcases le_or_gt t 0 with ht|ht
  · simp [for_nonpos ht, sq_nonneg]
  rw [abs_le]
  constructor
  · let n := ⌊1/t⌋₊
    have h₁ : point n ≤ t := by
      unfold point
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)).le
    have h₂ : t - t^2 ≤ point n := by
      have h : (n : ℝ) * t ≤ 1 :=
        (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
      calc
        _ ≤ t / (1+t) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [show 0 ≤ t^3 by positivity]
        _ ≤ point n := by
          unfold point
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
    have he : point n ≤ envelope t := by
      refine le_trans ?_ (step_le n t)
      exact le_max_of_le_right (le_min le_rfl (by nlinarith [sq_nonneg (point n)]))
    linarith
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun n => max_le ((min_le_right _ _).trans (by nlinarith)) ?_
    by_cases h : point n ≤ t^2 + t
    · exact (min_le_left _ _).trans h
    refine (min_le_right _ _).trans ?_
    by_cases h' : point n ≤ 2*t
    · nlinarith [point_pos n]
    · nlinarith [point_pos n, point_le_one n]

private lemma tangent : HasDerivAt envelope 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
    self_mem_nhdsWithin] with t ht hne
  change t ≠ 0 at hne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.dist_eq, zero_add, for_nonpos le_rfl, sub_zero, smul_eq_mul,
    show t⁻¹ * envelope t - 1 = (envelope t - t) / t by field_simp,
    abs_div, div_lt_iff₀ (abs_pos.mpr hne)]
  exact (quadratic t).trans_lt (by nlinarith [sq_abs t, abs_pos.mpr hne])

private lemma plateau {n : ℕ} {t : ℝ} (h : |t - point n| ≤ point n ^ 2 / 16) :
    envelope t = point n := by
  rw [abs_le] at h
  apply le_antisymm
  · refine ciSup_le fun m => max_le ((min_le_left _ _).trans (point_pos n).le) ?_
    rcases le_or_gt n m with hnm|hmn
    · exact (min_le_left _ _).trans (point_anti hnm)
    refine (min_le_right _ _).trans ?_
    nlinarith [gap hmn, point_anti hmn.le, point_pos n, sq_nonneg (point m)]
  · refine le_trans ?_ (step_le n t)
    exact le_max_of_le_right (le_min le_rfl (by linarith))

/-- An example, specified on all reals and used on the unit interval. -/
def distribution (x : ℝ) := (1 + envelope (2*x-1)) / 2

theorem properties : Monotone distribution ∧ Continuous distribution ∧
    distribution 0 = 0 ∧ distribution 1 = 1 ∧ HasDerivAt distribution 1 (1/2) := by
  refine ⟨fun x y h => ?_, ?_, ?_, ?_, ?_⟩
  · unfold distribution
    gcongr
    exact increasing (by linarith)
  · exact (continuous_const.add (regular.continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).div_const _
  · unfold distribution
    rw [for_nonpos (by norm_num : (2:ℝ)*0-1 ≤ 0)]
    norm_num
  · have h : envelope (2*1-1) = point 0 := plateau (by norm_num [point])
    unfold distribution
    rw [h]
    norm_num [point]
  · have h : HasDerivAt envelope 1 (2*(1/2)-1) := by norm_num; exact tangent
    have hf : HasDerivAt (fun x : ℝ => 2*x-1) (2*1) (1/2) :=
      ((hasDerivAt_id' (1/2 : ℝ)).const_mul 2).sub_const 1
    have hc : HasDerivAt (fun x : ℝ => envelope (2*x-1)) (1*(2*1)) (1/2) :=
      HasDerivAt.comp (h := fun x : ℝ => 2*x-1) (h₂ := envelope) (1/2) h hf
    have hd := (hc.const_add 1).div_const 2
    rw [show (1 : ℝ)*(2*1)/2 = 1 by norm_num] at hd
    exact hd

/-- All windows after undoing one prime factor are flat below this width. -/
theorem prime_window {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht : |t| ≤ 1 / (32 * (p : ℝ) * (p-1))) :
    distribution ((1/2+t) / (1 - (p:ℝ)⁻¹)) = distribution ((1/2) / (1 - (p:ℝ)⁻¹)) := by
  have h₂ : 2 ≤ p := hp.two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast h₂
  have h₀ : (0:ℝ) < p := by linarith
  have h₁ : (0:ℝ) < p-1 := by linarith
  have ha : point (p-2) = 1 / ((p:ℝ)-1) := by
    unfold point
    rw [Nat.cast_sub h₂]
    congr 1
    push_cast
    ring
  have flat (u : ℝ) (hu : |u| ≤ 1 / (32 * (p:ℝ) * (p-1))) :
      envelope (2*((1/2+u) / (1 - (p:ℝ)⁻¹))-1) = point (p-2) := by
    apply plateau
    rw [ha, show 2*((1/2+u) / (1 - (p:ℝ)⁻¹))-1 - 1/(p-1) =
      2 * (p:ℝ) * u / (p - 1) by
        rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp]
        field_simp
        ring, abs_div, abs_mul, abs_of_pos h₁, abs_of_pos (by positivity : 0 < 2*(p:ℝ))]
    field_simp at hu ⊢
    nlinarith
  have hzero := flat 0 (by rw [abs_zero]; positivity)
  rw [add_zero] at hzero
  unfold distribution
  rw [flat t ht, hzero]

/-- Extend the restriction to [0,1] by constants, including both endpoints. -/
def cdf (x : ℝ) := distribution (max 0 x)

theorem cdf_properties : Monotone cdf ∧ Continuous cdf ∧
    (∀ x ≤ 0, cdf x = 0) ∧ (∀ x ≥ 1, cdf x = 1) ∧ HasDerivAt cdf 1 (1/2) := by
  obtain ⟨hm, hc, hz, _, hd⟩ := properties
  refine ⟨fun _ _ h => hm (max_le_max le_rfl h), hc.comp (continuous_const.max continuous_id),
    fun x hx => by simp [cdf, max_eq_left hx, hz], ?_, ?_⟩
  · intro x hx
    have he : envelope (2*x-1) = 1 := by
      apply le_antisymm
      · refine ciSup_le fun n => max_le ((min_le_left _ _).trans zero_le_one)
          ((min_le_left _ _).trans (point_le_one n))
      · refine le_trans ?_ (step_le 0 _)
        apply le_max_of_le_right
        norm_num [point]
        linarith
    unfold cdf distribution
    rw [max_eq_right (by linarith : 0 ≤ x), he]
    norm_num
  · apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with x hx
    exact congrArg distribution (max_eq_right (le_of_lt hx))

theorem cdf_quadratic {t : ℝ} (ht : -1/2 ≤ t) :
    |cdf (1/2+t) - (1/2+t)| ≤ 2*t^2 := by
  unfold cdf distribution
  rw [max_eq_right (by linarith : 0 ≤ 1/2 + t), abs_le]
  have h := abs_le.mp (quadratic (2*(1/2+t)-1))
  constructor <;> nlinarith

theorem cdf_plateau {p : ℕ} (hp : p.Prime) {z : ℝ}
    (hz : |z - p / (2*((p:ℝ)-1))| ≤ 1 / (32*((p:ℝ)-1)^2)) :
    cdf z = p / (2*((p:ℝ)-1)) := by
  have h₂ := hp.two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast h₂
  have h₁ : (0:ℝ) < p-1 := by linarith
  have ha : point (p-2) = 1 / ((p:ℝ)-1) := by
    unfold point
    rw [Nat.cast_sub h₂]
    congr 1
    push_cast
    ring
  have hc : (p:ℝ) / (2*(p-1)) = (1 + point (p-2)) / 2 := by
    rw [ha]
    field_simp
    ring
  rw [hc, show 1/(32*((p:ℝ)-1)^2) = point (p-2)^2/32 by rw [ha]; field_simp, abs_le] at hz
  have hz' : 0 ≤ z := by nlinarith [point_le_one (p-2), point_pos (p-2)]
  unfold cdf distribution
  rw [max_eq_right hz', hc, plateau (show |2*z-1-point (p-2)| ≤ point (p-2)^2/16 by
    rw [abs_le]
    constructor <;> linarith)]

#print axioms properties
#print axioms prime_window
#print axioms cdf_properties
#print axioms cdf_quadratic
#print axioms cdf_plateau
end ShiftWindows
