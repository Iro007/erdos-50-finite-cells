module

public import Erdos50.Transfer

/-! A bound on just the two adjacent cells at each cutoff controls
all larger centered windows. No regularity of the limit is used here. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Erdos50

def BoundedCells (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop,
    mass Y (x-radius Y) (x+radius Y) ≤ K * radius Y

def BoundedWindows (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, f (x+t) - f (x-t) ≤ K*t

variable {x C : ℝ} {f : ℝ → ℝ}

private lemma coarser {Y N : ℕ} {t : ℝ} (hn : 0 < N) (hy : 0 < Y)
    (ht : radius Y ≤ t) (hs : 4*t < radius N) :
    ∃ Z : ℕ, N ≤ Z ∧ Z < Y ∧ 2*t ≤ radius Z ∧ radius Z ≤ 4*t := by
  have h₀ := (radius_pos hy).trans_le ht
  let Z := ⌊1 / (2*t)⌋₊
  unfold radius at *
  have hn' : (0 : ℝ) < N := by positivity
  have hnz : N ≤ Z := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by
    nlinarith [(lt_div_iff₀ hn').mp hs]))
  have hz : (0 : ℝ) < Z := by exact_mod_cast hn.trans_le hnz
  have hr : 2*t ≤ 1 / (Z : ℝ) := by
    rw [le_div_iff₀ hz, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*t)).mp (Nat.floor_le (by positivity))
  refine ⟨Z, hnz, ?_, hr, ?_⟩
  · by_contra! h
    have : 1 / (Z : ℝ) ≤ 1 / (Y : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    linarith
  · have hz' : 1 / (2*t) < (Z : ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_le_iff₀ hz]
    nlinarith [(div_lt_iff₀ (by positivity : 0 < 2*t)).mp hz',
      (lt_div_iff₀ hn').mp hs,
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ N by exact_mod_cast hn) h₀.le]

/-- To bound a larger window, compare it with a cell at a smaller cutoff. -/
theorem BoundedCells.controls (h : BoundedCells x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, Control x C Y := by
  obtain ⟨K,hK,hcell⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((eventually_gt_atTop 0).and hcell).and (loss_eventually (by norm_num : (0 : ℝ) < 1/32)))
  have hn := (hN N le_rfl).1.1
  let C := 8*K + 4*N
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro Y
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    intro hny t ht
    have ht' := (radius_pos (hn.trans_le hny)).trans_le ht
    by_cases hs : 4*t < radius N
    · obtain ⟨Z,hnz,hzy,htz,hzt⟩ := coarser hn (hn.trans_le hny) ht hs
      have hz := radius_pos (hn.trans_le hnz)
      have hl : LossAt Z ((1/16)*(radius Z/2)) := (hN Z hnz).2.mono (by linarith)
      have he := transfer_upper hzy.le hl (by positivity) hc.le (ih Z hzy hnz)
        (R := radius Z) le_rfl (a := x-t) (b := x+t) (by linarith) (by linarith)
      have hm := (mass_mono Z (show x-radius Z ≤ x-t by linarith)
        (show x+t+radius Z/2 ≤ x+radius Z by linarith)).trans (hN Z hnz).1.2
      have hk : 8*K ≤ C := le_add_of_nonneg_right (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hk hz.le, mul_le_mul_of_nonneg_left hzt hc.le]
    · have ht₁ : 1 ≤ 4*t*N := (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mp (not_lt.mp hs)
      exact (mass_le_one _ _ _).trans (ht₁.trans (by unfold C; nlinarith))

theorem BoundedWindows.controls (hf : IsDistributionOfPhiRatio f)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : BoundedWindows f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, Control x C Y := by
  obtain ⟨K,hK,hwin⟩ := h
  obtain ⟨δ,hδ,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hwin
  change 0 < δ at hδ
  let u := min δ (min x (1-x)) / 3
  have hu : 0 < u := by
    have hx₁ := hx.1
    have hx₂ := sub_pos.mpr hx.2
    unfold u
    positivity
  let C := 6*K + 1/u
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [loss_eventually (by norm_num : (0 : ℝ) < 1/2), eventually_gt_atTop 0]
    with Y hL hY
  intro t ht
  have ht' := (radius_pos hY).trans_le ht
  by_cases hs : t < u
  · have hu' := (lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hs))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu'.2
    have he := hf.lift_lower (hL.mono (show 1/2*radius Y ≤ 1/2*t by linarith)) ht'
      (a := x-t) (b := x+t) (by linarith) (by linarith) (by linarith)
    have h₃ : f (x+3*t) - f (x-3*t) ≤ K*(3*t) :=
      hw (show 3*t ∈ Set.Ioo 0 δ from ⟨by positivity, by linarith [hu'.1]⟩)
    have h₄ := hf.mono (a := x+t) (b := x+3*t) (by linarith) (by linarith) (by linarith)
    rw [show x-t-2*t = x-3*t by ring] at he
    unfold C
    nlinarith [show 0 ≤ 1/u*t by positivity]
  · refine (mass_le_one _ _ _).trans ?_
    have he := mul_le_mul_of_nonneg_left (not_lt.mp hs) (by positivity : 0 ≤ 1/u)
    rw [one_div_mul_cancel hu.ne'] at he
    unfold C
    nlinarith

theorem windows_of_controls (hf : IsDistributionOfPhiRatio f)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C)
    (hc : ∀ᶠ Y : ℕ in atTop, Control x C Y) : BoundedWindows f x := by
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (sub_pos.mpr hx.2))] with t ht
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht.2
  have ht' := ht.1
  have hl := radius_limit.div_const t
  rw [zero_div] at hl
  have he := hl.const_add (C*(2*t))
  rw [add_zero, show C*(2*t) = 2*C*t by ring] at he
  apply ge_of_tendsto he
  filter_upwards [hc, radius_limit.eventually_lt_const ht', eventually_gt_atTop 0]
    with Y hy hr hY
  have hs := (hf.compare (a := x-t) (b := x+t) (by linarith) (by linarith)
    (by linarith) ht' hY).2
  have hm := (mass_mono Y (show x-2*t ≤ x-t by linarith)
    (show x+t+t ≤ x+2*t by linarith)).trans (hy _ (by linarith))
  exact hs.trans (add_le_add_left (hm.trans_eq (by ring)) _)

end Erdos50
