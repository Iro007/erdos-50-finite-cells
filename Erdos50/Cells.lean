module

public import Erdos50.Control
public import Erdos50.Sampling

/-! Comparing the two cells separately. The term at the shared endpoint
is controlled by a smaller centered window, which also handles possible
atoms of the finite distribution at the endpoint. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Erdos50

def leftCell (x : ℝ) (Y : ℕ) := mass Y (x-radius Y) x / radius Y

def rightCell (x : ℝ) (Y : ℕ) := mass Y x (x+radius Y) / radius Y

def leftInc (f : ℝ → ℝ) (x h : ℝ) := f x - f (x-h)

def rightInc (f : ℝ → ℝ) (x h : ℝ) := f (x+h) - f x

variable {Y : ℕ} {x C D e y : ℝ} {f : ℝ → ℝ}

lemma cells_bound (ha : Tendsto (leftCell x) atTop (𝓝 y))
    (hb : Tendsto (rightCell x) atTop (𝓝 y)) : BoundedCells x := by
  refine ⟨|y+y|+1, by positivity, ?_⟩
  filter_upwards [(ha.add hb).eventually_lt_const (show y+y < |y+y|+1 by
    linarith [le_abs_self (y+y)]), eventually_gt_atTop 0] with Y h hY
  have hr := radius_pos hY
  unfold leftCell rightCell at h
  rw [← add_div, mass_add Y (by linarith : x-radius Y ≤ x) (by linarith : x ≤ x+radius Y)] at h
  exact (div_lt_iff₀ hr).mp h |>.le

private lemma compare_cells (hf : IsDistributionOfPhiRatio f)
    (hC : 0 < C) (hD : 0 < D) (he : 0 < e) (he' : e < 1/4) (hY : 0 < Y)
    (hx : 2*radius Y < x) (hx' : x+2*radius Y < 1)
    (hc : Control x C Y) (hl : LossAt Y (e*(e*radius Y)))
    (hw : f (x+2*(e*radius Y)) - f (x-2*(e*radius Y)) ≤ D*(2*(e*radius Y))) :
    (leftInc f x ((1-2*e)*radius Y) ≤ (leftCell x Y + (4*C+4*D)*e)*radius Y ∧
      (leftCell x Y - (4*C+4*D)*e)*radius Y ≤ leftInc f x ((1+2*e)*radius Y)) ∧
    (rightInc f x ((1-2*e)*radius Y) ≤ (rightCell x Y + (4*C+4*D)*e)*radius Y ∧
      (rightCell x Y - (4*C+4*D)*e)*radius Y ≤ rightInc f x ((1+2*e)*radius Y)) := by
  let r := radius Y
  let d := e*r
  have hr : 0 < r := radius_pos hY
  have hd : 0 < d := mul_pos he hr
  have hd' : 2*d < r := by unfold d; nlinarith
  change 2*r < x at hx
  change x+2*r < 1 at hx'
  have h₁ := hf.lift_lower hl hd (a := x-r) (b := x)
    (by linarith) (by linarith) (by linarith)
  have h₂ := hf.lift_lower hl hd (a := x) (b := x+r)
    (by linarith) (by linarith) (by linarith)
  have h₃ := hf.lift_lower hl hd (a := x) (b := x+2*d)
    (by linarith) (by linarith) (by linarith)
  change f (x+2*d) - f (x-2*d) ≤ D*(2*d) at hw
  have h₄ := hf.lift_upper hl hd hC.le hc (R := 2*r) (a := x-r) (b := x)
    (show r ≤ 2*r by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h₅ := hf.lift_upper hl hd hC.le hc (R := 2*r) (a := x) (b := x+(r-2*d))
    (show r ≤ 2*r by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rw [show x+(r-2*d)+2*d = x+r by ring] at h₅
  rw [← mass_add Y (b := x) (by linarith : x-r ≤ x) (by linarith : x ≤ x+2*d)] at h₄
  have hb := hc r le_rfl
  have hleft := (mass_mono Y (show x-r ≤ x-r from le_rfl)
    (show x ≤ x+r by linarith)).trans hb
  have hright := (mass_mono Y (show x-r ≤ x by linarith)
    (show x+r ≤ x+r from le_rfl)).trans hb
  have hsmall : mass Y x (x+2*d) ≤ 4*D*d := by
    nlinarith [mul_le_mul_of_nonneg_left he'.le (mass_nonneg Y x (x+2*d))]
  have herr : C*(2*r+d)*e ≤ 3*C*d := by
    have h' := mul_le_mul_of_nonneg_left (show 2*r+d ≤ 3*r by linarith) hC.le
    have hd₀ : d = e*r := rfl
    nlinarith [mul_le_mul_of_nonneg_right h' he.le, congrArg (fun u => C*u) hd₀]
  have hL : e*mass Y (x-r) x ≤ C*d := by unfold d; nlinarith
  have hR : e*mass Y x (x+r) ≤ C*d := by unfold d; nlinarith
  have hleft' := hf.mono (a := x-r) (b := x-(r-2*d)) (by linarith)
    (by linarith) (by linarith)
  have hright' := hf.mono (a := x+r) (b := x+(r+2*d)) (by linarith)
    (by linarith) (by linarith)
  have hcenter := hf.mono (a := x) (b := x+2*d) (by linarith) (by linarith) (by linarith)
  have hc' := mul_pos hC hd
  have hd'' := mul_pos hD hd
  rw [show x-r-2*d = x-(r+2*d) by ring] at h₁
  have aux₁ (m : ℝ) : (m/r+(4*C+4*D)*e)*r = m + (4*C+4*D)*d := by
    rw [add_mul, div_mul_cancel₀ _ hr.ne', mul_assoc]
  have aux₂ (m : ℝ) : (m/r-(4*C+4*D)*e)*r = m - (4*C+4*D)*d := by
    rw [sub_mul, div_mul_cancel₀ _ hr.ne', mul_assoc]
  unfold leftInc rightInc leftCell rightCell
  simp only [show (1-2*e)*radius Y = r-2*d by unfold d r; ring,
    show (1+2*e)*radius Y = r+2*d by unfold d r; ring]
  rw [aux₁, aux₂, aux₁, aux₂]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem track_cells (hf : IsDistributionOfPhiRatio f)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : BoundedWindows f x) :
    ∃ K, Tracks (leftInc f x) (leftCell x) K ∧ Tracks (rightInc f x) (rightCell x) K := by
  obtain ⟨C,hC,hc⟩ := h.controls hf hx
  obtain ⟨D,hD,hw⟩ := h
  refine ⟨4*C+4*D, ?_⟩
  have h₁ := (radius_limit.const_mul 2).eventually_lt_const (by simpa using hx.1 : 2*0 < x)
  have h₂ := ((radius_limit.const_mul 2).const_add x).eventually_lt_const
    (by simpa using hx.2 : x+2*0 < 1)
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 := Ioo_mem_nhdsGT (by norm_num)
  suffices hs : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ Y : ℕ in atTop,
      (leftInc f x ((1-2*e)*radius Y) ≤ (leftCell x Y + (4*C+4*D)*e)*radius Y ∧
       (leftCell x Y - (4*C+4*D)*e)*radius Y ≤ leftInc f x ((1+2*e)*radius Y)) ∧
      (rightInc f x ((1-2*e)*radius Y) ≤ (rightCell x Y + (4*C+4*D)*e)*radius Y ∧
       (rightCell x Y - (4*C+4*D)*e)*radius Y ≤ rightInc f x ((1+2*e)*radius Y)) from
    ⟨hs.mono fun _ hy => hy.mono fun _ hu => hu.1, hs.mono fun _ hy => hy.mono fun _ hu => hu.2⟩
  filter_upwards [he] with e hε
  have ht := (scaled_radius (mul_pos (by norm_num : (0 : ℝ) < 2) hε.1)).eventually hw
  filter_upwards [hc, h₁, h₂, ht, loss_eventually (mul_pos hε.1 hε.1),
    eventually_gt_atTop 0] with Y hc' hx' hx'' hw' hl hY
  rw [mul_assoc] at hl
  rw [mul_assoc] at hw'
  exact compare_cells hf hC hD hε.1 hε.2 hY hx' hx'' hc' hl hw'

end Erdos50
