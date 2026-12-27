/-
The copied definitions are Copyright 2025, 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Auditoría de la formulación de Erdős 50. Desde el paquete con los extremos:
    lake build Erdos50.Endpoints
    lake env lean experiments/IndependentCheck.lean

Se copiaron partialDensity, HasDensity e IsDistributionOfPhiRatio de
https://github.com/google-deepmind/formal-conjectures/tree/862ce93ad35062e515912f8820e133ef61d8398c
    FormalConjecturesForMathlib/Data/Set/Density.lean
    FormalConjectures/ErdosProblems/50.lean
Se usa el espacio de nombres Official para evitar la colisión con Erdos50.
-/
import Erdos50.Endpoints
import Mathlib.Order.Interval.Set.Nat

open Filter Set Topology
open scoped Nat Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Official

def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (φ n : ℝ) < c * n}.HasDensity (f c)

end Official

theorem density_bridge (f : ℝ → ℝ) :
    Official.IsDistributionOfPhiRatio f ↔ Erdos50.IsDistributionOfPhiRatio f := by
  simp only [Official.IsDistributionOfPhiRatio, Erdos50.IsDistributionOfPhiRatio,
    Set.HasDensity, Set.partialDensity, inter_univ, univ_inter, Set.ncard_Iio_nat]

noncomputable def P (Y : ℕ) (a b : ℝ) : ℝ :=
  let Q := ∏ p ∈ Nat.primesLE Y, p
  (∑ n ∈ Finset.range Q,
    if (∏ p ∈ Nat.primesLE Y, if p ∣ n then (1 - (p : ℝ)⁻¹) else 1) ∈ Set.Ico a b
    then (1 : ℝ) else 0) / Q

theorem criterion_audit {f : ℝ → ℝ} {x y : ℝ}
    (hf : Official.IsDistributionOfPhiRatio f) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt f y (Icc 0 1) x ↔
      Tendsto (fun Y : ℕ => (Y : ℝ) * P Y (x - 1/Y) x) atTop (𝓝 y) ∧
      Tendsto (fun Y : ℕ => (Y : ℝ) * P Y x (x + 1/Y)) atTop (𝓝 y) := by
  rw [Erdos50.derivative_iff_cells ((density_bridge f).mp hf) hx]
  unfold Erdos50.leftCell Erdos50.rightCell
  simp only [Erdos50.radius, one_div, div_inv_eq_mul,
    Erdos50.mass, Erdos50.avg, Erdos50.hit, Erdos50.ratio, Erdos50.period,
    P, Set.mem_Ico, mul_comm]

#print axioms density_bridge
#print axioms Erdos50.derivative_iff_cells
#print axioms criterion_audit

def OfficialStatement : Prop :=
  ∀ f : ℝ → ℝ, ∀ _hf : Official.IsDistributionOfPhiRatio f,
    ¬∃ x ∈ Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x

def CellStatement : Prop :=
  ¬ ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y > 0,
    Tendsto (fun Y : ℕ => (Y : ℝ) * P Y (x - 1/Y) x) atTop (𝓝 y) ∧
    Tendsto (fun Y : ℕ => (Y : ℝ) * P Y x (x + 1/Y)) atTop (𝓝 y)

theorem reduction_per_f {f : ℝ → ℝ} (hf : Official.IsDistributionOfPhiRatio f) :
    (¬∃ x ∈ Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x) ↔
    CellStatement := by
  rw [Erdos50.erdos50_iff ((density_bridge f).mp hf)]
  unfold CellStatement Erdos50.leftCell Erdos50.rightCell
  simp only [Erdos50.radius, one_div, div_inv_eq_mul,
    Erdos50.mass, Erdos50.avg, Erdos50.hit, Erdos50.ratio, Erdos50.period,
    P, Set.mem_Ico, mul_comm]

theorem reduction_conditional :
    OfficialStatement ↔ ((∃ f, Official.IsDistributionOfPhiRatio f) → CellStatement) := by
  constructor
  · rintro h ⟨f, hf⟩
    exact (reduction_per_f hf).mp (h f hf)
  · intro h f hf
    exact (reduction_per_f hf).mpr (h ⟨f, hf⟩)

theorem reduction_global (hs : ∃ f, Official.IsDistributionOfPhiRatio f) :
    OfficialStatement ↔ CellStatement := by
  rw [reduction_conditional]
  exact ⟨fun h => h hs, fun h _ => h⟩

#print axioms Erdos50.IsDistributionOfPhiRatio.at_zero
#print axioms Erdos50.IsDistributionOfPhiRatio.at_one
#print axioms Erdos50.erdos50_iff
#print axioms reduction_per_f
#print axioms reduction_conditional
#print axioms reduction_global
