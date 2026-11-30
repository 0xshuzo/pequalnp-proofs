import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605

def normalize (support : Bool) (total den : Nat) : Nat :=
  if support then max 1 (total / den) else 0

theorem normalized_sum {ι : Type} (S : Finset ι) (p w : ι → Nat)
    (D h lo hi : Nat) (hD : 0 < D) (hhi : 0 < hi)
    (mass : ∑ i ∈ S, p i = D*h) (support : Bool)
    (hsp : support = true ↔ ∃ i ∈ S, 0 < p i) :
    (normalize support (∑ i ∈ S, w i) D = 0 ↔ h = 0) ∧
    ((∀ i ∈ S, lo*p i ≤ w i ∧ w i ≤ hi*p i) →
      lo*h ≤ normalize support (∑ i ∈ S, w i) D ∧
      normalize support (∑ i ∈ S, w i) D ≤ hi*h) := by
  classical
  have pos : support = true ↔ 0 < h := by
    rw [hsp, ← Finset.sum_pos_iff_of_nonneg (fun i (_ : i ∈ S) => Nat.zero_le (p i)), mass]
    simp [Nat.pos_iff_ne_zero, Nat.ne_of_gt hD]
  cases H : support with
  | false =>
    have hz : h = 0 := by
      by_contra hh
      have := pos.mpr (Nat.pos_of_ne_zero hh)
      simp [H] at this
    simp [normalize, hz]
  | true =>
    have hh := pos.mp H
    simp only [normalize, if_true]
    refine ⟨by omega, fun good => ?_⟩
    have l : (lo*h)*D ≤ ∑ i ∈ S, w i := by
      calc
        _ = lo*(∑ i ∈ S, p i) := by rw [mass]; ac_rfl
        _ = ∑ i ∈ S, lo*p i := Finset.mul_sum ..
        _ ≤ _ := Finset.sum_le_sum fun i hiS => (good i hiS).1
    have u : (∑ i ∈ S, w i) ≤ (hi*h)*D := by
      calc
        _ ≤ ∑ i ∈ S, hi*p i := Finset.sum_le_sum fun i hiS => (good i hiS).2
        _ = hi*(∑ i ∈ S, p i) := (Finset.mul_sum ..).symm
        _ = _ := by rw [mass]; ac_rfl
    have uq : (∑ i ∈ S, w i) / D ≤ ((hi*h)*D)/D := Nat.div_le_div_right u
    exact ⟨((Nat.le_div_iff_mul_le hD).mpr l).trans (le_max_right _ _),
      max_le (Nat.mul_pos hhi hh) (by simpa [Nat.mul_div_cancel _ hD] using uq)⟩

end PEqualNP.Outside.L_meta_33605
