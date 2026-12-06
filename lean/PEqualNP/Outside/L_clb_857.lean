import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_857

lemma L_clb_857_key (s : ℕ) (g : Fin s → Bool) :
    1 ≤ (if PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn g) = true then (1 : ℤ) else (-1 : ℤ)) *
      (∑ i : Fin s, (if g i = true then (1 : ℤ) else (-1 : ℤ)))
      + (if s % 2 = 0 then (if PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn g) = true then (1 : ℤ) else (-1 : ℤ)) else 0) := by
  have hsum : (∑ i : Fin s, (if g i = true then (1 : ℤ) else (-1 : ℤ))) = 2 * ((Finset.univ.filter (fun i => g i = true)).card : ℤ) - s := by
    have : ∀ i : Fin s, (if g i = true then (1 : ℤ) else (-1 : ℤ)) = 2 * (if g i = true then (1:ℤ) else 0) - 1 := by
      intro i; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have hc : (List.ofFn g).count true = (Finset.univ.filter (fun i => g i = true)).card := by
    rw [List.count_ofFn]
  have hev : PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn g) = decide (s ≤ 2 * (Finset.univ.filter (fun i => g i = true)).card) := by
    simp [PEqualNP.CircuitLowerBounds.GateOp.eval, hc]
  rw [hev, hsum]
  generalize (Finset.univ.filter (fun i => g i = true)).card = c
  by_cases h : s ≤ 2 * c
  · have h' : (s:ℤ) ≤ 2 * c := by exact_mod_cast h
    simp only [h, decide_true, if_true]
    split_ifs <;> first | omega | simp_all
  · have h' : 2 * (c:ℤ) < s := by exact_mod_cast not_le.mp h
    simp only [h, decide_false]
    split_ifs <;> first | omega | simp_all

end PEqualNP.Outside.L_clb_857

theorem PEqualNP.Outside.L_clb_857 : (
  ∀ (N s : ℕ) (h : Fin s → Fin N → Bool) (mu : Fin N → ℕ),
    (∑ a : Fin N, (mu a : ℤ)) ≤
      (∑ i : Fin s, abs (∑ a : Fin N, (mu a : ℤ) * (if PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn (fun r : Fin s => h r a)) = true then (1 : ℤ) else (-1 : ℤ)) * (if h i a = true then (1 : ℤ) else (-1 : ℤ)))) +
      (if s % 2 = 0 then ∑ a : Fin N, (mu a : ℤ) * (if PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn (fun r : Fin s => h r a)) = true then (1 : ℤ) else (-1 : ℤ)) else (0 : ℤ))
  ) := by
  intro N s h mu
  set F : Fin N → ℤ := fun a => if PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn (fun r : Fin s => h r a)) = true then (1 : ℤ) else (-1 : ℤ) with hF
  set W : Fin s → Fin N → ℤ := fun i a => if h i a = true then (1 : ℤ) else (-1 : ℤ) with hW
  have hpt : ∀ a, (mu a : ℤ) ≤ ∑ i : Fin s, (mu a : ℤ) * F a * W i a + (if s % 2 = 0 then (mu a : ℤ) * F a else 0) := by
    intro a
    have k := PEqualNP.Outside.L_clb_857.L_clb_857_key s (fun r => h r a)
    have hm : (0:ℤ) ≤ mu a := by positivity
    have := mul_le_mul_of_nonneg_left k hm
    have e : (mu a : ℤ) * (F a * ∑ i : Fin s, W i a + (if s % 2 = 0 then F a else 0)) = ∑ i : Fin s, (mu a : ℤ) * F a * W i a + (if s % 2 = 0 then (mu a : ℤ) * F a else 0) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by ring)
      · split_ifs <;> simp
    rw [← e]; rw [mul_one] at this; exact this
  calc (∑ a : Fin N, (mu a : ℤ)) ≤ ∑ a : Fin N, (∑ i : Fin s, (mu a : ℤ) * F a * W i a + (if s % 2 = 0 then (mu a : ℤ) * F a else 0)) := Finset.sum_le_sum (fun a _ => hpt a)
    _ = (∑ i : Fin s, ∑ a : Fin N, (mu a : ℤ) * F a * W i a) + (if s % 2 = 0 then ∑ a : Fin N, (mu a : ℤ) * F a else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      split_ifs <;> simp
    _ ≤ _ := by
      gcongr with i _
      exact le_abs_self _
