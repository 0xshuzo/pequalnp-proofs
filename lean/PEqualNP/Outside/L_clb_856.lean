import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_856

open PEqualNP.CircuitLowerBounds

theorem count_cast {F : ℕ} (b : Fin F → Bool) :
    (((List.ofFn b).count true : ℕ) : ℤ) = ∑ j : Fin F, (if b j = true then (1 : ℤ) else 0) := by
  rw [List.count_ofFn, Finset.card_filter]
  push_cast
  rfl

theorem wire_val (a c g y : Bool) :
    (if (if a = true then c else if g = true then !y else y) = true then (1 : ℤ) else 0) =
      (if a = true then (0 : ℤ) else (if g = true then -1 else 1) * (if y = true then 1 else 0)) +
        (if a = true then (if c = true then (1 : ℤ) else 0) else if g = true then 1 else 0) := by
  cases a <;> cases c <;> cases g <;> cases y <;> simp

theorem inner_le {n F : ℕ} (v : Fin F → Fin n) (ng isC : Fin F → Bool) (j : Fin F) :
    (∑ i : Fin n, |(if isC j = true then (0 : ℤ) else
      if v j = i then (if ng j = true then -1 else 1) else 0)|) ≤ 1 := by
  by_cases hC : isC j = true
  · simp [hC]
  · have h : ∀ i : Fin n, |(if isC j = true then (0 : ℤ) else
        if v j = i then (if ng j = true then -1 else 1) else 0)| = if v j = i then 1 else 0 := by
      intro i
      by_cases hv : v j = i <;> by_cases hn : ng j = true <;> simp [hC, hv, hn]
    rw [Finset.sum_congr rfl (fun i _ => h i)]
    simp

theorem bound {n F : ℕ} (v : Fin F → Fin n) (ng isC : Fin F → Bool) :
    (∑ i : Fin n, |∑ j : Fin F, (if isC j = true then (0 : ℤ) else
      if v j = i then (if ng j = true then -1 else 1) else 0)|) ≤ (F : ℤ) := by
  calc (∑ i : Fin n, |∑ j : Fin F, (if isC j = true then (0 : ℤ) else
          if v j = i then (if ng j = true then -1 else 1) else 0)|)
      ≤ ∑ i : Fin n, ∑ j : Fin F, |(if isC j = true then (0 : ℤ) else
          if v j = i then (if ng j = true then -1 else 1) else 0)| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j : Fin F, ∑ i : Fin n, |(if isC j = true then (0 : ℤ) else
          if v j = i then (if ng j = true then -1 else 1) else 0)| := Finset.sum_comm
    _ ≤ ∑ j : Fin F, (1 : ℤ) := Finset.sum_le_sum (fun j _ => inner_le v ng isC j)
    _ = (F : ℤ) := by simp

theorem value {n F : ℕ} (v : Fin F → Fin n) (ng isC : Fin F → Bool) (x : Fin n → Bool) :
    (∑ i : Fin n, (∑ j : Fin F, (if isC j = true then (0 : ℤ) else
      if v j = i then (if ng j = true then -1 else 1) else 0)) *
        (if x i = true then (1 : ℤ) else (0 : ℤ))) =
      ∑ j : Fin F, (if isC j = true then (0 : ℤ) else
        (if ng j = true then -1 else 1) * (if x (v j) = true then 1 else 0)) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hC : isC j = true
  · simp [hC]
  · rw [Finset.sum_eq_single (v j)]
    · simp [hC]
    · intro i _ hi
      simp [hC, Ne.symm hi]
    · intro h
      exact absurd (Finset.mem_univ _) h

end PEqualNP.Outside.L_clb_856

open PEqualNP.Outside.L_clb_856 in
theorem PEqualNP.Outside.L_clb_856 : ∀ (n F : ℕ) (v : Fin F → Fin n) (ng cst isC : Fin F → Bool), 0 < n →
  ∃ (w : Fin n → ℤ) (t : ℤ), (∑ i : Fin n, |w i|) ≤ (F : ℤ) ∧
    ∀ x : Fin n → Bool,
      (PEqualNP.CircuitLowerBounds.GateOp.eval PEqualNP.CircuitLowerBounds.GateOp.maj (List.ofFn (fun j : Fin F => if isC j = true then cst j else if ng j = true then !(x (v j)) else x (v j))) = true ↔
        t ≤ ∑ i : Fin n, w i * (if x i = true then (1 : ℤ) else (0 : ℤ))) := by
  intro n F v ng cst isC _
  refine ⟨fun i => ∑ j : Fin F, (if isC j = true then (0 : ℤ) else
      if v j = i then (if ng j = true then -1 else 1) else 0),
    (((F + 1) / 2 : ℕ) : ℤ) - ∑ j : Fin F, (if isC j = true then
      (if cst j = true then (1 : ℤ) else 0) else if ng j = true then 1 else 0), ?_, ?_⟩
  · exact bound v ng isC
  · intro x
    have hval := value v ng isC x
    have hcnt := count_cast (fun j : Fin F =>
      if isC j = true then cst j else if ng j = true then !(x (v j)) else x (v j))
    have hsplit : (∑ j : Fin F, (if (if isC j = true then cst j else
        if ng j = true then !(x (v j)) else x (v j)) = true then (1 : ℤ) else 0)) =
        (∑ j : Fin F, (if isC j = true then (0 : ℤ) else
          (if ng j = true then -1 else 1) * (if x (v j) = true then 1 else 0))) +
        ∑ j : Fin F, (if isC j = true then
          (if cst j = true then (1 : ℤ) else 0) else if ng j = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => wire_val _ _ _ _)
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.length_ofFn, decide_eq_true_eq]
    rw [hval]
    have key : ∀ c : ℕ, (F ≤ 2 * c ↔ (F + 1) / 2 ≤ c) := by
      intro c
      omega
    rw [key, ← Nat.cast_le (α := ℤ), hcnt, hsplit]
    constructor <;> intro h <;> linarith
