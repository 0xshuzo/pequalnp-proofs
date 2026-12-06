import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26490_aux

private def N : List (List ℕ) := [[2, 6], [4, 5, 6], [1, 3], [1, 4, 7], [5, 6, 7], [0, 6], [2, 3, 7], [0, 5, 8], [1, 2, 5]]
private def vp : List ℕ := [0, 2, 3, 4, 5]
private def vq : List ℕ := [1, 6, 7, 8]

private def idx (P L i : ℕ) : ℕ :=
  if i < P then i else P + (i - P) % L

private def stepIdx (P L k : ℕ) : ℕ :=
  if k + 1 < P + L then k + 1 else P

private theorem idx_lt (P L i : ℕ) (hL : 0 < L) : idx P L i < P + L := by
  unfold idx
  split_ifs
  · omega
  · have := Nat.mod_lt (i - P) hL
    omega

private theorem idx_succ (P L i : ℕ) (hL : 0 < L) :
    idx P L (i + 1) = stepIdx P L (idx P L i) := by
  unfold idx stepIdx
  by_cases h1 : i + 1 < P
  · rw [if_pos h1, if_pos (by omega : i < P), if_pos (by omega)]
  · by_cases h2 : i < P
    · have hi : i + 1 = P := by omega
      rw [if_neg h1, if_pos h2, hi, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
      split_ifs <;> rfl
    · rw [if_neg h1, if_neg h2]
      have hsub : i + 1 - P = (i - P) + 1 := by omega
      rw [hsub]
      have hmod : (i - P) % L < L := Nat.mod_lt (i - P) hL
      by_cases hr : (i - P) % L + 1 < L
      · rw [if_pos (by omega)]
        have hstep : ((i - P) + 1) % L = (i - P) % L + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hreq : (i - P) % L + 1 = L := by omega
        rw [if_neg (by omega)]
        have hstep : ((i - P) + 1) % L = 0 := by
          by_cases hL1 : L = 1
          · subst hL1; simp [Nat.mod_one]
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hreq, Nat.mod_self]
        omega

private theorem p_step_ok :
    ∀ k : Fin 5, vp.getD (stepIdx 0 5 k.val) 0 ∈ N.getD (vp.getD k.val 0) [] := by
  decide

private theorem q_step_ok :
    ∀ k : Fin 4, vq.getD (stepIdx 0 4 k.val) 0 ∈ N.getD (vq.getD k.val 0) [] := by
  decide

private theorem pq_disj :
    ∀ kp : Fin 5, ∀ kq : Fin 4, vp.getD kp.val 0 ≠ vq.getD kq.val 0 := by
  decide

end PEqualNP.Outside.L_lib_26490_aux

theorem PEqualNP.Outside.L_lib_26490 : (
  let N : List (List ℕ) := [[2, 6], [4, 5, 6], [1, 3], [1, 4, 7], [5, 6, 7], [0, 6], [2, 3, 7], [0, 5, 8], [1, 2, 5]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  open PEqualNP.Outside.L_lib_26490_aux in
  refine ⟨fun i => vp.getD (idx 0 5 i) 0, fun i => vq.getD (idx 0 4 i) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    dsimp only
    rw [idx_succ 0 5 i (by omega), idx_succ 0 4 i (by omega)]
    exact ⟨p_step_ok ⟨idx 0 5 i, idx_lt 0 5 i (by omega)⟩,
           q_step_ok ⟨idx 0 4 i, idx_lt 0 4 i (by omega)⟩⟩
  · intro i j
    dsimp only
    exact pq_disj ⟨idx 0 5 i, idx_lt 0 5 i (by omega)⟩
                  ⟨idx 0 4 j, idx_lt 0 4 j (by omega)⟩
