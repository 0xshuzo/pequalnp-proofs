import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26039

def litR (k : ℕ) (v : List Bool) (l : ℕ) : Bool := v.getD (k - 1 - l / 2) false != (l % 2 == 1)

def dead (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) : Bool :=
  Cp.any fun cl => cl.all fun l => decide (l / 2 < k) && (litR k v l == litR k v (cl.headD 0))

def chk (Cp : List (List ℕ)) : ℕ → ℕ → List Bool → Bool
  | 0, k, v => dead Cp k v
  | f + 1, k, v => dead Cp k v || (chk Cp f (k + 1) (false :: v) && chk Cp f (k + 1) (true :: v))

theorem dead_sound (Cp : List (List ℕ)) (k : ℕ) (v : List Bool) (hd : dead Cp k v = true)
    (A : ℕ → Bool) (hA : ∀ j, j < k → A j = v.getD (k - 1 - j) false) :
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro hgood
  simp only [dead, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨cl, hcl, hall⟩ := hd
  obtain ⟨c, hc, hcc⟩ := List.getElem_of_mem hcl
  have hgd : Cp.getD c [] = cl := by rw [List.getD_eq_getElem _ _ hc, hcc]
  obtain ⟨p, hp, q, hq, hne⟩ := hgood c hc
  rw [hgd] at hp hq hne
  have key : ∀ r, r < cl.length → (A (cl.getD r 0 / 2) != (cl.getD r 0 % 2 == 1)) = litR k v (cl.headD 0) := by
    intro r hr
    have hmem : cl.getD r 0 ∈ cl := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hlt, heq⟩ := hall _ hmem
    rw [← heq, litR, hA _ hlt]
  exact hne ((key p hp).trans (key q hq).symm)

theorem chk_sound (Cp : List (List ℕ)) : ∀ (f k : ℕ) (v : List Bool), chk Cp f k v = true →
    ∀ A : ℕ → Bool, (∀ j, j < k → A j = v.getD (k - 1 - j) false) →
    ¬ ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  intro f
  induction f with
  | zero =>
    intro k v h A hA
    exact dead_sound Cp k v h A hA
  | succ f ih =>
    intro k v h A hA
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h0, h1⟩
    · exact dead_sound Cp k v h A hA
    · have hstep : chk Cp f (k + 1) (A k :: v) = true := by
        cases hk : A k
        · exact h0
        · exact h1
      refine ih (k + 1) (A k :: v) hstep A ?_
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have e : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [e, List.getD_cons_succ]
        exact hA j hlt
      · simp

end PEqualNP.Outside.L_lib_26039

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_26039 : (
  ∃ (Cl : List (List ℕ)) (n : ℕ),
    let m : ℕ := Cl.length
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
    9 ≤ n ∧
    n ≤ 10 ∧
    m = n ∧
    (∀ c : ℕ, c < m → ((len c = 3) ∧
       (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) ∧
    (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) ∧
    (∀ c : ℕ, c < m → ∀ d : ℕ, d < c → ∀ p : ℕ, p < len c → ∀ q : ℕ, q < p → ∀ r : ℕ, r < len d → ∀ s : ℕ, s < len d →
       ¬ (lit c p / 2 = lit d r / 2 ∧ lit c q / 2 = lit d s / 2)) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)
  ) := by
  refine ⟨[[0, 6, 16], [2, 6, 18], [4, 0, 14], [6, 4, 13], [8, 6, 11], [10, 3, 14], [12, 1, 19], [14, 9, 18], [16, 13, 14], [18, 4, 16]], 10, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro ⟨A, hA⟩
    exact PEqualNP.Outside.L_lib_26039.chk_sound _ 10 0 [] (by decide +kernel) A (fun j hj => absurd hj (Nat.not_lt_zero j)) hA
  · intro c hc
    refine ⟨fun v => Nat.testBit ([516, 257, 264, 13, 359, 259, 521, 648, 390, 9].getD c 0) v, ?_⟩
    revert c
    decide +kernel
