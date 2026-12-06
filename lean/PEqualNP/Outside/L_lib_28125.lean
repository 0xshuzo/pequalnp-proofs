import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28125

def hits (N : List (List ℕ)) (path : List ℕ) : ℕ → ℕ → Bool
  | 0, v => path.contains v
  | n + 1, v => path.contains v || (N.getD v []).all (hits N path n)

theorem hits_sound (N : List (List ℕ)) (path : List ℕ) (q : ℕ → ℕ)
    (step : ∀ j, q (j + 1) ∈ N.getD (q j) []) (avoid : ∀ j, q j ∉ path) :
    ∀ n j, hits N path n (q j) = true → False := by
  intro n
  induction n with
  | zero => intro j h; exact avoid j (List.contains_iff_mem.mp h)
  | succ n ih =>
    intro j h
    simp only [hits, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true] at h
    rcases h with h | h
    · exact avoid j h
    · exact ih (j + 1) (h _ (step j))

def crossCheck (N : List (List ℕ)) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, path, v =>
    if v ≤ 1 then hits N (v :: path) 10 1
    else (N.getD v []).all (crossCheck N n (v :: path))

theorem cross_sound (N : List (List ℕ)) (p q : ℕ → ℕ) (hq : q 0 = 1)
    (step : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (apart : ∀ i j, p i ≠ q j) :
    ∀ n path i, (∀ j, q j ∉ path) → crossCheck N n path (p i) = true → False := by
  intro n
  induction n with
  | zero => intro path i avoid h; cases h
  | succ n ih =>
    intro path i avoid h
    have avoid' : ∀ j, q j ∉ p i :: path := by
      intro j
      simp only [List.mem_cons, not_or]
      exact ⟨(apart i j).symm, avoid j⟩
    simp only [crossCheck] at h
    split at h
    · rw [← hq] at h
      exact hits_sound N _ q (fun j => (step j).2) avoid' 10 0 h
    · exact ih _ (i + 1) avoid' (List.all_eq_true.mp h _ (step i).1)

end PEqualNP.Outside.L_lib_28125

open PEqualNP.Outside.L_lib_28125 in
theorem PEqualNP.Outside.L_lib_28125 : (let N : List (List ℕ) := [[2, 7, 12, 17], [2, 3, 4, 5, 6], [3, 7], [4, 8], [5, 9], [6, 10], [0, 11], [8, 12], [9, 13], [10, 14], [11, 15], [0, 16], [13, 17], [14, 18], [15, 19], [16, 20], [0, 21], [1, 18], [1, 19], [1, 20], [1, 21], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp, hq, step, apart⟩
  have cert : (N.getD 0 []).all (crossCheck N 10 [0]) = true := by decide +kernel
  have first := (step 0).1
  rw [hp] at first
  apply cross_sound N p q hq step apart 10 [0] 1 _ (List.all_eq_true.mp cert _ first)
  intro j
  simpa only [List.mem_singleton, hp] using (apart 0 j).symm
