import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28080

def avoids (N : List (List ℕ)) (seen : List ℕ) : ℕ → ℕ → Bool
  | 0, v => !seen.contains v
  | n+1, v => !seen.contains v && (N.getD v []).any (avoids N seen n)

theorem avoids_walk {N : List (List ℕ)} {q : ℕ → ℕ}
    (hq : ∀ j, q (j+1) ∈ N.getD (q j) []) {seen : List ℕ}
    (hs : ∀ j, q j ∉ seen) (n j : ℕ) : avoids N seen n (q j) = true := by
  induction n generalizing j with
  | zero => simpa [avoids] using hs j
  | succ n ih =>
    simp only [avoids, Bool.and_eq_true, List.any_eq_true]
    exact ⟨by simpa using hs j, q (j+1), hq j, ih (j+1)⟩

def pairPossible (N : List (List ℕ)) : ℕ → List ℕ → ℕ → Bool
  | 0, seen, v => avoids N (v :: seen) 9 1
  | n+1, seen, v =>
    if v = 1 then false else if v ∈ seen then avoids N seen 9 1
    else (N.getD v []).any (pairPossible N n (v :: seen))

theorem pair_walk {N : List (List ℕ)} {p q : ℕ → ℕ} (hq0 : q 0 = 1)
    (hp : ∀ i, p (i+1) ∈ N.getD (p i) [])
    (hq : ∀ j, q (j+1) ∈ N.getD (q j) [])
    (hd : ∀ i j, p i ≠ q j) (n i : ℕ) (seen : List ℕ)
    (hs : ∀ j, q j ∉ seen) : pairPossible N n seen (p i) = true := by
  have push (t : ℕ) (s : List ℕ) (h : ∀ j, q j ∉ s) : ∀ j, q j ∉ p t :: s :=
    fun j hm => (List.mem_cons.mp hm).elim (fun e => hd t j e.symm) (h j)
  induction n generalizing i seen with
  | zero => simpa only [pairPossible, hq0] using avoids_walk hq (push i seen hs) 9 0
  | succ n ih =>
    have hn : p i ≠ 1 := hq0 ▸ hd i 0
    simp only [pairPossible, hn, ↓reduceIte]
    split
    · exact hq0 ▸ avoids_walk hq hs 9 0
    · exact List.any_eq_true.mpr ⟨p (i+1), hp i, ih (i+1) _ (push i seen hs)⟩

end PEqualNP.Outside.L_lib_28080

open PEqualNP.Outside.L_lib_28080 in
theorem PEqualNP.Outside.L_lib_28080 : (let N : List (List ℕ) := [[2, 8, 14], [2, 3, 4, 5, 6, 7], [3, 8, 9], [4, 9, 10], [5, 10, 11], [6, 11, 12], [7, 12, 13], [0, 13], [9, 14, 15], [10, 15, 16], [11, 16, 17], [12, 17, 18], [13, 18, 19], [0, 19], [1, 15], [1, 16], [1, 17], [1, 18], [1, 19], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hd⟩
  have h := pair_walk hq0 (fun i => (hstep i).1) (fun j => (hstep j).2)
    hd 9 0 [] (by simp)
  rw [hp0] at h
  have hc : pairPossible N 9 [] 0 = false := by decide +kernel
  simp [hc] at h
