import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28087

private def trace (N : List (List ℕ)) (allow : ℕ → Bool)
    (finish : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, v, seen => allow v && finish (v :: seen)
  | k + 1, v, seen => allow v &&
      (if v ∈ seen then finish seen else
        (N.getD v []).any fun w => trace N allow finish k w (v :: seen))

private theorem trace_walk (N : List (List ℕ)) (allow : ℕ → Bool)
    (finish : List ℕ → Bool) (p : ℕ → ℕ)
    (step : ∀ i, p (i + 1) ∈ N.getD (p i) [])
    (ok : ∀ i, allow (p i) = true)
    (done_ : ∀ s : List ℕ, (∀ v ∈ s, ∃ j, p j = v) → finish s = true)
    (k i : ℕ) (s : List ℕ) (hs : ∀ v ∈ s, ∃ j, p j = v) :
    trace N allow finish k (p i) s = true := by
  induction k generalizing i s with
  | zero =>
    simp only [trace, ok, Bool.true_and]
    apply done_
    exact List.forall_mem_cons.mpr ⟨⟨i, rfl⟩, hs⟩
  | succ k ih =>
    simp only [trace, ok, Bool.true_and]
    split
    · exact done_ s hs
    · apply List.any_eq_true.mpr
      exact ⟨p (i + 1), step i, ih (i + 1) _ (List.forall_mem_cons.mpr ⟨⟨i, rfl⟩, hs⟩)⟩

private def possible (N : List (List ℕ)) : Bool :=
  trace N (fun v => v != 2)
    (fun s => trace N (fun v => !s.contains v) (fun _ => true) 12 2 []) 12 0 []

end PEqualNP.Outside.L_lib_28087

open PEqualNP.Outside.L_lib_28087

theorem PEqualNP.Outside.L_lib_28087 : (let N : List (List ℕ) := [[1, 9], [3, 9, 10], [1, 3, 5], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [0, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, steps, disjoint⟩
  have no : possible N = false := by decide +kernel
  have yes : possible N = true := by
    unfold possible
    rw [← hp]
    apply trace_walk _ _ _ p (fun i => (steps i).1)
    · intro i
      simpa [hq] using disjoint i 0
    · intro s hs
      rw [← hq]
      apply trace_walk _ _ _ q (fun i => (steps i).2)
      · intro i
        suffices q i ∉ s by simpa using this
        intro h
        obtain ⟨j, hj⟩ := hs _ h
        exact disjoint j i hj
      · simp
      · simp
    · simp
  simp [no] at yes
