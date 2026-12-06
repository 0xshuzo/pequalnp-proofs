import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26160

private def walk (δ : ℕ → ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | i + 1 => δ (walk δ v i)

private theorem walk_mem {δ : ℕ → ℕ} {S : List ℕ} {v : ℕ} (hv : v ∈ S)
    (hcl : ∀ x ∈ S, δ x ∈ S) : ∀ i, walk δ v i ∈ S := by
  intro i
  induction i with
  | zero => exact hv
  | succ i ih => exact hcl _ ih

private theorem walk_step {δ : ℕ → ℕ} {S : List ℕ} {N : List (List ℕ)}
    (h : ∀ x ∈ S, δ x ∈ N.getD x []) {v : ℕ} (i : ℕ) (hm : walk δ v i ∈ S) :
    walk δ v (i + 1) ∈ N.getD (walk δ v i) [] := h _ hm

private theorem walk_avoid {N : List (List ℕ)} {S : List ℕ} {T : List (ℕ × ℕ)} {v a x : ℕ}
    (harc : ∀ w ∈ S, (List.lookup w T).getD w ∈ N.getD w [])
    (hcl : ∀ w ∈ S, (List.lookup w T).getD w ∈ S) (hv : v ∈ S)
    (hav : ∀ w ∈ S, w ≠ a ∧ w ≠ x) :
    ∃ p : ℕ → ℕ, p 0 = v ∧ (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) ∧ (∀ i : ℕ, (p i ≠ a ∧ p i ≠ x)) :=
  ⟨walk (fun w => (List.lookup w T).getD w) v, rfl, fun i => walk_step harc i (walk_mem hv hcl i),
    fun i => hav _ (walk_mem hv hcl i)⟩

private theorem pigeon (a b c d : ℕ) (ha : a ∈ [2, 3, 4]) (hb : b ∈ [2, 3, 4]) (hc : c ∈ [2, 3, 4])
    (hdd : d ∈ [2, 3, 4]) (hab : a ≠ b) (hcd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  have ha' : a = 2 ∨ a = 3 ∨ a = 4 := by simpa using ha
  have hb' : b = 2 ∨ b = 3 ∨ b = 4 := by simpa using hb
  have hc' : c = 2 ∨ c = 3 ∨ c = 4 := by simpa using hc
  have hdd' : d = 2 ∨ d = 3 ∨ d = 4 := by simpa using hdd
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    rcases hdd' with rfl | rfl | rfl <;> simp_all

private theorem no_split {p q : ℕ → ℕ}
    (hs : ∀ i : ℕ, p (i + 1) ∈ ([[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]] : List (List ℕ)).getD (p i) [] ∧
      q (i + 1) ∈ ([[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]] : List (List ℕ)).getD (q i) [])
    (hp0 : p 0 = 0) (hq0 : q 0 = 1) (hd : ∀ i j : ℕ, p i ≠ q j) : False := by

  have out : ∀ a ∈ ([2, 3, 4] : List ℕ),
      ∀ b ∈ ([[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]] : List (List ℕ)).getD a [], b ∈ [2, 3, 4] ∧ b ≠ a := by
    decide
  have p1 : p 1 ∈ ([2, 3, 4] : List ℕ) := by have := (hs 0).1; rwa [hp0] at this
  have q1 : q 1 ∈ ([2, 3, 4] : List ℕ) := by have := (hs 0).2; rwa [hq0] at this
  obtain ⟨p2, hp2⟩ := out _ p1 _ (hs 1).1
  obtain ⟨q2, hq2⟩ := out _ q1 _ (hs 1).2
  rcases pigeon _ _ _ _ p1 p2 q1 q2 hp2.symm hq2.symm with h | h | h | h
  · exact hd 1 1 h
  · exact hd 1 2 h
  · exact hd 2 1 h
  · exact hd 2 2 h

end PEqualNP.Outside.L_lib_26160

theorem PEqualNP.Outside.L_lib_26160 : (
  let N : List (List ℕ) := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]
  (¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) ∧
  (∀ x : ℕ, ((x ≠ 0 → ∃ p : ℕ → ℕ, p 0 = 0 ∧ (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) ∧ (∀ i : ℕ, (p i ≠ 1 ∧ p i ≠ x))) ∧
              (x ≠ 1 → ∃ q : ℕ → ℕ, q 0 = 1 ∧ (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) ∧ (∀ i : ℕ, (q i ≠ 0 ∧ q i ≠ x)))))
  ) := by
  refine ⟨fun h => ?_, fun x => ⟨fun hx0 => ?_, fun hx1 => ?_⟩⟩
  · obtain ⟨p, q, hp0, hq0, hs, hd⟩ := h
    exact PEqualNP.Outside.L_lib_26160.no_split hs hp0 hq0 hd
  ·
    by_cases hx2 : x = 2
    · subst hx2
      exact PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [0, 3, 4])
        (T := [(0, 3), (3, 4), (4, 3)]) (by decide) (by decide) (by decide) (by decide)
    · by_cases hx3 : x = 3
      · subst hx3
        exact PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [0, 2, 4])
          (T := [(0, 2), (2, 4), (4, 2)]) (by decide) (by decide) (by decide) (by decide)
      · refine PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [0, 2, 3])
          (T := [(0, 2), (2, 3), (3, 2)]) (by decide) (by decide) (by decide) ?_
        intro w hw
        have hw' : w = 0 ∨ w = 2 ∨ w = 3 := by simpa using hw
        exact ⟨fun hw1 => by omega, fun hwx => by omega⟩
  ·
    by_cases hx2 : x = 2
    · subst hx2
      exact PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [1, 3, 4])
        (T := [(1, 3), (3, 4), (4, 3)]) (by decide) (by decide) (by decide) (by decide)
    · by_cases hx3 : x = 3
      · subst hx3
        exact PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [1, 2, 4])
          (T := [(1, 2), (2, 4), (4, 2)]) (by decide) (by decide) (by decide) (by decide)
      · refine PEqualNP.Outside.L_lib_26160.walk_avoid (N := [[2, 3, 4], [2, 3, 4], [3, 4], [2, 4], [2, 3]]) (S := [1, 2, 3])
          (T := [(1, 2), (2, 3), (3, 2)]) (by decide) (by decide) (by decide) ?_
        intro w hw
        have hw' : w = 1 ∨ w = 2 ∨ w = 3 := by simpa using hw
        exact ⟨fun hw0 => by omega, fun hwx => by omega⟩
