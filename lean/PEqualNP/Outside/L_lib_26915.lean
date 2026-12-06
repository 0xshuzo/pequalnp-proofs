import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26915 : (let N : List (List ℕ) := [[1, 6], [3, 6], [0, 1], [4, 5], [2, 5], [0, 2], [3, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp, hq, hs, hd⟩
  let visits (w : ℕ → ℕ) (v : ℕ) : Prop := ∃ i, w i = v
  have nextVisit (w : ℕ → ℕ) (hw : ∀ i, w (i + 1) ∈ N.getD (w i) [])
      (v a b : ℕ) (row : N.getD v [] = [a, b]) (hit : visits w v) :
      visits w a ∨ visits w b := by
    obtain ⟨i, hi⟩ := hit
    have h := hw i
    rw [hi, row] at h
    rcases List.mem_cons.mp h with ha | hb
    · exact Or.inl ⟨i + 1, ha⟩
    · exact Or.inr ⟨i + 1, List.mem_singleton.mp hb⟩
  have disjoint {v : ℕ} (a : visits p v) (b : visits q v) : False := by
    obtain ⟨i, hi⟩ := a
    obtain ⟨j, hj⟩ := b
    exact hd i j (hi.trans hj.symm)
  have pn := nextVisit p (fun i => (hs i).1)
  have qn := nextVisit q (fun i => (hs i).2)
  have p2 : visits p 2 := ⟨0, hp⟩
  have q6 : visits q 6 := ⟨0, hq⟩
  have p1 : visits p 1 := by
    rcases pn 2 0 1 (by decide +kernel) p2 with h0 | h1
    · exact (pn 0 1 6 (by decide +kernel) h0).resolve_right (fun h => disjoint h q6)
    · exact h1
  have p3 := (pn 1 3 6 (by decide +kernel) p1).resolve_right (fun h => disjoint h q6)
  have q4 := (qn 6 3 4 (by decide +kernel) q6).resolve_left (disjoint p3)
  have q5 := (qn 4 2 5 (by decide +kernel) q4).resolve_left (disjoint p2)
  exact (pn 3 4 5 (by decide +kernel) p3).elim (fun h => disjoint h q4) (fun h => disjoint h q5)
