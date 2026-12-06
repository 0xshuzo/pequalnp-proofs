import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28974

private def NN : List (List ℕ) := [[6, 8], [4, 5], [0, 7], [1, 9], [0, 2, 5], [0, 2],
  [3, 7, 8], [1, 3], [3, 7], [1, 2]]

private lemma exists_extra {lM lN : List ℕ} (hsub : ∀ w ∈ lN, w ∈ lM)
    (hcard : 3 ≤ lM.toFinset.card) (h2 : lN.toFinset.card = 2) :
    ∃ x ∈ lM, x ∉ lN := by
  by_contra hcon
  push_neg at hcon
  have hsub2 : lM.toFinset ⊆ lN.toFinset := by
    intro x hx
    have hx' : x ∈ lM := by simpa using hx
    have hx2 := hcon x hx'
    simpa using hx2
  have hle : lM.toFinset.card ≤ 2 := by
    calc lM.toFinset.card ≤ lN.toFinset.card := Finset.card_le_card hsub2
      _ = 2 := h2
  omega

private lemma foldr_pick_mem {l : List ℕ} {g : ℕ → Prop} [∀ x, Decidable (g x)]
    (h : ∃ w, w ∈ l ∧ g w) :
    l.foldr (fun w acc => if g w then w else acc) 0 ∈ l ∧
      g (l.foldr (fun w acc => if g w then w else acc) 0) := by
  induction l with
  | nil => obtain ⟨w, hw, _⟩ := h; cases hw
  | cons a l ih =>
    obtain ⟨w, hw, hg⟩ := h
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hga : g a
    · rw [if_pos hga]
      exact ⟨Or.inl rfl, hga⟩
    · rw [if_neg hga]
      have hwa : ¬ (w = a) := by
        intro e
        rw [e] at hg
        exact hga hg
      have hmem' : w ∈ l := by
        rcases List.mem_cons.mp hw with h1 | h1
        · exact absurd h1 hwa
        · exact h1
      obtain ⟨h1, h2⟩ := ih ⟨w, hmem', hg⟩
      exact ⟨Or.inr h1, h2⟩

private def pickF (M : List (List ℕ)) (P : ℕ) : ℕ → ℕ := fun v =>
  (M.getD v []).foldr (fun w acc => if P.testBit w = P.testBit v then w else acc) 0

private lemma pick_spec (M : List (List ℕ)) (P : ℕ) {v : ℕ}
    (h : ∃ w, w ∈ M.getD v [] ∧ P.testBit w = P.testBit v) :
    (pickF M P) v ∈ M.getD v [] ∧ P.testBit ((pickF M P) v) = P.testBit v := by
  obtain ⟨w, hw, hb⟩ := h
  simp only [pickF]
  exact foldr_pick_mem (l := M.getD v []) (g := fun x => P.testBit x = P.testBit v)
    ⟨w, hw, hb⟩

private lemma main_lemma (M : List (List ℕ)) (P : ℕ)
    (h0 : P.testBit 0 = true) (h7 : P.testBit 7 = false)
    (harc : ∀ v : ℕ, v < 10 → ∃ w, w ∈ M.getD v [] ∧ P.testBit w = P.testBit v)
    (hval : ∀ v : ℕ, v < 10 → ∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have key : ∀ (i : ℕ) (s : ℕ), s < 10 →
      (pickF M P)^[i] s < 10 ∧ P.testBit ((pickF M P)^[i] s) = P.testBit s := by
    intro i s hs
    induction i with
    | zero => exact ⟨hs, rfl⟩
    | succ n ih =>
      have h1 := ih
      have h2 := pick_spec M P (harc _ h1.1)
      have h3 : (pickF M P)^[n + 1] s < 10 ∧ P.testBit ((pickF M P)^[n + 1] s) = P.testBit ((pickF M P)^[n] s) := by
        rw [Function.iterate_succ_apply']
        exact ⟨(hval _ h1.1 _ h2.1).1, h2.2⟩
      exact ⟨h3.1, h3.2.trans h1.2⟩
  refine ⟨fun i => (pickF M P)^[i] 0, fun i => (pickF M P)^[i] 7, rfl, rfl, ?_, ?_⟩
  · intro i
    have h01 := key i 0 (by omega)
    have h71 := key i 7 (by omega)
    have hs0 := pick_spec M P (harc _ h01.1)
    have hs7 := pick_spec M P (harc _ h71.1)
    show (pickF M P)^[i + 1] 0 ∈ M.getD ((pickF M P)^[i] 0) [] ∧
        (pickF M P)^[i + 1] 7 ∈ M.getD ((pickF M P)^[i] 7) []
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hs0.1, hs7.1⟩
  · intro i j him
    have him' : (pickF M P)^[i] 0 = (pickF M P)^[j] 7 := him
    have h0i := key i 0 (by omega)
    have h7j := key j 7 (by omega)
    rw [him'] at h0i
    have e1 : P.testBit ((pickF M P)^[j] 7) = true := h0i.2.trans h0
    have e2 : P.testBit ((pickF M P)^[j] 7) = false := h7j.2.trans h7
    exact Bool.noConfusion (e1.symm.trans e2)

end PEqualNP.Outside.L_lib_28974

open PEqualNP.Outside.L_lib_28974 in

theorem PEqualNP.Outside.L_lib_28974 : (let N : List (List ℕ) := [[6, 8], [4, 5], [0, 7], [1, 9], [0, 2, 5], [0, 2], [3, 7, 8], [1, 3], [3, 7], [1, 2]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  show ∀ (M : List (List ℕ)), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ [[6, 8], [4, 5], [0, 7], [1, 9], [0, 2, 5], [0, 2], [3, 7, 8], [1, 3], [3, 7], [1, 2]].getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  intro M hlen hval
  by_cases h1 : 0 ∈ M.getD 7 []
  ·
    by_cases h2 : 0 ∈ M.getD 9 []
    ·

      refine main_lemma M 585 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
      intro v hv
      match v with
      | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
      | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
      | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
      | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
      | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
      | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
      | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
      | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
      | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
      | 9 => exact ⟨0, h2, by decide⟩
    ·
      by_cases h3 : 3 ∈ M.getD 9 []
      ·

        refine main_lemma M 585 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
        intro v hv
        match v with
        | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
        | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
        | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
        | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
        | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
        | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
        | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
        | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
        | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
        | 9 => exact ⟨3, h3, by decide⟩
      ·
        by_cases h4 : 4 ∈ M.getD 9 []
        ·

          refine main_lemma M 601 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
          intro v hv
          match v with
          | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
          | 1 => exact ⟨5, (hval 1 hv).1 5 (by simp [NN]), by decide⟩
          | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
          | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
          | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
          | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
          | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
          | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
          | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
          | 9 => exact ⟨4, h4, by decide⟩
        ·
          by_cases h5 : 5 ∈ M.getD 9 []
          ·

            refine main_lemma M 617 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
            intro v hv
            match v with
            | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
            | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
            | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
            | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
            | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
            | 5 => exact ⟨0, (hval 5 hv).1 0 (by simp [NN]), by decide⟩
            | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
            | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
            | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
            | 9 => exact ⟨5, h5, by decide⟩
          ·
            by_cases h6 : 6 ∈ M.getD 9 []
            ·

              refine main_lemma M 585 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
              intro v hv
              match v with
              | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
              | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
              | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
              | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
              | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
              | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
              | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
              | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
              | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
              | 9 => exact ⟨6, h6, by decide⟩
            ·
              by_cases h7 : 7 ∈ M.getD 9 []
              ·
                by_cases h8 : 0 ∈ M.getD 8 []
                ·

                  refine main_lemma M 257 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                  intro v hv
                  match v with
                  | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                  | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                  | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                  | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
                  | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                  | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                  | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                  | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                  | 8 => exact ⟨0, h8, by decide⟩
                  | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                ·
                  by_cases h9 : 1 ∈ M.getD 8 []
                  ·

                    refine main_lemma M 275 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                    intro v hv
                    match v with
                    | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                    | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                    | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                    | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
                    | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                    | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                    | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                    | 7 => exact ⟨3, (hval 7 hv).1 3 (by simp [NN]), by decide⟩
                    | 8 => exact ⟨1, h9, by decide⟩
                    | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
                  ·
                    by_cases h10 : 2 ∈ M.getD 8 []
                    ·

                      refine main_lemma M 311 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                      intro v hv
                      match v with
                      | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                      | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                      | 2 => exact ⟨0, (hval 2 hv).1 0 (by simp [NN]), by decide⟩
                      | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
                      | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                      | 5 => exact ⟨0, (hval 5 hv).1 0 (by simp [NN]), by decide⟩
                      | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                      | 7 => exact ⟨3, (hval 7 hv).1 3 (by simp [NN]), by decide⟩
                      | 8 => exact ⟨2, h10, by decide⟩
                      | 9 => exact ⟨7, h7, by decide⟩
                    ·
                      by_cases h11 : 4 ∈ M.getD 8 []
                      ·

                        refine main_lemma M 273 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                        intro v hv
                        match v with
                        | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                        | 1 => exact ⟨5, (hval 1 hv).1 5 (by simp [NN]), by decide⟩
                        | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                        | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
                        | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                        | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                        | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                        | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                        | 8 => exact ⟨4, h11, by decide⟩
                        | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                      ·
                        by_cases h12 : 5 ∈ M.getD 8 []
                        ·

                          refine main_lemma M 289 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                          intro v hv
                          match v with
                          | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                          | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                          | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                          | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
                          | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                          | 5 => exact ⟨0, (hval 5 hv).1 0 (by simp [NN]), by decide⟩
                          | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                          | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                          | 8 => exact ⟨5, h12, by decide⟩
                          | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                        ·
                          by_cases h13 : 6 ∈ M.getD 8 []
                          ·

                            refine main_lemma M 321 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                            intro v hv
                            match v with
                            | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                            | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                            | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                            | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
                            | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                            | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                            | 6 => exact ⟨8, (hval 6 hv).1 8 (by simp [NN]), by decide⟩
                            | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                            | 8 => exact ⟨6, h13, by decide⟩
                            | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                          ·
                            by_cases h14 : 9 ∈ M.getD 8 []
                            ·
                              by_cases h15 : 0 ∈ M.getD 3 []
                              ·

                                refine main_lemma M 73 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                intro v hv
                                match v with
                                | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                                | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                | 3 => exact ⟨0, h15, by decide⟩
                                | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                                | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                                | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
                                | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                              ·
                                by_cases h16 : 2 ∈ M.getD 3 []
                                ·

                                  refine main_lemma M 787 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                  intro v hv
                                  match v with
                                  | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                                  | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                  | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                  | 3 => exact ⟨2, h16, by decide⟩
                                  | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                                  | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                  | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                  | 7 => exact ⟨3, (hval 7 hv).1 3 (by simp [NN]), by decide⟩
                                  | 8 => exact ⟨9, h14, by decide⟩
                                  | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                ·
                                  by_cases h17 : 4 ∈ M.getD 3 []
                                  ·

                                    refine main_lemma M 89 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                    intro v hv
                                    match v with
                                    | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                                    | 1 => exact ⟨5, (hval 1 hv).1 5 (by simp [NN]), by decide⟩
                                    | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                    | 3 => exact ⟨4, h17, by decide⟩
                                    | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                                    | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                    | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                    | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                                    | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
                                    | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                  ·
                                    by_cases h18 : 5 ∈ M.getD 3 []
                                    ·

                                      refine main_lemma M 105 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                      intro v hv
                                      match v with
                                      | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                                      | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                      | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                      | 3 => exact ⟨5, h18, by decide⟩
                                      | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                                      | 5 => exact ⟨0, (hval 5 hv).1 0 (by simp [NN]), by decide⟩
                                      | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                      | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                                      | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
                                      | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                    ·
                                      by_cases h19 : 6 ∈ M.getD 3 []
                                      ·

                                        refine main_lemma M 73 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                        intro v hv
                                        match v with
                                        | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                                        | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                        | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                        | 3 => exact ⟨6, h19, by decide⟩
                                        | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                                        | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                        | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                        | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                                        | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
                                        | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                      ·
                                        by_cases h20 : 7 ∈ M.getD 3 []
                                        ·

                                          refine main_lemma M 787 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                          intro v hv
                                          match v with
                                          | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                                          | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                          | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                          | 3 => exact ⟨7, h20, by decide⟩
                                          | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                                          | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                          | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                                          | 7 => exact ⟨3, (hval 7 hv).1 3 (by simp [NN]), by decide⟩
                                          | 8 => exact ⟨9, h14, by decide⟩
                                          | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                        ·
                                          by_cases h21 : 8 ∈ M.getD 3 []
                                          ·

                                            refine main_lemma M 265 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                                            intro v hv
                                            match v with
                                            | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                                            | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                                            | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                                            | 3 => exact ⟨8, h21, by decide⟩
                                            | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                                            | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                                            | 6 => exact ⟨7, (hval 6 hv).1 7 (by simp [NN]), by decide⟩
                                            | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                                            | 8 => exact ⟨3, (hval 8 hv).1 3 (by simp [NN]), by decide⟩
                                            | 9 => exact ⟨1, (hval 9 hv).1 1 (by simp [NN]), by decide⟩
                                          ·

                                            have hv' : 3 < 10 := by omega
                                            have hex := exists_extra (lM := M.getD 3 []) (lN := NN.getD 3 []) (fun w hw => (hval 3 hv').1 w hw) (hval 3 hv').2.2 (by simp [NN])
                                            rcases hex with ⟨x, hxM, hxN⟩
                                            have hv2 := (hval 3 hv').2.1 x hxM
                                            match x with
                                            | 0 => exact absurd hxM h15
                                            | 1 => exact absurd hxN (by simp [NN])
                                            | 2 => exact absurd hxM h16
                                            | 3 => exact absurd rfl hv2.2
                                            | 4 => exact absurd hxM h17
                                            | 5 => exact absurd hxM h18
                                            | 6 => exact absurd hxM h19
                                            | 7 => exact absurd hxM h20
                                            | 8 => exact absurd hxM h21
                                            | 9 => exact absurd hxN (by simp [NN])
                            ·

                              have hv' : 8 < 10 := by omega
                              have hex := exists_extra (lM := M.getD 8 []) (lN := NN.getD 8 []) (fun w hw => (hval 8 hv').1 w hw) (hval 8 hv').2.2 (by simp [NN])
                              rcases hex with ⟨x, hxM, hxN⟩
                              have hv2 := (hval 8 hv').2.1 x hxM
                              match x with
                              | 0 => exact absurd hxM h8
                              | 1 => exact absurd hxM h9
                              | 2 => exact absurd hxM h10
                              | 3 => exact absurd hxN (by simp [NN])
                              | 4 => exact absurd hxM h11
                              | 5 => exact absurd hxM h12
                              | 6 => exact absurd hxM h13
                              | 7 => exact absurd hxN (by simp [NN])
                              | 8 => exact absurd rfl hv2.2
                              | 9 => exact absurd hxM h14
              ·
                by_cases h22 : 8 ∈ M.getD 9 []
                ·

                  refine main_lemma M 777 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                  intro v hv
                  match v with
                  | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
                  | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                  | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                  | 3 => exact ⟨9, (hval 3 hv).1 9 (by simp [NN]), by decide⟩
                  | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
                  | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                  | 6 => exact ⟨7, (hval 6 hv).1 7 (by simp [NN]), by decide⟩
                  | 7 => exact ⟨1, (hval 7 hv).1 1 (by simp [NN]), by decide⟩
                  | 8 => exact ⟨3, (hval 8 hv).1 3 (by simp [NN]), by decide⟩
                  | 9 => exact ⟨8, h22, by decide⟩
                ·

                  have hv' : 9 < 10 := by omega
                  have hex := exists_extra (lM := M.getD 9 []) (lN := NN.getD 9 []) (fun w hw => (hval 9 hv').1 w hw) (hval 9 hv').2.2 (by simp [NN])
                  rcases hex with ⟨x, hxM, hxN⟩
                  have hv2 := (hval 9 hv').2.1 x hxM
                  match x with
                  | 0 => exact absurd hxM h2
                  | 1 => exact absurd hxN (by simp [NN])
                  | 2 => exact absurd hxN (by simp [NN])
                  | 3 => exact absurd hxM h3
                  | 4 => exact absurd hxM h4
                  | 5 => exact absurd hxM h5
                  | 6 => exact absurd hxM h6
                  | 7 => exact absurd hxM h7
                  | 8 => exact absurd hxM h22
                  | 9 => exact absurd rfl hv2.2
  ·
    by_cases h23 : 2 ∈ M.getD 7 []
    ·

      refine main_lemma M 91 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
      intro v hv
      match v with
      | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
      | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
      | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
      | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
      | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
      | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
      | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
      | 7 => exact ⟨2, h23, by decide⟩
      | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
      | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
    ·
      by_cases h24 : 4 ∈ M.getD 7 []
      ·

        refine main_lemma M 107 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
        intro v hv
        match v with
        | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
        | 1 => exact ⟨5, (hval 1 hv).1 5 (by simp [NN]), by decide⟩
        | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
        | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
        | 4 => exact ⟨2, (hval 4 hv).1 2 (by simp [NN]), by decide⟩
        | 5 => exact ⟨0, (hval 5 hv).1 0 (by simp [NN]), by decide⟩
        | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
        | 7 => exact ⟨4, h24, by decide⟩
        | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
        | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
      ·
        by_cases h25 : 5 ∈ M.getD 7 []
        ·

          refine main_lemma M 91 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
          intro v hv
          match v with
          | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
          | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
          | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
          | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
          | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
          | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
          | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
          | 7 => exact ⟨5, h25, by decide⟩
          | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
          | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
        ·
          by_cases h26 : 6 ∈ M.getD 7 []
          ·

            refine main_lemma M 283 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
            intro v hv
            match v with
            | 0 => exact ⟨8, (hval 0 hv).1 8 (by simp [NN]), by decide⟩
            | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
            | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
            | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
            | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
            | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
            | 6 => exact ⟨7, (hval 6 hv).1 7 (by simp [NN]), by decide⟩
            | 7 => exact ⟨6, h26, by decide⟩
            | 8 => exact ⟨3, (hval 8 hv).1 3 (by simp [NN]), by decide⟩
            | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
          ·
            by_cases h27 : 8 ∈ M.getD 7 []
            ·

              refine main_lemma M 91 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
              intro v hv
              match v with
              | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
              | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
              | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
              | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
              | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
              | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
              | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
              | 7 => exact ⟨8, h27, by decide⟩
              | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
              | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
            ·
              by_cases h28 : 9 ∈ M.getD 7 []
              ·

                refine main_lemma M 91 rfl rfl ?_ (fun v hv => (hval v hv).2.1)
                intro v hv
                match v with
                | 0 => exact ⟨6, (hval 0 hv).1 6 (by simp [NN]), by decide⟩
                | 1 => exact ⟨4, (hval 1 hv).1 4 (by simp [NN]), by decide⟩
                | 2 => exact ⟨7, (hval 2 hv).1 7 (by simp [NN]), by decide⟩
                | 3 => exact ⟨1, (hval 3 hv).1 1 (by simp [NN]), by decide⟩
                | 4 => exact ⟨0, (hval 4 hv).1 0 (by simp [NN]), by decide⟩
                | 5 => exact ⟨2, (hval 5 hv).1 2 (by simp [NN]), by decide⟩
                | 6 => exact ⟨3, (hval 6 hv).1 3 (by simp [NN]), by decide⟩
                | 7 => exact ⟨9, h28, by decide⟩
                | 8 => exact ⟨7, (hval 8 hv).1 7 (by simp [NN]), by decide⟩
                | 9 => exact ⟨2, (hval 9 hv).1 2 (by simp [NN]), by decide⟩
              ·

                have hv' : 7 < 10 := by omega
                have hex := exists_extra (lM := M.getD 7 []) (lN := NN.getD 7 []) (fun w hw => (hval 7 hv').1 w hw) (hval 7 hv').2.2 (by simp [NN])
                rcases hex with ⟨x, hxM, hxN⟩
                have hv2 := (hval 7 hv').2.1 x hxM
                match x with
                | 0 => exact absurd hxM h1
                | 1 => exact absurd hxN (by simp [NN])
                | 2 => exact absurd hxM h23
                | 3 => exact absurd hxN (by simp [NN])
                | 4 => exact absurd hxM h24
                | 5 => exact absurd hxM h25
                | 6 => exact absurd hxM h26
                | 7 => exact absurd rfl hv2.2
                | 8 => exact absurd hxM h27
                | 9 => exact absurd hxM h28
