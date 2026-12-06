import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25633_aux

private lemma thm_25613 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (col : ℕ → ℕ → Fin 3),
  ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) →
  (∀ i j0 j1 : ℕ, i + 1 < R → j0 ≤ j1 → j1 < C → (∀ j : ℕ, j0 ≤ j → j < j1 → d i j ≠ 0) →
     (col (i + 1) j0 = col i j0 + 1 ↔ col (i + 1) j1 = col i j1 + 1)) ∧
  (∀ j i0 i1 : ℕ, j + 1 < C → i0 ≤ i1 → i1 < R → (∀ i : ℕ, i0 ≤ i → i < i1 → d i j ≠ 0) →
     (col i0 (j + 1) = col i0 j + 1 ↔ col i1 (j + 1) = col i1 j + 1)) := by
  intro R C d col
  rintro ⟨hhor, hver, hdiag⟩
  have hsq_h : ∀ (a b c e x : Fin 3),
      a ≠ b → c ≠ e → a ≠ c → b ≠ e → x ≠ 0 →
      (x = 1 → a ≠ e) → (x = 2 → b ≠ c) →
      (c = a + 1 ↔ e = b + 1) := by decide
  have hsq_v : ∀ (a b c e x : Fin 3),
      a ≠ b → c ≠ e → a ≠ c → b ≠ e → x ≠ 0 →
      (x = 1 → a ≠ e) → (x = 2 → b ≠ c) →
      (b = a + 1 ↔ e = c + 1) := by decide
  constructor
  · intro i j0 j1 hi hle hj1 hall
    induction j1 with
    | zero =>
      have : j0 = 0 := by omega
      subst this; exact Iff.rfl
    | succ j1 ih =>
      by_cases h0 : j0 = j1 + 1
      · subst h0; exact Iff.rfl
      · have hprev := ih (by omega) (by omega) (fun j h1 h2 => hall j h1 (by omega))
        have hstep := hsq_h (col i j1) (col i (j1 + 1)) (col (i + 1) j1) (col (i + 1) (j1 + 1)) (d i j1)
          (hhor i j1 (by omega) hj1) (hhor (i + 1) j1 hi hj1)
          (hver i j1 hi (by omega)) (hver i (j1 + 1) hi hj1)
          (hall j1 (by omega) (by omega))
          (hdiag i j1 hi hj1).1 (hdiag i j1 hi hj1).2
        exact hprev.trans hstep
  · intro j i0 i1 hj hle hi1 hall
    induction i1 with
    | zero =>
      have : i0 = 0 := by omega
      subst this; exact Iff.rfl
    | succ i1 ih =>
      by_cases h0 : i0 = i1 + 1
      · subst h0; exact Iff.rfl
      · have hprev := ih (by omega) (by omega) (fun i h1 h2 => hall i h1 (by omega))
        have hstep := hsq_v (col i1 j) (col i1 (j + 1)) (col (i1 + 1) j) (col (i1 + 1) (j + 1)) (d i1 j)
          (hhor i1 j (by omega) hj) (hhor (i1 + 1) j hi1 hj)
          (hver i1 j hi1 (by omega)) (hver i1 (j + 1) hi1 hj)
          (hall i1 (by omega) (by omega))
          (hdiag i1 j hi1 hj).1 (hdiag i1 j hi1 hj).2
        exact hprev.trans hstep

namespace P25615_aux

private def Ymat : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
private def checkGrid (a b c : Bool) (t : List (List ℕ)) : Bool :=
  (List.range 13).all (fun i => (List.range 12).all (fun j =>
    (t.getD i []).getD j 0 != (t.getD i []).getD (j + 1) 0)) &&
  (List.range 12).all (fun i => (List.range 13).all (fun j =>
    (t.getD i []).getD j 0 != (t.getD (i + 1) []).getD j 0)) &&
  (List.range 12).all (fun i => (List.range 12).all (fun j =>
    let y := (Ymat.getD i []).getD j 0
    (y != 1 || (t.getD i []).getD j 0 != (t.getD (i + 1) []).getD (j + 1) 0) &&
    (y != 2 || (t.getD i []).getD (j + 1) 0 != (t.getD (i + 1) []).getD j 0))) &&
  (List.range 13).all (fun i => (List.range 13).all (fun j =>
    !(i == 0 || i == 12 || j == 0 || j == 12) ||
    (t.getD i []).getD j 0 ==
      (if (i == 5 && j == 0 && !a) || (i == 5 && j == 12 && !a) ||
          (i == 0 && j == 5 && !b) || (i == 12 && j == 5 && !c)
       then 2 else if (i + j) % 2 == 0 then 0 else 1))) &&
  (List.range 13).all (fun i => (List.range 13).all (fun j => (t.getD i []).getD j 0 < 3))
def tbl0 : List (List ℕ) := [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0], [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0], [1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0], [1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0]]
theorem chk0 : checkGrid false false false tbl0 = true := by decide
def tbl1 : List (List ℕ) := [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0], [2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2], [0, 2, 0, 2, 1, 2, 1, 0, 1, 2, 0, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 2, 1, 0, 1, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]]
theorem chk1 : checkGrid false false true tbl1 = true := by decide
def tbl2 : List (List ℕ) := [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0], [2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2], [0, 2, 0, 2, 1, 2, 1, 0, 1, 2, 0, 2, 0], [1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 2, 1, 0, 1, 2, 0, 1, 0], [1, 0, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]]
theorem chk2 : checkGrid false true true tbl2 = true := by decide
def tbl3 : List (List ℕ) := [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1], [0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1], [0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0]]
theorem chk3 : checkGrid true false false tbl3 = true := by decide
def tbl4 : List (List ℕ) := [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1], [0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1], [0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0], [1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0]]
theorem chk4 : checkGrid true true false tbl4 = true := by decide
def tbl5 : List (List ℕ) := [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0], [1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]]
theorem chk5 : checkGrid true true true tbl5 = true := by decide
theorem from_checkGrid (a b c : Bool) (t : List (List ℕ)) (d : ℕ → ℕ → Fin 3)
    (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = (Ymat.getD i []).getD j 0)
    (h : checkGrid a b c t = true) :
    ∃ col : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧
       (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧
       (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 →
         (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
         (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
      (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ a = false) ∨ (i = 5 ∧ j = 12 ∧ a = false) ∨ (i = 0 ∧ j = 5 ∧ b = false) ∨ (i = 12 ∧ j = 5 ∧ c = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  dsimp only [checkGrid] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  let col : ℕ → ℕ → Fin 3 := fun i j => Fin.ofNat 3 ((t.getD i []).getD j 0)
  have hval : ∀ i j, i < 13 → j < 13 → (col i j).val = (t.getD i []).getD j 0 := by
    intro i j hi hj
    dsimp only [col, Fin.ofNat]
    exact Nat.mod_eq_of_lt (h5 i hi j hj)
  refine ⟨col, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hi hj heq
    have hne := h1 i hi j (by omega)
    have hv := congrArg Fin.val heq
    rw [hval i j hi (by omega), hval i (j + 1) hi hj] at hv
    exact hne hv
  · intro i j hi hj heq
    have hne := h2 i (by omega) j hj
    have hv := congrArg Fin.val heq
    rw [hval i j (by omega) hj, hval (i + 1) j hi hj] at hv
    exact hne hv
  · intro i j hi hj
    have h3' := h3 i (by omega) j (by omega)
    refine ⟨?_, ?_⟩
    · intro hd1 heq
      have hy : (Ymat.getD i []).getD j 0 = 1 := by
        rw [← hd i j (by omega) (by omega)]; exact congrArg Fin.val hd1
      rcases h3'.1 with hne1 | hne
      · exact hne1 hy
      · have hv := congrArg Fin.val heq
        rw [hval i j (by omega) (by omega), hval (i + 1) (j + 1) hi hj] at hv
        exact hne hv
    · intro hd2 heq
      have hy : (Ymat.getD i []).getD j 0 = 2 := by
        rw [← hd i j (by omega) (by omega)]; exact congrArg Fin.val hd2
      rcases h3'.2 with hne2 | hne
      · exact hne2 hy
      · have hv := congrArg Fin.val heq
        rw [hval i (j + 1) (by omega) hj, hval (i + 1) j hi (by omega)] at hv
        exact hne hv
  · intro i j hi hj hb
    have h4' := h4 i (by omega) j (by omega)
    rcases h4' with hnb | heq
    · exfalso
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnb
      omega
    · apply Fin.ext
      rw [hval i j (by omega) (by omega), heq]
      cases a <;> cases b <;> cases c <;> (simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or, Bool.true_eq_false, and_false, and_true, false_or, or_false]; split_ifs <;> first | rfl | omega)

end P25615_aux

private lemma thm_25615 : ∀ (d : ℕ → ℕ → Fin 3),
  let Y : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  (∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = (Y.getD i []).getD j 0) →
  (∀ col : ℕ → ℕ → Fin 3,
     ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) →
     ((col 5 0 = col 4 0 + 1 ↔ col 5 12 = col 4 12 + 1) ∧
      ¬ ((col 5 0 = col 4 0 + 1 ↔ ¬ col 0 5 = col 0 4 + 1) ∧
         (¬ col 0 5 = col 0 4 + 1 ↔ col 12 5 = col 12 4 + 1)))) ∧
  (∀ pw pn ps : Bool, ¬ (pw = !pn ∧ !pn = ps) → ∃ col : ℕ → ℕ → Fin 3,
     ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pw = false) ∨ (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ ps = false) then 2 else if (i + j) % 2 = 0 then 0 else 1))) := by
  intro d Y hd
  constructor
  · intro col
    rintro ⟨hhor, hver, hdiag⟩
    let st : Fin 3 → Fin 3 → ℤ := fun a b => if b = a + 1 then 1 else -1
    have hst_pm : ∀ a b : Fin 3, st a b = 1 ∨ st a b = -1 := by decide
    have hst_sq : ∀ a b c e : Fin 3, a ≠ b → c ≠ e → a ≠ c → b ≠ e →
        st a b + st b e = st a c + st c e := by decide
    have hst_d1 : ∀ a b c e : Fin 3, a ≠ b → c ≠ e → a ≠ c → b ≠ e → a ≠ e →
        st a b = st a c ∧ st c e = st a b ∧ st b e = st a c := by decide
    have hst_d2 : ∀ a b c e : Fin 3, a ≠ b → c ≠ e → a ≠ c → b ≠ e → b ≠ c →
        st a b = -st a c ∧ st c e = st a b ∧ st b e = st a c := by decide
    let H : ℕ → ℕ → ℤ := fun i j => st (col i j) (col i (j + 1))
    let V : ℕ → ℕ → ℤ := fun i j => st (col i j) (col (i + 1) j)
    have hsq : ∀ i j, i < 12 → j < 12 → H i j + V i (j + 1) = V i j + H (i + 1) j := fun i j hi hj =>
      hst_sq _ _ _ _ (hhor i j (by omega) (by omega)) (hhor (i + 1) j (by omega) (by omega))
        (hver i j (by omega) (by omega)) (hver i (j + 1) (by omega) (by omega))
    have hd1 : ∀ i j, i < 12 → j < 12 → (Y.getD i []).getD j 0 = 1 →
        H i j = V i j ∧ H (i + 1) j = H i j ∧ V i (j + 1) = V i j := by
      intro i j hi hj hy
      have hdval : d i j = 1 := Fin.ext (by rw [hd i j hi hj, hy]; rfl)
      exact hst_d1 _ _ _ _ (hhor i j (by omega) (by omega)) (hhor (i + 1) j (by omega) (by omega))
        (hver i j (by omega) (by omega)) (hver i (j + 1) (by omega) (by omega)) ((hdiag i j (by omega) (by omega)).1 hdval)
    have hd2 : ∀ i j, i < 12 → j < 12 → (Y.getD i []).getD j 0 = 2 →
        H i j = -V i j ∧ H (i + 1) j = H i j ∧ V i (j + 1) = V i j := by
      intro i j hi hj hy
      have hdval : d i j = 2 := Fin.ext (by rw [hd i j hi hj, hy]; rfl)
      exact hst_d2 _ _ _ _ (hhor i j (by omega) (by omega)) (hhor (i + 1) j (by omega) (by omega))
        (hver i j (by omega) (by omega)) (hver i (j + 1) (by omega) (by omega)) ((hdiag i j (by omega) (by omega)).2 hdval)
    rcases hd1 4 0 (by decide) (by decide) (by decide) with ⟨s0a, s0b, s0c⟩
    rcases hd2 4 1 (by decide) (by decide) (by decide) with ⟨s1a, s1b, s1c⟩
    rcases hd1 4 2 (by decide) (by decide) (by decide) with ⟨s2a, s2b, s2c⟩
    rcases hd2 4 3 (by decide) (by decide) (by decide) with ⟨s3a, s3b, s3c⟩
    rcases hd2 5 2 (by decide) (by decide) (by decide) with ⟨s4a, s4b, s4c⟩
    rcases hd1 6 2 (by decide) (by decide) (by decide) with ⟨s5a, s5b, s5c⟩
    rcases hd2 7 2 (by decide) (by decide) (by decide) with ⟨s6a, s6b, s6c⟩
    rcases hd1 8 2 (by decide) (by decide) (by decide) with ⟨s7a, s7b, s7c⟩
    rcases hd2 9 2 (by decide) (by decide) (by decide) with ⟨s8a, s8b, s8c⟩
    rcases hd1 9 3 (by decide) (by decide) (by decide) with ⟨s9a, s9b, s9c⟩
    rcases hd1 4 6 (by decide) (by decide) (by decide) with ⟨s10a, s10b, s10c⟩
    rcases hd2 4 7 (by decide) (by decide) (by decide) with ⟨s11a, s11b, s11c⟩
    rcases hd1 4 8 (by decide) (by decide) (by decide) with ⟨s12a, s12b, s12c⟩
    rcases hd2 4 9 (by decide) (by decide) (by decide) with ⟨s13a, s13b, s13c⟩
    rcases hd1 4 10 (by decide) (by decide) (by decide) with ⟨s14a, s14b, s14c⟩
    rcases hd2 4 11 (by decide) (by decide) (by decide) with ⟨s15a, s15b, s15c⟩
    rcases hd1 0 4 (by decide) (by decide) (by decide) with ⟨s16a, s16b, s16c⟩
    rcases hd2 1 4 (by decide) (by decide) (by decide) with ⟨s17a, s17b, s17c⟩
    rcases hd1 2 4 (by decide) (by decide) (by decide) with ⟨s18a, s18b, s18c⟩
    rcases hd2 3 4 (by decide) (by decide) (by decide) with ⟨s19a, s19b, s19c⟩
    rcases hd1 3 5 (by decide) (by decide) (by decide) with ⟨s20a, s20b, s20c⟩
    rcases hd2 5 4 (by decide) (by decide) (by decide) with ⟨s21a, s21b, s21c⟩
    rcases hd1 5 5 (by decide) (by decide) (by decide) with ⟨s22a, s22b, s22c⟩
    rcases hd1 6 4 (by decide) (by decide) (by decide) with ⟨s23a, s23b, s23c⟩
    rcases hd2 7 4 (by decide) (by decide) (by decide) with ⟨s24a, s24b, s24c⟩
    rcases hd1 8 4 (by decide) (by decide) (by decide) with ⟨s25a, s25b, s25c⟩
    rcases hd2 8 5 (by decide) (by decide) (by decide) with ⟨s26a, s26b, s26c⟩
    rcases hd2 8 6 (by decide) (by decide) (by decide) with ⟨s27a, s27b, s27c⟩
    rcases hd2 11 4 (by decide) (by decide) (by decide) with ⟨s28a, s28b, s28c⟩
    rcases hd1 10 4 (by decide) (by decide) (by decide) with ⟨s29a, s29b, s29c⟩
    rcases hd2 10 5 (by decide) (by decide) (by decide) with ⟨s30a, s30b, s30c⟩
    rcases hd2 10 6 (by decide) (by decide) (by decide) with ⟨s31a, s31b, s31c⟩
    have q0 := hsq 4 4 (by decide) (by decide)
    have q1 := hsq 4 5 (by decide) (by decide)
    have q2 := hsq 9 4 (by decide) (by decide)
    have q3 := hsq 9 5 (by decide) (by decide)
    have q4 := hsq 9 6 (by decide) (by decide)
    have hpm1 := hst_pm (col 4 5) (col 5 5)
    have hpm2 := hst_pm (col 9 7) (col 10 7)
    have hpmW := hst_pm (col 4 0) (col 5 0)
    have hpmN := hst_pm (col 0 4) (col 0 5)
    have hpmS := hst_pm (col 12 4) (col 12 5)
    have hpmM := hst_pm (col 5 4) (col 5 5)
    have w1 : V 4 1 = V 4 0 := s0c
    have w2 : V 4 2 = V 4 1 := s1c
    have w3 : V 4 3 = V 4 2 := s2c
    have w4 : V 4 4 = V 4 3 := s3c
    have wH52 : H 5 2 = V 4 2 := s2b.trans s2a
    have d1 : H 6 2 = H 5 2 := s4b
    have d2 : H 7 2 = H 6 2 := s5b
    have d3 : H 8 2 = H 7 2 := s6b
    have d4 : H 9 2 = H 8 2 := s7b
    have d5 : V 9 2 = -H 9 2 := by linarith only [s8a]
    have d6 : V 9 3 = V 9 2 := s8c
    have d7 : V 9 4 = V 9 3 := s9c
    have hV94 : V 9 4 = -V 4 0 := by linarith only [w1, w2, wH52, d1, d2, d3, d4, d5, d6, d7]
    have e1 : V 4 7 = V 4 6 := s10c
    have e2 : V 4 8 = V 4 7 := s11c
    have e3 : V 4 9 = V 4 8 := s12c
    have e4 : V 4 10 = V 4 9 := s13c
    have e5 : V 4 11 = V 4 10 := s14c
    have e6 : V 4 12 = V 4 11 := s15c
    have n1 : H 1 4 = H 0 4 := s16b
    have n2 : H 2 4 = H 1 4 := s17b
    have n3 : H 3 4 = H 2 4 := s18b
    have n4 : H 4 4 = H 3 4 := s19b
    have n5 : V 3 5 = -H 3 4 := by linarith only [s19a, s19c]
    have n6 : H 4 5 = V 3 5 := s20b.trans s20a
    have hH44 : H 4 4 = H 0 4 := by linarith only [n1, n2, n3, n4]
    have hH45 : H 4 5 = -H 0 4 := by linarith only [n1, n2, n3, n5, n6]
    have m0 : V 5 5 = -H 5 4 := by linarith only [s21a, s21c]
    have m1 : H 5 5 = V 5 5 := s22a
    have m2 : H 6 4 = H 5 4 := s21b
    have m3 : H 7 4 = H 6 4 := s23b
    have m4 : H 8 4 = H 7 4 := s24b
    have m5 : H 9 4 = H 8 4 := s25b
    have m6 : V 8 5 = H 8 4 := s25c.trans s25a.symm
    have m7 : H 9 5 = -V 8 5 := by linarith only [s26b, s26a]
    have m8 : V 8 6 = V 8 5 := s26c
    have m9 : H 9 6 = -V 8 6 := by linarith only [s27b, s27a]
    have hH55 : H 5 5 = -H 5 4 := by linarith only [m0, m1]
    have hH94 : H 9 4 = H 5 4 := by linarith only [m2, m3, m4, m5]
    have hH95 : H 9 5 = -H 5 4 := by linarith only [m2, m3, m4, m6, m7]
    have hH96 : H 9 6 = -H 5 4 := by linarith only [m2, m3, m4, m6, m8, m9]
    have b0 : H 12 4 = H 11 4 := s28b
    have b1 : H 11 4 = H 10 4 := s29b
    have b2 : V 10 5 = H 10 4 := s29c.trans s29a.symm
    have b3 : H 10 5 = -V 10 5 := s30a
    have b4 : V 10 6 = V 10 5 := s30c
    have b5 : H 10 6 = -V 10 6 := s31a
    have hH104 : H 10 4 = H 12 4 := by linarith only [b0, b1]
    have hH105 : H 10 5 = -H 12 4 := by linarith only [b0, b1, b2, b3]
    have hH106 : H 10 6 = -H 12 4 := by linarith only [b0, b1, b2, b4, b5]
    have bq0 : H 4 4 + V 4 5 = V 4 4 + H 5 4 := q0
    have bq1 : H 4 5 + V 4 6 = V 4 5 + H 5 5 := q1
    have bq2 : H 9 4 + V 9 5 = V 9 4 + H 10 4 := q2
    have bq3 : H 9 5 + V 9 6 = V 9 5 + H 10 5 := q3
    have bq4 : H 9 6 + V 9 7 = V 9 6 + H 10 6 := q4
    have hVE : V 4 0 = V 4 12 := by linarith only [w1, w2, w3, w4, e1, e2, e3, e4, e5, e6, hH44, hH45, hH55, bq0, bq1]
    have hno : ¬ (V 4 0 = -H 0 4 ∧ -H 0 4 = H 12 4) := by
      rintro ⟨h1, h2⟩
      have hpm1' : V 4 5 = 1 ∨ V 4 5 = -1 := hpm1
      have hpm2' : V 9 7 = 1 ∨ V 9 7 = -1 := hpm2
      have hpmN' : H 0 4 = 1 ∨ H 0 4 = -1 := hpmN
      have hpmM' : H 5 4 = 1 ∨ H 5 4 = -1 := hpmM
      have hV45_eq : V 4 5 = -2 * H 0 4 + H 5 4 := by linarith only [h1, w1, w2, w3, w4, hH44, bq0]
      have hV97_eq : V 9 7 = 2 * H 0 4 + H 5 4 := by linarith only [h1, h2, hV94, hH94, hH95, hH96, hH104, hH105, hH106, bq2, bq3, bq4]
      rcases hpm1' with hA | hA <;> rcases hpm2' with hB | hB <;> rcases hpmN' with hC | hC <;> rcases hpmM' with hD | hD <;>
        linarith only [hA, hB, hC, hD, hV45_eq, hV97_eq]
    have hiff : ∀ a b : Fin 3, (b = a + 1 ↔ st a b = 1) := by decide
    have hniff : ∀ a b : Fin 3, (¬ b = a + 1 ↔ st a b = -1) := by decide
    constructor
    · rw [hiff, hiff]; change V 4 0 = 1 ↔ V 4 12 = 1; rw [hVE]
    · rw [hiff, hniff, hiff]
      change ¬ ((V 4 0 = 1 ↔ H 0 4 = -1) ∧ (H 0 4 = -1 ↔ H 12 4 = 1))
      intro hbad
      have hpmW' : V 4 0 = 1 ∨ V 4 0 = -1 := hpmW
      have hpmN' : H 0 4 = 1 ∨ H 0 4 = -1 := hpmN
      have hpmS' : H 12 4 = 1 ∨ H 12 4 = -1 := hpmS
      apply hno
      rcases hpmW' with hW | hW <;> rcases hpmN' with hN | hN <;> rcases hpmS' with hS | hS
      · exfalso; rw [hW, hN] at hbad; exact absurd (hbad.1.mp rfl) (by decide)
      · exfalso; rw [hW, hN] at hbad; exact absurd (hbad.1.mp rfl) (by decide)
      · exact ⟨by linarith only [hW, hN], by linarith only [hN, hS]⟩
      · exfalso; rw [hN, hS] at hbad; exact absurd (hbad.2.mp rfl) (by decide)
      · exfalso; rw [hN, hS] at hbad; exact absurd (hbad.2.mpr rfl) (by decide)
      · exact ⟨by linarith only [hW, hN], by linarith only [hN, hS]⟩
      · exfalso; rw [hW, hN] at hbad; exact absurd (hbad.1.mpr rfl) (by decide)
      · exfalso; rw [hW, hN] at hbad; exact absurd (hbad.1.mpr rfl) (by decide)
  · intro pw pn ps hok
    cases pw <;> cases pn <;> cases ps
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk0
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk1
    · exact absurd (by decide) hok
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk2
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk3
    · exact absurd (by decide) hok
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk4
    · exact P25615_aux.from_checkGrid _ _ _ _ d hd P25615_aux.chk5

namespace P25616_aux

open PEqualNP.UniformTemplate

private def encN (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => encN n f k + f k * n ^ k

private theorem encN_lt (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    encN n f k < n ^ k := by
  induction k with
  | zero => simp [encN]
  | succ k ih =>
    simp only [encN]
    have h1 : encN n f k < n ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k + 1 ≤ n := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [pow_succ']
    omega

private theorem dig_encN (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    ∀ u < k, dig n (encN n f k) (u + 1) = f u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    simp only [encN, dig, Nat.add_sub_cancel]
    have hprev : encN n f k < n ^ k := encN_lt n hn f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf u (Nat.lt_succ_self u))
    · have hult : u < k := by omega
      have hpow : n ^ k = n ^ u * (n * n ^ (k - 1 - u)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      have hmul : f k * n ^ k = (f k * n ^ (k - 1 - u) * n) * n ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) u hult

theorem main_25616 (n m : ℕ) :
    threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n → adj m u v = true → c u ≠ c v := by
  dsimp only [threeCol]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hall⟩
    refine ⟨fun u => ⟨dig 3 k (u + 1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u v hu hv hadj heq
    have h1 := List.all_eq_true.mp hall u (List.mem_range.mpr hu)
    have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
    have hval : dig 3 k (u + 1) = dig 3 k (v + 1) := congrArg Fin.val heq
    rw [hadj, hval] at h2
    simp at h2
  · rintro ⟨c, hc⟩
    refine ⟨encN 3 (fun u => (c u).val) n, List.mem_range.mpr (encN_lt 3 (by decide) _ n (fun u _ => (c u).isLt)), ?_⟩
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    rw [dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) u hu',
        dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) v hv']
    cases hadj : adj m u v
    · simp
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hval
      exact hc u v hu' hv' hadj (Fin.ext hval)

end P25616_aux

private lemma thm_25616 : ∀ (n m : ℕ),
  (PEqualNP.UniformTemplate.threeCol n m = true ↔
   (∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)) := by
  intro n m
  exact P25616_aux.main_25616 n m

namespace P25617_aux

open PEqualNP.UniformTemplate

private def encN (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => encN n f k + f k * n ^ k

private theorem encN_lt (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    encN n f k < n ^ k := by
  induction k with
  | zero => simp [encN]
  | succ k ih =>
    simp only [encN]
    have h1 : encN n f k < n ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k + 1 ≤ n := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [pow_succ']
    omega

private theorem dig_encN (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    ∀ u < k, dig n (encN n f k) (u + 1) = f u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    simp only [encN, dig, Nat.add_sub_cancel]
    have hprev : encN n f k < n ^ k := encN_lt n hn f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf u (Nat.lt_succ_self u))
    · have hult : u < k := by omega
      have hpow : n ^ k = n ^ u * (n * n ^ (k - 1 - u)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      have hmul : f k * n ^ k = (f k * n ^ (k - 1 - u) * n) * n ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) u hult

private theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  dsimp only [adj, pairIdx]
  rw [Nat.min_comm, Nat.max_comm]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

private theorem adj_self_false (m u : ℕ) : adj m u u = false := by
  simp [adj]

private theorem threeCol_iff_lt (n m : ℕ) :
    threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < v → v < n → adj m u v = true → c u ≠ c v := by
  dsimp only [threeCol]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hall⟩
    refine ⟨fun u => ⟨dig 3 k (u + 1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u v huv hvn hadj heq
    have h1 := List.all_eq_true.mp hall u (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hvn)
    have hval : dig 3 k (u + 1) = dig 3 k (v + 1) := congrArg Fin.val heq
    rw [hadj, hval] at h2; simp at h2
  · rintro ⟨c, hc⟩
    refine ⟨encN 3 (fun u => (c u).val) n, List.mem_range.mpr (encN_lt 3 (by decide) _ n (fun u _ => (c u).isLt)), ?_⟩
    rw [List.all_eq_true]; intro u hu
    rw [List.all_eq_true]; intro v hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    rw [dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) u hu',
        dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) v hv']
    cases hadj : adj m u v
    · simp
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hval
      have hcu : c u = c v := Fin.ext hval
      by_cases huv : u = v
      · subst huv; rw [adj_self_false] at hadj; exact Bool.noConfusion hadj
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact hc u v hlt hv' hadj hcu
        · rw [adj_symm] at hadj; exact hc v u hgt hu' hadj hcu.symm

theorem main_25617 (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (hadj : ∀ u v : ℕ, u < v → v < R * C →
      (adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) :
    threeCol (R * C) m = true ↔
      ∃ col : ℕ → ℕ → Fin 3,
        (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
        (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
        (∀ i j : ℕ, i + 1 < R → j + 1 < C →
          (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
          (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)) := by
  rw [threeCol_iff_lt]
  have hCpos : 0 < C := by omega
  have hlt_RC : ∀ i j, i < R → j < C → i * C + j < R * C := by
    intro i j hi hj
    have h1 : (i + 1) * C ≤ R * C := Nat.mul_le_mul_right C (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hdiv_mod : ∀ i j, j < C → (i * C + j) / C = i ∧ (i * C + j) % C = j := by
    intro i j hj
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hCpos, Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => c (i * C + j), ?_, ?_, ?_⟩
    · intro i j hi hj
      have hv : i * C + (j + 1) < R * C := hlt_RC i (j + 1) hi hj
      have hdm := hdiv_mod i j (by omega)
      have he : adj m (i * C + j) (i * C + (j + 1)) = true :=
        (hadj _ _ (by omega) hv).mpr (Or.inl ⟨by omega, by rw [hdm.2]; exact hj⟩)
      exact hc _ _ (by omega) hv he
    · intro i j hi hj
      have hv : (i + 1) * C + j < R * C := hlt_RC (i + 1) j hi hj
      have hsum : (i + 1) * C + j = i * C + j + C := by ring
      have he : adj m (i * C + j) ((i + 1) * C + j) = true :=
        (hadj _ _ (by omega) hv).mpr (Or.inr (Or.inl hsum))
      exact hc _ _ (by omega) hv he
    · intro i j hi hj
      refine ⟨?_, ?_⟩
      · intro hd1
        have hv : (i + 1) * C + (j + 1) < R * C := hlt_RC (i + 1) (j + 1) hi hj
        have hdm := hdiv_mod i j (by omega)
        have hsum : (i + 1) * C + (j + 1) = i * C + j + C + 1 := by ring
        have he : adj m (i * C + j) ((i + 1) * C + (j + 1)) = true :=
          (hadj _ _ (by omega) hv).mpr (Or.inr (Or.inr (Or.inl ⟨hsum, by rw [hdm.2]; exact hj, by rw [hdm.1, hdm.2]; exact hd1⟩)))
        exact hc _ _ (by omega) hv he
      · intro hd2
        have hv : (i + 1) * C + j < R * C := hlt_RC (i + 1) j hi (by omega)
        have hdm := hdiv_mod i (j + 1) hj
        have hlt : i * C + (j + 1) < (i + 1) * C + j := by
          have : (i + 1) * C + j = i * C + C + j := by ring
          omega
        have hsum : (i + 1) * C + j + 1 = i * C + (j + 1) + C := by ring
        have he : adj m (i * C + (j + 1)) ((i + 1) * C + j) = true :=
          (hadj _ _ hlt hv).mpr (Or.inr (Or.inr (Or.inr ⟨hsum, by rw [hdm.2]; omega, by rw [hdm.1, hdm.2, Nat.add_sub_cancel]; exact hd2⟩)))
        exact hc _ _ hlt hv he
  · rintro ⟨col, hhor, hver, hdiag⟩
    refine ⟨fun u => col (u / C) (u % C), ?_⟩
    intro u v huv hvn he
    dsimp only
    have hu_lt : u < R * C := by omega
    have hi : u / C < R := (Nat.div_lt_iff_lt_mul hCpos).mpr hu_lt
    have hj : u % C < C := Nat.mod_lt u hCpos
    have hu_eq : u = (u / C) * C + u % C := by
      have := Nat.mod_add_div u C; rw [Nat.mul_comm] at this; omega
    have hvi : v / C < R := (Nat.div_lt_iff_lt_mul hCpos).mpr hvn
    rcases (hadj u v huv hvn).mp he with ⟨hv1, hj1⟩ | hvC | ⟨hvC1, hj1, hd1⟩ | ⟨hvC2, hj1, hd2⟩
    · have hv_eq : v = (u / C) * C + (u % C + 1) := by omega
      have hdm := hdiv_mod (u / C) (u % C + 1) hj1
      rw [hv_eq, hdm.1, hdm.2]
      exact hhor (u / C) (u % C) hi hj1
    · have hv_eq : v = (u / C + 1) * C + u % C := by
        have : (u / C + 1) * C + u % C = (u / C) * C + u % C + C := by ring
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C) hj
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      exact hver (u / C) (u % C) hi1 hj
    · have hv_eq : v = (u / C + 1) * C + (u % C + 1) := by
        have : (u / C + 1) * C + (u % C + 1) = (u / C) * C + u % C + C + 1 := by ring
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C + 1) hj1
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      exact (hdiag (u / C) (u % C) hi1 hj1).1 hd1
    · have hv_eq : v = (u / C + 1) * C + (u % C - 1) := by
        have : (u / C + 1) * C + (u % C - 1) = (u / C) * C + u % C + C - 1 := by
          have : (u / C + 1) * C = (u / C) * C + C := by ring
          omega
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C - 1) (by omega)
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      have hjm : u % C - 1 + 1 = u % C := by omega
      have hdiag' := (hdiag (u / C) (u % C - 1) hi1 (by omega)).2 hd2
      rw [hjm] at hdiag'
      exact hdiag'

end P25617_aux

private lemma thm_25617 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
  (PEqualNP.UniformTemplate.threeCol (R * C) m = true ↔
   ∃ col : ℕ → ℕ → Fin 3, (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) := by
  intro R C d m hR hC hadj
  exact P25617_aux.main_25617 R C d m hR hC hadj

private lemma thm_25623 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (col : ℕ → ℕ → Fin 3),
  ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) →
  ∀ i j i0 i1 j0 j1 : ℕ, i0 ≤ i → i ≤ i1 → i1 + 1 < R → j0 ≤ j → j ≤ j1 → j1 + 1 < C →
    (∀ k : ℕ, j0 ≤ k → k ≤ j1 → d i k ≠ 0) → (∀ k : ℕ, i0 ≤ k → k ≤ i1 → d k j ≠ 0) →
    ((col (i + 1) j0 = col i j0 + 1 ↔ col (i + 1) (j1 + 1) = col i (j1 + 1) + 1) ∧
     (col i0 (j + 1) = col i0 j + 1 ↔ col (i1 + 1) (j + 1) = col (i1 + 1) j + 1) ∧
     ((col (i + 1) j0 = col i j0 + 1 ↔ col i0 (j + 1) = col i0 j + 1) ↔ d i j = 1)) := by
  intro R C d col hcol i j i0 i1 j0 j1 hi0 hi1 hiR hj0 hj1 hjC hrow hcolm
  obtain ⟨hH, hV, hD⟩ := hcol
  have loc : ∀ a b c e : Fin 3, a ≠ b → a ≠ c → b ≠ e → c ≠ e → ∀ t : Fin 3, t ≠ 0 →
      (t = 1 → a ≠ e) → (t = 2 → b ≠ c) →
      ((c = a + 1 ↔ e = b + 1) ∧ (b = a + 1 ↔ e = c + 1) ∧ ((c = a + 1 ↔ b = a + 1) ↔ t = 1)) := by
    decide
  have cell : ∀ p q : ℕ, p + 1 < R → q + 1 < C → d p q ≠ 0 →
      ((col (p + 1) q = col p q + 1 ↔ col (p + 1) (q + 1) = col p (q + 1) + 1) ∧
       (col p (q + 1) = col p q + 1 ↔ col (p + 1) (q + 1) = col (p + 1) q + 1) ∧
       ((col (p + 1) q = col p q + 1 ↔ col p (q + 1) = col p q + 1) ↔ d p q = 1)) := by
    intro p q hp hq hd
    exact loc (col p q) (col p (q + 1)) (col (p + 1) q) (col (p + 1) (q + 1))
      (hH p q (by omega) hq) (hV p q hp (by omega)) (hV p (q + 1) hp hq) (hH (p + 1) q hp hq)
      (d p q) hd (hD p q hp hq).1 (hD p q hp hq).2
  have chainV : ∀ n : ℕ, j0 + n ≤ j1 + 1 →
      (col (i + 1) j0 = col i j0 + 1 ↔ col (i + 1) (j0 + n) = col i (j0 + n) + 1) := by
    intro n
    induction n with
    | zero => intro _; exact Iff.rfl
    | succ n ih =>
      intro hn
      have h2 := (cell i (j0 + n) (by omega) (by omega) (hrow (j0 + n) (by omega) (by omega))).1
      rw [show j0 + (n + 1) = j0 + n + 1 by omega]
      exact (ih (by omega)).trans h2
  have chainH : ∀ n : ℕ, i0 + n ≤ i1 + 1 →
      (col i0 (j + 1) = col i0 j + 1 ↔ col (i0 + n) (j + 1) = col (i0 + n) j + 1) := by
    intro n
    induction n with
    | zero => intro _; exact Iff.rfl
    | succ n ih =>
      intro hn
      have h2 := (cell (i0 + n) j (by omega) (by omega) (hcolm (i0 + n) (by omega) (by omega))).2.1
      rw [show i0 + (n + 1) = i0 + n + 1 by omega]
      exact (ih (by omega)).trans h2
  have e1 := chainV (j1 + 1 - j0) (by omega)
  rw [show j0 + (j1 + 1 - j0) = j1 + 1 by omega] at e1
  have e2 := chainH (i1 + 1 - i0) (by omega)
  rw [show i0 + (i1 + 1 - i0) = i1 + 1 by omega] at e2
  have e3 := chainV (j - j0) (by omega)
  rw [show j0 + (j - j0) = j by omega] at e3
  have e4 := chainH (i - i0) (by omega)
  rw [show i0 + (i - i0) = i by omega] at e4
  have e5 := (cell i j (by omega) (by omega) (hrow j hj0 hj1)).2.2
  exact ⟨e1, e2, (iff_congr e3 e4).trans e5⟩

namespace P25624_aux

private abbrev even2 (K M : ℕ) (aW aE aN aS : Bool) (i j : ℕ) : Prop :=
  (i = M + 1 ∧ j = M + 1 ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
  (i = M + 1 ∧ 0 < j ∧ j < M + 1 ∧ aW = true) ∨
  (i = M + 1 ∧ M + 1 < j ∧ j < K ∧ aE = true) ∨
  (j = M + 1 ∧ 0 < i ∧ i < M + 1 ∧ aN = true) ∨
  (j = M + 1 ∧ M + 1 < i ∧ i < K ∧ aS = true)

private abbrev odd2 (K M : ℕ) (pw pe pn ps : Bool) (i j : ℕ) : Prop :=
  (i = M + 1 ∧ j = 0 ∧ pw = false) ∨
  (i = M + 1 ∧ j = K ∧ pe = false) ∨
  (i = 0 ∧ j = M + 1 ∧ pn = false) ∨
  (i = K ∧ j = M + 1 ∧ ps = false)

private def colT (K M : ℕ) (aW aE aN aS pw pe pn ps : Bool) (i j : ℕ) : Fin 3 :=
  if (i + j) % 2 = 0 then
    if even2 K M aW aE aN aS i j then 2 else 0
  else
    if odd2 K M pw pe pn ps i j then 2 else 1

private lemma colT_adj (K M : ℕ) (aW aE aN aS pw pe pn ps : Bool)
    (hK : K % 2 = 0) (hM : M % 2 = 0) (hM2 : 2 ≤ M) (hMK : M + 4 ≤ K)
    (hW : aW = true → pw = true) (hE : aE = true → pe = true)
    (hN : aN = true → pn = true) (hS : aS = true → ps = true)
    (i1 j1 i2 j2 : ℕ)
    (hadj : (i1 = i2 ∧ (j2 = j1 + 1 ∨ j1 = j2 + 1)) ∨ (j1 = j2 ∧ (i2 = i1 + 1 ∨ i1 = i2 + 1))) :
    colT K M aW aE aN aS pw pe pn ps i1 j1 ≠ colT K M aW aE aN aS pw pe pn ps i2 j2 := by
  have haux : ∀ u1 v1 u2 v2 : ℕ,
      (u1 + v1) % 2 = 0 → (u2 + v2) % 2 = 1 →
      ((u1 = u2 ∧ (v2 = v1 + 1 ∨ v1 = v2 + 1)) ∨ (v1 = v2 ∧ (u2 = u1 + 1 ∨ u1 = u2 + 1))) →
      colT K M aW aE aN aS pw pe pn ps u1 v1 ≠ colT K M aW aE aN aS pw pe pn ps u2 v2 := by
    intro u1 v1 u2 v2 hp1 hp2 ha
    unfold colT
    have hp2' : ¬ (u2 + v2) % 2 = 0 := by omega
    rw [if_pos hp1, if_neg hp2']
    by_cases he : even2 K M aW aE aN aS u1 v1 <;> by_cases ho : odd2 K M pw pe pn ps u2 v2
    · exfalso
      rcases ho with ⟨hu2, hv2, hpw⟩ | ⟨hu2, hv2, hpe⟩ | ⟨hu2, hv2, hpn⟩ | ⟨hu2, hv2, hps⟩
      · rcases he with ⟨_, _, _⟩ | ⟨_, _, _, haW⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · have := hW haW; rw [hpw] at this; exact Bool.false_ne_true this
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
      · rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, haE⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · have := hE haE; rw [hpe] at this; exact Bool.false_ne_true this
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
      · rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, haN⟩ | ⟨_, _, _, _⟩
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · have := hN haN; rw [hpn] at this; exact Bool.false_ne_true this
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
      · rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, haS⟩
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
        · have := hS haS; rw [hps] at this; exact Bool.false_ne_true this
    · rw [if_pos he, if_neg ho]; decide
    · rw [if_neg he, if_pos ho]; decide
    · rw [if_neg he, if_neg ho]; decide
  by_cases hp1 : (i1 + j1) % 2 = 0
  · exact haux i1 j1 i2 j2 hp1 (by rcases hadj with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega) hadj
  · exact Ne.symm (haux i2 j2 i1 j1
      (by rcases hadj with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega) (by omega)
      (by rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1.symm, Or.inr h2⟩
          · exact Or.inl ⟨h1.symm, Or.inl h2⟩
          · exact Or.inr ⟨h1.symm, Or.inr h2⟩
          · exact Or.inr ⟨h1.symm, Or.inl h2⟩))

private abbrev ov1 (K M : ℕ) (pw pe pn ps : Bool) (i j : ℕ) : Prop :=
  (i = M + 1 ∧ j = 0 ∧ pw = true) ∨
  (i = M + 1 ∧ j = K ∧ pe = true) ∨
  (i = 0 ∧ j = M + 1 ∧ pn = true) ∨
  (i = K ∧ j = M + 1 ∧ ps = true)

private abbrev ov0 (K M : ℕ) (pw pe pn ps : Bool) (i j : ℕ) : Prop :=
  (i = M + 1 ∧ j = 1 ∧ pw = true) ∨
  (i = M + 1 ∧ j = K - 1 ∧ pe = true) ∨
  (i = 1 ∧ j = M + 1 ∧ pn = true) ∨
  (i = K - 1 ∧ j = M + 1 ∧ ps = true)

private abbrev inBand (M i j : ℕ) : Prop :=
  (M ≤ i ∧ i ≤ M + 2) ∨ (M ≤ j ∧ j ≤ M + 2)

private def baseF (M : ℕ) (i j : ℕ) : Fin 3 :=
  if i = M + 1 ∨ j = M + 1 then
    if (i + j) % 2 = 0 then 1 else 2
  else if inBand M i j then
    if (i + j) % 2 = 0 then 0 else 2
  else
    if (i + j) % 2 = 0 then 0 else 1

private def colF (K M : ℕ) (pw pe pn ps : Bool) (i j : ℕ) : Fin 3 :=
  if ov1 K M pw pe pn ps i j then 1
  else if ov0 K M pw pe pn ps i j then 0
  else baseF M i j

private lemma colF_even_vals (K M : ℕ) (pw pe pn ps : Bool)
    (hK : K % 2 = 0) (hM : M % 2 = 0) (hM2 : 2 ≤ M) (hMK : M + 4 ≤ K)
    (i j : ℕ) (hp : (i + j) % 2 = 0) :
    colF K M pw pe pn ps i j =
      if ov0 K M pw pe pn ps i j then 0
      else if i = M + 1 ∨ j = M + 1 then 1 else 0 := by
  have hno1 : ¬ ov1 K M pw pe pn ps i j := by
    intro h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  unfold colF baseF
  rw [if_neg hno1]
  by_cases h0 : ov0 K M pw pe pn ps i j
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : i = M + 1 ∨ j = M + 1
    · rw [if_pos h1, if_pos h1, if_pos hp]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : inBand M i j
      · rw [if_pos h2, if_pos hp]
      · rw [if_neg h2, if_pos hp]

private lemma colF_odd_vals (K M : ℕ) (pw pe pn ps : Bool)
    (hK : K % 2 = 0) (hM : M % 2 = 0) (hM2 : 2 ≤ M) (hMK : M + 4 ≤ K)
    (i j : ℕ) (hp : (i + j) % 2 = 1) :
    colF K M pw pe pn ps i j =
      if ov1 K M pw pe pn ps i j then 1
      else if inBand M i j then 2 else 1 := by
  have hno0 : ¬ ov0 K M pw pe pn ps i j := by
    intro h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hp0 : ¬ (i + j) % 2 = 0 := by omega
  unfold colF baseF
  by_cases h1 : ov1 K M pw pe pn ps i j
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg hno0, if_neg h1]
    by_cases ha : i = M + 1 ∨ j = M + 1
    · have hb : inBand M i j := by rcases ha with h | h <;> [left; right] <;> omega
      rw [if_pos ha, if_neg hp0, if_pos hb]
    · rw [if_neg ha]
      by_cases hc : inBand M i j
      · rw [if_pos hc, if_neg hp0, if_pos hc]
      · rw [if_neg hc, if_neg hp0, if_neg hc]

private lemma colF_adj (K M : ℕ) (pw pe pn ps : Bool)
    (hK : K % 2 = 0) (hM : M % 2 = 0) (hM2 : 2 ≤ M) (hMK : M + 4 ≤ K)
    (i1 j1 i2 j2 : ℕ) (hi1 : i1 ≤ K) (hj1 : j1 ≤ K) (hi2 : i2 ≤ K) (hj2 : j2 ≤ K)
    (hadj : (i1 = i2 ∧ (j2 = j1 + 1 ∨ j1 = j2 + 1)) ∨ (j1 = j2 ∧ (i2 = i1 + 1 ∨ i1 = i2 + 1))) :
    colF K M pw pe pn ps i1 j1 ≠ colF K M pw pe pn ps i2 j2 := by
  have haux : ∀ u1 v1 u2 v2 : ℕ, u1 ≤ K → v1 ≤ K → u2 ≤ K → v2 ≤ K →
      (u1 + v1) % 2 = 0 → (u2 + v2) % 2 = 1 →
      ((u1 = u2 ∧ (v2 = v1 + 1 ∨ v1 = v2 + 1)) ∨ (v1 = v2 ∧ (u2 = u1 + 1 ∨ u1 = u2 + 1))) →
      colF K M pw pe pn ps u1 v1 ≠ colF K M pw pe pn ps u2 v2 := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 hp1 hp2 ha
    rw [colF_even_vals K M pw pe pn ps hK hM hM2 hMK u1 v1 hp1,
        colF_odd_vals K M pw pe pn ps hK hM hM2 hMK u2 v2 hp2]
    by_cases h0 : ov0 K M pw pe pn ps u1 v1
    · rw [if_pos h0]
      by_cases h1 : ov1 K M pw pe pn ps u2 v2
      · rw [if_pos h1]; decide
      · rw [if_neg h1]
        by_cases hband : inBand M u2 v2
        · rw [if_pos hband]; decide
        · rw [if_neg hband]; decide
    · rw [if_neg h0]
      by_cases hmid : u1 = M + 1 ∨ v1 = M + 1
      · rw [if_pos hmid]
        have hno1 : ¬ ov1 K M pw pe pn ps u2 v2 := by
          intro h1
          apply h0
          rcases h1 with ⟨hu2, hv2, hpw⟩ | ⟨hu2, hv2, hpe⟩ | ⟨hu2, hv2, hpn⟩ | ⟨hu2, hv2, hps⟩
          · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩
            · omega
            · left; exact ⟨by omega, by omega, hpw⟩
            · rcases hmid with h | h <;> omega
            · rcases hmid with h | h <;> omega
          · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩
            · right; left; exact ⟨by omega, by omega, hpe⟩
            · exfalso; rcases hmid with h | h <;> omega
            · rcases hmid with h | h <;> omega
            · rcases hmid with h | h <;> omega
          · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩
            · rcases hmid with h | h <;> omega
            · rcases hmid with h | h <;> omega
            · omega
            · right; right; left; exact ⟨by omega, by omega, hpn⟩
          · rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩
            · rcases hmid with h | h <;> omega
            · rcases hmid with h | h <;> omega
            · right; right; right; exact ⟨by omega, by omega, hps⟩
            · exfalso; rcases hmid with h | h <;> omega
        have hband : inBand M u2 v2 := by
          rcases hmid with h | h <;> rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> [left; left; left; left; right; right; right; right] <;> omega
        rw [if_neg hno1, if_pos hband]; decide
      · rw [if_neg hmid]
        by_cases h1 : ov1 K M pw pe pn ps u2 v2
        · rw [if_pos h1]; decide
        · rw [if_neg h1]
          by_cases hband : inBand M u2 v2
          · rw [if_pos hband]; decide
          · rw [if_neg hband]; decide
  by_cases hp1 : (i1 + j1) % 2 = 0
  · exact haux i1 j1 i2 j2 hi1 hj1 hi2 hj2 hp1 (by rcases hadj with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega) hadj
  · exact Ne.symm (haux i2 j2 i1 j1 hi2 hj2 hi1 hj1
      (by rcases hadj with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega) (by omega)
      (by rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1.symm, Or.inr h2⟩
          · exact Or.inl ⟨h1.symm, Or.inl h2⟩
          · exact Or.inr ⟨h1.symm, Or.inr h2⟩
          · exact Or.inr ⟨h1.symm, Or.inl h2⟩))

end P25624_aux

private lemma thm_25624 : ∀ (K M : ℕ) (aW aE aN aS pw pe pn ps b : Bool) (d : ℕ → ℕ → Fin 3),
  K % 2 = 0 → M % 2 = 0 → 2 ≤ M → M + 4 ≤ K →
  (∀ i j : ℕ, i < K → j < K →
    (d i j).val =
      (if (i = M ∧ j = M ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
          (i = M ∧ j < M ∧ aW = true) ∨ (i = M ∧ M < j ∧ aE = true) ∨
          (j = M ∧ i < M ∧ aN = true) ∨ (j = M ∧ M < i ∧ aS = true)
       then (if (i + j) % 2 = 0 then 1 else 2) else 0)) →
  (aW = true → pw = b) → (aE = true → pe = b) → (aN = true → pn = b) → (aS = true → ps = b) →
  ∃ col : ℕ → ℕ → Fin 3,
    ((∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
    (∀ i j : ℕ, i ≤ K → j ≤ K → (i = 0 ∨ i = K ∨ j = 0 ∨ j = K) →
        col i j = (if (i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨ (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  intro K M aW aE aN aS pw pe pn ps b d hK hM hM2 hMK hd hW hE hN hS
  cases b
  · refine ⟨P25624_aux.colF K M pw pe pn ps, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj
        exact P25624_aux.colF_adj K M pw pe pn ps hK hM hM2 hMK i j i (j + 1)
          (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · intro i j hi hj
        exact P25624_aux.colF_adj K M pw pe pn ps hK hM hM2 hMK i j (i + 1) j
          (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl⟩)
      · intro i j hi hj
        have hdi := hd i j (by omega) (by omega)
        constructor
        · intro hd1
          have hval : (d i j).val = 1 := by rw [hd1]; rfl
          rw [hval] at hdi
          have hcond : (i = M ∧ j = M ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
              (i = M ∧ j < M ∧ aW = true) ∨ (i = M ∧ M < j ∧ aE = true) ∨
              (j = M ∧ i < M ∧ aN = true) ∨ (j = M ∧ M < i ∧ aS = true) := by
            by_contra hc; rw [if_neg hc] at hdi; omega
          have hp : (i + j) % 2 = 0 := by
            rw [if_pos hcond] at hdi; by_contra hne; rw [if_neg hne] at hdi; omega
          have hp2 : ((i + 1) + (j + 1)) % 2 = 0 := by omega
          rw [P25624_aux.colF_even_vals K M pw pe pn ps hK hM hM2 hMK i j hp,
              P25624_aux.colF_even_vals K M pw pe pn ps hK hM hM2 hMK (i + 1) (j + 1) hp2]
          have hmid1 : ¬ (i = M + 1 ∨ j = M + 1) := by
            rcases hcond with ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, _⟩ | ⟨hjM, hiM, _⟩ | ⟨hjM, hiM, _⟩ <;> omega
          have hmid2 : i + 1 = M + 1 ∨ j + 1 = M + 1 := by
            rcases hcond with ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, _⟩ | ⟨hjM, hiM, _⟩ | ⟨hjM, hiM, _⟩ <;> omega
          have hno0 : ¬ P25624_aux.ov0 K M pw pe pn ps (i + 1) (j + 1) := by
            intro h0
            rcases h0 with ⟨h1, h2, hpw⟩ | ⟨h1, h2, hpe⟩ | ⟨h1, h2, hpn⟩ | ⟨h1, h2, hps⟩
            · rcases hcond with ⟨_, _, _⟩ | ⟨_, _, haW⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
              · omega
              · have := hW haW; rw [hpw] at this; exact Bool.false_ne_true this.symm
              · omega
              · omega
              · omega
            · rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, haE⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
              · omega
              · omega
              · have := hE haE; rw [hpe] at this; exact Bool.false_ne_true this.symm
              · omega
              · omega
            · rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, haN⟩ | ⟨_, _, _⟩
              · omega
              · omega
              · omega
              · have := hN haN; rw [hpn] at this; exact Bool.false_ne_true this.symm
              · omega
            · rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, haS⟩
              · omega
              · omega
              · omega
              · omega
              · have := hS haS; rw [hps] at this; exact Bool.false_ne_true this.symm
          rw [if_neg hno0, if_pos hmid2, if_neg hmid1]
          split_ifs <;> decide
        · intro hd2
          have hval : (d i j).val = 2 := by rw [hd2]; rfl
          rw [hval] at hdi
          have hcond : (i = M ∧ j = M ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
              (i = M ∧ j < M ∧ aW = true) ∨ (i = M ∧ M < j ∧ aE = true) ∨
              (j = M ∧ i < M ∧ aN = true) ∨ (j = M ∧ M < i ∧ aS = true) := by
            by_contra hc; rw [if_neg hc] at hdi; omega
          have hp : (i + j) % 2 = 1 := by
            rw [if_pos hcond] at hdi; by_contra hne; have : (i + j) % 2 = 0 := by omega
            rw [if_pos this] at hdi; omega
          have hp1 : (i + (j + 1)) % 2 = 0 := by omega
          have hp2 : ((i + 1) + j) % 2 = 0 := by omega
          rw [P25624_aux.colF_even_vals K M pw pe pn ps hK hM hM2 hMK i (j + 1) hp1,
              P25624_aux.colF_even_vals K M pw pe pn ps hK hM hM2 hMK (i + 1) j hp2]
          rcases hcond with ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, haW⟩ | ⟨hiM, hMj, haE⟩ | ⟨hjM, hiM, haN⟩ | ⟨hjM, hMi, haS⟩
          · omega
          · have hmid1 : ¬ (i = M + 1 ∨ j + 1 = M + 1) := by omega
            have hmid2 : i + 1 = M + 1 ∨ j = M + 1 := Or.inl (by omega)
            have hno0 : ¬ P25624_aux.ov0 K M pw pe pn ps (i + 1) j := by
              intro h0
              rcases h0 with ⟨_, _, hpw⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
              · have := hW haW; rw [hpw] at this; exact Bool.false_ne_true this.symm
              · omega
              · omega
              · omega
            rw [if_neg hmid1, if_neg hno0, if_pos hmid2]
            split_ifs <;> decide
          · have hmid1 : ¬ (i = M + 1 ∨ j + 1 = M + 1) := by omega
            have hmid2 : i + 1 = M + 1 ∨ j = M + 1 := Or.inl (by omega)
            have hno0 : ¬ P25624_aux.ov0 K M pw pe pn ps (i + 1) j := by
              intro h0
              rcases h0 with ⟨_, _, _⟩ | ⟨_, _, hpe⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
              · omega
              · have := hE haE; rw [hpe] at this; exact Bool.false_ne_true this.symm
              · omega
              · omega
            rw [if_neg hmid1, if_neg hno0, if_pos hmid2]
            split_ifs <;> decide
          · have hmid1 : i = M + 1 ∨ j + 1 = M + 1 := Or.inr (by omega)
            have hmid2 : ¬ (i + 1 = M + 1 ∨ j = M + 1) := by omega
            have hno0 : ¬ P25624_aux.ov0 K M pw pe pn ps i (j + 1) := by
              intro h0
              rcases h0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hpn⟩ | ⟨_, _, _⟩
              · omega
              · omega
              · have := hN haN; rw [hpn] at this; exact Bool.false_ne_true this.symm
              · omega
            rw [if_neg hno0, if_pos hmid1, if_neg hmid2]
            split_ifs <;> decide
          · have hmid1 : i = M + 1 ∨ j + 1 = M + 1 := Or.inr (by omega)
            have hmid2 : ¬ (i + 1 = M + 1 ∨ j = M + 1) := by omega
            have hno0 : ¬ P25624_aux.ov0 K M pw pe pn ps i (j + 1) := by
              intro h0
              rcases h0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hps⟩
              · omega
              · omega
              · omega
              · have := hS haS; rw [hps] at this; exact Bool.false_ne_true this.symm
            rw [if_neg hno0, if_pos hmid1, if_neg hmid2]
            split_ifs <;> decide
    · intro i j hi hj hbd
      by_cases hp : (i + j) % 2 = 0
      · rw [P25624_aux.colF_even_vals K M pw pe pn ps hK hM hM2 hMK i j hp]
        have hnoPin : ¬ ((i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨
            (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false)) := by
          intro h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
        have hnoMid : ¬ (i = M + 1 ∨ j = M + 1) := by
          rcases hbd with h | h | h | h <;> omega
        rw [if_neg hnoPin, if_pos hp, if_neg hnoMid]
        split_ifs <;> rfl
      · have hp1 : (i + j) % 2 = 1 := by omega
        rw [P25624_aux.colF_odd_vals K M pw pe pn ps hK hM hM2 hMK i j hp1, if_neg hp]
        by_cases h1 : P25624_aux.ov1 K M pw pe pn ps i j
        · have hnoPin : ¬ ((i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨
              (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false)) := by
            intro h
            rcases h1 with ⟨ha1, ha2, hpv⟩ | ⟨ha1, ha2, hpv⟩ | ⟨ha1, ha2, hpv⟩ | ⟨ha1, ha2, hpv⟩ <;>
            rcases h with ⟨hb1, hb2, hpf⟩ | ⟨hb1, hb2, hpf⟩ | ⟨hb1, hb2, hpf⟩ | ⟨hb1, hb2, hpf⟩ <;>
            first | omega | (rw [hpv] at hpf; exact Bool.false_ne_true hpf.symm)
          rw [if_pos h1, if_neg hnoPin]
        · rw [if_neg h1]
          by_cases hmid : i = M + 1 ∨ j = M + 1
          · have hband : P25624_aux.inBand M i j := by
              rcases hmid with h | h <;> [left; right] <;> omega
            have hPin : (i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨
                (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false) := by
              rcases hmid with hi1 | hj1
              · rcases hbd with h | h | h | h
                · omega
                · omega
                · left; refine ⟨hi1, h, ?_⟩
                  cases hpw : pw
                  · rfl
                  · exfalso; exact h1 (Or.inl ⟨hi1, h, hpw⟩)
                · right; left; refine ⟨hi1, h, ?_⟩
                  cases hpe : pe
                  · rfl
                  · exfalso; exact h1 (Or.inr (Or.inl ⟨hi1, h, hpe⟩))
              · rcases hbd with h | h | h | h
                · right; right; left; refine ⟨h, hj1, ?_⟩
                  cases hpn : pn
                  · rfl
                  · exfalso; exact h1 (Or.inr (Or.inr (Or.inl ⟨h, hj1, hpn⟩)))
                · right; right; right; refine ⟨h, hj1, ?_⟩
                  cases hps : ps
                  · rfl
                  · exfalso; exact h1 (Or.inr (Or.inr (Or.inr ⟨h, hj1, hps⟩)))
                · omega
                · omega
            rw [if_pos hband, if_pos hPin]
          · have hnoband : ¬ P25624_aux.inBand M i j := by
              intro hb; rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hbd with h | h | h | h <;> omega
            have hnoPin : ¬ ((i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨
                (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false)) := by
              intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
            rw [if_neg hnoband, if_neg hnoPin]
  · refine ⟨P25624_aux.colT K M aW aE aN aS pw pe pn ps, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj
        exact P25624_aux.colT_adj K M aW aE aN aS pw pe pn ps hK hM hM2 hMK hW hE hN hS
          i j i (j + 1) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · intro i j hi hj
        exact P25624_aux.colT_adj K M aW aE aN aS pw pe pn ps hK hM hM2 hMK hW hE hN hS
          i j (i + 1) j (Or.inr ⟨rfl, Or.inl rfl⟩)
      · intro i j hi hj
        have hdi := hd i j (by omega) (by omega)
        constructor
        · intro hd1
          have hval : (d i j).val = 1 := by rw [hd1]; rfl
          rw [hval] at hdi
          have hcond : (i = M ∧ j = M ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
              (i = M ∧ j < M ∧ aW = true) ∨ (i = M ∧ M < j ∧ aE = true) ∨
              (j = M ∧ i < M ∧ aN = true) ∨ (j = M ∧ M < i ∧ aS = true) := by
            by_contra hc; rw [if_neg hc] at hdi; omega
          have hp : (i + j) % 2 = 0 := by
            rw [if_pos hcond] at hdi; by_contra hne; rw [if_neg hne] at hdi; omega
          have hp2 : ((i + 1) + (j + 1)) % 2 = 0 := by omega
          unfold P25624_aux.colT
          rw [if_pos hp, if_pos hp2]
          have hno : ¬ P25624_aux.even2 K M aW aE aN aS i j := by
            intro he
            rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
            rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
          have hyes : P25624_aux.even2 K M aW aE aN aS (i + 1) (j + 1) := by
            rcases hcond with ⟨hiM, hjM, h⟩ | ⟨hiM, hjM, haW⟩ | ⟨hiM, hMj, haE⟩ | ⟨hjM, hiM, haN⟩ | ⟨hjM, hMi, haS⟩
            · exact Or.inl ⟨by omega, by omega, h⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, haW⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, haE⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, haN⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, haS⟩)))
          rw [if_neg hno, if_pos hyes]; decide
        · intro hd2
          have hval : (d i j).val = 2 := by rw [hd2]; rfl
          rw [hval] at hdi
          have hcond : (i = M ∧ j = M ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
              (i = M ∧ j < M ∧ aW = true) ∨ (i = M ∧ M < j ∧ aE = true) ∨
              (j = M ∧ i < M ∧ aN = true) ∨ (j = M ∧ M < i ∧ aS = true) := by
            by_contra hc; rw [if_neg hc] at hdi; omega
          have hp : (i + j) % 2 = 1 := by
            rw [if_pos hcond] at hdi; by_contra hne; have : (i + j) % 2 = 0 := by omega
            rw [if_pos this] at hdi; omega
          have hp1 : (i + (j + 1)) % 2 = 0 := by omega
          have hp2 : ((i + 1) + j) % 2 = 0 := by omega
          unfold P25624_aux.colT
          rw [if_pos hp1, if_pos hp2]
          rcases hcond with ⟨hiM, hjM, _⟩ | ⟨hiM, hjM, haW⟩ | ⟨hiM, hMj, haE⟩ | ⟨hjM, hiM, haN⟩ | ⟨hjM, hMi, haS⟩
          · omega
          · have hno : ¬ P25624_aux.even2 K M aW aE aN aS i (j + 1) := by
              intro he; rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            have hyes : P25624_aux.even2 K M aW aE aN aS (i + 1) j :=
              Or.inr (Or.inl ⟨by omega, by omega, by omega, haW⟩)
            rw [if_neg hno, if_pos hyes]; decide
          · have hno : ¬ P25624_aux.even2 K M aW aE aN aS i (j + 1) := by
              intro he; rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            have hyes : P25624_aux.even2 K M aW aE aN aS (i + 1) j := by
              by_cases hj1 : j = M + 1
              · exact Or.inl ⟨by omega, hj1, Or.inr (Or.inl haE)⟩
              · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, haE⟩))
            rw [if_neg hno, if_pos hyes]; decide
          · have hno : ¬ P25624_aux.even2 K M aW aE aN aS (i + 1) j := by
              intro he; rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            have hyes : P25624_aux.even2 K M aW aE aN aS i (j + 1) :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, haN⟩)))
            rw [if_pos hyes, if_neg hno]; decide
          · have hno : ¬ P25624_aux.even2 K M aW aE aN aS (i + 1) j := by
              intro he; rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
            have hyes : P25624_aux.even2 K M aW aE aN aS i (j + 1) := by
              by_cases hi1 : i = M + 1
              · exact Or.inl ⟨hi1, by omega, Or.inr (Or.inr (Or.inr haS))⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, haS⟩)))
            rw [if_pos hyes, if_neg hno]; decide
    · intro i j hi hj hbd
      unfold P25624_aux.colT
      by_cases hp : (i + j) % 2 = 0
      · have hnoEv : ¬ P25624_aux.even2 K M aW aE aN aS i j := by
          intro he
          rcases hbd with h | h | h | h <;>
          rcases he with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        have hnoOdd : ¬ P25624_aux.odd2 K M pw pe pn ps i j := by
          intro ho; rcases ho with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        rw [if_pos hp, if_neg hnoEv, if_neg hnoOdd, if_pos hp]
      · rw [if_neg hp]
        by_cases ho : P25624_aux.odd2 K M pw pe pn ps i j
        · rw [if_pos ho, if_pos ho]
        · rw [if_neg ho, if_neg ho, if_neg hp]

namespace P25625_aux

def bt (p q : Fin 3) : ℕ := if q = p + 1 then 1 else 0

theorem bt_one (p q : Fin 3) : bt p q = 1 ↔ q = p + 1 := by
  revert p q
  decide

theorem btle (p q : Fin 3) : bt p q ≤ 1 := by
  revert p q
  decide

theorem ice (a b c e : Fin 3) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ e) (h4 : c ≠ e) :
    bt a b + bt b e = bt a c + bt c e := by
  revert h1 h2 h3 h4
  revert a b c e
  decide

theorem dg1 (a b c e : Fin 3) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ e) (h4 : c ≠ e) (h5 : a ≠ e) :
    bt a b = bt a c ∧ bt b e = bt a b ∧ bt c e = bt a b := by
  revert h1 h2 h3 h4 h5
  revert a b c e
  decide

theorem dg2 (a b c e : Fin 3) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ e) (h4 : c ≠ e) (h5 : b ≠ c) :
    bt a b = bt c e ∧ bt a c = bt b e ∧ bt a b + bt a c = 1 := by
  revert h1 h2 h3 h4 h5
  revert a b c e
  decide

def Xtab : List (List ℕ) :=
  [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0],
    [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2],
    [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0],
    [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0],
    [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0],
    [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]

def Xl (i j : ℕ) : ℕ := (Xtab.getD i []).getD j 0

def cl (T : List (List (Fin 3))) (i j : ℕ) : Fin 3 := (T.getD i []).getD j 0

def T00 : List (List (Fin 3)) :=
  [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1],
    [0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0],
    [2, 1, 2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2],
    [0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0],
    [1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 1],
    [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0]]

def T01 : List (List (Fin 3)) :=
  [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 2, 0],
    [2, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2],
    [0, 2, 0, 2, 1, 2, 1, 0, 1, 2, 0, 2, 0],
    [1, 0, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 1],
    [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]]

def T10 : List (List (Fin 3)) :=
  [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1],
    [0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0],
    [1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0]]

def T11 : List (List (Fin 3)) :=
  [[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0],
    [1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1],
    [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0],
    [1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]]

theorem rowc (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) (col : ℕ → ℕ → Fin 3)
    (hcol : ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) :
    (col 5 0 = col 4 0 + 1 ↔ col 5 12 = col 4 12 + 1) := by
  obtain ⟨hh, hv, hdg⟩ := hcol
  have e4_0 : d 4 0 = 1 := Fin.ext (hd 4 0 (by norm_num) (by norm_num))
  have k4_0 : bt (col 4 0) (col 4 1) = bt (col 4 0) (col 5 0) ∧ bt (col 4 1) (col 5 1) = bt (col 4 0) (col 4 1) ∧ bt (col 5 0) (col 5 1) = bt (col 4 0) (col 4 1) :=
    dg1 (col 4 0) (col 4 1) (col 5 0) (col 5 1) (hh 4 0 (by norm_num) (by norm_num)) (hv 4 0 (by norm_num) (by norm_num)) (hv 4 1 (by norm_num) (by norm_num)) (hh 5 0 (by norm_num) (by norm_num)) ((hdg 4 0 (by norm_num) (by norm_num)).1 e4_0)
  have e4_1 : d 4 1 = 2 := Fin.ext (hd 4 1 (by norm_num) (by norm_num))
  have k4_1 : bt (col 4 1) (col 4 2) = bt (col 5 1) (col 5 2) ∧ bt (col 4 1) (col 5 1) = bt (col 4 2) (col 5 2) ∧ bt (col 4 1) (col 4 2) + bt (col 4 1) (col 5 1) = 1 :=
    dg2 (col 4 1) (col 4 2) (col 5 1) (col 5 2) (hh 4 1 (by norm_num) (by norm_num)) (hv 4 1 (by norm_num) (by norm_num)) (hv 4 2 (by norm_num) (by norm_num)) (hh 5 1 (by norm_num) (by norm_num)) ((hdg 4 1 (by norm_num) (by norm_num)).2 e4_1)
  have e4_2 : d 4 2 = 1 := Fin.ext (hd 4 2 (by norm_num) (by norm_num))
  have k4_2 : bt (col 4 2) (col 4 3) = bt (col 4 2) (col 5 2) ∧ bt (col 4 3) (col 5 3) = bt (col 4 2) (col 4 3) ∧ bt (col 5 2) (col 5 3) = bt (col 4 2) (col 4 3) :=
    dg1 (col 4 2) (col 4 3) (col 5 2) (col 5 3) (hh 4 2 (by norm_num) (by norm_num)) (hv 4 2 (by norm_num) (by norm_num)) (hv 4 3 (by norm_num) (by norm_num)) (hh 5 2 (by norm_num) (by norm_num)) ((hdg 4 2 (by norm_num) (by norm_num)).1 e4_2)
  have e4_3 : d 4 3 = 2 := Fin.ext (hd 4 3 (by norm_num) (by norm_num))
  have k4_3 : bt (col 4 3) (col 4 4) = bt (col 5 3) (col 5 4) ∧ bt (col 4 3) (col 5 3) = bt (col 4 4) (col 5 4) ∧ bt (col 4 3) (col 4 4) + bt (col 4 3) (col 5 3) = 1 :=
    dg2 (col 4 3) (col 4 4) (col 5 3) (col 5 4) (hh 4 3 (by norm_num) (by norm_num)) (hv 4 3 (by norm_num) (by norm_num)) (hv 4 4 (by norm_num) (by norm_num)) (hh 5 3 (by norm_num) (by norm_num)) ((hdg 4 3 (by norm_num) (by norm_num)).2 e4_3)
  have k4_4 : bt (col 4 4) (col 4 5) + bt (col 4 5) (col 5 5) = bt (col 4 4) (col 5 4) + bt (col 5 4) (col 5 5) :=
    ice (col 4 4) (col 4 5) (col 5 4) (col 5 5) (hh 4 4 (by norm_num) (by norm_num)) (hv 4 4 (by norm_num) (by norm_num)) (hv 4 5 (by norm_num) (by norm_num)) (hh 5 4 (by norm_num) (by norm_num))
  have ut4_4 : bt (col 4 4) (col 4 5) ≤ 1 := btle (col 4 4) (col 4 5)
  have ul4_4 : bt (col 4 4) (col 5 4) ≤ 1 := btle (col 4 4) (col 5 4)
  have ur4_4 : bt (col 4 5) (col 5 5) ≤ 1 := btle (col 4 5) (col 5 5)
  have ub4_4 : bt (col 5 4) (col 5 5) ≤ 1 := btle (col 5 4) (col 5 5)
  have k4_5 : bt (col 4 5) (col 4 6) + bt (col 4 6) (col 5 6) = bt (col 4 5) (col 5 5) + bt (col 5 5) (col 5 6) :=
    ice (col 4 5) (col 4 6) (col 5 5) (col 5 6) (hh 4 5 (by norm_num) (by norm_num)) (hv 4 5 (by norm_num) (by norm_num)) (hv 4 6 (by norm_num) (by norm_num)) (hh 5 5 (by norm_num) (by norm_num))
  have ut4_5 : bt (col 4 5) (col 4 6) ≤ 1 := btle (col 4 5) (col 4 6)
  have ul4_5 : bt (col 4 5) (col 5 5) ≤ 1 := btle (col 4 5) (col 5 5)
  have ur4_5 : bt (col 4 6) (col 5 6) ≤ 1 := btle (col 4 6) (col 5 6)
  have ub4_5 : bt (col 5 5) (col 5 6) ≤ 1 := btle (col 5 5) (col 5 6)
  have k4_6 : bt (col 4 6) (col 4 7) + bt (col 4 7) (col 5 7) = bt (col 4 6) (col 5 6) + bt (col 5 6) (col 5 7) :=
    ice (col 4 6) (col 4 7) (col 5 6) (col 5 7) (hh 4 6 (by norm_num) (by norm_num)) (hv 4 6 (by norm_num) (by norm_num)) (hv 4 7 (by norm_num) (by norm_num)) (hh 5 6 (by norm_num) (by norm_num))
  have ut4_6 : bt (col 4 6) (col 4 7) ≤ 1 := btle (col 4 6) (col 4 7)
  have ul4_6 : bt (col 4 6) (col 5 6) ≤ 1 := btle (col 4 6) (col 5 6)
  have ur4_6 : bt (col 4 7) (col 5 7) ≤ 1 := btle (col 4 7) (col 5 7)
  have ub4_6 : bt (col 5 6) (col 5 7) ≤ 1 := btle (col 5 6) (col 5 7)
  have k4_7 : bt (col 4 7) (col 4 8) + bt (col 4 8) (col 5 8) = bt (col 4 7) (col 5 7) + bt (col 5 7) (col 5 8) :=
    ice (col 4 7) (col 4 8) (col 5 7) (col 5 8) (hh 4 7 (by norm_num) (by norm_num)) (hv 4 7 (by norm_num) (by norm_num)) (hv 4 8 (by norm_num) (by norm_num)) (hh 5 7 (by norm_num) (by norm_num))
  have ut4_7 : bt (col 4 7) (col 4 8) ≤ 1 := btle (col 4 7) (col 4 8)
  have ul4_7 : bt (col 4 7) (col 5 7) ≤ 1 := btle (col 4 7) (col 5 7)
  have ur4_7 : bt (col 4 8) (col 5 8) ≤ 1 := btle (col 4 8) (col 5 8)
  have ub4_7 : bt (col 5 7) (col 5 8) ≤ 1 := btle (col 5 7) (col 5 8)
  have e4_8 : d 4 8 = 1 := Fin.ext (hd 4 8 (by norm_num) (by norm_num))
  have k4_8 : bt (col 4 8) (col 4 9) = bt (col 4 8) (col 5 8) ∧ bt (col 4 9) (col 5 9) = bt (col 4 8) (col 4 9) ∧ bt (col 5 8) (col 5 9) = bt (col 4 8) (col 4 9) :=
    dg1 (col 4 8) (col 4 9) (col 5 8) (col 5 9) (hh 4 8 (by norm_num) (by norm_num)) (hv 4 8 (by norm_num) (by norm_num)) (hv 4 9 (by norm_num) (by norm_num)) (hh 5 8 (by norm_num) (by norm_num)) ((hdg 4 8 (by norm_num) (by norm_num)).1 e4_8)
  have e4_9 : d 4 9 = 2 := Fin.ext (hd 4 9 (by norm_num) (by norm_num))
  have k4_9 : bt (col 4 9) (col 4 10) = bt (col 5 9) (col 5 10) ∧ bt (col 4 9) (col 5 9) = bt (col 4 10) (col 5 10) ∧ bt (col 4 9) (col 4 10) + bt (col 4 9) (col 5 9) = 1 :=
    dg2 (col 4 9) (col 4 10) (col 5 9) (col 5 10) (hh 4 9 (by norm_num) (by norm_num)) (hv 4 9 (by norm_num) (by norm_num)) (hv 4 10 (by norm_num) (by norm_num)) (hh 5 9 (by norm_num) (by norm_num)) ((hdg 4 9 (by norm_num) (by norm_num)).2 e4_9)
  have e4_10 : d 4 10 = 1 := Fin.ext (hd 4 10 (by norm_num) (by norm_num))
  have k4_10 : bt (col 4 10) (col 4 11) = bt (col 4 10) (col 5 10) ∧ bt (col 4 11) (col 5 11) = bt (col 4 10) (col 4 11) ∧ bt (col 5 10) (col 5 11) = bt (col 4 10) (col 4 11) :=
    dg1 (col 4 10) (col 4 11) (col 5 10) (col 5 11) (hh 4 10 (by norm_num) (by norm_num)) (hv 4 10 (by norm_num) (by norm_num)) (hv 4 11 (by norm_num) (by norm_num)) (hh 5 10 (by norm_num) (by norm_num)) ((hdg 4 10 (by norm_num) (by norm_num)).1 e4_10)
  have e4_11 : d 4 11 = 2 := Fin.ext (hd 4 11 (by norm_num) (by norm_num))
  have k4_11 : bt (col 4 11) (col 4 12) = bt (col 5 11) (col 5 12) ∧ bt (col 4 11) (col 5 11) = bt (col 4 12) (col 5 12) ∧ bt (col 4 11) (col 4 12) + bt (col 4 11) (col 5 11) = 1 :=
    dg2 (col 4 11) (col 4 12) (col 5 11) (col 5 12) (hh 4 11 (by norm_num) (by norm_num)) (hv 4 11 (by norm_num) (by norm_num)) (hv 4 12 (by norm_num) (by norm_num)) (hh 5 11 (by norm_num) (by norm_num)) ((hdg 4 11 (by norm_num) (by norm_num)).2 e4_11)
  have e3_4 : d 3 4 = 2 := Fin.ext (hd 3 4 (by norm_num) (by norm_num))
  have k3_4 : bt (col 3 4) (col 3 5) = bt (col 4 4) (col 4 5) ∧ bt (col 3 4) (col 4 4) = bt (col 3 5) (col 4 5) ∧ bt (col 3 4) (col 3 5) + bt (col 3 4) (col 4 4) = 1 :=
    dg2 (col 3 4) (col 3 5) (col 4 4) (col 4 5) (hh 3 4 (by norm_num) (by norm_num)) (hv 3 4 (by norm_num) (by norm_num)) (hv 3 5 (by norm_num) (by norm_num)) (hh 4 4 (by norm_num) (by norm_num)) ((hdg 3 4 (by norm_num) (by norm_num)).2 e3_4)
  have e3_5 : d 3 5 = 1 := Fin.ext (hd 3 5 (by norm_num) (by norm_num))
  have k3_5 : bt (col 3 5) (col 3 6) = bt (col 3 5) (col 4 5) ∧ bt (col 3 6) (col 4 6) = bt (col 3 5) (col 3 6) ∧ bt (col 4 5) (col 4 6) = bt (col 3 5) (col 3 6) :=
    dg1 (col 3 5) (col 3 6) (col 4 5) (col 4 6) (hh 3 5 (by norm_num) (by norm_num)) (hv 3 5 (by norm_num) (by norm_num)) (hv 3 6 (by norm_num) (by norm_num)) (hh 4 5 (by norm_num) (by norm_num)) ((hdg 3 5 (by norm_num) (by norm_num)).1 e3_5)
  have e3_6 : d 3 6 = 1 := Fin.ext (hd 3 6 (by norm_num) (by norm_num))
  have k3_6 : bt (col 3 6) (col 3 7) = bt (col 3 6) (col 4 6) ∧ bt (col 3 7) (col 4 7) = bt (col 3 6) (col 3 7) ∧ bt (col 4 6) (col 4 7) = bt (col 3 6) (col 3 7) :=
    dg1 (col 3 6) (col 3 7) (col 4 6) (col 4 7) (hh 3 6 (by norm_num) (by norm_num)) (hv 3 6 (by norm_num) (by norm_num)) (hv 3 7 (by norm_num) (by norm_num)) (hh 4 6 (by norm_num) (by norm_num)) ((hdg 3 6 (by norm_num) (by norm_num)).1 e3_6)
  have e3_7 : d 3 7 = 2 := Fin.ext (hd 3 7 (by norm_num) (by norm_num))
  have k3_7 : bt (col 3 7) (col 3 8) = bt (col 4 7) (col 4 8) ∧ bt (col 3 7) (col 4 7) = bt (col 3 8) (col 4 8) ∧ bt (col 3 7) (col 3 8) + bt (col 3 7) (col 4 7) = 1 :=
    dg2 (col 3 7) (col 3 8) (col 4 7) (col 4 8) (hh 3 7 (by norm_num) (by norm_num)) (hv 3 7 (by norm_num) (by norm_num)) (hv 3 8 (by norm_num) (by norm_num)) (hh 4 7 (by norm_num) (by norm_num)) ((hdg 3 7 (by norm_num) (by norm_num)).2 e3_7)
  have e5_4 : d 5 4 = 2 := Fin.ext (hd 5 4 (by norm_num) (by norm_num))
  have k5_4 : bt (col 5 4) (col 5 5) = bt (col 6 4) (col 6 5) ∧ bt (col 5 4) (col 6 4) = bt (col 5 5) (col 6 5) ∧ bt (col 5 4) (col 5 5) + bt (col 5 4) (col 6 4) = 1 :=
    dg2 (col 5 4) (col 5 5) (col 6 4) (col 6 5) (hh 5 4 (by norm_num) (by norm_num)) (hv 5 4 (by norm_num) (by norm_num)) (hv 5 5 (by norm_num) (by norm_num)) (hh 6 4 (by norm_num) (by norm_num)) ((hdg 5 4 (by norm_num) (by norm_num)).2 e5_4)
  have e5_5 : d 5 5 = 1 := Fin.ext (hd 5 5 (by norm_num) (by norm_num))
  have k5_5 : bt (col 5 5) (col 5 6) = bt (col 5 5) (col 6 5) ∧ bt (col 5 6) (col 6 6) = bt (col 5 5) (col 5 6) ∧ bt (col 6 5) (col 6 6) = bt (col 5 5) (col 5 6) :=
    dg1 (col 5 5) (col 5 6) (col 6 5) (col 6 6) (hh 5 5 (by norm_num) (by norm_num)) (hv 5 5 (by norm_num) (by norm_num)) (hv 5 6 (by norm_num) (by norm_num)) (hh 6 5 (by norm_num) (by norm_num)) ((hdg 5 5 (by norm_num) (by norm_num)).1 e5_5)
  have e5_6 : d 5 6 = 1 := Fin.ext (hd 5 6 (by norm_num) (by norm_num))
  have k5_6 : bt (col 5 6) (col 5 7) = bt (col 5 6) (col 6 6) ∧ bt (col 5 7) (col 6 7) = bt (col 5 6) (col 5 7) ∧ bt (col 6 6) (col 6 7) = bt (col 5 6) (col 5 7) :=
    dg1 (col 5 6) (col 5 7) (col 6 6) (col 6 7) (hh 5 6 (by norm_num) (by norm_num)) (hv 5 6 (by norm_num) (by norm_num)) (hv 5 7 (by norm_num) (by norm_num)) (hh 6 6 (by norm_num) (by norm_num)) ((hdg 5 6 (by norm_num) (by norm_num)).1 e5_6)
  have e5_7 : d 5 7 = 2 := Fin.ext (hd 5 7 (by norm_num) (by norm_num))
  have k5_7 : bt (col 5 7) (col 5 8) = bt (col 6 7) (col 6 8) ∧ bt (col 5 7) (col 6 7) = bt (col 5 8) (col 6 8) ∧ bt (col 5 7) (col 5 8) + bt (col 5 7) (col 6 7) = 1 :=
    dg2 (col 5 7) (col 5 8) (col 6 7) (col 6 8) (hh 5 7 (by norm_num) (by norm_num)) (hv 5 7 (by norm_num) (by norm_num)) (hv 5 8 (by norm_num) (by norm_num)) (hh 6 7 (by norm_num) (by norm_num)) ((hdg 5 7 (by norm_num) (by norm_num)).2 e5_7)
  rw [← bt_one (col 4 0) (col 5 0), ← bt_one (col 4 12) (col 5 12)]
  constructor
  · intro hx
    omega
  · intro hx
    omega

theorem colar (H04 H44 H45 H46 H47 V44 V45 V46 V47 V48 H54 H55 H56 H57 H74 H75 H76 H77 V74 V75 V76 V77 V78 H84 H85 H86 H87 H124 : ℕ)
    (fA : H44 = H04 ∧ H45 + H04 = 1 ∧ H46 + H04 = 1 ∧ H47 = H04)
    (fB : H54 + H55 = 1 ∧ H56 = H55 ∧ H57 + H55 = 1 ∧ H74 + H55 = 1 ∧ H75 = H55 ∧ H76 = H55 ∧ H77 + H55 = 1)
    (fD : H85 + H84 = 1 ∧ H86 + H84 = 1 ∧ H87 = H84 ∧ H124 = H84)
    (fE : V74 + V44 = 1) (fF : V78 + V48 = 1)
    (i1 : H44 + V45 = V44 + H54) (i2 : H45 + V46 = V45 + H55) (i3 : H46 + V47 = V46 + H56) (i4 : H47 + V48 = V47 + H57)
    (j1 : H74 + V75 = V74 + H84) (j2 : H75 + V76 = V75 + H85) (j3 : H76 + V77 = V76 + H86) (j4 : H77 + V78 = V77 + H87)
    (b1 : V45 ≤ 1) (b2 : V46 ≤ 1) (b3 : V47 ≤ 1) (b4 : V75 ≤ 1) (b5 : V76 ≤ 1) (b6 : V77 ≤ 1)
    (b7 : H04 ≤ 1) (b8 : H55 ≤ 1) (b9 : V44 ≤ 1) (b10 : H84 ≤ 1) :
    H04 = H124 := by
  omega

theorem colc (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) (col : ℕ → ℕ → Fin 3)
    (hcol : ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) :
    (col 0 5 = col 0 4 + 1 ↔ col 12 5 = col 12 4 + 1) := by
  obtain ⟨hh, hv, hdg⟩ := hcol
  have fA : bt (col 4 4) (col 4 5) = bt (col 0 4) (col 0 5) ∧ bt (col 4 5) (col 4 6) + bt (col 0 4) (col 0 5) = 1 ∧ bt (col 4 6) (col 4 7) + bt (col 0 4) (col 0 5) = 1 ∧ bt (col 4 7) (col 4 8) = bt (col 0 4) (col 0 5) := by
    have e0_4 : d 0 4 = 1 := Fin.ext (hd 0 4 (by norm_num) (by norm_num))
    have k0_4 : bt (col 0 4) (col 0 5) = bt (col 0 4) (col 1 4) ∧ bt (col 0 5) (col 1 5) = bt (col 0 4) (col 0 5) ∧ bt (col 1 4) (col 1 5) = bt (col 0 4) (col 0 5) :=
      dg1 (col 0 4) (col 0 5) (col 1 4) (col 1 5) (hh 0 4 (by norm_num) (by norm_num)) (hv 0 4 (by norm_num) (by norm_num)) (hv 0 5 (by norm_num) (by norm_num)) (hh 1 4 (by norm_num) (by norm_num)) ((hdg 0 4 (by norm_num) (by norm_num)).1 e0_4)
    have e1_4 : d 1 4 = 2 := Fin.ext (hd 1 4 (by norm_num) (by norm_num))
    have k1_4 : bt (col 1 4) (col 1 5) = bt (col 2 4) (col 2 5) ∧ bt (col 1 4) (col 2 4) = bt (col 1 5) (col 2 5) ∧ bt (col 1 4) (col 1 5) + bt (col 1 4) (col 2 4) = 1 :=
      dg2 (col 1 4) (col 1 5) (col 2 4) (col 2 5) (hh 1 4 (by norm_num) (by norm_num)) (hv 1 4 (by norm_num) (by norm_num)) (hv 1 5 (by norm_num) (by norm_num)) (hh 2 4 (by norm_num) (by norm_num)) ((hdg 1 4 (by norm_num) (by norm_num)).2 e1_4)
    have e2_4 : d 2 4 = 1 := Fin.ext (hd 2 4 (by norm_num) (by norm_num))
    have k2_4 : bt (col 2 4) (col 2 5) = bt (col 2 4) (col 3 4) ∧ bt (col 2 5) (col 3 5) = bt (col 2 4) (col 2 5) ∧ bt (col 3 4) (col 3 5) = bt (col 2 4) (col 2 5) :=
      dg1 (col 2 4) (col 2 5) (col 3 4) (col 3 5) (hh 2 4 (by norm_num) (by norm_num)) (hv 2 4 (by norm_num) (by norm_num)) (hv 2 5 (by norm_num) (by norm_num)) (hh 3 4 (by norm_num) (by norm_num)) ((hdg 2 4 (by norm_num) (by norm_num)).1 e2_4)
    have e3_4 : d 3 4 = 2 := Fin.ext (hd 3 4 (by norm_num) (by norm_num))
    have k3_4 : bt (col 3 4) (col 3 5) = bt (col 4 4) (col 4 5) ∧ bt (col 3 4) (col 4 4) = bt (col 3 5) (col 4 5) ∧ bt (col 3 4) (col 3 5) + bt (col 3 4) (col 4 4) = 1 :=
      dg2 (col 3 4) (col 3 5) (col 4 4) (col 4 5) (hh 3 4 (by norm_num) (by norm_num)) (hv 3 4 (by norm_num) (by norm_num)) (hv 3 5 (by norm_num) (by norm_num)) (hh 4 4 (by norm_num) (by norm_num)) ((hdg 3 4 (by norm_num) (by norm_num)).2 e3_4)
    have e3_5 : d 3 5 = 1 := Fin.ext (hd 3 5 (by norm_num) (by norm_num))
    have k3_5 : bt (col 3 5) (col 3 6) = bt (col 3 5) (col 4 5) ∧ bt (col 3 6) (col 4 6) = bt (col 3 5) (col 3 6) ∧ bt (col 4 5) (col 4 6) = bt (col 3 5) (col 3 6) :=
      dg1 (col 3 5) (col 3 6) (col 4 5) (col 4 6) (hh 3 5 (by norm_num) (by norm_num)) (hv 3 5 (by norm_num) (by norm_num)) (hv 3 6 (by norm_num) (by norm_num)) (hh 4 5 (by norm_num) (by norm_num)) ((hdg 3 5 (by norm_num) (by norm_num)).1 e3_5)
    have e3_6 : d 3 6 = 1 := Fin.ext (hd 3 6 (by norm_num) (by norm_num))
    have k3_6 : bt (col 3 6) (col 3 7) = bt (col 3 6) (col 4 6) ∧ bt (col 3 7) (col 4 7) = bt (col 3 6) (col 3 7) ∧ bt (col 4 6) (col 4 7) = bt (col 3 6) (col 3 7) :=
      dg1 (col 3 6) (col 3 7) (col 4 6) (col 4 7) (hh 3 6 (by norm_num) (by norm_num)) (hv 3 6 (by norm_num) (by norm_num)) (hv 3 7 (by norm_num) (by norm_num)) (hh 4 6 (by norm_num) (by norm_num)) ((hdg 3 6 (by norm_num) (by norm_num)).1 e3_6)
    have e3_7 : d 3 7 = 2 := Fin.ext (hd 3 7 (by norm_num) (by norm_num))
    have k3_7 : bt (col 3 7) (col 3 8) = bt (col 4 7) (col 4 8) ∧ bt (col 3 7) (col 4 7) = bt (col 3 8) (col 4 8) ∧ bt (col 3 7) (col 3 8) + bt (col 3 7) (col 4 7) = 1 :=
      dg2 (col 3 7) (col 3 8) (col 4 7) (col 4 8) (hh 3 7 (by norm_num) (by norm_num)) (hv 3 7 (by norm_num) (by norm_num)) (hv 3 8 (by norm_num) (by norm_num)) (hh 4 7 (by norm_num) (by norm_num)) ((hdg 3 7 (by norm_num) (by norm_num)).2 e3_7)
    omega
  have fB : bt (col 5 4) (col 5 5) + bt (col 5 5) (col 5 6) = 1 ∧ bt (col 5 6) (col 5 7) = bt (col 5 5) (col 5 6) ∧ bt (col 5 7) (col 5 8) + bt (col 5 5) (col 5 6) = 1 ∧ bt (col 7 4) (col 7 5) + bt (col 5 5) (col 5 6) = 1 ∧ bt (col 7 5) (col 7 6) = bt (col 5 5) (col 5 6) ∧ bt (col 7 6) (col 7 7) = bt (col 5 5) (col 5 6) ∧ bt (col 7 7) (col 7 8) + bt (col 5 5) (col 5 6) = 1 := by
    have e5_4 : d 5 4 = 2 := Fin.ext (hd 5 4 (by norm_num) (by norm_num))
    have k5_4 : bt (col 5 4) (col 5 5) = bt (col 6 4) (col 6 5) ∧ bt (col 5 4) (col 6 4) = bt (col 5 5) (col 6 5) ∧ bt (col 5 4) (col 5 5) + bt (col 5 4) (col 6 4) = 1 :=
      dg2 (col 5 4) (col 5 5) (col 6 4) (col 6 5) (hh 5 4 (by norm_num) (by norm_num)) (hv 5 4 (by norm_num) (by norm_num)) (hv 5 5 (by norm_num) (by norm_num)) (hh 6 4 (by norm_num) (by norm_num)) ((hdg 5 4 (by norm_num) (by norm_num)).2 e5_4)
    have e5_5 : d 5 5 = 1 := Fin.ext (hd 5 5 (by norm_num) (by norm_num))
    have k5_5 : bt (col 5 5) (col 5 6) = bt (col 5 5) (col 6 5) ∧ bt (col 5 6) (col 6 6) = bt (col 5 5) (col 5 6) ∧ bt (col 6 5) (col 6 6) = bt (col 5 5) (col 5 6) :=
      dg1 (col 5 5) (col 5 6) (col 6 5) (col 6 6) (hh 5 5 (by norm_num) (by norm_num)) (hv 5 5 (by norm_num) (by norm_num)) (hv 5 6 (by norm_num) (by norm_num)) (hh 6 5 (by norm_num) (by norm_num)) ((hdg 5 5 (by norm_num) (by norm_num)).1 e5_5)
    have e5_6 : d 5 6 = 1 := Fin.ext (hd 5 6 (by norm_num) (by norm_num))
    have k5_6 : bt (col 5 6) (col 5 7) = bt (col 5 6) (col 6 6) ∧ bt (col 5 7) (col 6 7) = bt (col 5 6) (col 5 7) ∧ bt (col 6 6) (col 6 7) = bt (col 5 6) (col 5 7) :=
      dg1 (col 5 6) (col 5 7) (col 6 6) (col 6 7) (hh 5 6 (by norm_num) (by norm_num)) (hv 5 6 (by norm_num) (by norm_num)) (hv 5 7 (by norm_num) (by norm_num)) (hh 6 6 (by norm_num) (by norm_num)) ((hdg 5 6 (by norm_num) (by norm_num)).1 e5_6)
    have e5_7 : d 5 7 = 2 := Fin.ext (hd 5 7 (by norm_num) (by norm_num))
    have k5_7 : bt (col 5 7) (col 5 8) = bt (col 6 7) (col 6 8) ∧ bt (col 5 7) (col 6 7) = bt (col 5 8) (col 6 8) ∧ bt (col 5 7) (col 5 8) + bt (col 5 7) (col 6 7) = 1 :=
      dg2 (col 5 7) (col 5 8) (col 6 7) (col 6 8) (hh 5 7 (by norm_num) (by norm_num)) (hv 5 7 (by norm_num) (by norm_num)) (hv 5 8 (by norm_num) (by norm_num)) (hh 6 7 (by norm_num) (by norm_num)) ((hdg 5 7 (by norm_num) (by norm_num)).2 e5_7)
    have e6_4 : d 6 4 = 1 := Fin.ext (hd 6 4 (by norm_num) (by norm_num))
    have k6_4 : bt (col 6 4) (col 6 5) = bt (col 6 4) (col 7 4) ∧ bt (col 6 5) (col 7 5) = bt (col 6 4) (col 6 5) ∧ bt (col 7 4) (col 7 5) = bt (col 6 4) (col 6 5) :=
      dg1 (col 6 4) (col 6 5) (col 7 4) (col 7 5) (hh 6 4 (by norm_num) (by norm_num)) (hv 6 4 (by norm_num) (by norm_num)) (hv 6 5 (by norm_num) (by norm_num)) (hh 7 4 (by norm_num) (by norm_num)) ((hdg 6 4 (by norm_num) (by norm_num)).1 e6_4)
    have e6_5 : d 6 5 = 2 := Fin.ext (hd 6 5 (by norm_num) (by norm_num))
    have k6_5 : bt (col 6 5) (col 6 6) = bt (col 7 5) (col 7 6) ∧ bt (col 6 5) (col 7 5) = bt (col 6 6) (col 7 6) ∧ bt (col 6 5) (col 6 6) + bt (col 6 5) (col 7 5) = 1 :=
      dg2 (col 6 5) (col 6 6) (col 7 5) (col 7 6) (hh 6 5 (by norm_num) (by norm_num)) (hv 6 5 (by norm_num) (by norm_num)) (hv 6 6 (by norm_num) (by norm_num)) (hh 7 5 (by norm_num) (by norm_num)) ((hdg 6 5 (by norm_num) (by norm_num)).2 e6_5)
    have e6_6 : d 6 6 = 2 := Fin.ext (hd 6 6 (by norm_num) (by norm_num))
    have k6_6 : bt (col 6 6) (col 6 7) = bt (col 7 6) (col 7 7) ∧ bt (col 6 6) (col 7 6) = bt (col 6 7) (col 7 7) ∧ bt (col 6 6) (col 6 7) + bt (col 6 6) (col 7 6) = 1 :=
      dg2 (col 6 6) (col 6 7) (col 7 6) (col 7 7) (hh 6 6 (by norm_num) (by norm_num)) (hv 6 6 (by norm_num) (by norm_num)) (hv 6 7 (by norm_num) (by norm_num)) (hh 7 6 (by norm_num) (by norm_num)) ((hdg 6 6 (by norm_num) (by norm_num)).2 e6_6)
    have e6_7 : d 6 7 = 1 := Fin.ext (hd 6 7 (by norm_num) (by norm_num))
    have k6_7 : bt (col 6 7) (col 6 8) = bt (col 6 7) (col 7 7) ∧ bt (col 6 8) (col 7 8) = bt (col 6 7) (col 6 8) ∧ bt (col 7 7) (col 7 8) = bt (col 6 7) (col 6 8) :=
      dg1 (col 6 7) (col 6 8) (col 7 7) (col 7 8) (hh 6 7 (by norm_num) (by norm_num)) (hv 6 7 (by norm_num) (by norm_num)) (hv 6 8 (by norm_num) (by norm_num)) (hh 7 7 (by norm_num) (by norm_num)) ((hdg 6 7 (by norm_num) (by norm_num)).1 e6_7)
    omega
  have fD : bt (col 8 5) (col 8 6) + bt (col 8 4) (col 8 5) = 1 ∧ bt (col 8 6) (col 8 7) + bt (col 8 4) (col 8 5) = 1 ∧ bt (col 8 7) (col 8 8) = bt (col 8 4) (col 8 5) ∧ bt (col 12 4) (col 12 5) = bt (col 8 4) (col 8 5) := by
    have e8_4 : d 8 4 = 1 := Fin.ext (hd 8 4 (by norm_num) (by norm_num))
    have k8_4 : bt (col 8 4) (col 8 5) = bt (col 8 4) (col 9 4) ∧ bt (col 8 5) (col 9 5) = bt (col 8 4) (col 8 5) ∧ bt (col 9 4) (col 9 5) = bt (col 8 4) (col 8 5) :=
      dg1 (col 8 4) (col 8 5) (col 9 4) (col 9 5) (hh 8 4 (by norm_num) (by norm_num)) (hv 8 4 (by norm_num) (by norm_num)) (hv 8 5 (by norm_num) (by norm_num)) (hh 9 4 (by norm_num) (by norm_num)) ((hdg 8 4 (by norm_num) (by norm_num)).1 e8_4)
    have e8_5 : d 8 5 = 2 := Fin.ext (hd 8 5 (by norm_num) (by norm_num))
    have k8_5 : bt (col 8 5) (col 8 6) = bt (col 9 5) (col 9 6) ∧ bt (col 8 5) (col 9 5) = bt (col 8 6) (col 9 6) ∧ bt (col 8 5) (col 8 6) + bt (col 8 5) (col 9 5) = 1 :=
      dg2 (col 8 5) (col 8 6) (col 9 5) (col 9 6) (hh 8 5 (by norm_num) (by norm_num)) (hv 8 5 (by norm_num) (by norm_num)) (hv 8 6 (by norm_num) (by norm_num)) (hh 9 5 (by norm_num) (by norm_num)) ((hdg 8 5 (by norm_num) (by norm_num)).2 e8_5)
    have e8_6 : d 8 6 = 2 := Fin.ext (hd 8 6 (by norm_num) (by norm_num))
    have k8_6 : bt (col 8 6) (col 8 7) = bt (col 9 6) (col 9 7) ∧ bt (col 8 6) (col 9 6) = bt (col 8 7) (col 9 7) ∧ bt (col 8 6) (col 8 7) + bt (col 8 6) (col 9 6) = 1 :=
      dg2 (col 8 6) (col 8 7) (col 9 6) (col 9 7) (hh 8 6 (by norm_num) (by norm_num)) (hv 8 6 (by norm_num) (by norm_num)) (hv 8 7 (by norm_num) (by norm_num)) (hh 9 6 (by norm_num) (by norm_num)) ((hdg 8 6 (by norm_num) (by norm_num)).2 e8_6)
    have e8_7 : d 8 7 = 1 := Fin.ext (hd 8 7 (by norm_num) (by norm_num))
    have k8_7 : bt (col 8 7) (col 8 8) = bt (col 8 7) (col 9 7) ∧ bt (col 8 8) (col 9 8) = bt (col 8 7) (col 8 8) ∧ bt (col 9 7) (col 9 8) = bt (col 8 7) (col 8 8) :=
      dg1 (col 8 7) (col 8 8) (col 9 7) (col 9 8) (hh 8 7 (by norm_num) (by norm_num)) (hv 8 7 (by norm_num) (by norm_num)) (hv 8 8 (by norm_num) (by norm_num)) (hh 9 7 (by norm_num) (by norm_num)) ((hdg 8 7 (by norm_num) (by norm_num)).1 e8_7)
    have e9_4 : d 9 4 = 2 := Fin.ext (hd 9 4 (by norm_num) (by norm_num))
    have k9_4 : bt (col 9 4) (col 9 5) = bt (col 10 4) (col 10 5) ∧ bt (col 9 4) (col 10 4) = bt (col 9 5) (col 10 5) ∧ bt (col 9 4) (col 9 5) + bt (col 9 4) (col 10 4) = 1 :=
      dg2 (col 9 4) (col 9 5) (col 10 4) (col 10 5) (hh 9 4 (by norm_num) (by norm_num)) (hv 9 4 (by norm_num) (by norm_num)) (hv 9 5 (by norm_num) (by norm_num)) (hh 10 4 (by norm_num) (by norm_num)) ((hdg 9 4 (by norm_num) (by norm_num)).2 e9_4)
    have e10_4 : d 10 4 = 1 := Fin.ext (hd 10 4 (by norm_num) (by norm_num))
    have k10_4 : bt (col 10 4) (col 10 5) = bt (col 10 4) (col 11 4) ∧ bt (col 10 5) (col 11 5) = bt (col 10 4) (col 10 5) ∧ bt (col 11 4) (col 11 5) = bt (col 10 4) (col 10 5) :=
      dg1 (col 10 4) (col 10 5) (col 11 4) (col 11 5) (hh 10 4 (by norm_num) (by norm_num)) (hv 10 4 (by norm_num) (by norm_num)) (hv 10 5 (by norm_num) (by norm_num)) (hh 11 4 (by norm_num) (by norm_num)) ((hdg 10 4 (by norm_num) (by norm_num)).1 e10_4)
    have e11_4 : d 11 4 = 2 := Fin.ext (hd 11 4 (by norm_num) (by norm_num))
    have k11_4 : bt (col 11 4) (col 11 5) = bt (col 12 4) (col 12 5) ∧ bt (col 11 4) (col 12 4) = bt (col 11 5) (col 12 5) ∧ bt (col 11 4) (col 11 5) + bt (col 11 4) (col 12 4) = 1 :=
      dg2 (col 11 4) (col 11 5) (col 12 4) (col 12 5) (hh 11 4 (by norm_num) (by norm_num)) (hv 11 4 (by norm_num) (by norm_num)) (hv 11 5 (by norm_num) (by norm_num)) (hh 12 4 (by norm_num) (by norm_num)) ((hdg 11 4 (by norm_num) (by norm_num)).2 e11_4)
    omega
  have fE : bt (col 7 4) (col 8 4) + bt (col 4 4) (col 5 4) = 1 := by
    have e4_2 : d 4 2 = 1 := Fin.ext (hd 4 2 (by norm_num) (by norm_num))
    have k4_2 : bt (col 4 2) (col 4 3) = bt (col 4 2) (col 5 2) ∧ bt (col 4 3) (col 5 3) = bt (col 4 2) (col 4 3) ∧ bt (col 5 2) (col 5 3) = bt (col 4 2) (col 4 3) :=
      dg1 (col 4 2) (col 4 3) (col 5 2) (col 5 3) (hh 4 2 (by norm_num) (by norm_num)) (hv 4 2 (by norm_num) (by norm_num)) (hv 4 3 (by norm_num) (by norm_num)) (hh 5 2 (by norm_num) (by norm_num)) ((hdg 4 2 (by norm_num) (by norm_num)).1 e4_2)
    have e4_3 : d 4 3 = 2 := Fin.ext (hd 4 3 (by norm_num) (by norm_num))
    have k4_3 : bt (col 4 3) (col 4 4) = bt (col 5 3) (col 5 4) ∧ bt (col 4 3) (col 5 3) = bt (col 4 4) (col 5 4) ∧ bt (col 4 3) (col 4 4) + bt (col 4 3) (col 5 3) = 1 :=
      dg2 (col 4 3) (col 4 4) (col 5 3) (col 5 4) (hh 4 3 (by norm_num) (by norm_num)) (hv 4 3 (by norm_num) (by norm_num)) (hv 4 4 (by norm_num) (by norm_num)) (hh 5 3 (by norm_num) (by norm_num)) ((hdg 4 3 (by norm_num) (by norm_num)).2 e4_3)
    have e5_2 : d 5 2 = 2 := Fin.ext (hd 5 2 (by norm_num) (by norm_num))
    have k5_2 : bt (col 5 2) (col 5 3) = bt (col 6 2) (col 6 3) ∧ bt (col 5 2) (col 6 2) = bt (col 5 3) (col 6 3) ∧ bt (col 5 2) (col 5 3) + bt (col 5 2) (col 6 2) = 1 :=
      dg2 (col 5 2) (col 5 3) (col 6 2) (col 6 3) (hh 5 2 (by norm_num) (by norm_num)) (hv 5 2 (by norm_num) (by norm_num)) (hv 5 3 (by norm_num) (by norm_num)) (hh 6 2 (by norm_num) (by norm_num)) ((hdg 5 2 (by norm_num) (by norm_num)).2 e5_2)
    have e6_2 : d 6 2 = 1 := Fin.ext (hd 6 2 (by norm_num) (by norm_num))
    have k6_2 : bt (col 6 2) (col 6 3) = bt (col 6 2) (col 7 2) ∧ bt (col 6 3) (col 7 3) = bt (col 6 2) (col 6 3) ∧ bt (col 7 2) (col 7 3) = bt (col 6 2) (col 6 3) :=
      dg1 (col 6 2) (col 6 3) (col 7 2) (col 7 3) (hh 6 2 (by norm_num) (by norm_num)) (hv 6 2 (by norm_num) (by norm_num)) (hv 6 3 (by norm_num) (by norm_num)) (hh 7 2 (by norm_num) (by norm_num)) ((hdg 6 2 (by norm_num) (by norm_num)).1 e6_2)
    have e7_2 : d 7 2 = 2 := Fin.ext (hd 7 2 (by norm_num) (by norm_num))
    have k7_2 : bt (col 7 2) (col 7 3) = bt (col 8 2) (col 8 3) ∧ bt (col 7 2) (col 8 2) = bt (col 7 3) (col 8 3) ∧ bt (col 7 2) (col 7 3) + bt (col 7 2) (col 8 2) = 1 :=
      dg2 (col 7 2) (col 7 3) (col 8 2) (col 8 3) (hh 7 2 (by norm_num) (by norm_num)) (hv 7 2 (by norm_num) (by norm_num)) (hv 7 3 (by norm_num) (by norm_num)) (hh 8 2 (by norm_num) (by norm_num)) ((hdg 7 2 (by norm_num) (by norm_num)).2 e7_2)
    have e7_3 : d 7 3 = 1 := Fin.ext (hd 7 3 (by norm_num) (by norm_num))
    have k7_3 : bt (col 7 3) (col 7 4) = bt (col 7 3) (col 8 3) ∧ bt (col 7 4) (col 8 4) = bt (col 7 3) (col 7 4) ∧ bt (col 8 3) (col 8 4) = bt (col 7 3) (col 7 4) :=
      dg1 (col 7 3) (col 7 4) (col 8 3) (col 8 4) (hh 7 3 (by norm_num) (by norm_num)) (hv 7 3 (by norm_num) (by norm_num)) (hv 7 4 (by norm_num) (by norm_num)) (hh 8 3 (by norm_num) (by norm_num)) ((hdg 7 3 (by norm_num) (by norm_num)).1 e7_3)
    omega
  have fF : bt (col 7 8) (col 8 8) + bt (col 4 8) (col 5 8) = 1 := by
    have e4_8 : d 4 8 = 1 := Fin.ext (hd 4 8 (by norm_num) (by norm_num))
    have k4_8 : bt (col 4 8) (col 4 9) = bt (col 4 8) (col 5 8) ∧ bt (col 4 9) (col 5 9) = bt (col 4 8) (col 4 9) ∧ bt (col 5 8) (col 5 9) = bt (col 4 8) (col 4 9) :=
      dg1 (col 4 8) (col 4 9) (col 5 8) (col 5 9) (hh 4 8 (by norm_num) (by norm_num)) (hv 4 8 (by norm_num) (by norm_num)) (hv 4 9 (by norm_num) (by norm_num)) (hh 5 8 (by norm_num) (by norm_num)) ((hdg 4 8 (by norm_num) (by norm_num)).1 e4_8)
    have e4_9 : d 4 9 = 2 := Fin.ext (hd 4 9 (by norm_num) (by norm_num))
    have k4_9 : bt (col 4 9) (col 4 10) = bt (col 5 9) (col 5 10) ∧ bt (col 4 9) (col 5 9) = bt (col 4 10) (col 5 10) ∧ bt (col 4 9) (col 4 10) + bt (col 4 9) (col 5 9) = 1 :=
      dg2 (col 4 9) (col 4 10) (col 5 9) (col 5 10) (hh 4 9 (by norm_num) (by norm_num)) (hv 4 9 (by norm_num) (by norm_num)) (hv 4 10 (by norm_num) (by norm_num)) (hh 5 9 (by norm_num) (by norm_num)) ((hdg 4 9 (by norm_num) (by norm_num)).2 e4_9)
    have e5_9 : d 5 9 = 1 := Fin.ext (hd 5 9 (by norm_num) (by norm_num))
    have k5_9 : bt (col 5 9) (col 5 10) = bt (col 5 9) (col 6 9) ∧ bt (col 5 10) (col 6 10) = bt (col 5 9) (col 5 10) ∧ bt (col 6 9) (col 6 10) = bt (col 5 9) (col 5 10) :=
      dg1 (col 5 9) (col 5 10) (col 6 9) (col 6 10) (hh 5 9 (by norm_num) (by norm_num)) (hv 5 9 (by norm_num) (by norm_num)) (hv 5 10 (by norm_num) (by norm_num)) (hh 6 9 (by norm_num) (by norm_num)) ((hdg 5 9 (by norm_num) (by norm_num)).1 e5_9)
    have e6_9 : d 6 9 = 2 := Fin.ext (hd 6 9 (by norm_num) (by norm_num))
    have k6_9 : bt (col 6 9) (col 6 10) = bt (col 7 9) (col 7 10) ∧ bt (col 6 9) (col 7 9) = bt (col 6 10) (col 7 10) ∧ bt (col 6 9) (col 6 10) + bt (col 6 9) (col 7 9) = 1 :=
      dg2 (col 6 9) (col 6 10) (col 7 9) (col 7 10) (hh 6 9 (by norm_num) (by norm_num)) (hv 6 9 (by norm_num) (by norm_num)) (hv 6 10 (by norm_num) (by norm_num)) (hh 7 9 (by norm_num) (by norm_num)) ((hdg 6 9 (by norm_num) (by norm_num)).2 e6_9)
    have e7_9 : d 7 9 = 1 := Fin.ext (hd 7 9 (by norm_num) (by norm_num))
    have k7_9 : bt (col 7 9) (col 7 10) = bt (col 7 9) (col 8 9) ∧ bt (col 7 10) (col 8 10) = bt (col 7 9) (col 7 10) ∧ bt (col 8 9) (col 8 10) = bt (col 7 9) (col 7 10) :=
      dg1 (col 7 9) (col 7 10) (col 8 9) (col 8 10) (hh 7 9 (by norm_num) (by norm_num)) (hv 7 9 (by norm_num) (by norm_num)) (hv 7 10 (by norm_num) (by norm_num)) (hh 8 9 (by norm_num) (by norm_num)) ((hdg 7 9 (by norm_num) (by norm_num)).1 e7_9)
    have e7_8 : d 7 8 = 2 := Fin.ext (hd 7 8 (by norm_num) (by norm_num))
    have k7_8 : bt (col 7 8) (col 7 9) = bt (col 8 8) (col 8 9) ∧ bt (col 7 8) (col 8 8) = bt (col 7 9) (col 8 9) ∧ bt (col 7 8) (col 7 9) + bt (col 7 8) (col 8 8) = 1 :=
      dg2 (col 7 8) (col 7 9) (col 8 8) (col 8 9) (hh 7 8 (by norm_num) (by norm_num)) (hv 7 8 (by norm_num) (by norm_num)) (hv 7 9 (by norm_num) (by norm_num)) (hh 8 8 (by norm_num) (by norm_num)) ((hdg 7 8 (by norm_num) (by norm_num)).2 e7_8)
    omega
  have k4_4 : bt (col 4 4) (col 4 5) + bt (col 4 5) (col 5 5) = bt (col 4 4) (col 5 4) + bt (col 5 4) (col 5 5) :=
    ice (col 4 4) (col 4 5) (col 5 4) (col 5 5) (hh 4 4 (by norm_num) (by norm_num)) (hv 4 4 (by norm_num) (by norm_num)) (hv 4 5 (by norm_num) (by norm_num)) (hh 5 4 (by norm_num) (by norm_num))
  have ut4_4 : bt (col 4 4) (col 4 5) ≤ 1 := btle (col 4 4) (col 4 5)
  have ul4_4 : bt (col 4 4) (col 5 4) ≤ 1 := btle (col 4 4) (col 5 4)
  have ur4_4 : bt (col 4 5) (col 5 5) ≤ 1 := btle (col 4 5) (col 5 5)
  have ub4_4 : bt (col 5 4) (col 5 5) ≤ 1 := btle (col 5 4) (col 5 5)
  have k4_5 : bt (col 4 5) (col 4 6) + bt (col 4 6) (col 5 6) = bt (col 4 5) (col 5 5) + bt (col 5 5) (col 5 6) :=
    ice (col 4 5) (col 4 6) (col 5 5) (col 5 6) (hh 4 5 (by norm_num) (by norm_num)) (hv 4 5 (by norm_num) (by norm_num)) (hv 4 6 (by norm_num) (by norm_num)) (hh 5 5 (by norm_num) (by norm_num))
  have ut4_5 : bt (col 4 5) (col 4 6) ≤ 1 := btle (col 4 5) (col 4 6)
  have ul4_5 : bt (col 4 5) (col 5 5) ≤ 1 := btle (col 4 5) (col 5 5)
  have ur4_5 : bt (col 4 6) (col 5 6) ≤ 1 := btle (col 4 6) (col 5 6)
  have ub4_5 : bt (col 5 5) (col 5 6) ≤ 1 := btle (col 5 5) (col 5 6)
  have k4_6 : bt (col 4 6) (col 4 7) + bt (col 4 7) (col 5 7) = bt (col 4 6) (col 5 6) + bt (col 5 6) (col 5 7) :=
    ice (col 4 6) (col 4 7) (col 5 6) (col 5 7) (hh 4 6 (by norm_num) (by norm_num)) (hv 4 6 (by norm_num) (by norm_num)) (hv 4 7 (by norm_num) (by norm_num)) (hh 5 6 (by norm_num) (by norm_num))
  have ut4_6 : bt (col 4 6) (col 4 7) ≤ 1 := btle (col 4 6) (col 4 7)
  have ul4_6 : bt (col 4 6) (col 5 6) ≤ 1 := btle (col 4 6) (col 5 6)
  have ur4_6 : bt (col 4 7) (col 5 7) ≤ 1 := btle (col 4 7) (col 5 7)
  have ub4_6 : bt (col 5 6) (col 5 7) ≤ 1 := btle (col 5 6) (col 5 7)
  have k4_7 : bt (col 4 7) (col 4 8) + bt (col 4 8) (col 5 8) = bt (col 4 7) (col 5 7) + bt (col 5 7) (col 5 8) :=
    ice (col 4 7) (col 4 8) (col 5 7) (col 5 8) (hh 4 7 (by norm_num) (by norm_num)) (hv 4 7 (by norm_num) (by norm_num)) (hv 4 8 (by norm_num) (by norm_num)) (hh 5 7 (by norm_num) (by norm_num))
  have ut4_7 : bt (col 4 7) (col 4 8) ≤ 1 := btle (col 4 7) (col 4 8)
  have ul4_7 : bt (col 4 7) (col 5 7) ≤ 1 := btle (col 4 7) (col 5 7)
  have ur4_7 : bt (col 4 8) (col 5 8) ≤ 1 := btle (col 4 8) (col 5 8)
  have ub4_7 : bt (col 5 7) (col 5 8) ≤ 1 := btle (col 5 7) (col 5 8)
  have k7_4 : bt (col 7 4) (col 7 5) + bt (col 7 5) (col 8 5) = bt (col 7 4) (col 8 4) + bt (col 8 4) (col 8 5) :=
    ice (col 7 4) (col 7 5) (col 8 4) (col 8 5) (hh 7 4 (by norm_num) (by norm_num)) (hv 7 4 (by norm_num) (by norm_num)) (hv 7 5 (by norm_num) (by norm_num)) (hh 8 4 (by norm_num) (by norm_num))
  have ut7_4 : bt (col 7 4) (col 7 5) ≤ 1 := btle (col 7 4) (col 7 5)
  have ul7_4 : bt (col 7 4) (col 8 4) ≤ 1 := btle (col 7 4) (col 8 4)
  have ur7_4 : bt (col 7 5) (col 8 5) ≤ 1 := btle (col 7 5) (col 8 5)
  have ub7_4 : bt (col 8 4) (col 8 5) ≤ 1 := btle (col 8 4) (col 8 5)
  have k7_5 : bt (col 7 5) (col 7 6) + bt (col 7 6) (col 8 6) = bt (col 7 5) (col 8 5) + bt (col 8 5) (col 8 6) :=
    ice (col 7 5) (col 7 6) (col 8 5) (col 8 6) (hh 7 5 (by norm_num) (by norm_num)) (hv 7 5 (by norm_num) (by norm_num)) (hv 7 6 (by norm_num) (by norm_num)) (hh 8 5 (by norm_num) (by norm_num))
  have ut7_5 : bt (col 7 5) (col 7 6) ≤ 1 := btle (col 7 5) (col 7 6)
  have ul7_5 : bt (col 7 5) (col 8 5) ≤ 1 := btle (col 7 5) (col 8 5)
  have ur7_5 : bt (col 7 6) (col 8 6) ≤ 1 := btle (col 7 6) (col 8 6)
  have ub7_5 : bt (col 8 5) (col 8 6) ≤ 1 := btle (col 8 5) (col 8 6)
  have k7_6 : bt (col 7 6) (col 7 7) + bt (col 7 7) (col 8 7) = bt (col 7 6) (col 8 6) + bt (col 8 6) (col 8 7) :=
    ice (col 7 6) (col 7 7) (col 8 6) (col 8 7) (hh 7 6 (by norm_num) (by norm_num)) (hv 7 6 (by norm_num) (by norm_num)) (hv 7 7 (by norm_num) (by norm_num)) (hh 8 6 (by norm_num) (by norm_num))
  have ut7_6 : bt (col 7 6) (col 7 7) ≤ 1 := btle (col 7 6) (col 7 7)
  have ul7_6 : bt (col 7 6) (col 8 6) ≤ 1 := btle (col 7 6) (col 8 6)
  have ur7_6 : bt (col 7 7) (col 8 7) ≤ 1 := btle (col 7 7) (col 8 7)
  have ub7_6 : bt (col 8 6) (col 8 7) ≤ 1 := btle (col 8 6) (col 8 7)
  have k7_7 : bt (col 7 7) (col 7 8) + bt (col 7 8) (col 8 8) = bt (col 7 7) (col 8 7) + bt (col 8 7) (col 8 8) :=
    ice (col 7 7) (col 7 8) (col 8 7) (col 8 8) (hh 7 7 (by norm_num) (by norm_num)) (hv 7 7 (by norm_num) (by norm_num)) (hv 7 8 (by norm_num) (by norm_num)) (hh 8 7 (by norm_num) (by norm_num))
  have ut7_7 : bt (col 7 7) (col 7 8) ≤ 1 := btle (col 7 7) (col 7 8)
  have ul7_7 : bt (col 7 7) (col 8 7) ≤ 1 := btle (col 7 7) (col 8 7)
  have ur7_7 : bt (col 7 8) (col 8 8) ≤ 1 := btle (col 7 8) (col 8 8)
  have ub7_7 : bt (col 8 7) (col 8 8) ≤ 1 := btle (col 8 7) (col 8 8)
  have hfin : bt (col 0 4) (col 0 5) = bt (col 12 4) (col 12 5) :=
    colar (bt (col 0 4) (col 0 5)) (bt (col 4 4) (col 4 5)) (bt (col 4 5) (col 4 6)) (bt (col 4 6) (col 4 7)) (bt (col 4 7) (col 4 8)) (bt (col 4 4) (col 5 4)) (bt (col 4 5) (col 5 5)) (bt (col 4 6) (col 5 6)) (bt (col 4 7) (col 5 7)) (bt (col 4 8) (col 5 8)) (bt (col 5 4) (col 5 5)) (bt (col 5 5) (col 5 6)) (bt (col 5 6) (col 5 7)) (bt (col 5 7) (col 5 8)) (bt (col 7 4) (col 7 5)) (bt (col 7 5) (col 7 6)) (bt (col 7 6) (col 7 7)) (bt (col 7 7) (col 7 8)) (bt (col 7 4) (col 8 4)) (bt (col 7 5) (col 8 5)) (bt (col 7 6) (col 8 6)) (bt (col 7 7) (col 8 7)) (bt (col 7 8) (col 8 8)) (bt (col 8 4) (col 8 5)) (bt (col 8 5) (col 8 6)) (bt (col 8 6) (col 8 7)) (bt (col 8 7) (col 8 8)) (bt (col 12 4) (col 12 5)) fA fB fD fE fF k4_4 k4_5 k4_6 k4_7 k7_4 k7_5 k7_6 k7_7
      ur4_4 ur4_5 ur4_6 ur7_4 ur7_5 ur7_6 (btle (col 0 4) (col 0 5)) (btle (col 5 5) (col 5 6)) ul4_4 ub7_4
  rw [← bt_one (col 0 4) (col 0 5), ← bt_one (col 12 4) (col 12 5), hfin]

theorem glue (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) (T : List (List (Fin 3))) (pw pn : Bool)
    (h1 : ∀ i, i < 13 → ∀ j, j < 12 → cl T i j ≠ cl T i (j + 1))
    (h2 : ∀ i, i < 12 → ∀ j, j < 13 → cl T i j ≠ cl T (i + 1) j)
    (h3 : ∀ i, i < 12 → ∀ j, j < 12 → (Xl i j = 1 → cl T i j ≠ cl T (i + 1) (j + 1)) ∧ (Xl i j = 2 → cl T i (j + 1) ≠ cl T (i + 1) j))
    (h4 : ∀ i, i < 13 → ∀ j, j < 13 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        cl T i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pw = false) ∨ (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ pn = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) :
    ∃ col : ℕ → ℕ → Fin 3, ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pw = false) ∨ (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ pn = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  refine ⟨cl T, ⟨fun i j hi hj => h1 i hi j (by omega), fun i j hi hj => h2 i (by omega) j hj, fun i j hi hj => ⟨fun hx => (h3 i (by omega) j (by omega)).1 (by rw [← hd i j (by omega) (by omega), hx]; rfl), fun hx => (h3 i (by omega) j (by omega)).2 (by rw [← hd i j (by omega) (by omega), hx]; rfl)⟩⟩, fun i j hi hj hb => h4 i (by omega) j (by omega) hb⟩

theorem g00 (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) :
    ∃ col : ℕ → ℕ → Fin 3, ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ false = false) ∨ (i = 5 ∧ j = 12 ∧ false = false) ∨ (i = 0 ∧ j = 5 ∧ false = false) ∨ (i = 12 ∧ j = 5 ∧ false = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) :=
  glue d hd T00 false false (by decide) (by decide) (by decide) (by decide)

theorem g01 (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) :
    ∃ col : ℕ → ℕ → Fin 3, ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ false = false) ∨ (i = 5 ∧ j = 12 ∧ false = false) ∨ (i = 0 ∧ j = 5 ∧ true = false) ∨ (i = 12 ∧ j = 5 ∧ true = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) :=
  glue d hd T01 false true (by decide) (by decide) (by decide) (by decide)

theorem g10 (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) :
    ∃ col : ℕ → ℕ → Fin 3, ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ true = false) ∨ (i = 5 ∧ j = 12 ∧ true = false) ∨ (i = 0 ∧ j = 5 ∧ false = false) ∨ (i = 12 ∧ j = 5 ∧ false = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) :=
  glue d hd T10 true false (by decide) (by decide) (by decide) (by decide)

theorem g11 (d : ℕ → ℕ → Fin 3) (hd : ∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = Xl i j) :
    ∃ col : ℕ → ℕ → Fin 3, ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ true = false) ∨ (i = 5 ∧ j = 12 ∧ true = false) ∨ (i = 0 ∧ j = 5 ∧ true = false) ∨ (i = 12 ∧ j = 5 ∧ true = false) then 2 else if (i + j) % 2 = 0 then 0 else 1)) :=
  glue d hd T11 true true (by decide) (by decide) (by decide) (by decide)

end P25625_aux

private lemma thm_25625 : ∀ (d : ℕ → ℕ → Fin 3),
  let X : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  (∀ i j : ℕ, i < 12 → j < 12 → (d i j).val = (X.getD i []).getD j 0) →
  (∀ col : ℕ → ℕ → Fin 3,
     ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) →
     ((col 5 0 = col 4 0 + 1 ↔ col 5 12 = col 4 12 + 1) ∧
      (col 0 5 = col 0 4 + 1 ↔ col 12 5 = col 12 4 + 1))) ∧
  (∀ pw pn : Bool, ∃ col : ℕ → ℕ → Fin 3,
     ((∀ i j : ℕ, i < 13 → j + 1 < 13 → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 13 → j < 13 → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ∧
     (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        col i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pw = false) ∨ (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ pn = false) then 2 else if (i + j) % 2 = 0 then 0 else 1))) := by

  intro d X hd
  constructor
  · intro col hcol
    exact ⟨P25625_aux.rowc d hd col hcol, P25625_aux.colc d hd col hcol⟩
  · intro pw pn
    cases pw
    · cases pn
      · exact P25625_aux.g00 d hd
      · exact P25625_aux.g01 d hd
    · cases pn
      · exact P25625_aux.g10 d hd
      · exact P25625_aux.g11 d hd

private lemma thm_25626 : ∀ (K M TR TC : ℕ) (pat : ℕ → ℕ → ℕ → ℕ) (rel : ℕ → Bool → Bool → Bool → Bool → Prop)
    (T : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Fin 3),
  K % 2 = 0 → M + 1 < K →
  (∀ (t : ℕ) (e c : ℕ → ℕ → Fin 3) (pw pe pn ps : Bool),
    (∃ a b : ℕ, a < TR ∧ b < TC ∧ T a b = t) →
    (∀ i j : ℕ, i < K → j < K → (e i j).val = pat t i j) →
    ((∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) → c i j ≠ c i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) → c i j ≠ c (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) → (e i j = 1 → c i j ≠ c (i + 1) (j + 1)) ∧ (e i j = 2 → c i (j + 1) ≠ c (i + 1) j))) →
    (pw = true ↔ c (M + 1) 0 = c M 0 + 1) → (pe = true ↔ c (M + 1) K = c M K + 1) →
    (pn = true ↔ c 0 (M + 1) = c 0 M + 1) → (ps = true ↔ c K (M + 1) = c K M + 1) →
    rel t pw pe pn ps) →
  (∀ (t : ℕ) (e : ℕ → ℕ → Fin 3) (pw pe pn ps : Bool),
    (∃ a b : ℕ, a < TR ∧ b < TC ∧ T a b = t) →
    (∀ i j : ℕ, i < K → j < K → (e i j).val = pat t i j) →
    rel t pw pe pn ps →
    ∃ c : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) → c i j ≠ c i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) → c i j ≠ c (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) → (e i j = 1 → c i j ≠ c (i + 1) (j + 1)) ∧ (e i j = 2 → c i (j + 1) ≠ c (i + 1) j))) ∧
      (∀ i j : ℕ, i ≤ K → j ≤ K → (i = 0 ∨ i = K ∨ j = 0 ∨ j = K) →
        c i j = (if (i = M + 1 ∧ j = 0 ∧ pw = false) ∨ (i = M + 1 ∧ j = K ∧ pe = false) ∨ (i = 0 ∧ j = M + 1 ∧ pn = false) ∨ (i = K ∧ j = M + 1 ∧ ps = false) then 2 else if (i + j) % 2 = 0 then 0 else 1))) →
  (∀ i j : ℕ, i < K * TR → j < K * TC → (d i j).val = pat (T (i / K) (j / K)) (i % K) (j % K)) →
  ((∃ col : ℕ → ℕ → Fin 3, (∀ i j : ℕ, i < (K * TR + 1) → j + 1 < (K * TC + 1) → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < (K * TR + 1) → j < (K * TC + 1) → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < (K * TR + 1) → j + 1 < (K * TC + 1) → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   ∃ hb vb : ℕ → ℕ → Bool, ∀ a b : ℕ, a < TR → b < TC →
     rel (T a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b)) := by
  intro K M TR TC pat rel T d hK hMK H1 H2 Hd
  have hK0 : 0 < K := by omega
  have dm : ∀ a i, i < K → (K * a + i) / K = a ∧ (K * a + i) % K = i := by
    intro a i hi
    constructor
    · rw [Nat.mul_add_div hK0, Nat.div_eq_of_lt hi, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have dmK : ∀ a, (K * a + K) / K = a + 1 ∧ (K * a + K) % K = 0 := by
    intro a
    have h : K * a + K = K * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [h, Nat.mul_div_cancel_left _ hK0, Nat.mul_mod_right]
    exact ⟨rfl, rfl⟩
  have mulle : ∀ a n, a < n → K * a + K ≤ K * n := by
    intro a n h
    have h1 : K * (a + 1) ≤ K * n := Nat.mul_le_mul_left K h
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact h1
  have par : ∀ a, (K * a) % 2 = 0 := by
    intro a
    rw [Nat.mul_mod, hK, Nat.zero_mul, Nat.zero_mod]
  constructor
  · rintro ⟨col, hH, hV, hD⟩
    refine ⟨fun a b => decide (col (K * a + (M + 1)) (K * b) = col (K * a + M) (K * b) + 1),
            fun a b => decide (col (K * a) (K * b + (M + 1)) = col (K * a) (K * b + M) + 1), ?_⟩
    intro a b ha hb
    have hA := mulle a TR ha
    have hB := mulle b TC hb
    have hpat : ∀ i j : ℕ, i < K → j < K → (d (K * a + i) (K * b + j)).val = pat (T a b) i j := by
      intro i j hi hj
      have h := Hd (K * a + i) (K * b + j) (by omega) (by omega)
      rw [(dm a i hi).1, (dm a i hi).2, (dm b j hj).1, (dm b j hj).2] at h
      exact h
    have hprop : (∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) →
          col (K * a + i) (K * b + j) ≠ col (K * a + i) (K * b + (j + 1))) ∧
        (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) →
          col (K * a + i) (K * b + j) ≠ col (K * a + (i + 1)) (K * b + j)) ∧
        (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) →
          (d (K * a + i) (K * b + j) = 1 → col (K * a + i) (K * b + j) ≠ col (K * a + (i + 1)) (K * b + (j + 1))) ∧
          (d (K * a + i) (K * b + j) = 2 → col (K * a + i) (K * b + (j + 1)) ≠ col (K * a + (i + 1)) (K * b + j))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi hj
        exact hH (K * a + i) (K * b + j) (by omega) (by omega)
      · intro i j hi hj
        exact hV (K * a + i) (K * b + j) (by omega) (by omega)
      · intro i j hi hj
        exact hD (K * a + i) (K * b + j) (by omega) (by omega)
    have hpw : (decide (col (K * a + (M + 1)) (K * b) = col (K * a + M) (K * b) + 1) = true ↔
        col (K * a + (M + 1)) (K * b + 0) = col (K * a + M) (K * b + 0) + 1) := by simp
    have hpe : (decide (col (K * a + (M + 1)) (K * (b + 1)) = col (K * a + M) (K * (b + 1)) + 1) = true ↔
        col (K * a + (M + 1)) (K * b + K) = col (K * a + M) (K * b + K) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; simp
    have hpn : (decide (col (K * a) (K * b + (M + 1)) = col (K * a) (K * b + M) + 1) = true ↔
        col (K * a + 0) (K * b + (M + 1)) = col (K * a + 0) (K * b + M) + 1) := by simp
    have hps : (decide (col (K * (a + 1)) (K * b + (M + 1)) = col (K * (a + 1)) (K * b + M) + 1) = true ↔
        col (K * a + K) (K * b + (M + 1)) = col (K * a + K) (K * b + M) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; simp
    exact H1 (T a b) (fun i j => d (K * a + i) (K * b + j)) (fun i j => col (K * a + i) (K * b + j)) _ _ _ _
      ⟨a, b, ha, hb, rfl⟩ hpat hprop hpw hpe hpn hps
  · rintro ⟨hbf, vbf, hrel⟩
    rcases Nat.eq_zero_or_pos TR with hTR | hTR
    · refine ⟨fun i j => if (i + j) % 2 = 0 then 0 else 1, ?_, ?_, ?_⟩
      · intro i j _ _
        show (if (i + j) % 2 = 0 then (0 : Fin 3) else 1) ≠ (if (i + (j + 1)) % 2 = 0 then (0 : Fin 3) else 1)
        split_ifs <;> first | decide | (exfalso; omega)
      · intro i j _ _
        show (if (i + j) % 2 = 0 then (0 : Fin 3) else 1) ≠ (if (i + 1 + j) % 2 = 0 then (0 : Fin 3) else 1)
        split_ifs <;> first | decide | (exfalso; omega)
      · intro i j hi _
        exfalso
        rw [hTR] at hi
        omega
    rcases Nat.eq_zero_or_pos TC with hTC | hTC
    · refine ⟨fun i j => if (i + j) % 2 = 0 then 0 else 1, ?_, ?_, ?_⟩
      · intro i j _ hj
        exfalso
        rw [hTC] at hj
        omega
      · intro i j _ _
        show (if (i + j) % 2 = 0 then (0 : Fin 3) else 1) ≠ (if (i + 1 + j) % 2 = 0 then (0 : Fin 3) else 1)
        split_ifs <;> first | decide | (exfalso; omega)
      · intro i j _ hj
        exfalso
        rw [hTC] at hj
        omega
    have hex : ∀ a b : ℕ, ∃ c : ℕ → ℕ → Fin 3, a < TR → b < TC →
        ((∀ i j : ℕ, i < (K + 1) → j + 1 < (K + 1) → c i j ≠ c i (j + 1)) ∧
         (∀ i j : ℕ, i + 1 < (K + 1) → j < (K + 1) → c i j ≠ c (i + 1) j) ∧
         (∀ i j : ℕ, i + 1 < (K + 1) → j + 1 < (K + 1) →
           (d (K * a + i) (K * b + j) = 1 → c i j ≠ c (i + 1) (j + 1)) ∧
           (d (K * a + i) (K * b + j) = 2 → c i (j + 1) ≠ c (i + 1) j))) ∧
        (∀ i j : ℕ, i ≤ K → j ≤ K → (i = 0 ∨ i = K ∨ j = 0 ∨ j = K) →
          c i j = (if (i = M + 1 ∧ j = 0 ∧ hbf a b = false) ∨ (i = M + 1 ∧ j = K ∧ hbf a (b + 1) = false) ∨
            (i = 0 ∧ j = M + 1 ∧ vbf a b = false) ∨ (i = K ∧ j = M + 1 ∧ vbf (a + 1) b = false)
            then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
      intro a b
      by_cases hab : a < TR ∧ b < TC
      · have hA := mulle a TR hab.1
        have hB := mulle b TC hab.2
        obtain ⟨c, hc⟩ := H2 (T a b) (fun i j => d (K * a + i) (K * b + j)) (hbf a b) (hbf a (b + 1))
          (vbf a b) (vbf (a + 1) b) ⟨a, b, hab.1, hab.2, rfl⟩ (by
            intro i j hi hj
            have h := Hd (K * a + i) (K * b + j) (by omega) (by omega)
            rw [(dm a i hi).1, (dm a i hi).2, (dm b j hj).1, (dm b j hj).2] at h
            exact h) (hrel a b hab.1 hab.2)
        exact ⟨c, fun _ _ => hc⟩
      · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hab⟩
    obtain ⟨cc, hcc⟩ := Classical.skolem.mp (fun a => Classical.skolem.mp (hex a))
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Fin 3, ∀ i j, G i j =
        (if (i % K = M + 1 ∧ j % K = 0 ∧ hbf (i / K) (j / K) = false) ∨
            (i % K = 0 ∧ j % K = M + 1 ∧ vbf (i / K) (j / K) = false)
          then 2 else if (i + j) % 2 = 0 then 0 else 1) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℕ → Fin 3, ∀ i j, col i j =
        (if i % K = 0 ∨ j % K = 0 then G i j else cc (i / K) (j / K) (i % K) (j % K)) :=
      ⟨_, fun _ _ => rfl⟩
    have hK1 : K ≠ M + 1 := by omega
    have hK2 : K ≠ 0 := by omega
    have key : ∀ a b i j, a < TR → b < TC → i ≤ K → j ≤ K →
        col (K * a + i) (K * b + j) = cc a b i j := by
      intro a b i j ha hb i_le j_le
      have hpa := par a
      have hpb := par b
      have hbd := (hcc a b ha hb).2
      rcases Nat.lt_or_ge i K with hiK | hiK <;> rcases Nat.lt_or_ge j K with hjK | hjK
      · obtain ⟨hdi, hmi⟩ := dm a i hiK
        obtain ⟨hdj, hmj⟩ := dm b j hjK
        by_cases hin : i = 0 ∨ j = 0
        · have hpar : (K * a + i + (K * b + j)) % 2 = (i + j) % 2 := by omega
          have hiK' : i ≠ K := by omega
          have hjK' : j ≠ K := by omega
          rw [hcol, if_pos (by rw [hmi, hmj]; exact hin), hG, hmi, hmj, hdi, hdj, hpar,
            hbd i j i_le j_le (by omega)]
          simp [hiK', hjK']
        · rw [hcol, if_neg (by rw [hmi, hmj]; exact hin), hdi, hdj, hmi, hmj]
      · have hj : j = K := by omega
        rw [hj]
        obtain ⟨hdi, hmi⟩ := dm a i hiK
        obtain ⟨hdj, hmj⟩ := dmK b
        have hpar : (K * a + i + (K * b + K)) % 2 = (i + K) % 2 := by omega
        have hiK' : i ≠ K := by omega
        rw [hcol, if_pos (by rw [hmj]; exact Or.inr rfl), hG, hmi, hmj, hdi, hdj, hpar,
          hbd i K i_le (le_refl K) (by omega)]
        simp [hiK', hK1, hK2]
      · have hi : i = K := by omega
        rw [hi]
        obtain ⟨hdi, hmi⟩ := dmK a
        obtain ⟨hdj, hmj⟩ := dm b j hjK
        have hpar : (K * a + K + (K * b + j)) % 2 = (K + j) % 2 := by omega
        have hjK' : j ≠ K := by omega
        rw [hcol, if_pos (by rw [hmi]; exact Or.inl rfl), hG, hmi, hmj, hdi, hdj, hpar,
          hbd K j (le_refl K) j_le (by omega)]
        simp [hjK', hK1, hK2]
      · have hi : i = K := by omega
        have hj : j = K := by omega
        rw [hi, hj]
        obtain ⟨hdi, hmi⟩ := dmK a
        obtain ⟨hdj, hmj⟩ := dmK b
        have hpar : (K * a + K + (K * b + K)) % 2 = (K + K) % 2 := by omega
        rw [hcol, if_pos (by rw [hmi]; exact Or.inl rfl), hG, hmi, hmj, hdi, hdj, hpar,
          hbd K K (le_refl K) (le_refl K) (by omega)]
        simp [hK1, hK2]
    have tileS : ∀ (n i : ℕ), i < K * n → ∃ a i', i = K * a + i' ∧ a < n ∧ i' < K := by
      intro n i hi
      refine ⟨i / K, i % K, (Nat.div_add_mod i K).symm, ?_, Nat.mod_lt _ hK0⟩
      rw [Nat.div_lt_iff_lt_mul hK0, Nat.mul_comm]
      exact hi
    have tileR : ∀ (n i : ℕ), 0 < n → i < K * n + 1 → ∃ a i', i = K * a + i' ∧ a < n ∧ i' ≤ K := by
      intro n i hn hi
      rcases Nat.lt_or_ge i (K * n) with h | h
      · obtain ⟨a, i', h1, h2, h3⟩ := tileS n i h
        exact ⟨a, i', h1, h2, by omega⟩
      · refine ⟨n - 1, K, ?_, by omega, le_refl K⟩
        have h2 : K * (n - 1) + K = K * n := by
          have := mulle (n - 1) n (by omega)
          have h3 : K * (n - 1 + 1) = K * n := by rw [Nat.sub_add_cancel hn]
          rw [Nat.mul_add, Nat.mul_one] at h3
          exact h3
        omega
    refine ⟨col, ?_, ?_, ?_⟩
    · intro i j hi hj
      obtain ⟨a, i', rfl, ha, hi'⟩ := tileR TR i hTR hi
      obtain ⟨b, j', rfl, hb, hj'⟩ := tileS TC j (by omega)
      rw [show K * b + j' + 1 = K * b + (j' + 1) by omega, key a b i' j' ha hb hi' (by omega),
        key a b i' (j' + 1) ha hb hi' (by omega)]
      exact (hcc a b ha hb).1.1 i' j' (by omega) (by omega)
    · intro i j hi hj
      obtain ⟨a, i', rfl, ha, hi'⟩ := tileS TR i (by omega)
      obtain ⟨b, j', rfl, hb, hj'⟩ := tileR TC j hTC hj
      rw [show K * a + i' + 1 = K * a + (i' + 1) by omega, key a b i' j' ha hb (by omega) hj',
        key a b (i' + 1) j' ha hb (by omega) hj']
      exact (hcc a b ha hb).1.2.1 i' j' (by omega) (by omega)
    · intro i j hi hj
      obtain ⟨a, i', rfl, ha, hi'⟩ := tileS TR i (by omega)
      obtain ⟨b, j', rfl, hb, hj'⟩ := tileS TC j (by omega)
      have h3 := (hcc a b ha hb).1.2.2 i' j' (by omega) (by omega)
      rw [show K * a + i' + 1 = K * a + (i' + 1) by omega, show K * b + j' + 1 = K * b + (j' + 1) by omega,
        key a b i' j' ha hb (by omega) (by omega), key a b (i' + 1) (j' + 1) ha hb (by omega) (by omega),
        key a b i' (j' + 1) ha hb (by omega) (by omega), key a b (i' + 1) j' ha hb (by omega) (by omega)]
      exact h3

namespace P25627_aux

private def tileT (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (a b : ℕ) : ℕ :=
  let TC : ℕ := nv + 4 * nc
  if b < nv then
    (if a = b then 6
     else if a + b = 2 * nv + 2 then 5
     else if b < a ∧ a + b < 2 * nv + 2 then 2
     else if b + 1 = TC then 10 else 1)
  else if a < nv then
    (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
       (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
        else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
        else if b + 1 = TC then 10 else 1)
     else 1)
  else if a = nv then
    (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
     else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
     else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
  else if a = nv + 1 then
    (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
  else if a = nv + 2 then
    (if (b - nv) % 4 = 1 then 6
     else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
     else 0)
  else
    (if (b - nv) % 4 = 1 then
       (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
        else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
        else 1)
     else if b + 1 = TC then 10 else 1)

private def relS' (t : ℕ) (pw pe pn ps : Bool) : Prop :=
  (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
  (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
  (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
  (t = 11 → pw = pe ∧ pn = ps) ∧
  (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))

private lemma hrel0 (pw pe pn ps : Bool) : relS' 0 pw pe pn ps := by simp [relS']
private lemma hrel10 (pw pe pn ps : Bool) : relS' 10 pw pe pn ps := by simp [relS']
private lemma hrel1 (pw pe pn ps : Bool) (h : pw = pe) : relS' 1 pw pe pn ps := by simp [relS', h]
private lemma hrel2 (pw pe pn ps : Bool) (h : pn = ps) : relS' 2 pw pe pn ps := by simp [relS', h]
private lemma hrel3 (pw pe pn ps : Bool) (h : pw = pn) : relS' 3 pw pe pn ps := by simp [relS', h]
private lemma hrel4 (pw pe pn ps : Bool) (h : pw = ps) : relS' 4 pw pe pn ps := by simp [relS', h]
private lemma hrel5 (pw pe pn ps : Bool) (h : pe = pn) : relS' 5 pw pe pn ps := by simp [relS', h]
private lemma hrel6 (pw pe pn ps : Bool) (h : pe = ps) : relS' 6 pw pe pn ps := by simp [relS', h]
private lemma hrel7 (pw pe pn ps : Bool) (h : pw ≠ pn) : relS' 7 pw pe pn ps := by simp [relS', h]
private lemma hrel8 (pw pe pn ps : Bool) (h1 : pw = pe) (h2 : pe = ps) : relS' 8 pw pe pn ps := by simp [relS', h1, h2]
private lemma hrel9 (pw pe pn ps : Bool) (h1 : pw = pe) (h2 : pe = pn) : relS' 9 pw pe pn ps := by simp [relS', h1, h2]
private lemma hrel11 (pw pe pn ps : Bool) (h1 : pw = pe) (h2 : pn = ps) : relS' 11 pw pe pn ps := by simp [relS', h1, h2]
private lemma nae_equiv (a b c : Bool) :
    (¬ (a = !(!b) ∧ (!decide ((!b) = c)) = true)) ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma hrel12 (pw pe pn ps : Bool) (h1 : pw = pe) (h2 : ¬ (pw = !pn ∧ !pn = ps)) : relS' 12 pw pe pn ps := by
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨h1, h2⟩⟩

private lemma not_not_eq (a : Bool) : !!a = a := by cases a <;> rfl

private lemma fwd_top (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (hb vb : ℕ → ℕ → Bool)
    (hok : ∀ a b : ℕ, a < 2 * nv + 3 → b < nv + 4 * nc →
      relS' (tileT nv nc var neg a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b))
    (v : ℕ) (hv : v < nv) (b : ℕ) (hlb : v + 1 ≤ b) (hub : b < nv + 4 * nc) :
    hb v b = hb v (v + 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = v
    · subst k; rfl
    · have hprev := ih (by omega) (by omega)
      have htile := hok v k (by omega) (by omega)
      have hpwpe : hb v k = hb v (k + 1) := by
        by_cases hknv : k < nv
        · have hT : tileT nv nc var neg v k = 1 := by
            unfold tileT
            simp only [hknv, ↓reduceIte, show v ≠ k by omega, show v + k ≠ 2 * nv + 2 by omega,
              show ¬ (k < v ∧ v + k < 2 * nv + 2) by omega, show k + 1 ≠ nv + 4 * nc by omega]
          rw [hT] at htile; exact htile.1 rfl
        · have hT_or : tileT nv nc var neg v k = 1 ∨ tileT nv nc var neg v k = 8 ∨ tileT nv nc var neg v k = 11 := by
            unfold tileT
            simp only [hknv, hv, ↓reduceIte]
            by_cases hr : (k - nv) % 4 = 1 ∨ (k - nv) % 4 = 3
            · simp only [hr, ↓reduceIte]
              by_cases heq : var ((k - nv) / 4) ((k - nv) % 4 / 2) = v
              · simp only [heq, ↓reduceIte, show k + 1 ≠ nv + 4 * nc by omega]
                exact Or.inr (Or.inl trivial)
              · simp only [heq, ↓reduceIte]
                by_cases hlt : var ((k - nv) / 4) ((k - nv) % 4 / 2) < v
                · simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inr trivial)
                · simp only [hlt, ↓reduceIte, show k + 1 ≠ nv + 4 * nc by omega]; exact Or.inl trivial
            · simp only [hr, ↓reduceIte]; exact Or.inl trivial
          rcases hT_or with hT | hT | hT
          · rw [hT] at htile; exact htile.1 rfl
          · rw [hT] at htile; exact (htile.2.2.2.2.2.2.2.1 rfl).1
          · rw [hT] at htile; exact (htile.2.2.2.2.2.2.2.2.2.1 rfl).1
      exact hpwpe.symm.trans hprev

private lemma fwd_col (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (hb vb : ℕ → ℕ → Bool)
    (hok : ∀ a b : ℕ, a < 2 * nv + 3 → b < nv + 4 * nc →
      relS' (tileT nv nc var neg a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b))
    (v : ℕ) (hv : v < nv) (a : ℕ) (hlb : v + 1 ≤ a) (hub : a ≤ 2 * nv + 2 - v) :
    vb a v = hb v (v + 1) := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = v
    · subst k
      have htile := hok v v (by omega) (by omega)
      have hT : tileT nv nc var neg v v = 6 := by
        unfold tileT; simp only [hv, ↓reduceIte]
      rw [hT] at htile
      exact (htile.2.2.2.2.2.1 rfl).symm
    · have hprev := ih (by omega) (by omega)
      have htile := hok k v (by omega) (by omega)
      have hT : tileT nv nc var neg k v = 2 := by
        unfold tileT
        simp only [hv, ↓reduceIte, show k ≠ v by omega, show k + v ≠ 2 * nv + 2 by omega,
          show v < k by omega, show k + v < 2 * nv + 2 by omega, and_self]
      rw [hT] at htile
      exact (htile.2.1 rfl).symm.trans hprev

private lemma fwd_bot (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (hb vb : ℕ → ℕ → Bool)
    (hok : ∀ a b : ℕ, a < 2 * nv + 3 → b < nv + 4 * nc →
      relS' (tileT nv nc var neg a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b))
    (v : ℕ) (hv : v < nv) (b : ℕ) (hlb : v + 1 ≤ b) (hub : b < nv + 4 * nc) :
    hb (2 * nv + 2 - v) b = hb v (v + 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = v
    · subst k
      have htile := hok (2 * nv + 2 - v) v (by omega) (by omega)
      have hT : tileT nv nc var neg (2 * nv + 2 - v) v = 5 := by
        unfold tileT
        simp only [hv, ↓reduceIte, show 2 * nv + 2 - v ≠ v by omega, show 2 * nv + 2 - v + v = 2 * nv + 2 by omega]
      rw [hT] at htile
      exact (htile.2.2.2.2.1 rfl).trans (fwd_col nv nc var neg hb vb hok v hv (2 * nv + 2 - v) (by omega) (le_refl _))
    · have hprev := ih (by omega) (by omega)
      have htile := hok (2 * nv + 2 - v) k (by omega) (by omega)
      have hpwpe : hb (2 * nv + 2 - v) k = hb (2 * nv + 2 - v) (k + 1) := by
        by_cases hknv : k < nv
        · have hT : tileT nv nc var neg (2 * nv + 2 - v) k = 1 := by
            unfold tileT
            simp only [hknv, ↓reduceIte, show 2 * nv + 2 - v ≠ k by omega,
              show 2 * nv + 2 - v + k ≠ 2 * nv + 2 by omega,
              show ¬ (k < 2 * nv + 2 - v ∧ 2 * nv + 2 - v + k < 2 * nv + 2) by omega,
              show k + 1 ≠ nv + 4 * nc by omega]
          rw [hT] at htile; exact htile.1 rfl
        · have hT_or : tileT nv nc var neg (2 * nv + 2 - v) k = 1 ∨
              tileT nv nc var neg (2 * nv + 2 - v) k = 9 ∨
              tileT nv nc var neg (2 * nv + 2 - v) k = 11 := by
            unfold tileT
            simp only [hknv, ↓reduceIte, show ¬ (2 * nv + 2 - v < nv) by omega,
              show 2 * nv + 2 - v ≠ nv by omega, show 2 * nv + 2 - v ≠ nv + 1 by omega,
              show 2 * nv + 2 - v ≠ nv + 2 by omega]
            by_cases hr : (k - nv) % 4 = 1
            · simp only [hr, ↓reduceIte]
              by_cases heq : var ((k - nv) / 4) 2 + (2 * nv + 2 - v) = 2 * nv + 2
              · simp only [heq, ↓reduceIte]; exact Or.inr (Or.inl trivial)
              · simp only [heq, ↓reduceIte]
                by_cases hlt : var ((k - nv) / 4) 2 + (2 * nv + 2 - v) < 2 * nv + 2
                · simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inr trivial)
                · simp only [hlt, ↓reduceIte]; exact Or.inl trivial
            · simp only [hr, ↓reduceIte, show k + 1 ≠ nv + 4 * nc by omega]; exact Or.inl trivial
          rcases hT_or with hT | hT | hT
          · rw [hT] at htile; exact htile.1 rfl
          · rw [hT] at htile; exact (htile.2.2.2.2.2.2.2.2.1 rfl).1
          · rw [hT] at htile; exact (htile.2.2.2.2.2.2.2.2.2.1 rfl).1
      exact hpwpe.symm.trans hprev

private lemma fwd_clause (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool)
    (hvar : ∀ q k : ℕ, q < nc → k < 3 → var q k < nv)
    (hb vb : ℕ → ℕ → Bool)
    (hok : ∀ a b : ℕ, a < 2 * nv + 3 → b < nv + 4 * nc →
      relS' (tileT nv nc var neg a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b))
    (q : ℕ) (hq : q < nc) :
    let x : ℕ → Bool := fun v => hb v (v + 1)
    ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
       (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)) := by
  intro x
  let b0 := nv + 4 * q
  have hv0 : var q 0 < nv := hvar q 0 hq (by omega)
  have hv1 : var q 1 < nv := hvar q 1 hq (by omega)
  have hv2 : var q 2 < nv := hvar q 2 hq (by omega)
  have hq1_div : (b0 + 1 - nv) / 4 = q := by omega
  have hq1_mod : (b0 + 1 - nv) % 4 = 1 := by omega
  have hq3_div : (b0 + 3 - nv) / 4 = q := by omega
  have hq3_mod : (b0 + 3 - nv) % 4 = 3 := by omega
  have hq0_mod : (b0 - nv) % 4 = 0 := by omega
  have hq2_div : (b0 + 2 - nv) / 4 = q := by omega
  have hq2_mod : (b0 + 2 - nv) % 4 = 2 := by omega
  have h_drop0 : ∀ a, var q 0 + 1 ≤ a → a ≤ nv → vb a (b0 + 1) = x (var q 0) := by
    intro a hlb hub
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = var q 0
      · subst k
        have htile := hok (var q 0) (b0 + 1) (by omega) (by omega)
        have hT : tileT nv nc var neg (var q 0) (b0 + 1) = 8 := by
          unfold tileT
          simp only [show ¬ (b0 + 1 < nv) by omega, hv0, hq1_mod, hq1_div,
            show (1 : ℕ) / 2 = 0 by rfl, show b0 + 1 + 1 ≠ nv + 4 * nc by omega,
            true_or, ↓reduceIte]
        rw [hT] at htile
        have ⟨h1, h2⟩ := htile.2.2.2.2.2.2.2.1 rfl
        exact h2.symm.trans (h1.symm.trans (fwd_top nv nc var neg hb vb hok (var q 0) hv0 (b0 + 1) (by omega) (by omega)))
      · have hprev := ih (by omega) (by omega)
        have htile := hok k (b0 + 1) (by omega) (by omega)
        have hT : tileT nv nc var neg k (b0 + 1) = 11 := by
          unfold tileT
          simp only [show ¬ (b0 + 1 < nv) by omega, show k < nv by omega, hq1_mod, hq1_div,
            show (1 : ℕ) / 2 = 0 by rfl, show var q 0 ≠ k by omega, show var q 0 < k by omega,
            true_or, ↓reduceIte]
        rw [hT] at htile
        exact (htile.2.2.2.2.2.2.2.2.2.1 rfl).2.symm.trans hprev
  have h_drop1 : ∀ a, var q 1 + 1 ≤ a → a ≤ nv → vb a (b0 + 3) = x (var q 1) := by
    intro a hlb hub
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = var q 1
      · subst k
        have htile := hok (var q 1) (b0 + 3) (by omega) (by omega)
        have hpwps : hb (var q 1) (b0 + 3) = vb (var q 1 + 1) (b0 + 3) := by
          by_cases hlast : b0 + 3 + 1 = nv + 4 * nc
          · have hT : tileT nv nc var neg (var q 1) (b0 + 3) = 4 := by
              unfold tileT
              simp only [show ¬ (b0 + 3 < nv) by omega, hv1, hq3_mod, hq3_div,
                show (3 : ℕ) / 2 = 1 by rfl, hlast, or_true, ↓reduceIte]
            rw [hT] at htile; exact htile.2.2.2.1 rfl
          · have hT : tileT nv nc var neg (var q 1) (b0 + 3) = 8 := by
              unfold tileT
              simp only [show ¬ (b0 + 3 < nv) by omega, hv1, hq3_mod, hq3_div,
                show (3 : ℕ) / 2 = 1 by rfl, hlast, or_true, ↓reduceIte]
            rw [hT] at htile
            have ⟨h1, h2⟩ := htile.2.2.2.2.2.2.2.1 rfl
            exact h1.trans h2
        exact hpwps.symm.trans (fwd_top nv nc var neg hb vb hok (var q 1) hv1 (b0 + 3) (by omega) (by omega))
      · have hprev := ih (by omega) (by omega)
        have htile := hok k (b0 + 3) (by omega) (by omega)
        have hT : tileT nv nc var neg k (b0 + 3) = 11 := by
          unfold tileT
          simp only [show ¬ (b0 + 3 < nv) by omega, show k < nv by omega, hq3_mod, hq3_div,
            show (3 : ℕ) / 2 = 1 by rfl, show var q 1 ≠ k by omega, show var q 1 < k by omega,
            or_true, ↓reduceIte]
        rw [hT] at htile
        exact (htile.2.2.2.2.2.2.2.2.2.1 rfl).2.symm.trans hprev
  have h_lift2 : ∀ d, d ≤ nv - 1 - var q 2 → vb (2 * nv + 2 - var q 2 - d) (b0 + 1) = x (var q 2) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      have htile := hok (2 * nv + 2 - var q 2) (b0 + 1) (by omega) (by omega)
      have hT : tileT nv nc var neg (2 * nv + 2 - var q 2) (b0 + 1) = 9 := by
        unfold tileT
        simp only [show ¬ (b0 + 1 < nv) by omega, show ¬ (2 * nv + 2 - var q 2 < nv) by omega,
          show 2 * nv + 2 - var q 2 ≠ nv by omega, show 2 * nv + 2 - var q 2 ≠ nv + 1 by omega,
          show 2 * nv + 2 - var q 2 ≠ nv + 2 by omega, hq1_mod, hq1_div,
          show var q 2 + (2 * nv + 2 - var q 2) = 2 * nv + 2 by omega, ↓reduceIte]
      rw [hT] at htile
      have ⟨h1, h2⟩ := htile.2.2.2.2.2.2.2.2.1 rfl
      exact h2.symm.trans (h1.symm.trans (fwd_bot nv nc var neg hb vb hok (var q 2) hv2 (b0 + 1) (by omega) (by omega)))
    | succ k ih =>
      have hprev := ih (by omega)
      set a := 2 * nv + 2 - var q 2 - (k + 1)
      have hsucc : a + 1 = 2 * nv + 2 - var q 2 - k := by omega
      have htile := hok a (b0 + 1) (by omega) (by omega)
      have hT : tileT nv nc var neg a (b0 + 1) = 11 := by
        unfold tileT
        simp only [show ¬ (b0 + 1 < nv) by omega, show ¬ (a < nv) by omega,
          show a ≠ nv by omega, show a ≠ nv + 1 by omega, show a ≠ nv + 2 by omega,
          hq1_mod, hq1_div, show var q 2 + a ≠ 2 * nv + 2 by omega,
          show var q 2 + a < 2 * nv + 2 by omega, ↓reduceIte]
      rw [hT] at htile
      have hpnps := (htile.2.2.2.2.2.2.2.2.2.1 rfl).2
      rw [hsucc] at hpnps
      exact hpnps.trans hprev
  have hv_drop0 : vb nv (b0 + 1) = x (var q 0) := h_drop0 nv (by omega) (le_refl _)
  have hv_drop1 : vb nv (b0 + 3) = x (var q 1) := h_drop1 nv (by omega) (le_refl _)
  have hv_lift2 : vb (nv + 3) (b0 + 1) = x (var q 2) := by
    have h := h_lift2 (nv - 1 - var q 2) (le_refl _)
    rwa [show 2 * nv + 2 - var q 2 - (nv - 1 - var q 2) = nv + 3 by omega] at h
  have h_t_nv_1 := hok nv (b0 + 1) (by omega) (by omega)
  have hT_nv_1 : tileT nv nc var neg nv (b0 + 1) = if neg q 0 = true then 7 else 3 := by
    unfold tileT
    simp only [show ¬ (b0 + 1 < nv) by omega, show ¬ (nv < nv) by omega, hq1_mod, hq1_div, ↓reduceIte,
      show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by omega]
  have hL0_hb : hb nv (b0 + 1) = (x (var q 0) != neg q 0) := by
    rw [hT_nv_1] at h_t_nv_1
    cases hn0 : neg q 0
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h_t_nv_1
      have heq := h_t_nv_1.2.2.1 rfl
      rw [hv_drop0] at heq; cases hx0 : x (var q 0) <;> simp_all
    · simp only [hn0, ↓reduceIte] at h_t_nv_1
      have hne := h_t_nv_1.2.2.2.2.2.2.1 rfl
      rw [hv_drop0] at hne
      cases hx0 : x (var q 0) <;> cases hhb : hb nv (b0 + 1) <;> simp_all
  have h_t_nv_0 := hok nv b0 (by omega) (by omega)
  have hT_nv_0 : tileT nv nc var neg nv b0 = 6 := by
    unfold tileT
    simp only [show ¬ (b0 < nv) by omega, show ¬ (nv < nv) by omega, hq0_mod, true_or, ↓reduceIte]
  have hL0_vb : vb (nv + 1) b0 = (x (var q 0) != neg q 0) := by
    rw [hT_nv_0] at h_t_nv_0
    exact (h_t_nv_0.2.2.2.2.2.1 rfl).symm.trans hL0_hb
  have h_t_nv1_0 := hok (nv + 1) b0 (by omega) (by omega)
  have hT_nv1_0 : tileT nv nc var neg (nv + 1) b0 = 5 := by
    unfold tileT
    simp only [show ¬ (b0 < nv) by omega, show ¬ (nv + 1 < nv) by omega,
      show nv + 1 ≠ nv by omega, hq0_mod, ↓reduceIte]
  have hL0_hb1 : hb (nv + 1) (b0 + 1) = (x (var q 0) != neg q 0) := by
    rw [hT_nv1_0] at h_t_nv1_0
    exact (h_t_nv1_0.2.2.2.2.1 rfl).trans hL0_vb
  have h_t_nv1_1 := hok (nv + 1) (b0 + 1) (by omega) (by omega)
  have hT_nv1_1 : tileT nv nc var neg (nv + 1) (b0 + 1) = 1 := by
    unfold tileT
    simp only [show ¬ (b0 + 1 < nv) by omega, show ¬ (nv + 1 < nv) by omega,
      show nv + 1 ≠ nv by omega, hq1_mod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have hL0_in : hb (nv + 1) (b0 + 2) = (x (var q 0) != neg q 0) := by
    rw [hT_nv1_1] at h_t_nv1_1
    exact (h_t_nv1_1.1 rfl).symm.trans hL0_hb1
  have h_t_nv_3 := hok nv (b0 + 3) (by omega) (by omega)
  have hT_nv_3 : tileT nv nc var neg nv (b0 + 3) = if neg q 1 = true then 3 else 7 := by
    unfold tileT
    simp only [show ¬ (b0 + 3 < nv) by omega, show ¬ (nv < nv) by omega, hq3_mod, hq3_div,
      show ¬ ((3 : ℕ) = 0 ∨ (3 : ℕ) = 2) by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hL1_hb : hb nv (b0 + 3) = !(x (var q 1) != neg q 1) := by
    rw [hT_nv_3] at h_t_nv_3
    cases hn1 : neg q 1
    · simp only [hn1, Bool.false_eq_true, ↓reduceIte] at h_t_nv_3
      have hne := h_t_nv_3.2.2.2.2.2.2.1 rfl
      rw [hv_drop1] at hne
      cases hx1 : x (var q 1) <;> cases hhb : hb nv (b0 + 3) <;> simp_all
    · simp only [hn1, ↓reduceIte] at h_t_nv_3
      have heq := h_t_nv_3.2.2.1 rfl
      rw [hv_drop1] at heq
      cases hx1 : x (var q 1) <;> cases hhb : hb nv (b0 + 3) <;> simp_all
  have h_t_nv_2 := hok nv (b0 + 2) (by omega) (by omega)
  have hT_nv_2 : tileT nv nc var neg nv (b0 + 2) = 6 := by
    unfold tileT
    simp only [show ¬ (b0 + 2 < nv) by omega, show ¬ (nv < nv) by omega, hq2_mod, or_true, ↓reduceIte]
  have hL1_in : vb (nv + 1) (b0 + 2) = !(x (var q 1) != neg q 1) := by
    rw [hT_nv_2] at h_t_nv_2
    exact (h_t_nv_2.2.2.2.2.2.1 rfl).symm.trans hL1_hb
  have h_t_nv2_1 := hok (nv + 2) (b0 + 1) (by omega) (by omega)
  have hT_nv2_1 : tileT nv nc var neg (nv + 2) (b0 + 1) = 6 := by
    unfold tileT
    simp only [show ¬ (b0 + 1 < nv) by omega, show ¬ (nv + 2 < nv) by omega,
      show nv + 2 ≠ nv by omega, show nv + 2 ≠ nv + 1 by omega, hq1_mod, ↓reduceIte]
  have hL2_hb : hb (nv + 2) (b0 + 2) = x (var q 2) := by
    rw [hT_nv2_1] at h_t_nv2_1
    exact (h_t_nv2_1.2.2.2.2.2.1 rfl).trans hv_lift2
  have h_t_nv2_2 := hok (nv + 2) (b0 + 2) (by omega) (by omega)
  have hT_nv2_2 : tileT nv nc var neg (nv + 2) (b0 + 2) = if neg q 2 = true then 7 else 3 := by
    unfold tileT
    simp only [show ¬ (b0 + 2 < nv) by omega, show ¬ (nv + 2 < nv) by omega,
      show nv + 2 ≠ nv by omega, show nv + 2 ≠ nv + 1 by omega, hq2_mod, hq2_div,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hL2_in : vb (nv + 2) (b0 + 2) = (x (var q 2) != neg q 2) := by
    rw [hT_nv2_2] at h_t_nv2_2
    cases hn2 : neg q 2
    · simp only [hn2, Bool.false_eq_true, ↓reduceIte] at h_t_nv2_2
      have heq := h_t_nv2_2.2.2.1 rfl
      rw [hL2_hb] at heq
      cases hx2 : x (var q 2) <;> cases hvb : vb (nv + 2) (b0 + 2) <;> simp_all
    · simp only [hn2, ↓reduceIte] at h_t_nv2_2
      have hne := h_t_nv2_2.2.2.2.2.2.2.1 rfl
      rw [hL2_hb] at hne
      cases hx2 : x (var q 2) <;> cases hvb : vb (nv + 2) (b0 + 2) <;> simp_all
  have h_t_nv1_2 := hok (nv + 1) (b0 + 2) (by omega) (by omega)
  have hT_nv1_2 : tileT nv nc var neg (nv + 1) (b0 + 2) = 12 := by
    unfold tileT
    simp only [show ¬ (b0 + 2 < nv) by omega, show ¬ (nv + 1 < nv) by omega,
      show nv + 1 ≠ nv by omega, hq2_mod, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  rw [hT_nv1_2] at h_t_nv1_2
  have hnae := (h_t_nv1_2.2.2.2.2.2.2.2.2.2.2 rfl).2
  rw [hL0_in, hL1_in, hL2_in] at hnae
  exact (nae_equiv _ _ _).mp hnae

private def mkHb (nv : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool) (a b : ℕ) : Bool :=
  if a < nv then x a
  else if a = nv then
    if b < nv then false
    else if (b - nv) % 4 = 1 then x (var ((b - nv) / 4) 0) != neg ((b - nv) / 4) 0
    else if (b - nv) % 4 = 3 then !(x (var ((b - nv) / 4) 1) != neg ((b - nv) / 4) 1)
    else false
  else if a = nv + 1 then
    if b < nv then false
    else if (b - nv) % 4 = 0 then false
    else x (var ((b - nv) / 4) 0) != neg ((b - nv) / 4) 0
  else if a = nv + 2 then
    if b < nv then false
    else if (b - nv) % 4 = 2 then x (var ((b - nv) / 4) 2)
    else false
  else x (2 * nv + 2 - a)

private def mkVb (nv : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool) (a b : ℕ) : Bool :=
  if b < nv then x b
  else if (b - nv) % 4 = 0 then x (var ((b - nv) / 4) 0) != neg ((b - nv) / 4) 0
  else if (b - nv) % 4 = 1 then
    if a ≤ nv then x (var ((b - nv) / 4) 0) else x (var ((b - nv) / 4) 2)
  else if (b - nv) % 4 = 2 then
    if a ≤ nv + 1 then !(x (var ((b - nv) / 4) 1) != neg ((b - nv) / 4) 1)
    else x (var ((b - nv) / 4) 2) != neg ((b - nv) / 4) 2
  else x (var ((b - nv) / 4) 1)

private lemma bwd_left (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (a b : ℕ) (ha : a < 2 * nv + 3) (hbnv : b < nv) :
    relS' (tileT nv nc var neg a b)
      (mkHb nv var neg x a b) (mkHb nv var neg x a (b + 1))
      (mkVb nv var neg x a b) (mkVb nv var neg x (a + 1) b) := by
  unfold tileT
  simp only [hbnv, ↓reduceIte]
  by_cases hab : a = b
  · subst a; simp only [↓reduceIte]; apply hrel6
    simp only [mkHb, mkVb, hbnv, ↓reduceIte]
  · simp only [hab, ↓reduceIte]
    by_cases hsum : a + b = 2 * nv + 2
    · simp only [hsum, ↓reduceIte]; apply hrel5
      simp only [mkHb, mkVb, hbnv, show ¬ (a < nv) by omega, show a ≠ nv by omega,
        show a ≠ nv + 1 by omega, show a ≠ nv + 2 by omega, ↓reduceIte]
      congr 1; omega
    · simp only [hsum, ↓reduceIte]
      by_cases hmid : b < a ∧ a + b < 2 * nv + 2
      · simp only [hmid, ↓reduceIte]; apply hrel2
        simp only [mkVb, hbnv, ↓reduceIte]
      · simp only [hmid, ↓reduceIte]
        by_cases hlast : b + 1 = nv + 4 * nc
        · simp only [hlast, ↓reduceIte]; exact hrel10 _ _ _ _
        · simp only [hlast, ↓reduceIte]; apply hrel1
          by_cases hanv : a < nv
          · simp only [mkHb, hanv, ↓reduceIte]
          · simp only [mkHb, hanv, show a ≠ nv by omega, show a ≠ nv + 1 by omega,
              show a ≠ nv + 2 by omega, ↓reduceIte]

private lemma bwd_right_top (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (a b : ℕ) (hbnv : ¬ b < nv) (hanv : a < nv) :
    relS' (tileT nv nc var neg a b)
      (mkHb nv var neg x a b) (mkHb nv var neg x a (b + 1))
      (mkVb nv var neg x a b) (mkVb nv var neg x (a + 1) b) := by
  unfold tileT
  simp only [hbnv, hanv, ↓reduceIte]
  by_cases hr : (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3
  · simp only [hr, ↓reduceIte]
    by_cases heq : var ((b - nv) / 4) ((b - nv) % 4 / 2) = a
    · simp only [heq, ↓reduceIte]
      have hvb_eq : x a = mkVb nv var neg x (a + 1) b := by
        simp only [mkVb, hbnv, ↓reduceIte]
        rcases hr with hr1 | hr3
        · simp only [hr1, show (1 : ℕ) ≠ 0 by omega, show a + 1 ≤ nv by omega, ↓reduceIte]
          have h0 : (b - nv) % 4 / 2 = 0 := by omega
          rw [h0] at heq; rw [heq]
        · simp only [hr3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
          have h1 : (b - nv) % 4 / 2 = 1 := by omega
          rw [h1] at heq; rw [heq]
      by_cases hlast : b + 1 = nv + 4 * nc
      · simp only [hlast, ↓reduceIte]; apply hrel4
        simp only [mkHb, hanv, ↓reduceIte]; exact hvb_eq
      · simp only [hlast, ↓reduceIte]; apply hrel8
        · simp only [mkHb, hanv, ↓reduceIte]
        · simp only [mkHb, hanv, ↓reduceIte]; exact hvb_eq
    · simp only [heq, ↓reduceIte]
      by_cases hlt : var ((b - nv) / 4) ((b - nv) % 4 / 2) < a
      · simp only [hlt, ↓reduceIte]; apply hrel11
        · simp only [mkHb, hanv, ↓reduceIte]
        · simp only [mkVb, hbnv, ↓reduceIte]
          rcases hr with hr1 | hr3
          · simp only [hr1, show (1 : ℕ) ≠ 0 by omega, show a ≤ nv by omega,
              show a + 1 ≤ nv by omega, ↓reduceIte]
          · simp only [hr3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases hlast : b + 1 = nv + 4 * nc
        · simp only [hlast, ↓reduceIte]; exact hrel10 _ _ _ _
        · simp only [hlast, ↓reduceIte]; apply hrel1; simp only [mkHb, hanv, ↓reduceIte]
  · simp only [hr, ↓reduceIte]; apply hrel1; simp only [mkHb, hanv, ↓reduceIte]

private lemma bwd_right_mid (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (hx : ∀ q : ℕ, q < nc →
      ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
         (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)))
    (a b : ℕ) (hbnv : ¬ b < nv) (hb_lt : b < nv + 4 * nc) (hmid : a = nv ∨ a = nv + 1 ∨ a = nv + 2) :
    relS' (tileT nv nc var neg a b)
      (mkHb nv var neg x a b) (mkHb nv var neg x a (b + 1))
      (mkVb nv var neg x a b) (mkVb nv var neg x (a + 1) b) := by
  have hq : (b - nv) / 4 < nc := by omega
  have hmod : (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 2 ∨ (b - nv) % 4 = 3 := by omega
  rcases hmid with ha0 | ha1 | ha2
  · subst a
    unfold tileT
    simp only [hbnv, show ¬ (nv < nv) by omega, ↓reduceIte]
    rcases hmod with hr0 | hr1 | hr2 | hr3
    · simp only [hr0, true_or, ↓reduceIte]; apply hrel6
      have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
      have hrem : (b + 1 - nv) % 4 = 1 := by omega
      simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, show ¬ (b + 1 < nv) by omega,
        hr0, hrem, hdiv, ↓reduceIte]
    · simp only [hr1, show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by omega, ↓reduceIte]
      cases hn0 : neg ((b - nv) / 4) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply hrel3
        simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, hr1,
          show (1 : ℕ) ≠ 0 by omega, le_refl, hn0, ↓reduceIte]
        cases x (var ((b - nv) / 4) 0) <;> rfl
      · simp only [↓reduceIte]; apply hrel7
        simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, hr1,
          show (1 : ℕ) ≠ 0 by omega, le_refl, hn0, ↓reduceIte]
        cases x (var ((b - nv) / 4) 0) <;> decide
    · simp only [hr2, or_true, ↓reduceIte]; apply hrel6
      have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
      have hrem : (b + 1 - nv) % 4 = 3 := by omega
      simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, show ¬ (b + 1 < nv) by omega,
        hr2, hrem, hdiv, show (3 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, le_refl, ↓reduceIte]
    · simp only [hr3, show ¬ ((3 : ℕ) = 0 ∨ (3 : ℕ) = 2) by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
      cases hn1 : neg ((b - nv) / 4) 1
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply hrel7
        simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, hr3,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hn1, ↓reduceIte]
        cases x (var ((b - nv) / 4) 1) <;> decide
      · simp only [↓reduceIte]; apply hrel3
        simp only [mkHb, mkVb, show ¬ (nv < nv) by omega, hbnv, hr3,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hn1, ↓reduceIte]
        cases x (var ((b - nv) / 4) 1) <;> rfl
  · subst a
    unfold tileT
    simp only [hbnv, show ¬ (nv + 1 < nv) by omega, show nv + 1 ≠ nv by omega, ↓reduceIte]
    rcases hmod with hr0 | hr1 | hr2 | hr3
    · simp only [hr0, ↓reduceIte]; apply hrel5
      have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
      have hrem : (b + 1 - nv) % 4 = 1 := by omega
      simp only [mkHb, mkVb, show ¬ (nv + 1 < nv) by omega, show nv + 1 ≠ nv by omega,
        hbnv, show ¬ (b + 1 < nv) by omega, hr0, hrem, hdiv, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    · simp only [hr1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; apply hrel1
      have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
      have hrem : (b + 1 - nv) % 4 = 2 := by omega
      simp only [mkHb, show ¬ (nv + 1 < nv) by omega, show nv + 1 ≠ nv by omega,
        hbnv, show ¬ (b + 1 < nv) by omega, hr1, hrem, hdiv,
        show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
    · simp only [hr2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; apply hrel12
      · have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
        have hrem : (b + 1 - nv) % 4 = 3 := by omega
        simp only [mkHb, show ¬ (nv + 1 < nv) by omega, show nv + 1 ≠ nv by omega,
          hbnv, show ¬ (b + 1 < nv) by omega, hr2, hrem, hdiv,
          show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
      · simp only [mkHb, mkVb, show ¬ (nv + 1 < nv) by omega, show nv + 1 ≠ nv by omega,
          hbnv, hr2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          le_refl, show ¬ (nv + 1 + 1 ≤ nv + 1) by omega, ↓reduceIte]
        exact (nae_equiv _ _ _).mpr (hx ((b - nv) / 4) hq)
    · simp only [hr3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact hrel10 _ _ _ _
  · subst a
    unfold tileT
    simp only [hbnv, show ¬ (nv + 2 < nv) by omega, show nv + 2 ≠ nv by omega,
      show nv + 2 ≠ nv + 1 by omega, ↓reduceIte]
    rcases hmod with hr0 | hr1 | hr2 | hr3
    · simp only [hr0, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact hrel0 _ _ _ _
    · simp only [hr1, ↓reduceIte]; apply hrel6
      have hdiv : (b + 1 - nv) / 4 = (b - nv) / 4 := by omega
      have hrem : (b + 1 - nv) % 4 = 2 := by omega
      simp only [mkHb, mkVb, show ¬ (nv + 2 < nv) by omega, show nv + 2 ≠ nv by omega,
        show nv + 2 ≠ nv + 1 by omega, hbnv, show ¬ (b + 1 < nv) by omega,
        hr1, hrem, hdiv, show (1 : ℕ) ≠ 0 by omega, show ¬ (nv + 2 + 1 ≤ nv) by omega, ↓reduceIte]
    · simp only [hr2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      cases hn2 : neg ((b - nv) / 4) 2
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply hrel3
        simp only [mkHb, mkVb, show ¬ (nv + 2 < nv) by omega, show nv + 2 ≠ nv by omega,
          show nv + 2 ≠ nv + 1 by omega, hbnv, hr2, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show ¬ (nv + 2 ≤ nv + 1) by omega, hn2, ↓reduceIte]
        cases x (var ((b - nv) / 4) 2) <;> rfl
      · simp only [↓reduceIte]; apply hrel7
        simp only [mkHb, mkVb, show ¬ (nv + 2 < nv) by omega, show nv + 2 ≠ nv by omega,
          show nv + 2 ≠ nv + 1 by omega, hbnv, hr2, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show ¬ (nv + 2 ≤ nv + 1) by omega, hn2, ↓reduceIte]
        cases x (var ((b - nv) / 4) 2) <;> decide
    · simp only [hr3, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact hrel0 _ _ _ _

private lemma bwd_right_bot (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (x : ℕ → Bool)
    (a b : ℕ) (hbnv : ¬ b < nv) (hbot : nv + 3 ≤ a) :
    relS' (tileT nv nc var neg a b)
      (mkHb nv var neg x a b) (mkHb nv var neg x a (b + 1))
      (mkVb nv var neg x a b) (mkVb nv var neg x (a + 1) b) := by
  have hne : ¬ (a < nv) ∧ a ≠ nv ∧ a ≠ nv + 1 ∧ a ≠ nv + 2 := by omega
  unfold tileT
  simp only [hbnv, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
  by_cases hr1 : (b - nv) % 4 = 1
  · simp only [hr1, ↓reduceIte]
    by_cases heq : var ((b - nv) / 4) 2 + a = 2 * nv + 2
    · simp only [heq, ↓reduceIte]; apply hrel9
      · simp only [mkHb, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
      · simp only [mkHb, mkVb, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hbnv, hr1,
          show (1 : ℕ) ≠ 0 by omega, show ¬ (a ≤ nv) by omega, ↓reduceIte]
        congr 1; omega
    · simp only [heq, ↓reduceIte]
      by_cases hlt : var ((b - nv) / 4) 2 + a < 2 * nv + 2
      · simp only [hlt, ↓reduceIte]; apply hrel11
        · simp only [mkHb, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
        · simp only [mkVb, hbnv, hr1, show (1 : ℕ) ≠ 0 by omega,
            show ¬ (a ≤ nv) by omega, show ¬ (a + 1 ≤ nv) by omega, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]; apply hrel1
        simp only [mkHb, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
  · simp only [hr1, ↓reduceIte]
    by_cases hlast : b + 1 = nv + 4 * nc
    · simp only [hlast, ↓reduceIte]; exact hrel10 _ _ _ _
    · simp only [hlast, ↓reduceIte]; apply hrel1
      simp only [mkHb, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]

end P25627_aux

private lemma thm_25627 : ∀ (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool),
  (∀ q k : ℕ, q < nc → k < 3 → var q k < nv) →
  let TR : ℕ := 2 * nv + 3
  let TC : ℕ := nv + 4 * nc
  let T : ℕ → ℕ → ℕ := fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = TC then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = TC then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = TC then 10 else 1)
  let relS : ℕ → Bool → Bool → Bool → Bool → Prop := fun t pw pe pn ps =>
    (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
    (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
    (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
    (t = 11 → pw = pe ∧ pn = ps) ∧
    (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))
  ((∃ hb vb : ℕ → ℕ → Bool, ∀ a b : ℕ, a < TR → b < TC →
      relS (T a b) (hb a b) (hb a (b + 1)) (vb a b) (vb (a + 1) b)) ↔
   (∃ x : ℕ → Bool, ∀ q : ℕ, q < nc →
      ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
         (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)))) := by
  intro nv nc var neg hvar TR TC T relS
  constructor
  · rintro ⟨hb, vb, hok⟩
    exact ⟨fun v => hb v (v + 1), fun q hq =>
      P25627_aux.fwd_clause nv nc var neg hvar hb vb hok q hq⟩
  · rintro ⟨x, hx⟩
    refine ⟨P25627_aux.mkHb nv var neg x,
            P25627_aux.mkVb nv var neg x, ?_⟩
    intro a b ha hb_lt
    by_cases hbnv : b < nv
    · exact P25627_aux.bwd_left nv nc var neg x a b ha hbnv
    · by_cases hanv : a < nv
      · exact P25627_aux.bwd_right_top nv nc var neg x a b hbnv hanv
      · by_cases hmid : a = nv ∨ a = nv + 1 ∨ a = nv + 2
        · exact P25627_aux.bwd_right_mid nv nc var neg x hx a b hbnv hb_lt hmid
        · exact P25627_aux.bwd_right_bot nv nc var neg x a b hbnv (by omega)

private lemma thm_25629 : ∀ (N g : ℕ),
  let nv : ℕ := 4 * N + 1
  let nc : ℕ := 2 * N + 3 * (N * N)
  let var : ℕ → ℕ → ℕ := fun q k =>
    if q < 2 * N then
      (if q % 2 = 0 then (if k = 0 then 3 * (q / 2) else if k = 1 then 3 * (q / 2) + 1 else 3 * N + q / 2)
       else (if k = 0 then 3 * N + q / 2 else if k = 1 then 3 * (q / 2) + 2 else 4 * N))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then
      (if k = 0 then 3 * ((q - 2 * N) / 3 / N) + (q - 2 * N) % 3
       else if k = 1 then 3 * ((q - 2 * N) / 3 % N) + (q - 2 * N) % 3 else 4 * N)
    else 4 * N
  let neg : ℕ → ℕ → Bool := fun q k =>
    if q < 2 * N then (if q % 2 = 0 then false else decide (k = 0))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then decide (k < 2)
    else decide (k = 1)
  ((∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < N → v < N → PEqualNP.UniformTemplate.adj g u v = true → c u ≠ c v) ↔
   (∃ x : ℕ → Bool, ∀ q : ℕ, q < nc →
      ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
         (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)))) := by
  intro N g nv nc var neg
  constructor
  · rintro ⟨c, hc⟩
    let x : ℕ → Bool := fun i =>
      if i < 3 * N then decide ((c (i / 3)).val = i % 3)
      else if i < 4 * N then decide ((c (i - 3 * N)).val = 2)
      else false
    have hx_var : ∀ u k, u < N → k < 3 → x (3 * u + k) = decide ((c u).val = k) := by
      intro u k hu hk
      dsimp only [x]
      rw [if_pos (by omega)]
      have h1 : (3 * u + k) / 3 = u := by omega
      have h2 : (3 * u + k) % 3 = k := by omega
      rw [h1, h2]
    have hx_aux : ∀ u, u < N → x (3 * N + u) = decide ((c u).val = 2) := by
      intro u hu
      dsimp only [x]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    have hx_const : x (4 * N) = false := by
      dsimp only [x]
      rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨x, ?_⟩
    intro q hq
    by_cases hq1 : q < 2 * N
    · have hu : q / 2 < N := by omega
      by_cases hev : q % 2 = 0
      · have hv0 : var q 0 = 3 * (q / 2) := by dsimp only [var]; rw [if_pos hq1, if_pos hev, if_pos rfl]
        have hv1 : var q 1 = 3 * (q / 2) + 1 := by dsimp only [var]; rw [if_pos hq1, if_pos hev, if_neg (by decide), if_pos rfl]
        have hv2 : var q 2 = 3 * N + q / 2 := by dsimp only [var]; rw [if_pos hq1, if_pos hev, if_neg (by decide), if_neg (by decide)]
        have hn0 : neg q 0 = false := by dsimp only [neg]; rw [if_pos hq1, if_pos hev]
        have hn1 : neg q 1 = false := by dsimp only [neg]; rw [if_pos hq1, if_pos hev]
        have hn2 : neg q 2 = false := by dsimp only [neg]; rw [if_pos hq1, if_pos hev]
        rw [hv0, hv1, hv2, hn0, hn1, hn2]
        have h0 : x (3 * (q / 2)) = decide ((c (q / 2)).val = 0) := by
          simpa using hx_var (q / 2) 0 hu (by decide)
        rw [h0, hx_var (q / 2) 1 hu (by decide), hx_aux (q / 2) hu]
        have hv := (c (q / 2)).isLt
        generalize (c (q / 2)).val = cv at hv ⊢
        interval_cases cv <;> decide
      · have hv0 : var q 0 = 3 * N + q / 2 := by dsimp only [var]; rw [if_pos hq1, if_neg hev, if_pos rfl]
        have hv1 : var q 1 = 3 * (q / 2) + 2 := by dsimp only [var]; rw [if_pos hq1, if_neg hev, if_neg (by decide), if_pos rfl]
        have hv2 : var q 2 = 4 * N := by dsimp only [var]; rw [if_pos hq1, if_neg hev, if_neg (by decide), if_neg (by decide)]
        have hn0 : neg q 0 = true := by dsimp only [neg]; rw [if_pos hq1, if_neg hev]; decide
        have hn1 : neg q 1 = false := by dsimp only [neg]; rw [if_pos hq1, if_neg hev]; decide
        have hn2 : neg q 2 = false := by dsimp only [neg]; rw [if_pos hq1, if_neg hev]; decide
        rw [hv0, hv1, hv2, hn0, hn1, hn2, hx_aux (q / 2) hu, hx_var (q / 2) 2 hu (by decide), hx_const]
        have hv := (c (q / 2)).isLt
        generalize (c (q / 2)).val = cv at hv ⊢
        interval_cases cv <;> decide
    · set r := q - 2 * N
      set u := r / 3 / N
      set v := r / 3 % N
      set k := r % 3
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        dsimp only [nc] at hq
        rw [hN0] at hq hq1; omega
      have hu : u < N := by
        dsimp only [u, r, nc] at hq hq1 ⊢
        have hr : q - 2 * N < 3 * (N * N) := by omega
        have h3 : (q - 2 * N) / 3 < N * N := by omega
        exact (Nat.div_lt_iff_lt_mul hNpos).mpr h3
      have hv : v < N := Nat.mod_lt _ hNpos
      have hk : k < 3 := Nat.mod_lt _ (by decide)
      by_cases hadj : PEqualNP.UniformTemplate.adj g u v = true
      · have hv0 : var q 0 = 3 * u + k := by dsimp only [var]; rw [if_neg hq1, if_pos hadj, if_pos rfl]
        have hv1 : var q 1 = 3 * v + k := by dsimp only [var]; rw [if_neg hq1, if_pos hadj, if_neg (by decide), if_pos rfl]
        have hv2 : var q 2 = 4 * N := by dsimp only [var]; rw [if_neg hq1, if_pos hadj, if_neg (by decide), if_neg (by decide)]
        have hn0 : neg q 0 = true := by dsimp only [neg]; rw [if_neg hq1, if_pos hadj]; decide
        have hn1 : neg q 1 = true := by dsimp only [neg]; rw [if_neg hq1, if_pos hadj]; decide
        have hn2 : neg q 2 = false := by dsimp only [neg]; rw [if_neg hq1, if_pos hadj]; decide
        rw [hv0, hv1, hv2, hn0, hn1, hn2, hx_var u k hu hk, hx_var v k hv hk, hx_const]
        have hne := hc u v hu hv hadj
        have hnotboth : ¬ ((c u).val = k ∧ (c v).val = k) := by
          rintro ⟨h1, h2⟩; exact hne (Fin.ext (h1.trans h2.symm))
        by_cases h1 : (c u).val = k <;> by_cases h2 : (c v).val = k <;> simp_all
      · have hv0 : var q 0 = 4 * N := by dsimp only [var]; rw [if_neg hq1, if_neg hadj]
        have hv1 : var q 1 = 4 * N := by dsimp only [var]; rw [if_neg hq1, if_neg hadj]
        have hv2 : var q 2 = 4 * N := by dsimp only [var]; rw [if_neg hq1, if_neg hadj]
        have hn0 : neg q 0 = false := by dsimp only [neg]; rw [if_neg hq1, if_neg hadj]; decide
        have hn1 : neg q 1 = true := by dsimp only [neg]; rw [if_neg hq1, if_neg hadj]; decide
        have hn2 : neg q 2 = false := by dsimp only [neg]; rw [if_neg hq1, if_neg hadj]; decide
        rw [hv0, hv1, hv2, hn0, hn1, hn2, hx_const]
        decide
  · rintro ⟨x0, hx0⟩
    let x : ℕ → Bool := fun i => if x0 (4 * N) = true then !(x0 i) else x0 i
    have hx_const : x (4 * N) = false := by
      dsimp only [x]; cases h : x0 (4 * N) <;> simp
    have hx : ∀ q < nc, ¬ ((x (var q 0) != neg q 0) = (x (var q 1) != neg q 1) ∧
        (x (var q 1) != neg q 1) = (x (var q 2) != neg q 2)) := by
      intro q hq
      have h0 := hx0 q hq
      dsimp only [x]
      cases h4 : x0 (4 * N)
      · simpa using h0
      · simp only [↓reduceIte]
        have hflip : ∀ a0 a1 a2 n0 n1 n2 : Bool,
            ¬ ((a0 != n0) = (a1 != n1) ∧ (a1 != n1) = (a2 != n2)) →
            ¬ (((!a0) != n0) = ((!a1) != n1) ∧ ((!a1) != n1) = ((!a2) != n2)) := by decide
        exact hflip _ _ _ _ _ _ h0
    have hhas : ∀ u < N, x (3 * u) = true ∨ x (3 * u + 1) = true ∨ x (3 * u + 2) = true := by
      intro u hu
      have h1 := hx (2 * u) (by dsimp only [nc]; omega)
      have h2 := hx (2 * u + 1) (by dsimp only [nc]; omega)
      have hv0a : var (2 * u) 0 = 3 * u := by
        dsimp only [var]; rw [if_pos (by omega), if_pos (by omega), if_pos rfl, show 2 * u / 2 = u by omega]
      have hv1a : var (2 * u) 1 = 3 * u + 1 := by
        dsimp only [var]; rw [if_pos (by omega), if_pos (by omega), if_neg (by decide), if_pos rfl, show 2 * u / 2 = u by omega]
      have hv2a : var (2 * u) 2 = 3 * N + u := by
        dsimp only [var]; rw [if_pos (by omega), if_pos (by omega), if_neg (by decide), if_neg (by decide), show 2 * u / 2 = u by omega]
      have hn0a : neg (2 * u) 0 = false := by dsimp only [neg]; rw [if_pos (by omega), if_pos (by omega)]
      have hn1a : neg (2 * u) 1 = false := by dsimp only [neg]; rw [if_pos (by omega), if_pos (by omega)]
      have hn2a : neg (2 * u) 2 = false := by dsimp only [neg]; rw [if_pos (by omega), if_pos (by omega)]
      have hv0b : var (2 * u + 1) 0 = 3 * N + u := by
        dsimp only [var]; rw [if_pos (by omega), if_neg (by omega), if_pos rfl, show (2 * u + 1) / 2 = u by omega]
      have hv1b : var (2 * u + 1) 1 = 3 * u + 2 := by
        dsimp only [var]; rw [if_pos (by omega), if_neg (by omega), if_neg (by decide), if_pos rfl, show (2 * u + 1) / 2 = u by omega]
      have hv2b : var (2 * u + 1) 2 = 4 * N := by
        dsimp only [var]; rw [if_pos (by omega), if_neg (by omega), if_neg (by decide), if_neg (by decide)]
      have hn0b : neg (2 * u + 1) 0 = true := by dsimp only [neg]; rw [if_pos (by omega), if_neg (by omega)]; decide
      have hn1b : neg (2 * u + 1) 1 = false := by dsimp only [neg]; rw [if_pos (by omega), if_neg (by omega)]; decide
      have hn2b : neg (2 * u + 1) 2 = false := by dsimp only [neg]; rw [if_pos (by omega), if_neg (by omega)]; decide
      rw [hv0a, hv1a, hv2a, hn0a, hn1a, hn2a] at h1
      rw [hv0b, hv1b, hv2b, hn0b, hn1b, hn2b, hx_const] at h2
      have h3 : ∀ a b c d : Bool,
          ¬ ((a != false) = (b != false) ∧ (b != false) = (d != false)) →
          ¬ ((d != true) = (c != false) ∧ (c != false) = (false != false)) →
          a = true ∨ b = true ∨ c = true := by decide
      exact h3 _ _ _ _ h1 h2
    let c : ℕ → Fin 3 := fun u => if x (3 * u) = true then 0 else if x (3 * u + 1) = true then 1 else 2
    have hc_true : ∀ u < N, x (3 * u + (c u).val) = true := by
      intro u hu
      rcases hhas u hu with h0 | h1 | h2
      · dsimp only [c]; rw [if_pos h0]; simpa using h0
      · dsimp only [c]; split_ifs with h0
        · simpa using h0
        · exact h1
      · dsimp only [c]; split_ifs with h0 h1'
        · simpa using h0
        · exact h1'
        · exact h2
    refine ⟨c, ?_⟩
    intro u v hu hv hadj heq
    set k := (c u).val
    have hk : k < 3 := (c u).isLt
    have hxu : x (3 * u + k) = true := hc_true u hu
    have hxv : x (3 * v + k) = true := by
      have := hc_true v hv
      rw [← heq] at this; exact this
    let q := 2 * N + 3 * (u * N + v) + k
    have hq_lt : q < nc := by
      dsimp only [q, nc]
      have h1 : (u + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hq_ge : ¬ (q < 2 * N) := by dsimp only [q]; omega
    have hNpos : 0 < N := by omega
    have hsub : q - 2 * N = 3 * (u * N + v) + k := by dsimp only [q]; omega
    have hdiv3 : (q - 2 * N) / 3 = u * N + v := by rw [hsub]; omega
    have hmod3 : (q - 2 * N) % 3 = k := by rw [hsub]; omega
    have hdivN : (q - 2 * N) / 3 / N = u := by
      rw [hdiv3, Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmodN : (q - 2 * N) / 3 % N = v := by
      rw [hdiv3, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    have hcl := hx q hq_lt
    have hv0 : var q 0 = 3 * u + k := by dsimp only [var]; rw [if_neg hq_ge, hdivN, hmodN, hmod3, if_pos hadj, if_pos rfl]
    have hv1 : var q 1 = 3 * v + k := by dsimp only [var]; rw [if_neg hq_ge, hdivN, hmodN, hmod3, if_pos hadj, if_neg (by decide), if_pos rfl]
    have hv2 : var q 2 = 4 * N := by dsimp only [var]; rw [if_neg hq_ge, hdivN, hmodN, if_pos hadj, if_neg (by decide), if_neg (by decide)]
    have hn0 : neg q 0 = true := by dsimp only [neg]; rw [if_neg hq_ge, hdivN, hmodN, if_pos hadj]; decide
    have hn1 : neg q 1 = true := by dsimp only [neg]; rw [if_neg hq_ge, hdivN, hmodN, if_pos hadj]; decide
    have hn2 : neg q 2 = false := by dsimp only [neg]; rw [if_neg hq_ge, hdivN, hmodN, if_pos hadj]; decide
    rw [hv0, hv1, hv2, hn0, hn1, hn2, hxu, hxv, hx_const] at hcl
    exact hcl (by decide)

private def t7_d (i j : ℕ) : ℕ :=
  if i = 4 ∧ j = 4 then 2
  else if (i = 4 ∧ j < 4) ∨ (j = 4 ∧ i < 4) then (if (i + j) % 2 = 0 then 1 else 2)
  else 0

private def t7_cornerTF : List (List ℕ) :=
  [[0, 1, 0, 1, 0, 2, 0],
   [1, 0, 1, 0, 2, 1, 2],
   [0, 1, 0, 1, 0, 2, 0],
   [1, 0, 1, 0, 2, 1, 2],
   [0, 1, 0, 1, 0, 2, 0],
   [1, 2, 1, 2, 1, 0, 1],
   [0, 1, 0, 1, 0, 1, 0]]

private def t7_cornerFT : List (List ℕ) :=
  [[0, 1, 0, 1, 0, 1, 0],
   [1, 0, 1, 0, 1, 2, 1],
   [0, 1, 0, 1, 0, 1, 0],
   [1, 0, 1, 0, 1, 2, 1],
   [0, 2, 0, 2, 0, 1, 0],
   [2, 1, 2, 1, 2, 0, 1],
   [0, 2, 0, 2, 0, 1, 0]]

private def t7_col (pw pe ps : Bool) (i j : ℕ) : Fin 3 :=
  if i = 5 ∧ j = 12 ∧ pe = false then 2
  else if i = 12 ∧ j = 5 ∧ ps = false then 2
  else if i < 7 ∧ j < 7 then
    let v := ((if pw then t7_cornerTF else t7_cornerFT).getD i []).getD j 0
    if v = 0 then 0 else if v = 1 then 1 else 2
  else if (i + j) % 2 = 0 then 0 else 1

private def t7_check (pw pe ps : Bool) : Bool :=
  (List.range 13).all (fun i => (List.range 12).all (fun j => t7_col pw pe ps i j != t7_col pw pe ps i (j + 1))) &&
  (List.range 12).all (fun i => (List.range 13).all (fun j => t7_col pw pe ps i j != t7_col pw pe ps (i + 1) j)) &&
  (List.range 12).all (fun i => (List.range 12).all (fun j =>
    (t7_d i j != 1 || t7_col pw pe ps i j != t7_col pw pe ps (i + 1) (j + 1)) &&
    (t7_d i j != 2 || t7_col pw pe ps i (j + 1) != t7_col pw pe ps (i + 1) j))) &&
  (List.range 13).all (fun i => (List.range 13).all (fun j =>
    (!(i == 0 || i == 12 || j == 0 || j == 12)) ||
    t7_col pw pe ps i j ==
      (if (i == 5 && j == 0 && !pw) || (i == 5 && j == 12 && !pe) ||
          (i == 0 && j == 5 && pw) || (i == 12 && j == 5 && !ps)
       then 2 else if (i + j) % 2 == 0 then 0 else 1)))

private lemma t7_check_all : ∀ pw pe ps : Bool, t7_check pw pe ps = true := by
  decide

private lemma t7_complete (e : ℕ → ℕ → Fin 3) (pw pe pn ps : Bool)
    (he : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val = t7_d i j)
    (hne : pw ≠ pn) :
    ∃ c : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < 13 → j + 1 < 13 → c i j ≠ c i (j + 1)) ∧
       (∀ i j : ℕ, i + 1 < 13 → j < 13 → c i j ≠ c (i + 1) j) ∧
       (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 →
         (e i j = 1 → c i j ≠ c (i + 1) (j + 1)) ∧
         (e i j = 2 → c i (j + 1) ≠ c (i + 1) j))) ∧
      (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        c i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pe = false) ∨
                    (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ ps = false)
                 then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  have hchk := t7_check_all pw pe ps
  unfold t7_check at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hH, hV⟩, hD⟩, hB⟩
  refine ⟨t7_col pw pe ps, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hi hj; exact hH i hi j (by omega)
  · intro i j hi hj; exact hV i (by omega) j hj
  · intro i j hi hj
    have hd := hD i (by omega) j (by omega)
    have heij := he i j (by omega) (by omega)
    constructor
    · intro h1
      have hv : t7_d i j = 1 := by rw [← heij, h1]; rfl
      rcases hd.1 with hne1 | hok
      · exact absurd hv hne1
      · exact hok
    · intro h2
      have hv : t7_d i j = 2 := by rw [← heij, h2]; rfl
      rcases hd.2 with hne2 | hok
      · exact absurd hv hne2
      · exact hok
  · intro i j hi hj hbd
    have hbij := hB i (by omega) j (by omega)
    have hbd' : ¬ (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12 → False) := fun f => f hbd
    rcases hbij with hfalse | heq
    · exfalso
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hfalse
      rcases hbd with rfl | rfl | rfl | rfl <;> simp_all
    · rw [heq]
      have hpn_iff : pw = true ↔ pn = false := by cases pw <;> cases pn <;> simp_all
      have hiff : ((((i = 5 ∧ j = 0) ∧ pw = false ∨ (i = 5 ∧ j = 12) ∧ pe = false) ∨
          (i = 0 ∧ j = 5) ∧ pw = true) ∨ (i = 12 ∧ j = 5) ∧ ps = false) ↔
          ((i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pe = false) ∨
           (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ ps = false)) := by
        constructor
        · rintro (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hpn_iff.mp h3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
          · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hpn_iff.mpr h3⟩)
          · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
      exact if_congr hiff rfl rfl

private lemma tile_le_12 (nv nc : ℕ) (var : ℕ → ℕ → ℕ) (neg : ℕ → ℕ → Bool) (a b : ℕ) :
    let TC : ℕ := nv + 4 * nc
    let T : ℕ → ℕ → ℕ := fun a b =>
      if b < nv then
        (if a = b then 6
         else if a + b = 2 * nv + 2 then 5
         else if b < a ∧ a + b < 2 * nv + 2 then 2
         else if b + 1 = TC then 10 else 1)
      else if a < nv then
        (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
           (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
            else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
            else if b + 1 = TC then 10 else 1)
         else 1)
      else if a = nv then
        (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
         else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
         else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
      else if a = nv + 1 then
        (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
      else if a = nv + 2 then
        (if (b - nv) % 4 = 1 then 6
         else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
         else 0)
      else
        (if (b - nv) % 4 = 1 then
           (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
            else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
            else 1)
         else if b + 1 = TC then 10 else 1)
    T a b ≤ 12 := by
  intro TC T; dsimp only [T]; split_ifs <;> omega

private lemma pat_on_phase (t : ℕ) (aW aE aN aS : Bool)
    (ht : t ≠ 0 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 12)
    (hW : aW = true ↔ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10))
    (hE : aE = true ↔ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9))
    (hN : aN = true ↔ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9))
    (hS : aS = true ↔ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
    (hAny : aW = true ∨ aE = true ∨ aN = true ∨ aS = true)
    (X Y : List (List ℕ)) (i j : ℕ) :
    (if t = 11 then (X.getD i []).getD j 0
     else if t = 12 then (Y.getD i []).getD j 0
     else if t = 0 then 0
     else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
     else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨
             (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
             (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨
             (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
       then (if (i + j) % 2 = 0 then 1 else 2)
     else 0) =
    (if (i = 4 ∧ j = 4 ∧ (aW = true ∨ aE = true ∨ aN = true ∨ aS = true)) ∨
        (i = 4 ∧ j < 4 ∧ aW = true) ∨ (i = 4 ∧ 4 < j ∧ aE = true) ∨
        (j = 4 ∧ i < 4 ∧ aN = true) ∨ (j = 4 ∧ 4 < i ∧ aS = true)
     then (if (i + j) % 2 = 0 then 1 else 2) else 0) := by
  simp only [ht.2.2.1, ht.2.2.2, ht.1, ht.2.1, ↓reduceIte, hAny, and_true]
  by_cases h44 : i = 4 ∧ j = 4
  · rcases h44 with ⟨rfl, rfl⟩; simp
  · simp only [h44, false_or, ↓reduceIte]
    have hW' : (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 9 ∨ t = 10) ↔ aW = true := by
      rw [hW]; constructor
      · rintro (h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd h ht.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hN' : (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 9) ↔ aN = true := by
      rw [hN]; constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd h ht.2.1
        · exact Or.inr (Or.inr (Or.inr h))
    have hE' : (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9) ↔ aE = true := hE.symm
    have hS' : (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8) ↔ aS = true := hS.symm
    refine if_congr ?_ rfl rfl
    simp only [hW', hE', hN', hS']

private lemma bool_eq_of_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma bool_ne_of_iff_not (a b : Bool) (h : ¬ (a = true ↔ b = true)) : a ≠ b := by
  cases a <;> cases b <;> simp_all

private lemma nae_of_iff (pw pn ps : Bool)
    (h : ¬ ((pw = true ↔ ¬ pn = true) ∧ (¬ pn = true ↔ ps = true))) :
    ¬ (pw = !pn ∧ !pn = ps) := by
  cases pw <;> cases pn <;> cases ps <;> simp_all

private lemma iff_of_nae (pw pn ps : Bool) (h : ¬ (pw = !pn ∧ !pn = ps)) :
    ¬ (pw = !pn ∧ !pn = ps) := h

private lemma fin3_ne_zero_of_ite (x : Fin 3) (P : Prop) [Decidable P]
    (h : x.val = if P then 1 else 2) : x ≠ 0 := by
  intro h0; rw [h0] at h; split_ifs at h <;> simp at h

private lemma fin3_ne_zero_of_val_one (x : Fin 3) (h : x.val = 1) : x ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

private lemma fin3_ne_zero_of_val_two (x : Fin 3) (h : x.val = 2) : x ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

private lemma tile_sound (t : ℕ) (ht : t ≤ 12) (e c : ℕ → ℕ → Fin 3) (pw pe pn ps : Bool)
    (X Y : List (List ℕ))
    (hX : X = [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]])
    (hY : Y = [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]])
    (he : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val =
      if t = 11 then (X.getD i []).getD j 0
      else if t = 12 then (Y.getD i []).getD j 0
      else if t = 0 then 0
      else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
      else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
              (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
        then (if (i + j) % 2 = 0 then 1 else 2)
      else 0)
    (hc : (∀ i j : ℕ, i < 13 → j + 1 < 13 → c i j ≠ c i (j + 1)) ∧
          (∀ i j : ℕ, i + 1 < 13 → j < 13 → c i j ≠ c (i + 1) j) ∧
          (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 →
            (e i j = 1 → c i j ≠ c (i + 1) (j + 1)) ∧ (e i j = 2 → c i (j + 1) ≠ c (i + 1) j)))
    (hpw : pw = true ↔ c 5 0 = c 4 0 + 1) (hpe : pe = true ↔ c 5 12 = c 4 12 + 1)
    (hpn : pn = true ↔ c 0 5 = c 0 4 + 1) (hps : ps = true ↔ c 12 5 = c 12 4 + 1) :
    (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
    (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
    (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
    (t = 11 → pw = pe ∧ pn = ps) ∧
    (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps)) := by
  have h13 := thm_25613 13 13 e c hc
  have h23 := thm_25623 13 13 e c hc
  have h_nz_row : ∀ (t0 : ℕ) (ht0 : t0 ≠ 0 ∧ t0 ≠ 11 ∧ t0 ≠ 12),
      (t = t0) →
      ∀ (k : ℕ), k < 12 →
        (k = 4 ∨ (k < 4 ∧ (t0 = 1 ∨ t0 = 3 ∨ t0 = 4 ∨ t0 = 7 ∨ t0 = 8 ∨ t0 = 9 ∨ t0 = 10)) ∨
                 (4 < k ∧ (t0 = 1 ∨ t0 = 5 ∨ t0 = 6 ∨ t0 = 8 ∨ t0 = 9))) →
        e 4 k ≠ 0 := by
    intro t0 ht0 hteq k hk hcond
    subst t
    have hv := he 4 k (by omega) hk
    simp only [ht0.2.1, ht0.2.2, ht0.1, ↓reduceIte] at hv
    by_cases h4 : k = 4
    · subst h4; simp only [and_self, ↓reduceIte] at hv
      by_cases h7 : t0 = 7 <;> simp only [h7, ↓reduceIte] at hv
      · exact fin3_ne_zero_of_val_two _ hv
      · exact fin3_ne_zero_of_val_one _ hv
    · have harm : (True ∧ k < 4 ∧ (t0 = 1 ∨ t0 = 3 ∨ t0 = 4 ∨ t0 = 7 ∨ t0 = 8 ∨ t0 = 9 ∨ t0 = 10)) ∨
                  (True ∧ 4 < k ∧ (t0 = 1 ∨ t0 = 5 ∨ t0 = 6 ∨ t0 = 8 ∨ t0 = 9)) ∨
                  (k = 4 ∧ 4 < 4 ∧ (t0 = 2 ∨ t0 = 3 ∨ t0 = 5 ∨ t0 = 7 ∨ t0 = 9)) ∨
                  (k = 4 ∧ 4 < 4 ∧ (t0 = 2 ∨ t0 = 4 ∨ t0 = 6 ∨ t0 = 8)) := by
        rcases hcond with h | h | h
        · exact absurd h h4
        · exact Or.inl ⟨trivial, h⟩
        · exact Or.inr (Or.inl ⟨trivial, h⟩)
      rw [if_neg (by omega), if_pos harm] at hv
      exact fin3_ne_zero_of_ite (e 4 k) ((4 + k) % 2 = 0) hv
  have h_nz_col : ∀ (t0 : ℕ) (ht0 : t0 ≠ 0 ∧ t0 ≠ 11 ∧ t0 ≠ 12),
      (t = t0) →
      ∀ (k : ℕ), k < 12 →
        (k = 4 ∨ (k < 4 ∧ (t0 = 2 ∨ t0 = 3 ∨ t0 = 5 ∨ t0 = 7 ∨ t0 = 9)) ∨
                 (4 < k ∧ (t0 = 2 ∨ t0 = 4 ∨ t0 = 6 ∨ t0 = 8))) →
        e k 4 ≠ 0 := by
    intro t0 ht0 hteq k hk hcond
    subst t
    have hv := he k 4 hk (by omega)
    simp only [ht0.2.1, ht0.2.2, ht0.1, ↓reduceIte] at hv
    by_cases h4 : k = 4
    · subst h4; simp only [and_self, ↓reduceIte] at hv
      by_cases h7 : t0 = 7 <;> simp only [h7, ↓reduceIte] at hv
      · exact fin3_ne_zero_of_val_two _ hv
      · exact fin3_ne_zero_of_val_one _ hv
    · have harm : (k = 4 ∧ 4 < 4 ∧ (t0 = 1 ∨ t0 = 3 ∨ t0 = 4 ∨ t0 = 7 ∨ t0 = 8 ∨ t0 = 9 ∨ t0 = 10)) ∨
                  (k = 4 ∧ 4 < 4 ∧ (t0 = 1 ∨ t0 = 5 ∨ t0 = 6 ∨ t0 = 8 ∨ t0 = 9)) ∨
                  (True ∧ k < 4 ∧ (t0 = 2 ∨ t0 = 3 ∨ t0 = 5 ∨ t0 = 7 ∨ t0 = 9)) ∨
                  (True ∧ 4 < k ∧ (t0 = 2 ∨ t0 = 4 ∨ t0 = 6 ∨ t0 = 8)) := by
        rcases hcond with h | h | h
        · exact absurd h h4
        · exact Or.inr (Or.inr (Or.inl ⟨trivial, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨trivial, h⟩))
      rw [if_neg (by omega), if_pos harm] at hv
      exact fin3_ne_zero_of_ite (e k 4) ((k + 4) % 2 = 0) hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hrow : ∀ j, 0 ≤ j → j < 12 → e 4 j ≠ 0 := fun j _ hj =>
      h_nz_row 1 (by omega) rfl j hj (by omega)
    have hiff := h13.1 4 0 12 (by omega) (by omega) (by omega) hrow
    exact bool_eq_of_iff pw pe (hpw.trans (hiff.trans hpe.symm))
  · rintro rfl
    have hcol : ∀ i, 0 ≤ i → i < 12 → e i 4 ≠ 0 := fun i _ hi =>
      h_nz_col 2 (by omega) rfl i hi (by omega)
    have hiff := h13.2 4 0 12 (by omega) (by omega) (by omega) hcol
    exact bool_eq_of_iff pn ps (hpn.trans (hiff.trans hps.symm))
  · rintro rfl
    have hrow : ∀ k, 0 ≤ k → k ≤ 4 → e 4 k ≠ 0 := fun k _ hk =>
      h_nz_row 3 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 0 ≤ k → k ≤ 4 → e k 4 ≠ 0 := fun k _ hk =>
      h_nz_col 3 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have hc23 := (h23 4 4 0 4 0 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol).2.2.mpr h44
    exact bool_eq_of_iff pw pn (hpw.trans (hc23.trans hpn.symm))
  · rintro rfl
    have hrow : ∀ k, 0 ≤ k → k ≤ 4 → e 4 k ≠ 0 := fun k _ hk =>
      h_nz_row 4 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 4 ≤ k → k ≤ 11 → e k 4 ≠ 0 := fun k hk1 hk2 =>
      h_nz_col 4 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have ⟨_, hcs, hwn⟩ := h23 4 4 4 11 0 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol
    exact bool_eq_of_iff pw ps (hpw.trans ((hwn.mpr h44).trans (hcs.trans hps.symm)))
  · rintro rfl
    have hrow : ∀ k, 4 ≤ k → k ≤ 11 → e 4 k ≠ 0 := fun k hk1 hk2 =>
      h_nz_row 5 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 0 ≤ k → k ≤ 4 → e k 4 ≠ 0 := fun k _ hk =>
      h_nz_col 5 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have ⟨hre, _, hwn⟩ := h23 4 4 0 4 4 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol
    exact bool_eq_of_iff pe pn (hpe.trans (hre.symm.trans ((hwn.mpr h44).trans hpn.symm)))
  · rintro rfl
    have hrow : ∀ k, 4 ≤ k → k ≤ 11 → e 4 k ≠ 0 := fun k hk1 hk2 =>
      h_nz_row 6 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 4 ≤ k → k ≤ 11 → e k 4 ≠ 0 := fun k hk1 hk2 =>
      h_nz_col 6 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have ⟨hre, hcs, hwn⟩ := h23 4 4 4 11 4 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol
    exact bool_eq_of_iff pe ps (hpe.trans (hre.symm.trans ((hwn.mpr h44).trans (hcs.trans hps.symm))))
  · rintro rfl
    have hrow : ∀ k, 0 ≤ k → k ≤ 4 → e 4 k ≠ 0 := fun k _ hk =>
      h_nz_row 7 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 0 ≤ k → k ≤ 4 → e k 4 ≠ 0 := fun k _ hk =>
      h_nz_col 7 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 ≠ 1 := by
      intro h1; have hv := he 4 4 (by omega) (by omega); rw [h1] at hv; simp at hv
    have hc23 := (h23 4 4 0 4 0 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol).2.2
    exact bool_ne_of_iff_not pw pn (fun h => h44 (hc23.mp (hpw.symm.trans (h.trans hpn))))
  · rintro rfl
    have hrow : ∀ k, 0 ≤ k → k ≤ 11 → e 4 k ≠ 0 := fun k _ hk =>
      h_nz_row 8 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 4 ≤ k → k ≤ 11 → e k 4 ≠ 0 := fun k hk1 hk2 =>
      h_nz_col 8 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have ⟨hre, hcs, hwn⟩ := h23 4 4 4 11 0 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol
    have h1 := bool_eq_of_iff pw pe (hpw.trans (hre.trans hpe.symm))
    have h2 := bool_eq_of_iff pw ps (hpw.trans ((hwn.mpr h44).trans (hcs.trans hps.symm)))
    exact ⟨h1, h1.symm.trans h2⟩
  · rintro rfl
    have hrow : ∀ k, 0 ≤ k → k ≤ 11 → e 4 k ≠ 0 := fun k _ hk =>
      h_nz_row 9 (by omega) rfl k (by omega) (by omega)
    have hcol : ∀ k, 0 ≤ k → k ≤ 4 → e k 4 ≠ 0 := fun k _ hk =>
      h_nz_col 9 (by omega) rfl k (by omega) (by omega)
    have h44 : e 4 4 = 1 := Fin.ext (by simpa using he 4 4 (by omega) (by omega))
    have ⟨hre, _, hwn⟩ := h23 4 4 0 4 0 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hrow hcol
    have h1 := bool_eq_of_iff pw pe (hpw.trans (hre.trans hpe.symm))
    have h2 := bool_eq_of_iff pw pn (hpw.trans ((hwn.mpr h44).trans hpn.symm))
    exact ⟨h1, h1.symm.trans h2⟩
  · rintro rfl
    have heX : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val = (X.getD i []).getD j 0 := by
      intro i j hi hj; simpa using he i j hi hj
    rw [hX] at heX
    have ⟨h1, h2⟩ := (thm_25625 e heX).1 c hc
    exact ⟨bool_eq_of_iff pw pe (hpw.trans (h1.trans hpe.symm)),
           bool_eq_of_iff pn ps (hpn.trans (h2.trans hps.symm))⟩
  · rintro rfl
    have heY : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val = (Y.getD i []).getD j 0 := by
      intro i j hi hj; simpa using he i j hi hj
    rw [hY] at heY
    have ⟨h1, h2⟩ := (thm_25615 e heY).1 c hc
    refine ⟨bool_eq_of_iff pw pe (hpw.trans (h1.trans hpe.symm)), ?_⟩
    apply nae_of_iff
    intro ⟨ha, hb⟩
    exact h2 ⟨hpw.symm.trans (ha.trans (not_congr hpn)), (not_congr hpn).symm.trans (hb.trans hps)⟩

private lemma tile_complete (t : ℕ) (ht : t ≤ 12) (e : ℕ → ℕ → Fin 3) (pw pe pn ps : Bool)
    (X Y : List (List ℕ))
    (hX : X = [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]])
    (hY : Y = [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]])
    (he : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val =
      if t = 11 then (X.getD i []).getD j 0
      else if t = 12 then (Y.getD i []).getD j 0
      else if t = 0 then 0
      else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
      else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
              (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
        then (if (i + j) % 2 = 0 then 1 else 2)
      else 0)
    (hrel : (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
      (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
      (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
      (t = 11 → pw = pe ∧ pn = ps) ∧
      (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))) :
    ∃ c : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < 13 → j + 1 < 13 → c i j ≠ c i (j + 1)) ∧
       (∀ i j : ℕ, i + 1 < 13 → j < 13 → c i j ≠ c (i + 1) j) ∧
       (∀ i j : ℕ, i + 1 < 13 → j + 1 < 13 →
         (e i j = 1 → c i j ≠ c (i + 1) (j + 1)) ∧ (e i j = 2 → c i (j + 1) ≠ c (i + 1) j))) ∧
      (∀ i j : ℕ, i ≤ 12 → j ≤ 12 → (i = 0 ∨ i = 12 ∨ j = 0 ∨ j = 12) →
        c i j = (if (i = 5 ∧ j = 0 ∧ pw = false) ∨ (i = 5 ∧ j = 12 ∧ pe = false) ∨
                    (i = 0 ∧ j = 5 ∧ pn = false) ∨ (i = 12 ∧ j = 5 ∧ ps = false)
                 then 2 else if (i + j) % 2 = 0 then 0 else 1)) := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thm_25624 12 4 false false false false pw pe pn ps false e rfl rfl (by omega) (by omega)
      (fun i j hi hj => by simpa using he i j hi hj)
      (by simp) (by simp) (by simp) (by simp)
  · exact thm_25624 12 4 true true false false pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 1 true true false false (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (fun _ => (hrel.1 rfl).symm) (by simp) (by simp)
  · exact thm_25624 12 4 false false true true pw pe pn ps pn e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 2 false false true true (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (by simp) (by simp) (fun _ => rfl) (fun _ => (hrel.2.1 rfl).symm)
  · exact thm_25624 12 4 true false true false pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 3 true false true false (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (by simp) (fun _ => (hrel.2.2.1 rfl).symm) (by simp)
  · exact thm_25624 12 4 true false false true pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 4 true false false true (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (by simp) (by simp) (fun _ => (hrel.2.2.2.1 rfl).symm)
  · exact thm_25624 12 4 false true true false pw pe pn ps pe e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 5 false true true false (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (by simp) (fun _ => rfl) (fun _ => (hrel.2.2.2.2.1 rfl).symm) (by simp)
  · exact thm_25624 12 4 false true false true pw pe pn ps pe e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 6 false true false true (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (by simp) (fun _ => rfl) (by simp) (fun _ => (hrel.2.2.2.2.2.1 rfl).symm)
  · refine t7_complete e pw pe pn ps ?_ (hrel.2.2.2.2.2.2.1 rfl)
    intro i j hi hj
    rw [he i j hi hj]
    unfold t7_d
    simp only [show (7 : ℕ) ≠ 11 by decide, show (7 : ℕ) ≠ 12 by decide, show (7 : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases h44 : i = 4 ∧ j = 4
    · simp [h44]
    · simp [h44]
  · have ⟨hwe, hes⟩ := hrel.2.2.2.2.2.2.2.1 rfl
    exact thm_25624 12 4 true true false true pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 8 true true false true (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (fun _ => hwe.symm) (by simp) (fun _ => (hwe.trans hes).symm)
  · have ⟨hwe, hen⟩ := hrel.2.2.2.2.2.2.2.2.1 rfl
    exact thm_25624 12 4 true true true false pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 9 true true true false (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (fun _ => hwe.symm) (fun _ => (hwe.trans hen).symm) (by simp)
  · exact thm_25624 12 4 true false false false pw pe pn ps pw e rfl rfl (by omega) (by omega)
      (fun i j hi hj => (he i j hi hj).trans (pat_on_phase 10 true false false false (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) X Y i j))
      (fun _ => rfl) (by simp) (by simp) (by simp)
  · have ⟨hwe, hns⟩ := hrel.2.2.2.2.2.2.2.2.2.1 rfl
    have heX : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val = (X.getD i []).getD j 0 := by
      intro i j hi hj; simpa using he i j hi hj
    rw [hX] at heX
    obtain ⟨c, hcp, hcb⟩ := (thm_25625 e heX).2 pw pn
    refine ⟨c, hcp, fun i j hi hj hbd => ?_⟩
    rw [← hwe, ← hns]; exact hcb i j hi hj hbd
  · have ⟨hwe, hnae⟩ := hrel.2.2.2.2.2.2.2.2.2.2 rfl
    have heY : ∀ i j : ℕ, i < 12 → j < 12 → (e i j).val = (Y.getD i []).getD j 0 := by
      intro i j hi hj; simpa using he i j hi hj
    rw [hY] at heY
    obtain ⟨c, hcp, hcb⟩ := (thm_25615 e heY).2 pw pn ps hnae
    refine ⟨c, hcp, fun i j hi hj hbd => ?_⟩
    rw [← hwe]; exact hcb i j hi hj hbd

end PEqualNP.Outside.L_lib_25633_aux

theorem PEqualNP.Outside.L_lib_25633 : ∀ (N g : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ N →
  let nv : ℕ := 4 * N + 1
  let nc : ℕ := 2 * N + 3 * (N * N)
  let var : ℕ → ℕ → ℕ := fun q k =>
    if q < 2 * N then
      (if q % 2 = 0 then (if k = 0 then 3 * (q / 2) else if k = 1 then 3 * (q / 2) + 1 else 3 * N + q / 2)
       else (if k = 0 then 3 * N + q / 2 else if k = 1 then 3 * (q / 2) + 2 else 4 * N))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then
      (if k = 0 then 3 * ((q - 2 * N) / 3 / N) + (q - 2 * N) % 3
       else if k = 1 then 3 * ((q - 2 * N) / 3 % N) + (q - 2 * N) % 3 else 4 * N)
    else 4 * N
  let neg : ℕ → ℕ → Bool := fun q k =>
    if q < 2 * N then (if q % 2 = 0 then false else decide (k = 0))
    else if PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true then decide (k < 2)
    else decide (k = 1)
  let TR : ℕ := 2 * nv + 3
  let TC : ℕ := nv + 4 * nc
  let T : ℕ → ℕ → ℕ := fun a b =>
    if b < nv then
      (if a = b then 6
       else if a + b = 2 * nv + 2 then 5
       else if b < a ∧ a + b < 2 * nv + 2 then 2
       else if b + 1 = TC then 10 else 1)
    else if a < nv then
      (if (b - nv) % 4 = 1 ∨ (b - nv) % 4 = 3 then
         (if var ((b - nv) / 4) ((b - nv) % 4 / 2) = a then (if b + 1 = TC then 4 else 8)
          else if var ((b - nv) / 4) ((b - nv) % 4 / 2) < a then 11
          else if b + 1 = TC then 10 else 1)
       else 1)
    else if a = nv then
      (if (b - nv) % 4 = 0 ∨ (b - nv) % 4 = 2 then 6
       else if (b - nv) % 4 = 1 then (if neg ((b - nv) / 4) 0 = true then 7 else 3)
       else (if neg ((b - nv) / 4) 1 = true then 3 else 7))
    else if a = nv + 1 then
      (if (b - nv) % 4 = 0 then 5 else if (b - nv) % 4 = 1 then 1 else if (b - nv) % 4 = 2 then 12 else 10)
    else if a = nv + 2 then
      (if (b - nv) % 4 = 1 then 6
       else if (b - nv) % 4 = 2 then (if neg ((b - nv) / 4) 2 = true then 7 else 3)
       else 0)
    else
      (if (b - nv) % 4 = 1 then
         (if var ((b - nv) / 4) 2 + a = 2 * nv + 2 then 9
          else if var ((b - nv) / 4) 2 + a < 2 * nv + 2 then 11
          else 1)
       else if b + 1 = TC then 10 else 1)
  let X : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0, 0, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let Y : List (List ℕ) := [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1, 2], [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 2, 2, 1, 0, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]]
  let pat : ℕ → ℕ → ℕ → ℕ := fun t i j =>
    if t = 11 then (X.getD i []).getD j 0
    else if t = 12 then (Y.getD i []).getD j 0
    else if t = 0 then 0
    else if i = 4 ∧ j = 4 then (if t = 7 then 2 else 1)
    else if (i = 4 ∧ j < 4 ∧ (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10)) ∨ (i = 4 ∧ 4 < j ∧ (t = 1 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9)) ∨
            (j = 4 ∧ i < 4 ∧ (t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9)) ∨ (j = 4 ∧ 4 < i ∧ (t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8))
      then (if (i + j) % 2 = 0 then 1 else 2)
    else 0
  (∀ i j : ℕ, i < 12 * TR → j < 12 * TC → (d i j).val = pat (T (i / 12) (j / 12)) (i % 12) (j % 12)) →
  let R : ℕ := 12 * TR + 1
  let C : ℕ := 12 * TC + 1
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
  PEqualNP.UniformTemplate.threeCol (R * C) m = PEqualNP.UniformTemplate.threeCol N g := by
  intro N g d m hN nv nc var neg TR TC T X Y pat hd R C hm
  let relS : ℕ → Bool → Bool → Bool → Bool → Prop := fun t pw pe pn ps =>
    (t = 1 → pw = pe) ∧ (t = 2 → pn = ps) ∧ (t = 3 → pw = pn) ∧ (t = 4 → pw = ps) ∧
    (t = 5 → pe = pn) ∧ (t = 6 → pe = ps) ∧ (t = 7 → pw ≠ pn) ∧
    (t = 8 → pw = pe ∧ pe = ps) ∧ (t = 9 → pw = pe ∧ pe = pn) ∧
    (t = 11 → pw = pe ∧ pn = ps) ∧
    (t = 12 → pw = pe ∧ ¬ (pw = !pn ∧ !pn = ps))
  have h1 := PEqualNP.Outside.L_lib_25633_aux.thm_25617 R C d m (by omega) (by omega) hm
  have h2 := PEqualNP.Outside.L_lib_25633_aux.thm_25626 12 4 TR TC pat relS T d rfl (by omega)
    (fun t e c pw pe pn ps ⟨a, b, _, _, hab⟩ he hc hpw hpe hpn hps => by
      have ht : t ≤ 12 := by rw [← hab]; exact PEqualNP.Outside.L_lib_25633_aux.tile_le_12 nv nc var neg a b
      exact PEqualNP.Outside.L_lib_25633_aux.tile_sound t ht e c pw pe pn ps X Y rfl rfl he hc hpw hpe hpn hps)
    (fun t e pw pe pn ps ⟨a, b, _, _, hab⟩ he hrel => by
      have ht : t ≤ 12 := by rw [← hab]; exact PEqualNP.Outside.L_lib_25633_aux.tile_le_12 nv nc var neg a b
      exact PEqualNP.Outside.L_lib_25633_aux.tile_complete t ht e pw pe pn ps X Y rfl rfl he hrel)
    hd
  have hvar_lt : ∀ q k : ℕ, q < nc → k < 3 → var q k < nv := by
    intro q k hq hk
    dsimp only [var, nv, nc] at hq ⊢
    by_cases hq2 : q < 2 * N
    · simp only [hq2, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hq2, ↓reduceIte]
      by_cases hadj : PEqualNP.UniformTemplate.adj g ((q - 2 * N) / 3 / N) ((q - 2 * N) / 3 % N) = true
      · simp only [hadj, ↓reduceIte]
        have hlt1 : (q - 2 * N) / 3 < N * N := by omega
        have hlt2 : (q - 2 * N) / 3 / N < N := Nat.div_lt_of_lt_mul hlt1
        have hlt3 : (q - 2 * N) / 3 % N < N := Nat.mod_lt _ (by omega)
        split_ifs <;> omega
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte]; omega
  have h3 := PEqualNP.Outside.L_lib_25633_aux.thm_25627 nv nc var neg hvar_lt
  have h4 := PEqualNP.Outside.L_lib_25633_aux.thm_25629 N g
  have h5 := PEqualNP.Outside.L_lib_25633_aux.thm_25616 N g
  exact Bool.eq_iff_iff.mpr (h1.trans (h2.trans (h3.trans (h4.symm.trans h5.symm))))
