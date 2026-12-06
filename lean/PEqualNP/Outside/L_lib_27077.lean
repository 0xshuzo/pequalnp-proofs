import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27077_aux
lemma andI {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]
lemma orL {a b : Bool} (h : a = true) : (a || b) = true := by simp [h]
lemma orR {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]
lemma dj {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) : (!(decide P && decide Q)) = true := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all
lemma impI {P : Prop} [Decidable P] {d : Bool} (h : P → d = true) : (!decide P || d) = true := by
  by_cases hP : P <;> simp [hP, h]
end PEqualNP.Outside.L_lib_27077_aux

open PEqualNP.Outside.L_lib_27077_aux in
theorem PEqualNP.Outside.L_lib_27077 : (let N : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5], [4, 6], [0, 6, 7], [1, 6], [1, 7], [1, 6, 8], [0, 1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp, hq, hstep, hdis⟩
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, (a0 && (b1 && ((!(a0 && b0)) && ((!(a1 && b1)) && ((!(a2 && b2)) && ((!(a3 && b3)) && ((!(a4 && b4)) && ((!(a5 && b5)) && ((!(a6 && b6)) && ((!(a7 && b7)) && ((!(a8 && b8)) && ((!a0 || (a2 || a5)) && ((!a1 || (a2 || (a3 || a4))) && ((!a2 || (a3 || a5)) && ((!a3 || (a4 || a6)) && ((!a4 || (a0 || (a6 || a7))) && ((!a5 || (a1 || a6)) && ((!a6 || (a1 || a7)) && ((!a7 || (a1 || (a6 || a8))) && ((!a8 || (a0 || (a1 || a2))) && ((!b0 || (b2 || b5)) && ((!b1 || (b2 || (b3 || b4))) && ((!b2 || (b3 || b5)) && ((!b3 || (b4 || b6)) && ((!b4 || (b0 || (b6 || b7))) && ((!b5 || (b1 || b6)) && ((!b6 || (b1 || b7)) && ((!b7 || (b1 || (b6 || b8))) && (!b8 || (b0 || (b1 || b2))))))))))))))))))))))))))))))) = false := by
    decide +kernel
  classical
  have hF : ((decide (∃ i, p i = 0)) && ((decide (∃ i, q i = 1)) && ((!((decide (∃ i, p i = 0)) && (decide (∃ i, q i = 0)))) && ((!((decide (∃ i, p i = 1)) && (decide (∃ i, q i = 1)))) && ((!((decide (∃ i, p i = 2)) && (decide (∃ i, q i = 2)))) && ((!((decide (∃ i, p i = 3)) && (decide (∃ i, q i = 3)))) && ((!((decide (∃ i, p i = 4)) && (decide (∃ i, q i = 4)))) && ((!((decide (∃ i, p i = 5)) && (decide (∃ i, q i = 5)))) && ((!((decide (∃ i, p i = 6)) && (decide (∃ i, q i = 6)))) && ((!((decide (∃ i, p i = 7)) && (decide (∃ i, q i = 7)))) && ((!((decide (∃ i, p i = 8)) && (decide (∃ i, q i = 8)))) && ((!(decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 2)) || (decide (∃ i, p i = 5)))) && ((!(decide (∃ i, p i = 1)) || ((decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 3)) || (decide (∃ i, p i = 4))))) && ((!(decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 3)) || (decide (∃ i, p i = 5)))) && ((!(decide (∃ i, p i = 3)) || ((decide (∃ i, p i = 4)) || (decide (∃ i, p i = 6)))) && ((!(decide (∃ i, p i = 4)) || ((decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 6)) || (decide (∃ i, p i = 7))))) && ((!(decide (∃ i, p i = 5)) || ((decide (∃ i, p i = 1)) || (decide (∃ i, p i = 6)))) && ((!(decide (∃ i, p i = 6)) || ((decide (∃ i, p i = 1)) || (decide (∃ i, p i = 7)))) && ((!(decide (∃ i, p i = 7)) || ((decide (∃ i, p i = 1)) || ((decide (∃ i, p i = 6)) || (decide (∃ i, p i = 8))))) && ((!(decide (∃ i, p i = 8)) || ((decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 1)) || (decide (∃ i, p i = 2))))) && ((!(decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 2)) || (decide (∃ i, q i = 5)))) && ((!(decide (∃ i, q i = 1)) || ((decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 3)) || (decide (∃ i, q i = 4))))) && ((!(decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 3)) || (decide (∃ i, q i = 5)))) && ((!(decide (∃ i, q i = 3)) || ((decide (∃ i, q i = 4)) || (decide (∃ i, q i = 6)))) && ((!(decide (∃ i, q i = 4)) || ((decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 6)) || (decide (∃ i, q i = 7))))) && ((!(decide (∃ i, q i = 5)) || ((decide (∃ i, q i = 1)) || (decide (∃ i, q i = 6)))) && ((!(decide (∃ i, q i = 6)) || ((decide (∃ i, q i = 1)) || (decide (∃ i, q i = 7)))) && ((!(decide (∃ i, q i = 7)) || ((decide (∃ i, q i = 1)) || ((decide (∃ i, q i = 6)) || (decide (∃ i, q i = 8))))) && (!(decide (∃ i, q i = 8)) || ((decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 1)) || (decide (∃ i, q i = 2))))))))))))))))))))))))))))))))) = true :=
    andI (decide_eq_true ⟨0, hp⟩)
    (andI (decide_eq_true ⟨0, hq⟩)
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (dj (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact hdis i j (hi.trans hj.symm)))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))
    ((impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))]))))))))))))))))))))))))))))))
  exact Bool.false_ne_true ((key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ i, p i = 8)) (decide (∃ i, q i = 0)) (decide (∃ i, q i = 1)) (decide (∃ i, q i = 2)) (decide (∃ i, q i = 3)) (decide (∃ i, q i = 4)) (decide (∃ i, q i = 5)) (decide (∃ i, q i = 6)) (decide (∃ i, q i = 7)) (decide (∃ i, q i = 8))).symm.trans hF)
