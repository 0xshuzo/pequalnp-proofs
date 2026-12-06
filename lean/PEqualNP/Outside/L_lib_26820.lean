import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26820_aux
lemma andI {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]
lemma orL {a b : Bool} (h : a = true) : (a || b) = true := by simp [h]
lemma orR {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]
lemma dj {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) : (!(decide P && decide Q)) = true := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all
lemma impI {P : Prop} [Decidable P] {d : Bool} (h : P → d = true) : (!decide P || d) = true := by
  by_cases hP : P <;> simp [hP, h]
end PEqualNP.Outside.L_lib_26820_aux

open PEqualNP.Outside.L_lib_26820_aux in
theorem PEqualNP.Outside.L_lib_26820 : (let N : List (List ℕ) := [[1, 2], [2, 3, 4, 5], [3, 4, 6], [0, 2, 4, 5, 7], [2, 3], [2, 4], [1, 3], [0, 2, 4, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp, hq, hstep, hdis⟩
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool, (a0 && (b6 && ((!(a0 && b0)) && ((!(a1 && b1)) && ((!(a2 && b2)) && ((!(a3 && b3)) && ((!(a4 && b4)) && ((!(a5 && b5)) && ((!(a6 && b6)) && ((!(a7 && b7)) && ((!a0 || (a1 || a2)) && ((!a1 || (a2 || (a3 || (a4 || a5)))) && ((!a2 || (a3 || (a4 || a6))) && ((!a3 || (a0 || (a2 || (a4 || (a5 || a7))))) && ((!a4 || (a2 || a3)) && ((!a5 || (a2 || a4)) && ((!a6 || (a1 || a3)) && ((!a7 || (a0 || (a2 || (a4 || a5)))) && ((!b0 || (b1 || b2)) && ((!b1 || (b2 || (b3 || (b4 || b5)))) && ((!b2 || (b3 || (b4 || b6))) && ((!b3 || (b0 || (b2 || (b4 || (b5 || b7))))) && ((!b4 || (b2 || b3)) && ((!b5 || (b2 || b4)) && ((!b6 || (b1 || b3)) && (!b7 || (b0 || (b2 || (b4 || b5))))))))))))))))))))))))))))) = false := by
    decide +kernel
  classical
  have hF : ((decide (∃ i, p i = 0)) && ((decide (∃ i, q i = 6)) && ((!((decide (∃ i, p i = 0)) && (decide (∃ i, q i = 0)))) && ((!((decide (∃ i, p i = 1)) && (decide (∃ i, q i = 1)))) && ((!((decide (∃ i, p i = 2)) && (decide (∃ i, q i = 2)))) && ((!((decide (∃ i, p i = 3)) && (decide (∃ i, q i = 3)))) && ((!((decide (∃ i, p i = 4)) && (decide (∃ i, q i = 4)))) && ((!((decide (∃ i, p i = 5)) && (decide (∃ i, q i = 5)))) && ((!((decide (∃ i, p i = 6)) && (decide (∃ i, q i = 6)))) && ((!((decide (∃ i, p i = 7)) && (decide (∃ i, q i = 7)))) && ((!(decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 1)) || (decide (∃ i, p i = 2)))) && ((!(decide (∃ i, p i = 1)) || ((decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 3)) || ((decide (∃ i, p i = 4)) || (decide (∃ i, p i = 5)))))) && ((!(decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 3)) || ((decide (∃ i, p i = 4)) || (decide (∃ i, p i = 6))))) && ((!(decide (∃ i, p i = 3)) || ((decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 4)) || ((decide (∃ i, p i = 5)) || (decide (∃ i, p i = 7))))))) && ((!(decide (∃ i, p i = 4)) || ((decide (∃ i, p i = 2)) || (decide (∃ i, p i = 3)))) && ((!(decide (∃ i, p i = 5)) || ((decide (∃ i, p i = 2)) || (decide (∃ i, p i = 4)))) && ((!(decide (∃ i, p i = 6)) || ((decide (∃ i, p i = 1)) || (decide (∃ i, p i = 3)))) && ((!(decide (∃ i, p i = 7)) || ((decide (∃ i, p i = 0)) || ((decide (∃ i, p i = 2)) || ((decide (∃ i, p i = 4)) || (decide (∃ i, p i = 5)))))) && ((!(decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 1)) || (decide (∃ i, q i = 2)))) && ((!(decide (∃ i, q i = 1)) || ((decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 3)) || ((decide (∃ i, q i = 4)) || (decide (∃ i, q i = 5)))))) && ((!(decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 3)) || ((decide (∃ i, q i = 4)) || (decide (∃ i, q i = 6))))) && ((!(decide (∃ i, q i = 3)) || ((decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 4)) || ((decide (∃ i, q i = 5)) || (decide (∃ i, q i = 7))))))) && ((!(decide (∃ i, q i = 4)) || ((decide (∃ i, q i = 2)) || (decide (∃ i, q i = 3)))) && ((!(decide (∃ i, q i = 5)) || ((decide (∃ i, q i = 2)) || (decide (∃ i, q i = 4)))) && ((!(decide (∃ i, q i = 6)) || ((decide (∃ i, q i = 1)) || (decide (∃ i, q i = 3)))) && (!(decide (∃ i, q i = 7)) || ((decide (∃ i, q i = 0)) || ((decide (∃ i, q i = 2)) || ((decide (∃ i, q i = 4)) || (decide (∃ i, q i = 5))))))))))))))))))))))))))))))) = true :=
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
      rcases h1 with h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩))))]))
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
      rcases h1 with h1 | h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩))))), orR (orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))))]))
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
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    (andI (impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).1
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩))))]))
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
      rcases h1 with h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩))))]))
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
      rcases h1 with h1 | h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩))))), orR (orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩)))))]))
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
      rcases h1 with h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR ((decide_eq_true ⟨i + 1, h1⟩))]))
    ((impI (by
      rintro ⟨i, hi⟩
      have h1 := (hstep i).2
      rw [hi] at h1
      simp [N] at h1
      rcases h1 with h1 | h1 | h1 | h1
      exacts [orL ((decide_eq_true ⟨i + 1, h1⟩)), orR (orL ((decide_eq_true ⟨i + 1, h1⟩))), orR (orR (orL ((decide_eq_true ⟨i + 1, h1⟩)))), orR (orR (orR ((decide_eq_true ⟨i + 1, h1⟩))))])))))))))))))))))))))))))))
  exact Bool.false_ne_true ((key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ i, q i = 0)) (decide (∃ i, q i = 1)) (decide (∃ i, q i = 2)) (decide (∃ i, q i = 3)) (decide (∃ i, q i = 4)) (decide (∃ i, q i = 5)) (decide (∃ i, q i = 6)) (decide (∃ i, q i = 7))).symm.trans hF)
