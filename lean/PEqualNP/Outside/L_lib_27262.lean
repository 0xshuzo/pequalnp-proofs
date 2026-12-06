import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27262

inductive Tr where
  | leaf : ℕ → ℕ → Tr
  | node : ℕ → Tr → Tr → Tr → Tr

def lk : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | p :: l, x => if p.1 = x then some p.2 else lk l x

theorem lk_some : ∀ (l : List (ℕ × ℕ)) (x p : ℕ), lk l x = some p → (x, p) ∈ l
  | [], x, p, h => by simp [lk] at h
  | q :: l, x, p, h => by
    unfold lk at h
    split at h
    · rename_i hq
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons.mpr (Or.inl (by rw [← hq]))
    · exact List.mem_cons.mpr (Or.inr (lk_some l x p h))

def edge (E : List (ℕ × ℕ)) (x y : ℕ) : Bool := E.any (fun e => decide (e.1 = x) && decide (e.2 = y))

def chk (E : List (ℕ × ℕ)) : Tr → List (ℕ × ℕ) → Bool
  | .leaf x y, asg => edge E x y && (match lk asg x, lk asg y with
      | some p, some q => decide (p = q)
      | _, _ => false)
  | .node v a b c, asg => chk E a ((v, 0) :: asg) && chk E b ((v, 1) :: asg) && chk E c ((v, 2) :: asg)

theorem chk_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hE : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (t : Tr) (asg : List (ℕ × ℕ)), (∀ q ∈ asg, (col q.1).val = q.2) → chk E t asg = true → False := by
  intro t
  induction t with
  | leaf x y =>
    intro asg hasg h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨he, hm⟩ := h
    simp only [edge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨e, heE, h1, h2⟩ := he
    split at hm
    · rename_i p q hp hq
      have hx := hasg _ (lk_some asg x p hp)
      have hy := hasg _ (lk_some asg y q hq)
      simp only [decide_eq_true_eq] at hm
      apply hE e heE
      apply Fin.ext
      rw [h1, h2]
      simp only at hx hy
      omega
    · simp at hm
  | node v a b c iha ihb ihc =>
    intro asg hasg h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    have hv := (col v).isLt
    rcases (by omega : (col v).val = 0 ∨ (col v).val = 1 ∨ (col v).val = 2) with h0 | h0 | h0
    · refine iha ((v, 0) :: asg) ?_ ha
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h0
      · exact hasg q hq
    · refine ihb ((v, 1) :: asg) ?_ hb
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h0
      · exact hasg q hq
    · refine ihc ((v, 2) :: asg) ?_ hc
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h0
      · exact hasg q hq

def Ed : List (ℕ × ℕ) := [(0, 3), (0, 6), (0, 10), (0, 13), (1, 4), (1, 9), (1, 14), (2, 11), (2, 13), (2, 20), (3, 6), (3, 10), (3, 20), (4, 7), (4, 8), (4, 17), (4, 18), (4, 19), (4, 22), (5, 7), (5, 11), (5, 12), (5, 16), (6, 13), (6, 20), (7, 15), (8, 15), (8, 21), (9, 15), (9, 17), (9, 21), (10, 18), (10, 23), (11, 23), (12, 14), (12, 19), (12, 22), (13, 23), (14, 18), (14, 21), (15, 16), (16, 17), (16, 19), (18, 20), (21, 22)]

def T0 : Tr := (.node 6 (.leaf 0 6) (.leaf 3 6) (.node 10 (.leaf 0 10) (.leaf 3 10) (.node 13 (.leaf 0 13) (.node 20 (.node 2 (.leaf 2 20) (.leaf 2 13) (.node 18 (.leaf 18 20) (.node 23 (.node 11 (.leaf 11 23) (.node 1 (.node 4 (.leaf 1 4) (.leaf 4 18) (.node 14 (.leaf 1 14) (.leaf 14 18) (.node 15 (.node 7 (.leaf 7 15) (.node 8 (.leaf 8 15) (.node 21 (.node 22 (.leaf 21 22) (.node 12 (.node 5 (.leaf 5 12) (.leaf 5 7) (.node 16 (.leaf 15 16) (.node 17 (.node 19 (.leaf 12 19) (.leaf 16 19) (.leaf 4 19)) (.leaf 16 17) (.leaf 4 17)) (.leaf 5 16))) (.leaf 12 22) (.leaf 12 14)) (.leaf 4 22)) (.leaf 8 21) (.leaf 14 21)) (.leaf 4 8)) (.leaf 4 7)) (.node 7 (.node 5 (.leaf 5 7) (.leaf 5 11) (.node 8 (.node 9 (.leaf 1 9) (.leaf 9 15) (.node 16 (.node 17 (.leaf 16 17) (.node 19 (.leaf 16 19) (.node 12 (.node 21 (.leaf 8 21) (.node 22 (.leaf 12 22) (.leaf 21 22) (.leaf 4 22)) (.leaf 9 21)) (.leaf 12 19) (.leaf 5 12)) (.leaf 4 19)) (.leaf 4 17)) (.leaf 15 16) (.leaf 5 16))) (.leaf 8 15) (.leaf 4 8))) (.leaf 7 15) (.leaf 4 7)) (.node 9 (.leaf 1 9) (.node 17 (.node 16 (.leaf 16 17) (.node 19 (.node 12 (.leaf 12 19) (.node 21 (.node 8 (.leaf 8 21) (.node 22 (.leaf 21 22) (.leaf 12 22) (.leaf 4 22)) (.leaf 4 8)) (.leaf 9 21) (.leaf 14 21)) (.leaf 12 14)) (.leaf 16 19) (.leaf 4 19)) (.leaf 15 16)) (.leaf 9 17) (.leaf 4 17)) (.leaf 9 15))))) (.node 7 (.node 4 (.leaf 4 7) (.leaf 1 4) (.node 5 (.leaf 5 7) (.leaf 5 11) (.node 21 (.node 8 (.leaf 8 21) (.node 9 (.leaf 9 21) (.leaf 1 9) (.node 14 (.leaf 14 21) (.leaf 1 14) (.node 15 (.leaf 7 15) (.leaf 8 15) (.leaf 9 15)))) (.leaf 4 8)) (.node 8 (.node 22 (.node 12 (.leaf 12 22) (.node 19 (.node 16 (.leaf 16 19) (.node 15 (.leaf 7 15) (.leaf 15 16) (.node 9 (.node 17 (.leaf 9 17) (.leaf 16 17) (.leaf 4 17)) (.leaf 1 9) (.leaf 9 15))) (.leaf 5 16)) (.leaf 12 19) (.leaf 4 19)) (.leaf 5 12)) (.leaf 21 22) (.leaf 4 22)) (.leaf 8 21) (.leaf 4 8)) (.node 9 (.node 14 (.node 12 (.leaf 12 14) (.node 17 (.leaf 9 17) (.node 16 (.node 19 (.leaf 16 19) (.leaf 12 19) (.leaf 4 19)) (.leaf 16 17) (.leaf 5 16)) (.leaf 4 17)) (.leaf 5 12)) (.leaf 1 14) (.leaf 14 21)) (.leaf 1 9) (.leaf 9 21))))) (.node 8 (.node 4 (.leaf 4 8) (.leaf 1 4) (.node 15 (.leaf 8 15) (.leaf 7 15) (.node 9 (.node 17 (.leaf 9 17) (.node 16 (.node 5 (.leaf 5 16) (.leaf 5 7) (.node 19 (.leaf 16 19) (.node 12 (.node 14 (.leaf 12 14) (.leaf 1 14) (.node 21 (.leaf 8 21) (.node 22 (.leaf 12 22) (.leaf 21 22) (.leaf 4 22)) (.leaf 14 21))) (.leaf 12 19) (.leaf 5 12)) (.leaf 4 19))) (.leaf 16 17) (.leaf 15 16)) (.leaf 4 17)) (.leaf 1 9) (.leaf 9 15)))) (.node 12 (.node 5 (.leaf 5 12) (.leaf 5 7) (.node 14 (.leaf 12 14) (.leaf 1 14) (.node 21 (.node 9 (.leaf 9 21) (.leaf 1 9) (.node 15 (.node 16 (.leaf 15 16) (.node 17 (.node 4 (.leaf 4 17) (.leaf 1 4) (.node 19 (.leaf 12 19) (.leaf 16 19) (.leaf 4 19))) (.leaf 16 17) (.leaf 9 17)) (.leaf 5 16)) (.leaf 7 15) (.leaf 9 15))) (.leaf 8 21) (.leaf 14 21)))) (.node 4 (.node 19 (.leaf 4 19) (.leaf 12 19) (.node 22 (.leaf 4 22) (.leaf 12 22) (.node 21 (.node 9 (.leaf 9 21) (.leaf 1 9) (.node 14 (.leaf 14 21) (.leaf 1 14) (.node 15 (.node 16 (.leaf 15 16) (.node 17 (.leaf 4 17) (.leaf 16 17) (.leaf 9 17)) (.leaf 16 19)) (.leaf 7 15) (.leaf 9 15)))) (.leaf 8 21) (.leaf 21 22)))) (.leaf 1 4) (.node 19 (.node 22 (.node 21 (.leaf 21 22) (.leaf 8 21) (.node 9 (.node 14 (.node 15 (.leaf 9 15) (.leaf 7 15) (.node 16 (.leaf 16 19) (.node 17 (.leaf 9 17) (.leaf 16 17) (.leaf 4 17)) (.leaf 15 16))) (.leaf 1 14) (.leaf 14 21)) (.leaf 1 9) (.leaf 9 21))) (.leaf 12 22) (.leaf 4 22)) (.leaf 12 19) (.leaf 4 19))) (.node 5 (.node 14 (.node 21 (.leaf 14 21) (.leaf 8 21) (.node 9 (.node 15 (.leaf 9 15) (.leaf 7 15) (.node 16 (.leaf 5 16) (.node 17 (.leaf 9 17) (.leaf 16 17) (.node 4 (.node 19 (.leaf 4 19) (.leaf 16 19) (.leaf 12 19)) (.leaf 1 4) (.leaf 4 17))) (.leaf 15 16))) (.leaf 1 9) (.leaf 9 21))) (.leaf 1 14) (.leaf 12 14)) (.leaf 5 7) (.leaf 5 12))) (.node 4 (.node 15 (.node 9 (.leaf 9 15) (.leaf 1 9) (.node 17 (.leaf 4 17) (.node 16 (.leaf 15 16) (.leaf 16 17) (.node 5 (.node 19 (.leaf 4 19) (.node 12 (.leaf 5 12) (.leaf 12 19) (.node 14 (.node 21 (.leaf 14 21) (.node 22 (.leaf 4 22) (.leaf 21 22) (.leaf 12 22)) (.leaf 8 21)) (.leaf 1 14) (.leaf 12 14))) (.leaf 16 19)) (.leaf 5 7) (.leaf 5 16))) (.leaf 9 17))) (.leaf 7 15) (.leaf 8 15)) (.leaf 1 4) (.leaf 4 8))) (.node 4 (.node 5 (.node 21 (.node 9 (.leaf 9 21) (.leaf 1 9) (.node 14 (.leaf 14 21) (.leaf 1 14) (.node 12 (.leaf 5 12) (.node 17 (.leaf 4 17) (.node 16 (.leaf 5 16) (.leaf 16 17) (.node 19 (.leaf 4 19) (.leaf 12 19) (.leaf 16 19))) (.leaf 9 17)) (.leaf 12 14)))) (.node 8 (.leaf 4 8) (.leaf 8 21) (.node 22 (.leaf 4 22) (.leaf 21 22) (.node 12 (.leaf 5 12) (.node 19 (.leaf 4 19) (.leaf 12 19) (.node 16 (.leaf 5 16) (.node 15 (.node 9 (.leaf 9 15) (.leaf 1 9) (.node 17 (.leaf 4 17) (.leaf 16 17) (.leaf 9 17))) (.leaf 15 16) (.leaf 7 15)) (.leaf 16 19))) (.leaf 12 22)))) (.node 8 (.leaf 4 8) (.node 9 (.node 14 (.node 15 (.leaf 9 15) (.leaf 8 15) (.leaf 7 15)) (.leaf 1 14) (.leaf 14 21)) (.leaf 1 9) (.leaf 9 21)) (.leaf 8 21))) (.leaf 5 11) (.leaf 5 7)) (.leaf 1 4) (.leaf 4 7))) (.node 4 (.node 14 (.node 15 (.node 9 (.leaf 9 15) (.node 17 (.leaf 4 17) (.leaf 9 17) (.node 16 (.leaf 15 16) (.node 19 (.leaf 4 19) (.leaf 16 19) (.node 12 (.leaf 12 14) (.node 21 (.leaf 14 21) (.leaf 9 21) (.node 8 (.leaf 4 8) (.node 22 (.leaf 4 22) (.leaf 12 22) (.leaf 21 22)) (.leaf 8 21))) (.leaf 12 19))) (.leaf 16 17))) (.leaf 1 9)) (.node 7 (.leaf 4 7) (.leaf 7 15) (.node 5 (.node 8 (.leaf 4 8) (.leaf 8 15) (.node 9 (.node 16 (.leaf 5 16) (.leaf 15 16) (.node 17 (.leaf 4 17) (.node 19 (.leaf 4 19) (.node 12 (.leaf 5 12) (.leaf 12 19) (.node 21 (.leaf 9 21) (.node 22 (.leaf 4 22) (.leaf 21 22) (.leaf 12 22)) (.leaf 8 21))) (.leaf 16 19)) (.leaf 16 17))) (.leaf 9 15) (.leaf 1 9))) (.leaf 5 11) (.leaf 5 7))) (.node 7 (.leaf 4 7) (.node 8 (.leaf 4 8) (.node 21 (.leaf 14 21) (.leaf 8 21) (.node 22 (.leaf 4 22) (.node 12 (.leaf 12 14) (.leaf 12 22) (.node 5 (.node 16 (.leaf 5 16) (.node 17 (.leaf 4 17) (.leaf 16 17) (.node 19 (.leaf 4 19) (.leaf 16 19) (.leaf 12 19))) (.leaf 15 16)) (.leaf 5 7) (.leaf 5 12))) (.leaf 21 22))) (.leaf 8 15)) (.leaf 7 15))) (.leaf 14 18) (.leaf 1 14)) (.leaf 4 18) (.leaf 1 4))) (.leaf 2 11)) (.leaf 13 23) (.leaf 10 23)) (.leaf 10 18))) (.leaf 3 20) (.leaf 6 20)) (.leaf 6 13))))

end PEqualNP.Outside.L_lib_27262

theorem PEqualNP.Outside.L_lib_27262 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 10), (0, 13), (1, 4), (1, 9), (1, 14), (2, 11), (2, 13), (2, 20), (3, 6), (3, 10), (3, 20), (4, 7), (4, 8), (4, 17), (4, 18), (4, 19), (4, 22), (5, 7), (5, 11), (5, 12), (5, 16), (6, 13), (6, 20), (7, 15), (8, 15), (8, 21), (9, 15), (9, 17), (9, 21), (10, 18), (10, 23), (11, 23), (12, 14), (12, 19), (12, 22), (13, 23), (14, 18), (14, 21), (15, 16), (16, 17), (16, 19), (18, 20), (21, 22)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col0, hcol0⟩
  have hσ : ∀ a b x y : Fin 3, a ≠ b → x ≠ y → (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
      (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by decide
  have h01 : col0 0 ≠ col0 3 := hcol0 (0, 3) (by simp)
  refine PEqualNP.Outside.L_lib_27262.chk_sound PEqualNP.Outside.L_lib_27262.Ed
    (fun v => if col0 v = col0 0 then 0 else if col0 v = col0 3 then 1 else 2)
    (fun e he => hσ _ _ _ _ h01 (hcol0 e he)) PEqualNP.Outside.L_lib_27262.T0 [(3, 1), (0, 0)] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · show ((if col0 3 = col0 0 then (0 : Fin 3) else if col0 3 = col0 3 then 1 else 2) : Fin 3).val = 1
    rw [if_neg (Ne.symm h01), if_pos rfl]
    rfl
  · show ((if col0 0 = col0 0 then (0 : Fin 3) else if col0 0 = col0 3 then 1 else 2) : Fin 3).val = 0
    rw [if_pos rfl]
    rfl

