import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27146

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

def Ed : List (ℕ × ℕ) := [(0, 5), (0, 13), (0, 14), (1, 3), (1, 11), (1, 12), (1, 16), (2, 5), (2, 7), (2, 10), (2, 14), (3, 4), (3, 6), (3, 8), (4, 9), (4, 13), (5, 7), (6, 9), (6, 12), (6, 15), (7, 10), (7, 13), (8, 11), (8, 13), (9, 11), (9, 16), (10, 12), (10, 14), (11, 15), (13, 15), (13, 16)]

def T0 : Tr := (.node 10 (.node 2 (.leaf 2 10) (.leaf 2 5) (.node 7 (.leaf 7 10) (.leaf 5 7) (.leaf 2 7))) (.node 14 (.leaf 0 14) (.leaf 10 14) (.node 2 (.node 7 (.leaf 2 7) (.leaf 5 7) (.node 13 (.leaf 0 13) (.node 1 (.node 12 (.leaf 1 12) (.leaf 10 12) (.node 16 (.leaf 1 16) (.leaf 13 16) (.node 3 (.leaf 1 3) (.node 6 (.node 9 (.leaf 6 9) (.node 11 (.leaf 1 11) (.leaf 9 11) (.node 8 (.node 15 (.leaf 6 15) (.leaf 13 15) (.leaf 11 15)) (.leaf 3 8) (.leaf 8 11))) (.leaf 9 16)) (.leaf 3 6) (.leaf 6 12)) (.node 4 (.node 8 (.node 9 (.leaf 4 9) (.node 6 (.node 11 (.leaf 1 11) (.leaf 9 11) (.node 15 (.leaf 6 15) (.leaf 13 15) (.leaf 11 15))) (.leaf 6 9) (.leaf 3 6)) (.leaf 9 16)) (.leaf 8 13) (.leaf 3 8)) (.leaf 4 13) (.leaf 3 4))))) (.node 3 (.node 4 (.leaf 3 4) (.leaf 4 13) (.node 8 (.leaf 3 8) (.leaf 8 13) (.node 11 (.node 9 (.leaf 9 11) (.node 6 (.leaf 3 6) (.leaf 6 9) (.node 12 (.node 15 (.leaf 11 15) (.leaf 13 15) (.leaf 6 15)) (.leaf 1 12) (.leaf 6 12))) (.leaf 4 9)) (.leaf 1 11) (.leaf 8 11)))) (.leaf 1 3) (.node 4 (.node 8 (.node 11 (.leaf 8 11) (.leaf 1 11) (.node 9 (.leaf 4 9) (.node 6 (.node 12 (.leaf 6 12) (.leaf 1 12) (.node 15 (.leaf 6 15) (.leaf 13 15) (.leaf 11 15))) (.leaf 6 9) (.leaf 3 6)) (.leaf 9 11))) (.leaf 8 13) (.leaf 3 8)) (.leaf 4 13) (.leaf 3 4))) (.node 12 (.node 16 (.node 3 (.node 4 (.leaf 3 4) (.leaf 4 13) (.node 8 (.leaf 3 8) (.leaf 8 13) (.node 9 (.leaf 9 16) (.node 6 (.leaf 3 6) (.leaf 6 9) (.node 11 (.node 15 (.leaf 11 15) (.leaf 13 15) (.leaf 6 15)) (.leaf 9 11) (.leaf 1 11))) (.leaf 4 9)))) (.node 6 (.leaf 6 12) (.leaf 3 6) (.node 9 (.leaf 9 16) (.node 11 (.node 8 (.leaf 8 11) (.leaf 3 8) (.node 15 (.leaf 11 15) (.leaf 13 15) (.leaf 6 15))) (.leaf 9 11) (.leaf 1 11)) (.leaf 6 9))) (.leaf 1 3)) (.leaf 13 16) (.leaf 1 16)) (.leaf 10 12) (.leaf 1 12))) (.leaf 7 13))) (.leaf 2 5) (.leaf 2 14))) (.node 2 (.node 7 (.leaf 2 7) (.leaf 5 7) (.leaf 7 10)) (.leaf 2 5) (.leaf 2 10)))

end PEqualNP.Outside.L_lib_27146

theorem PEqualNP.Outside.L_lib_27146 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 13), (0, 14), (1, 3), (1, 11), (1, 12), (1, 16), (2, 5), (2, 7), (2, 10), (2, 14), (3, 4), (3, 6), (3, 8), (4, 9), (4, 13), (5, 7), (6, 9), (6, 12), (6, 15), (7, 10), (7, 13), (8, 11), (8, 13), (9, 11), (9, 16), (10, 12), (10, 14), (11, 15), (13, 15), (13, 16)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col0, hcol0⟩
  have hσ : ∀ a b x y : Fin 3, a ≠ b → x ≠ y → (if x = a then (0 : Fin 3) else if x = b then 1 else 2) ≠
      (if y = a then (0 : Fin 3) else if y = b then 1 else 2) := by decide
  have h01 : col0 0 ≠ col0 5 := hcol0 (0, 5) (by simp)
  refine PEqualNP.Outside.L_lib_27146.chk_sound PEqualNP.Outside.L_lib_27146.Ed
    (fun v => if col0 v = col0 0 then 0 else if col0 v = col0 5 then 1 else 2)
    (fun e he => hσ _ _ _ _ h01 (hcol0 e he)) PEqualNP.Outside.L_lib_27146.T0 [(5, 1), (0, 0)] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · show ((if col0 5 = col0 0 then (0 : Fin 3) else if col0 5 = col0 5 then 1 else 2) : Fin 3).val = 1
    rw [if_neg (Ne.symm h01), if_pos rfl]
    rfl
  · show ((if col0 0 = col0 0 then (0 : Fin 3) else if col0 0 = col0 5 then 1 else 2) : Fin 3).val = 0
    rw [if_pos rfl]
    rfl

