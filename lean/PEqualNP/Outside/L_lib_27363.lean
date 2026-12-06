import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic

namespace PEqualNP.Outside.L_lib_27363

def mark (a b c d : Fin 3) : Bool :=
  ([5, 7, 9, 10, 12, 13, 14, 15, 19, 22, 23, 32, 33, 35, 36, 37, 39, 40, 41, 43, 44,
     46, 49, 50, 51, 52, 53] : List Nat).contains (a.val + 3 * b.val + 9 * c.val + 27 * d.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem adjacent_marks : ∀ a b c d e f g h : Fin 3,
    d ≠ 2 → h ≠ 2 → a ≠ e → b ≠ e → a ≠ f → c ≠ f → b ≠ g → d ≠ g → c ≠ h →
    mark a b c d ≠ mark e f g h := by
  decide +kernel

theorem seven_impossible : ∀ a b c d e f g : Bool,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f → f ≠ g → g ≠ a → False := by
  intro a b c d e f g ab bc cd de ef fg ga
  apply ga
  rw [Bool.eq_not_of_ne ab, Bool.eq_not_of_ne bc, Bool.eq_not_of_ne cd,
    Bool.eq_not_of_ne de, Bool.eq_not_of_ne ef, Bool.eq_not_of_ne fg]
  simp

end PEqualNP.Outside.L_lib_27363

open PEqualNP.Outside.L_lib_27363 in
theorem PEqualNP.Outside.L_lib_27363 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 20), (0, 26), (1, 4), (1, 11), (1, 18), (1, 27), (2, 9), (2, 15), (2, 17), (2, 22), (3, 4), (3, 5), (3, 11), (3, 12), (4, 29), (5, 13), (5, 22), (6, 10), (6, 20), (6, 25), (6, 26), (6, 27), (7, 15), (7, 17), (7, 18), (8, 16), (8, 21), (8, 23), (8, 24), (9, 25), (9, 26), (9, 28), (10, 14), (10, 21), (10, 23), (11, 19), (11, 28), (12, 13), (12, 25), (12, 28), (13, 16), (13, 23), (14, 18), (14, 20), (14, 27), (15, 16), (15, 24), (16, 22), (17, 19), (17, 28), (18, 19), (18, 21), (18, 24), (18, 29), (20, 29), (21, 25), (22, 26), (23, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, hc⟩
  let perm := Equiv.swap (col 18) (2 : Fin 3)
  let c (v : ℕ) : Fin 3 := perm (col v)
  have apex : c 18 = 2 := Equiv.swap_apply_left _ _
  have edge (a b : ℕ) (h : (a, b) ∈ E ∨ (b, a) ∈ E) : c a ≠ c b := by
    intro same
    have eq : col a = col b := perm.injective same
    rcases h with h | h
    · exact hc (a, b) h eq
    · exact hc (b, a) h eq.symm
  have top (v : ℕ) (h : (v, 18) ∈ E ∨ (18, v) ∈ E) : c v ≠ 2 := by
    rw [← apex]
    exact edge v 18 h
  subst E
  apply seven_impossible
    (mark (c 5) (c 16) (c 4) (c 24))
    (mark (c 13) (c 3) (c 8) (c 1))
    (mark (c 12) (c 23) (c 11) (c 21))
    (mark (c 25) (c 28) (c 10) (c 19))
    (mark (c 9) (c 6) (c 17) (c 14))
    (mark (c 26) (c 2) (c 20) (c 7))
    (mark (c 22) (c 0) (c 15) (c 29)) <;>
    apply adjacent_marks <;>
    first | (apply top; decide) | (apply edge; decide)
