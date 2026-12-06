import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27210

private def HasTwin (apex left right : Fin 3) : Prop :=
  ∃ twin : Fin 3, twin ≠ apex ∧ twin ≠ left ∧ twin ≠ right

set_option synthInstance.maxSize 512 in
private theorem noLayeredPentagon :
    ∀ apex a b c d e : Fin 3,
      a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
      HasTwin apex e b → HasTwin apex a c → HasTwin apex b d →
      HasTwin apex c e → HasTwin apex d a → False := by
  unfold HasTwin
  decide +kernel

end PEqualNP.Outside.L_lib_27210

open PEqualNP.Outside.L_lib_27210

theorem PEqualNP.Outside.L_lib_27210 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 5), (0, 18), (1, 4), (1, 6), (1, 7), (1, 10), (1, 14), (1, 16), (2, 7), (2, 18), (2, 20), (3, 13), (3, 15), (3, 17), (4, 12), (4, 19), (5, 7), (5, 9), (5, 20), (6, 11), (6, 13), (6, 19), (7, 8), (8, 16), (8, 18), (9, 16), (9, 18), (10, 18), (10, 20), (11, 12), (11, 17), (12, 13), (12, 14), (12, 15), (14, 17), (15, 19), (16, 20), (17, 19)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E hE ⟨col, proper⟩
  have edge {u v : ℕ} (h : (u, v) ∈ E ∨ (v, u) ∈ E) : col u ≠ col v :=
    h.elim (proper (u, v)) (fun hr => (proper (v, u) hr).symm)
  subst E
  have h01 : col 0 = col 1 := by
    by_contra n01
    refine noLayeredPentagon (col 18) (col 1) (col 7) (col 5) (col 20) (col 16)
      ?_ ?_ ?_ ?_ ?_ ⟨col 8, ?_, ?_, ?_⟩ ⟨col 0, ?_, n01, ?_⟩
      ⟨col 2, ?_, ?_, ?_⟩ ⟨col 9, ?_, ?_, ?_⟩ ⟨col 10, ?_, ?_, ?_⟩
    all_goals
      apply edge
      decide +kernel
  have h13 : col 1 = col 3 := by
    by_contra n13
    refine noLayeredPentagon (col 12) (col 1) (col 3) (col 17) (col 19) (col 6)
      n13 ?_ ?_ ?_ ?_ ⟨col 13, ?_, ?_, ?_⟩ ⟨col 14, ?_, ?_, ?_⟩
      ⟨col 15, ?_, ?_, ?_⟩ ⟨col 11, ?_, ?_, ?_⟩ ⟨col 4, ?_, ?_, ?_⟩
    all_goals
      apply edge
      decide +kernel
  exact edge (u := 0) (v := 3) (by decide +kernel) (h01.trans h13)
