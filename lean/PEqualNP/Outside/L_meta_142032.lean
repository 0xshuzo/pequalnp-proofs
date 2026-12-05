import Mathlib.Tactic.FinCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75058848464896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide



