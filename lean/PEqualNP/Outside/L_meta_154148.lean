import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154148 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16900696334175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 5]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.and, [2, 7]⟩,
      ⟨.or, [4, 8]⟩,
      ⟨.not, [9]⟩], 10⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    dsimp [C] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · intro x
    have h (a b c d e f : Bool) :
        C.eval (List.ofFn (![a, b, c, d, e, f] : Fin 6 → Bool)) =
          (16900696334175 : ℕ).testBit
            (PEqualNP.MetaComplexity.tableIndex
              (![a, b, c, d, e, f] : Fin 6 → Bool)) := by
      dsimp only [C]
      cases a <;> cases b <;> cases c <;>
        cases d <;> cases e <;> cases f <;> decide
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
