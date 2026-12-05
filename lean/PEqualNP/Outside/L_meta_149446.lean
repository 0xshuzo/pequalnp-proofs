import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_149446 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      (18446462603011686400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩,
      ⟨.or, [5, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · have correct : ∀ a b c d e f : Bool,
        C.eval (List.ofFn ![a, b, c, d, e, f]) =
          (18446462603011686400 : ℕ).testBit (tableIndex ![a, b, c, d, e, f]) := by
      intro a b c d e f
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
    intro x
    have hx : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
      funext i
      fin_cases i <;> rfl
    simpa only [hx] using correct (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
