import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167235

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17298607647734431744 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167235

theorem PEqualNP.Outside.L_meta_167235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298607647734431744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167235.witness, PEqualNP.Outside.L_meta_167235.witness_ok, by decide, PEqualNP.Outside.L_meta_167235.witness_eval⟩
