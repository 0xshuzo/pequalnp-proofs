import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167276

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297829379744499848 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167276

theorem PEqualNP.Outside.L_meta_167276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379744499848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_167276.witness, PEqualNP.Outside.L_meta_167276.witness_ok, by decide, PEqualNP.Outside.L_meta_167276.witness_eval⟩
