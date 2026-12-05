import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168856

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18373838743033138380 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168856

theorem PEqualNP.Outside.L_meta_168856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373838743033138380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_168856.witness, PEqualNP.Outside.L_meta_168856.witness_ok, by decide, PEqualNP.Outside.L_meta_168856.witness_eval⟩
