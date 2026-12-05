import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17726157134019626495 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_171286

theorem PEqualNP.Outside.L_meta_171286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157134019626495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_171286.witness, PEqualNP.Outside.L_meta_171286.witness_ok, by decide, PEqualNP.Outside.L_meta_171286.witness_eval⟩
