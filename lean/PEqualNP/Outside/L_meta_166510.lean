import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166510

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446744072884309711 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166510

theorem PEqualNP.Outside.L_meta_166510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072884309711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166510.witness, PEqualNP.Outside.L_meta_166510.witness_ok, by decide, PEqualNP.Outside.L_meta_166510.witness_eval⟩
