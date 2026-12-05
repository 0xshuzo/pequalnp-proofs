import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170056

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14109711454685873103 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170056

theorem PEqualNP.Outside.L_meta_170056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14109711454685873103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170056.witness, PEqualNP.Outside.L_meta_170056.witness_ok, by decide, PEqualNP.Outside.L_meta_170056.witness_eval⟩
