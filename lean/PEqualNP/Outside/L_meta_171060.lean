import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171060

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18229723551153011772 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_171060

theorem PEqualNP.Outside.L_meta_171060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723551153011772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171060.witness, PEqualNP.Outside.L_meta_171060.witness_ok, by decide, PEqualNP.Outside.L_meta_171060.witness_eval⟩
