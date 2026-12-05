import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165229

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446744072867349765 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165229

theorem PEqualNP.Outside.L_meta_165229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072867349765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165229.witness, PEqualNP.Outside.L_meta_165229.witness_ok, by decide, PEqualNP.Outside.L_meta_165229.witness_eval⟩
