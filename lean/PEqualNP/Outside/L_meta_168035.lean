import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168035

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18224093969812291583 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168035

theorem PEqualNP.Outside.L_meta_168035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18224093969812291583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168035.witness, PEqualNP.Outside.L_meta_168035.witness_ok, by decide, PEqualNP.Outside.L_meta_168035.witness_eval⟩
