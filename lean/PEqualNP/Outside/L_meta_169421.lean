import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169421

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12144106515192121480 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169421

theorem PEqualNP.Outside.L_meta_169421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144106515192121480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_169421.witness, PEqualNP.Outside.L_meta_169421.witness_ok, by decide, PEqualNP.Outside.L_meta_169421.witness_eval⟩
