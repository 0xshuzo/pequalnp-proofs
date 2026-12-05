import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165738

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18017493634882600960 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_165738

theorem PEqualNP.Outside.L_meta_165738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18017493634882600960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_165738.witness, PEqualNP.Outside.L_meta_165738.witness_ok, by decide, PEqualNP.Outside.L_meta_165738.witness_eval⟩
