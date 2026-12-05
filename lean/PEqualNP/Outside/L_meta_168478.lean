import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168478

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (15987178193492696541 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168478

theorem PEqualNP.Outside.L_meta_168478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178193492696541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168478.witness, PEqualNP.Outside.L_meta_168478.witness_ok, by decide, PEqualNP.Outside.L_meta_168478.witness_eval⟩
