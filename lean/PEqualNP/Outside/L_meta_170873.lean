import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170873

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18062524824830016160 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170873

theorem PEqualNP.Outside.L_meta_170873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524824830016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_170873.witness, PEqualNP.Outside.L_meta_170873.witness_ok, by decide, PEqualNP.Outside.L_meta_170873.witness_eval⟩
