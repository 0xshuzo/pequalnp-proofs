import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171196

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (2459659700341519155 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_171196

theorem PEqualNP.Outside.L_meta_171196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459659700341519155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171196.witness, PEqualNP.Outside.L_meta_171196.witness_ok, by decide, PEqualNP.Outside.L_meta_171196.witness_eval⟩
