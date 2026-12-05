import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170790

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18212834798676799488 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170790

theorem PEqualNP.Outside.L_meta_170790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212834798676799488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170790.witness, PEqualNP.Outside.L_meta_170790.witness_ok, by decide, PEqualNP.Outside.L_meta_170790.witness_eval⟩
