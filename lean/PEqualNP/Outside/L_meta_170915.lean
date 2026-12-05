import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170915

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem witness_ok : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18446725308997431020 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170915

theorem PEqualNP.Outside.L_meta_170915 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308997431020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170915.witness, PEqualNP.Outside.L_meta_170915.witness_ok, by decide, PEqualNP.Outside.L_meta_170915.witness_eval⟩
