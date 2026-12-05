import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139760_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩], 9⟩

lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139760_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_139760 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611686015206162431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_139760_aux.witness, PEqualNP.Outside.L_meta_139760_aux.witness_legal, by decide, by decide +kernel⟩
