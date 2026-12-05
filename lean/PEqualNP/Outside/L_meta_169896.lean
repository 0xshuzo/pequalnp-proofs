import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169896_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩], 12⟩

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169896_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_169896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700868232693189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169896_aux.witness,
    PEqualNP.Outside.L_meta_169896_aux.witness_fanInTwo, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
