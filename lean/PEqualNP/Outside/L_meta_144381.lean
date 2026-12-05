import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144381_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩], 8⟩

lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144381_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_144381 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1347440720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_144381_aux.witness, PEqualNP.Outside.L_meta_144381_aux.witness_legal, by decide, by decide +kernel⟩
