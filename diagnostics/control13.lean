import PEqualNP.Defs

namespace PEqualNP.Outside.SixInput17094
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.SixInput17094

open PEqualNP.Outside.SixInput17094 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.control13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586636820239024778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨witness, fan, by decide +kernel, ?_⟩
  decide +kernel
