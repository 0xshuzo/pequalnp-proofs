import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151923_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151923_aux

theorem PEqualNP.Outside.L_meta_151923 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090908760264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151923_aux.C0, PEqualNP.Outside.L_meta_151923_aux.fan, by decide, by decide +kernel⟩
