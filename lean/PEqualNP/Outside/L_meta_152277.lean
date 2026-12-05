import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152277_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152277_aux

theorem PEqualNP.Outside.L_meta_152277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211106232582336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_152277_aux.C0, PEqualNP.Outside.L_meta_152277_aux.fan, by decide, by decide +kernel⟩
