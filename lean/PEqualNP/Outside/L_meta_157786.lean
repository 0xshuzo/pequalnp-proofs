import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157786_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157786_aux

theorem PEqualNP.Outside.L_meta_157786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829509148085125120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157786_aux.C0, PEqualNP.Outside.L_meta_157786_aux.fan, by decide, by decide +kernel⟩
