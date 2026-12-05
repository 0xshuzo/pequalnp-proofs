import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149538_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149538_aux

theorem PEqualNP.Outside.L_meta_149538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4223219952211455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_149538_aux.C0, PEqualNP.Outside.L_meta_149538_aux.fan, by decide, by decide +kernel⟩
