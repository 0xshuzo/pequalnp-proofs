import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156620_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156620_aux

theorem PEqualNP.Outside.L_meta_156620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719170372142418944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156620_aux.C0, PEqualNP.Outside.L_meta_156620_aux.fan, by decide, by decide +kernel⟩
