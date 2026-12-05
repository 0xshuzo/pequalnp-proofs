import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155386_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155386_aux

theorem PEqualNP.Outside.L_meta_155386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470934122495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_155386_aux.C0, PEqualNP.Outside.L_meta_155386_aux.fan, by decide, by decide +kernel⟩
