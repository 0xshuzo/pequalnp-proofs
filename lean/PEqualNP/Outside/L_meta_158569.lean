import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158569_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158569_aux

theorem PEqualNP.Outside.L_meta_158569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967078458294064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158569_aux.C0, PEqualNP.Outside.L_meta_158569_aux.fan, by decide, by decide +kernel⟩

