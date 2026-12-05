import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147979_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147979_aux

theorem PEqualNP.Outside.L_meta_147979 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3458764513820540928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147979_aux.C0, PEqualNP.Outside.L_meta_147979_aux.fan, by decide, by decide +kernel⟩
