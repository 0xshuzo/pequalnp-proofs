import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152499_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152499_aux

theorem PEqualNP.Outside.L_meta_152499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16074436771455426323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152499_aux.C0, PEqualNP.Outside.L_meta_152499_aux.fan, by decide, by decide +kernel⟩
