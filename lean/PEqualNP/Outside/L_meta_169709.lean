import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169709_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169709_aux

theorem PEqualNP.Outside.L_meta_169709 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897015972617557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169709_aux.C0, PEqualNP.Outside.L_meta_169709_aux.fan, by decide, by decide +kernel⟩
