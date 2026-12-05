import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149551_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149551_aux

theorem PEqualNP.Outside.L_meta_149551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555195583744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149551_aux.C0, PEqualNP.Outside.L_meta_149551_aux.fan, by decide, by decide +kernel⟩
