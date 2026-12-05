import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169981_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169981_aux

theorem PEqualNP.Outside.L_meta_169981 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767279345172485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169981_aux.C0, PEqualNP.Outside.L_meta_169981_aux.fan, by decide, by decide +kernel⟩
