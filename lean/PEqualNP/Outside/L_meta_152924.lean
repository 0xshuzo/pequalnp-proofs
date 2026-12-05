import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152924_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152924_aux

theorem PEqualNP.Outside.L_meta_152924 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010875550535424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152924_aux.C0, PEqualNP.Outside.L_meta_152924_aux.fan, by decide, by decide +kernel⟩
