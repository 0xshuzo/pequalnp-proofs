import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151513_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151513_aux

theorem PEqualNP.Outside.L_meta_151513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217205958022245291 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151513_aux.C0, PEqualNP.Outside.L_meta_151513_aux.fan, by decide, by decide +kernel⟩
