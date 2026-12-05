import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146529_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146529_aux

theorem PEqualNP.Outside.L_meta_146529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214865015039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146529_aux.C0, PEqualNP.Outside.L_meta_146529_aux.fan, by decide, by decide +kernel⟩
