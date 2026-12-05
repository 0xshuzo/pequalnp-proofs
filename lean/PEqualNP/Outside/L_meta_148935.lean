import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148935_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148935_aux

theorem PEqualNP.Outside.L_meta_148935 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889347540354129919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148935_aux.C0, PEqualNP.Outside.L_meta_148935_aux.fan, by decide, by decide +kernel⟩
