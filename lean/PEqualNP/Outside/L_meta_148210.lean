import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148210_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148210_aux

theorem PEqualNP.Outside.L_meta_148210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710305271742464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148210_aux.C0, PEqualNP.Outside.L_meta_148210_aux.fan, by decide, by decide +kernel⟩
