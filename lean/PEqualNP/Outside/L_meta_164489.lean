import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164489_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164489_aux

theorem PEqualNP.Outside.L_meta_164489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13510802924371968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164489_aux.C0, PEqualNP.Outside.L_meta_164489_aux.fan, by decide, by decide +kernel⟩
