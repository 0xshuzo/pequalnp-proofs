import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148572_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148572_aux

theorem PEqualNP.Outside.L_meta_148572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345434551070752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148572_aux.C0, PEqualNP.Outside.L_meta_148572_aux.fan, by decide, by decide +kernel⟩
