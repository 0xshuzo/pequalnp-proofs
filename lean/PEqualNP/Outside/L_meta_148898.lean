import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148898_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148898_aux

theorem PEqualNP.Outside.L_meta_148898 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506390040201396224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_148898_aux.C0, PEqualNP.Outside.L_meta_148898_aux.fan, by decide, by decide +kernel⟩
