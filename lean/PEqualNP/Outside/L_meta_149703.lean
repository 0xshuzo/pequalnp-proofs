import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149703_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149703_aux

theorem PEqualNP.Outside.L_meta_149703 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422255377065770888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149703_aux.C0, PEqualNP.Outside.L_meta_149703_aux.fan, by decide, by decide +kernel⟩
