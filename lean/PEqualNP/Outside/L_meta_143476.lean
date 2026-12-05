import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143476_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143476_aux

theorem PEqualNP.Outside.L_meta_143476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348595695235840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143476_aux.C0, PEqualNP.Outside.L_meta_143476_aux.fan, by decide, by decide +kernel⟩
