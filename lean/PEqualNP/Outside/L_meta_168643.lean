import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168643_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168643_aux

theorem PEqualNP.Outside.L_meta_168643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395830092005120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168643_aux.C0, PEqualNP.Outside.L_meta_168643_aux.fan, by decide, by decide +kernel⟩
