import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153593_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153593_aux

theorem PEqualNP.Outside.L_meta_153593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967951209018112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153593_aux.C0, PEqualNP.Outside.L_meta_153593_aux.fan, by decide, by decide +kernel⟩
