import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143474_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143474_aux

theorem PEqualNP.Outside.L_meta_143474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818344407040000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143474_aux.C0, PEqualNP.Outside.L_meta_143474_aux.fan, by decide, by decide +kernel⟩
