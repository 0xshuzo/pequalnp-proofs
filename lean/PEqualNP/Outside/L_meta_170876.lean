import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170876_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170876_aux

theorem PEqualNP.Outside.L_meta_170876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16535624092170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_170876_aux.C0, PEqualNP.Outside.L_meta_170876_aux.fan, by decide, by decide +kernel⟩
