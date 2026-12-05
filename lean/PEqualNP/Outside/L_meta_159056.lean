import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159056_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159056_aux

theorem PEqualNP.Outside.L_meta_159056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776853500624895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159056_aux.C0, PEqualNP.Outside.L_meta_159056_aux.fan, by decide, by decide +kernel⟩

