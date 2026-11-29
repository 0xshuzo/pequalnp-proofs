import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67678_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [6, 9]⟩,
  ⟨.or, [12, 8]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [14, 5]⟩,
  ⟨.and, [15, 13]⟩,
  ⟨.or, [0, 2]⟩,
  ⟨.or, [17, 4]⟩,
  ⟨.and, [18, 7]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.and, [20, 11]⟩,
  ⟨.and, [4, 12]⟩,
  ⟨.and, [5, 10]⟩,
  ⟨.or, [16, 19]⟩,
  ⟨.or, [24, 21]⟩,
  ⟨.or, [25, 22]⟩,
  ⟨.or, [26, 23]⟩], 27⟩

def leg (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem mono : Monotone2 C := by
  intro g hg
  have all : C.gates.all leg = true := by decide +kernel
  have h := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [leg, e] at h ⊢ <;> exact h

theorem back : ReadsBack 12 C := by
  have all : ∀ j : Fin C.gates.length, ∀ u ∈ (C.gates.get j).inputs, u < 12 + j.val := by decide +kernel
  intro j hj u hu
  apply all ⟨j, hj⟩ u
  simpa [gateAt, List.getD_eq_getElem?_getD, hj] using hu

end PEqualNP.Outside.L_meta_67678_aux

theorem PEqualNP.Outside.L_meta_67678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31331459951 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_67678_aux.C, PEqualNP.Outside.L_meta_67678_aux.mono, PEqualNP.Outside.L_meta_67678_aux.back, by decide, by decide +kernel⟩
