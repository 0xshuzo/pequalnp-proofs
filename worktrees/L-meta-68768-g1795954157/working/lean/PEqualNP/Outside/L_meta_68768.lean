import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68768_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [9, 11]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.or, [13, 7]⟩,
  ⟨.or, [12, 10]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.and, [0, 14]⟩,
  ⟨.and, [1, 13]⟩,
  ⟨.and, [2, 15]⟩,
  ⟨.and, [3, 16]⟩,
  ⟨.and, [4, 17]⟩,
  ⟨.and, [5, 20]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.or, [27, 23]⟩,
  ⟨.or, [28, 24]⟩,
  ⟨.or, [29, 25]⟩,
  ⟨.or, [30, 26]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_68768_aux

theorem PEqualNP.Outside.L_meta_68768 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32310999652 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68768_aux.C, PEqualNP.Outside.L_meta_68768_aux.mono, PEqualNP.Outside.L_meta_68768_aux.back, by decide, by decide +kernel⟩
