import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25014_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [5, 8]⟩,
  ⟨.or, [7, 15]⟩,
  ⟨.or, [2, 13]⟩,
  ⟨.or, [3, 14]⟩,
  ⟨.or, [1, 11]⟩,
  ⟨.or, [0, 10]⟩,
  ⟨.or, [4, 9]⟩,
  ⟨.or, [16, 19]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [7, 12]⟩,
  ⟨.or, [18, 22]⟩,
  ⟨.or, [21, 24]⟩,
  ⟨.or, [20, 26]⟩,
  ⟨.or, [16, 21]⟩,
  ⟨.or, [17, 22]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.or, [16, 20]⟩,
  ⟨.or, [6, 15]⟩,
  ⟨.and, [33, 25]⟩,
  ⟨.and, [28, 27]⟩,
  ⟨.and, [23, 31]⟩,
  ⟨.and, [32, 30]⟩,
  ⟨.and, [19, 29]⟩,
  ⟨.or, [38, 37]⟩,
  ⟨.or, [39, 36]⟩,
  ⟨.or, [40, 35]⟩,
  ⟨.or, [41, 34]⟩], 42⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_25014_aux

theorem PEqualNP.Outside.L_meta_25014 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (14500150567228511850 : ℕ).testBit (8 * u.val + v.val)) 27 :=
  ⟨PEqualNP.Outside.L_meta_25014_aux.witness, PEqualNP.Outside.L_meta_25014_aux.monoTwoB_sound _ (by decide +kernel), by decide, by decide +kernel⟩
