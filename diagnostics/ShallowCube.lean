import PEqualNP.Defs

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace PEqualNP.Outside.L_pcx_119_aux.ShallowCube

abbrev Row := Fin 4
abbrev Hole := Fin 3
abbrev Code := BitVec 2

def selected (m : Fin 7) (j : Hole) : Bool := (m.val + 1).testBit j.val

def sumCode (a b c : Code) := a ^^^ b ^^^ c

private theorem switchWitness : ∀ a b c u v w : Code, ∃ m : Fin 7,
    sumCode (if selected m 0 then u else a) (if selected m 1 then v else b)
      (if selected m 2 then w else c) = sumCode a b c := by decide +kernel

private theorem hasSwitch : ∀ m : Fin 7, ∃ j : Hole, selected m j = true := by decide +kernel

def observe (f : Hole → Row → Code) (x : Hole → Row) : Code :=
  sumCode (f 0 (x 0)) (f 1 (x 1)) (f 2 (x 2))

-- Each coordinate of the two-bit result is a separate arbitrary physical parity.
theorem samePairHits (f : Hole → Row → Code) (x : Hole → Row) (r : Row) :
    ∃ y : Hole → Row, observe f y = observe f x ∧ ∃ j : Hole, y j = r := by
  obtain ⟨m,hm⟩ := switchWitness (f 0 (x 0)) (f 1 (x 1)) (f 2 (x 2)) (f 0 r) (f 1 r) (f 2 r)
  let y := fun j : Hole => if selected m j then r else x j
  refine ⟨y,?_,?_⟩
  · change sumCode (f 0 (if selected m 0 then r else x 0))
        (f 1 (if selected m 1 then r else x 1)) (f 2 (if selected m 2 then r else x 2)) = _
    simpa only [apply_ite,observe] using hm
  · obtain ⟨j,hj⟩ := hasSwitch m
    exact ⟨j,by simp [y,hj]⟩

end PEqualNP.Outside.L_pcx_119_aux.ShallowCube
