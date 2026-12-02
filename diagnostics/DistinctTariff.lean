import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.DistinctTariff

/-- b,c,d,e count blank coordinates taken with multiplicities 2,3,4,5. -/
def test (P Y b c d e : ℕ) : Bool :=
  if b+c+d+e ≤ 25 then
    let s := (25+b+2*c+3*d+4*e : ℤ)
    let q := (25+3*b+8*c+15*d+24*e : ℤ)
    let den := 12005*q-379*s^2
    decide (0<den ∧ (P:ℤ)*den ≤ 1000*(c+d+e:ℤ)*den + Y*100*s^2)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem capThree : ∀ (b : Fin 26) (c : Fin 9),
    test 8142 13124 b c 0 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem capFour : ∀ (b : Fin 26) (c d : Fin 4),
    test 3188 5140 b c d 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem capFive : ∀ (b : Fin 26) (c d e : Fin 3),
    test 2011 3243 b c d e = true := by decide +kernel

theorem totals (H Z : ℝ) (rankBound : Z ≤ 17) :
    (31*8142 ≤ 1000*H+13124*Z → 29 < H) ∧
    (31*3188 ≤ 1000*H+5140*Z → 11 < H) ∧
    (31*2011 ≤ 1000*H+3243*Z → 7 < H) := by
  constructor
  · intro h; linarith
  constructor <;> intro h <;> linarith

end PEqualNP.Outside.L_meta_10008.DistinctTariff
