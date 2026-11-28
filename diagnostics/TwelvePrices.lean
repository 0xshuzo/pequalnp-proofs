import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.L_meta_9750.DeletionPrices
open PEqualNP.Outside.L_meta_9752.Engine

def names (xs : List (Nat × Nat × Nat)) : List (Sig × Row × Row) :=
  xs.map (fun x => (inputs.getD x.1 zero,Fin.ofNat 2048 x.2.1,Fin.ofNat 2048 x.2.2))
theorem priced (T : Sig) (mask q prior L off on : Nat) (swaps : List Nat)
    (xs : List (Nat × Nat × Nat)) (lower : Face true q prior)
    (valid : checkLift (swaps.map swapRows ++ fixRows off on) T (varsX mask)
      (varsX q) (graphGoal q) (names xs)=true)
    (pt : properB T=true) (pg : properB (graphGoal q)=true)
    (fee : L ≤ prior + ((names xs).map Prod.fst).toFinset.card) :
    Lower true (varsX mask) T L := by
  intro p bank reached hit
  exact fee.trans (lift_ok valid (proper_of _ pt) (proper_of _ pg) lower p bank reached hit)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def face0 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffeffffffeeffffffeeffffffeeffeeffeefffffffefffffffcfffffffefffffffcfffffffefffffffcfffffefefffffcfcfffffffafffffff0fffffffafff0fff0ffffffaaffffff00ffffaaaa00000000
theorem price_face0 : Lower true (varsX 2047) face0 17 :=
  priced face0 2047 2047 17 17 0 0 [] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face1 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffafffffffafffffffafffafffafffffffafffffffafffffafafafafafafffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffefffffffcfffffffcfffffffefffffffefffffcfcfffffcfcfffffffafffffffafffffff0fff0fff0ffffffaaffffffaaffff000000000000
theorem price_face1 : Lower true (varsX 2047) face1 16 :=
  priced face1 2047 1023 15 16 32 0 [32, 33, 50, 67, 165, 134, 135, 152, 169] [(5, 16, 48)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face2 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefefffffffefffffffefffffffefffefffefffffffefffffffefffffefefefefefefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcffffffeeffffffeeffffffccffccffccfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0fffffffefffffffafffffffcfff0fff0ffffffeeffffffaaffffcccc00000000
theorem price_face2 : Lower true (varsX 2047) face2 17 :=
  priced face2 2047 2047 17 17 0 0 [16, 50, 134, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face3 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffefeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffeeeeeeeeeeeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffffefffffffefffffffcfffcfffcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffcfcfffff0f0ffffffeeffffffaaffffffccff00ff00ffffffeeffffffaaffffcccc00000000
theorem price_face3 : Lower true (varsX 2047) face3 16 :=
  priced face3 2047 1023 15 16 128 0 [32, 49, 101, 134, 167] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face4 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffefffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffeffffffeeffffffeeffffffeeffeeffeeffffffeeffffffeeffffffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffcfffcfffffefefffffefefffffcfcfcfcfcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffffffcfffffff0ffffffeeffffffaaffffffccff00ff00ffffeeeeffffaaaaffffcccc00000000
theorem price_face4 : Lower true (varsX 2047) face4 16 :=
  priced face4 2047 1023 15 16 128 0 [49, 101, 167, 169] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face5 : Sig := 0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffefffefffefffeffffffeeffffffeeffffffeeffffffeeffffffeeffffffeeffeeffeeffeeffeefffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffffefffffffefffffffcfffffffcfffffefefffffefefffffcfcfffffcfcfffffffefffffffafffffffcfffffff0fffffffefffffffafffcfffcfff0fff0ffffffeeffffffaaffffffccffffff00ffffeeeeffffaaaacccccccc00000000
theorem price_face5 : Lower true (varsX 2047) face5 16 :=
  priced face5 2047 1023 15 16 32 0 [165, 166, 167, 168, 169] [(5, 2, 34)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face6 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffcfffffffffffffffefffffffffffffffcfffffffffffffffefffffffcfffffffcfffffffffffffefefffffcfcfffffcfcfffffffffffffffafffffffffffffff0fffffffffffffffafffffffffff0fff0ffffffffffffffaaffffff00ffffff00ffffffffffffaaaa0000000000000000
theorem price_face6 : Lower true (varsX 2047) face6 17 :=
  priced face6 2047 2047 17 17 0 0 [80, 97, 114, 131, 148, 165, 166, 167, 168, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face7 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffeeffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffcfffffffcfffffffffffffcfcfffffcfcfffffcfcfffffffffffffffcfffffffffffffff0fffffffffffcfffcfffffffffff0fff0ffffffffffffffccffffff00ffffff00ffffffffcccccccc0000000000000000
theorem price_face7 : Lower true (varsX 2047) face7 16 :=
  priced face7 2047 1023 15 16 1 0 [160, 49, 50, 67, 164, 165, 118, 167] [(0, 1024, 1025)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face8 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face8 : Lower true (varsX 2047) face8 17 :=
  priced face8 2047 2047 17 17 0 0 [80, 129, 114, 99, 164, 149, 134, 151] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face9 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffefffffffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face9 : Lower true (varsX 2047) face9 16 :=
  priced face9 2047 1023 15 16 4 0 [16, 49, 162, 165, 118, 135, 168, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face10 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffefffeffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffeeffffffeeffffffffffffffeeffffffffffffffeeffffffffffeeffeeffeeffeeffeeffeefffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face10 : Lower true (varsX 2047) face10 16 :=
  priced face10 2047 1023 15 16 4 0 [16, 162, 164, 165, 166, 135, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def face11 : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffffffffffcfffffffffffffffefffffffffffffffefffffffffffffffcfffffffcfffffffcfffffffffffffefefffffffffffffefefffffffffffffcfcfffffcfcfffffcfcfffffffffffffffefffffffffffffffafffffffffffffffcfffffffffffffff0fffffffffffffffefffffffffffffffafffffffffffcfffcfffffffffff0fff0ffffffffffffffeeffffffffffffffaaffffffffffffffccffffff00ffffff00ffffffffffffeeeeffffffffffffaaaaffffffffcccccccc0000000000000000
theorem price_face11 : Lower true (varsX 2047) face11 16 :=
  priced face11 2047 1023 15 16 1 0 [160, 161, 162, 163, 164, 165, 166, 167, 168, 169] [(0, 128, 129)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def deletion (k : Nat) : Sig :=
  let x := fun i : Nat => if i = k then zero else inputs.getD (if i < k then i else i-1) zero
  (x 0 &&& x 7) ||| (x 0 &&& x 11) ||| (x 1 &&& x 6) ||| (x 1 &&& x 10) ||| (x 1 &&& x 11) ||| (x 2 &&& x 9) ||| (x 2 &&& x 10) ||| (x 3 &&& x 8) ||| (x 3 &&& x 9) ||| (x 3 &&& x 11) ||| (x 4 &&& x 7) ||| (x 4 &&& x 8) ||| (x 4 &&& x 10) ||| (x 5 &&& x 6) ||| (x 5 &&& x 7) ||| (x 5 &&& x 9)
theorem exact0 : Lower true (varsX 2047) (deletion 0) 17 := by
  rw [show deletion 0 = face0 by decide +kernel]
  exact price_face0
theorem exact1 : Lower true (varsX 2047) (deletion 1) 16 := by
  rw [show deletion 1 = face1 by decide +kernel]
  exact price_face1
theorem exact2 : Lower true (varsX 2047) (deletion 2) 17 := by
  rw [show deletion 2 = face2 by decide +kernel]
  exact price_face2
theorem exact3 : Lower true (varsX 2047) (deletion 3) 16 := by
  rw [show deletion 3 = face3 by decide +kernel]
  exact price_face3
theorem exact4 : Lower true (varsX 2047) (deletion 4) 16 := by
  rw [show deletion 4 = face4 by decide +kernel]
  exact price_face4
theorem exact5 : Lower true (varsX 2047) (deletion 5) 16 := by
  rw [show deletion 5 = face5 by decide +kernel]
  exact price_face5
theorem exact6 : Lower true (varsX 2047) (deletion 6) 17 := by
  rw [show deletion 6 = face6 by decide +kernel]
  exact price_face6
theorem exact7 : Lower true (varsX 2047) (deletion 7) 16 := by
  rw [show deletion 7 = face7 by decide +kernel]
  exact price_face7
theorem exact8 : Lower true (varsX 2047) (deletion 8) 17 := by
  rw [show deletion 8 = face8 by decide +kernel]
  exact price_face8
theorem exact9 : Lower true (varsX 2047) (deletion 9) 16 := by
  rw [show deletion 9 = face9 by decide +kernel]
  exact price_face9
theorem exact10 : Lower true (varsX 2047) (deletion 10) 16 := by
  rw [show deletion 10 = face10 by decide +kernel]
  exact price_face10
theorem exact11 : Lower true (varsX 2047) (deletion 11) 16 := by
  rw [show deletion 11 = face11 by decide +kernel]
  exact price_face11
end PEqualNP.Outside.L_meta_9750.DeletionPrices
