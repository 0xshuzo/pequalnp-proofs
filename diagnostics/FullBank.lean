import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_9755_aux.FullBank
abbrev W := BitVec 29
abbrev I := BitVec 6
def gate (o : BitVec 2) (a b : W) : W := if o=0 then a &&& b else if o=1 then a ||| b else ~~~a

def evaluate (bank : I → W) (p q : BitVec 2) (a b c d : I) : W :=
  let u := gate p (bank a) (bank b)
  let tap (i : I) := if i=40 then u else bank i
  gate q (tap c) (tap d)
def bank4733 (i : I) : W :=
  if i=0 then 0 else if i=1 then 124210 else if i=2 then 407313 else if i=3 then 1722506 else if i=4 then 6820916 else if i=5 then 6944054 else if i=6 then 10519241 else if i=7 then 12241611 else if i=8 then 15264002 else if i=9 then 50403341 else if i=10 then 52123791 else if i=11 then 104883072 else if i=12 then 104982450 else if i=13 then 105281425 else if i=14 then 106589066 else if i=15 then 115401673 else if i=16 then 117107659 else if i=17 then 201588846 else if i=18 then 201738368 else if i=19 then 203311342 else if i=20 then 216983938 else if i=21 then 286262128 else if i=22 then 286386034 else if i=23 then 319906946 else if i=24 then 335146370 else if i=25 then 391144432 else if i=26 then 391243762 else if i=27 then 411073536 else if i=28 then 411172146 else if i=29 then 411467537 else if i=30 then 412777610 else if i=31 then 417889332 else if i=32 then 417987894 else if i=33 then 461470733 else if i=34 then 463174799 else if i=35 then 515932032 else if i=36 then 516325265 else if i=37 then 521628802 else if i=38 then 536866178 else if i=39 then 536870911 else 0
set_option maxHeartbeats 0 in
theorem exclude4733 (p q : BitVec 2) (a b c d : I) : evaluate bank4733 p q a b c d ≠ 536838144 := by
  unfold evaluate bank4733 gate
  bv_decide (config := {timeout := 90})
def bank31369 (i : I) : W :=
  if i=0 then 0 else if i=1 then 124210 else if i=2 then 407313 else if i=3 then 1722506 else if i=4 then 1966180 else if i=5 then 6820916 else if i=6 then 6944054 else if i=7 then 7223093 else if i=8 then 10519241 else if i=9 then 50403341 else if i=10 then 57220157 else if i=11 then 104883072 else if i=12 then 104982450 else if i=13 then 121701490 else if i=14 then 123667574 else if i=15 then 201588846 else if i=16 then 203311342 else if i=17 then 208409726 else if i=18 then 212108015 else if i=19 then 251992175 else if i=20 then 258808959 else if i=21 then 286262128 else if i=22 then 286386034 else if i=23 then 286668657 else if i=24 then 293082996 else if i=25 then 293484405 else if i=26 then 296780793 else if i=27 then 391144432 else if i=28 then 391243762 else if i=29 then 411073536 else if i=30 then 411172146 else if i=31 then 413172022 else if i=32 then 415138166 else if i=33 then 417889332 else if i=34 then 417987894 else if i=35 then 487850878 else if i=36 then 498369535 else if i=37 then 534873462 else if i=38 then 536839542 else if i=39 then 536870911 else 0
set_option maxHeartbeats 0 in
theorem exclude31369 (p q : BitVec 2) (a b c d : I) : evaluate bank31369 p q a b c d ≠ 536838144 := by
  unfold evaluate bank31369 gate
  bv_decide (config := {timeout := 90})
def bank23598 (i : I) : W :=
  if i=0 then 0 else if i=1 then 124210 else if i=2 then 407313 else if i=3 then 1722506 else if i=4 then 6820916 else if i=5 then 7223093 else if i=6 then 8004417 else if i=7 then 10519241 else if i=8 then 12241611 else if i=9 then 50403341 else if i=10 then 50430656 else if i=11 then 58434497 else if i=12 then 60922573 else if i=13 then 104883072 else if i=14 then 104982450 else if i=15 then 105281425 else if i=16 then 106589066 else if i=17 then 115401673 else if i=18 then 117107659 else if i=19 then 201588846 else if i=20 then 212108015 else if i=21 then 286262128 else if i=22 then 286386034 else if i=23 then 286668657 else if i=24 then 293082996 else if i=25 then 293484405 else if i=26 then 296780793 else if i=27 then 391144432 else if i=28 then 391243762 else if i=29 then 411073536 else if i=30 then 411467537 else if i=31 then 478413713 else if i=32 then 486417361 else if i=33 then 487850878 else if i=34 then 498369535 else if i=35 then 515932032 else if i=36 then 516325265 else if i=37 then 528843729 else if i=38 then 536847313 else if i=39 then 536870911 else 0
set_option maxHeartbeats 0 in
theorem exclude23598 (p q : BitVec 2) (a b c d : I) : evaluate bank23598 p q a b c d ≠ 536838144 := by
  unfold evaluate bank23598 gate
  bv_decide (config := {timeout := 90})
def bank17386 (i : I) : W :=
  if i=0 then 0 else if i=1 then 124210 else if i=2 then 407313 else if i=3 then 1722506 else if i=4 then 6820916 else if i=5 then 6944054 else if i=6 then 7223093 else if i=7 then 10519241 else if i=8 then 10590212 else if i=9 then 50403341 else if i=10 then 52123791 else if i=11 then 57220157 else if i=12 then 60922573 else if i=13 then 104883072 else if i=14 then 105281425 else if i=15 then 201588846 else if i=16 then 208409726 else if i=17 then 239344657 else if i=18 then 249928725 else if i=19 then 251992175 else if i=20 then 258808959 else if i=21 then 286262128 else if i=22 then 286668657 else if i=23 then 286929925 else if i=24 then 293082996 else if i=25 then 293484405 else if i=26 then 297516037 else if i=27 then 411073536 else if i=28 then 411172146 else if i=29 then 411467537 else if i=30 then 412777610 else if i=31 then 417889332 else if i=32 then 417987894 else if i=33 then 461470733 else if i=34 then 463174799 else if i=35 then 515932032 else if i=36 then 516325265 else if i=37 then 526269461 else if i=38 then 536853525 else if i=39 then 536870911 else 0
set_option maxHeartbeats 0 in
theorem exclude17386 (p q : BitVec 2) (a b c d : I) : evaluate bank17386 p q a b c d ≠ 536838144 := by
  unfold evaluate bank17386 gate
  bv_decide (config := {timeout := 90})
end PEqualNP.Outside.L_meta_9755_aux.FullBank
