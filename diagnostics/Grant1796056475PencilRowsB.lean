import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796056475Pencils

def points : Finset ℕ := {0,1,3,9}
def bad (r : Fin 9) : Finset ℕ := {26+4*r.val,27+4*r.val,28+4*r.val}

theorem escape (K : Finset ℕ) (budget : K.card ≤ 12) (hpts : points ⊆ K) :
    ∃ r : Fin 9, ∀ w ∈ K, w ∉ bad r := by
  classical
  by_contra! no
  have separate {r t : Fin 9} {w : ℕ} (a:w∈bad r) (b:w∈bad t) : r=t := by
    simp only [bad,Finset.mem_insert,Finset.mem_singleton] at a b
    apply Fin.ext
    rcases a with a|a|a <;> rcases b with b|b|b <;> omega
  have outside {r : Fin 9} {w : ℕ} (a:w∈bad r) : w∉points := by
    simp only [bad,Finset.mem_insert,Finset.mem_singleton] at a
    simp only [points,Finset.mem_insert,Finset.mem_singleton,not_or]
    rcases a with h|h|h <;> omega
  let port (r:Fin 9) : ↥(K \ points) :=
    ⟨(no r).choose, Finset.mem_sdiff.mpr ⟨(no r).choose_spec.1,outside (no r).choose_spec.2⟩⟩
  have inject : Function.Injective port := by
    intro r t eqn
    have hs : (no r).choose=(no t).choose := congrArg (fun u : ↥(K \ points) => u.val) eqn
    exact separate ((no r).choose_spec.2) (hs.symm ▸ (no t).choose_spec.2)
  have card:=Fintype.card_le_of_injective port inject
  simp only [Fintype.card_fin,Fintype.card_coe,Finset.card_sdiff_of_subset hpts] at card
  have four:points.card=4:=by decide
  omega

end PEqualNP.Outside.Grant1796056475Pencils

namespace PEqualNP.Outside.Grant1796056475Pencils
open PEqualNP.CircuitLowerBounds
abbrev Word := BitVec 513
def word (a:List Nat) : Word := BitVec.ofNat 513 (a.foldr (fun lo high=>lo+2^60*high) 0)
abbrev Instr := Bool × Nat × Nat
def update (bank:List Word) (g:Instr) := bank ++
  [if g.1 then (bank.getD g.2.1 0 ||| bank.getD g.2.2 0) else bank.getD g.2.1 0 &&& bank.getD g.2.2 0]
def layout : List Instr := [(true,14,15), (true,26,19), (true,27,25), (false,2,28), (true,14,16), (true,30,17), (true,31,21), (false,4,32), (true,15,17), (true,34,18), (true,35,22), (false,5,36), (true,16,18), (true,38,19), (true,39,23), (false,6,40), (true,17,19), (true,42,20), (true,43,24), (false,7,44), (true,18,20), (true,46,21), (true,47,25), (false,8,48), (true,14,20), (true,50,22), (true,51,23), (false,10,52), (true,15,21), (true,54,23), (true,55,24), (false,11,56), (true,16,22), (true,58,24), (true,59,25), (false,12,60), (true,29,33), (true,62,37), (true,63,41), (true,64,45), (true,65,49), (true,66,53), (true,67,57), (true,68,61), (true,17,23), (true,70,25), (true,14,18), (true,72,24), (true,15,16), (true,74,20), (true,19,21), (true,76,22)]
def ports : List Word := [(word [768614336404564650,768614336404564650,768614336404564650,768614336404564650,768614336404564650,768614336404564650,768614336404564650,768614336404564650,2863311530]),(word [922337203685477580,922337203685477580,922337203685477580,922337203685477580,922337203685477580,922337203685477580,922337203685477580,922337203685477580,3435973836]),(word [67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880,1085102592571150095,4042322160]),(word [1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,1081144290312257280,4486075893411855,71777214294589695,1148435428713435120,4278255360]),(word [1152640033925038080,1148417973697904655,1080865010063769855,17591917613055,281470681808895,4503530908942320,72056494543077120,1152903912689233920,8589869056]),(word [1152921500311879680,1152921435887370255,1152920405095219455,1152903912420806655,1152640029630201855,1148417904980525055,1080863910585696255,268435455,4294967295]),(word [0,1152921504606846960,255,1152921504606842880,65535,1152921504605798400,16777215,1152921504338411520,4294967295]),(word [0,0,1152921504606846720,1152921504606846975,65535,0,1152921504590069760,1152921504606846975,4294967295]),(word [0,0,0,0,1152921504606781440,1152921504606846975,1152921504606846975,1152921504606846975,4294967295]),(word [0,0,0,0,0,0,0,0,4294967296])]
def rawMap : List (List Nat) := [[0,1,9,2,10,10,10,10,10,3,10,10,10,8,5,6,10,10,10,7,10,10,10,10,10,4],[0,1,10,2,9,10,10,10,10,3,10,10,10,8,5,10,6,4,10,10,10,7,10,10,10,10],[0,1,10,2,10,9,10,10,10,3,10,10,10,8,10,6,10,4,5,10,10,10,7,10,10,10],[0,1,10,2,10,10,9,10,10,3,10,10,10,8,10,10,6,10,5,7,10,10,10,4,10,10],[0,1,10,2,10,10,10,9,10,3,10,10,10,8,10,10,10,4,10,7,6,10,10,10,5,10],[0,1,10,2,10,10,10,10,9,3,10,10,10,8,10,10,10,10,5,10,6,7,10,10,10,4],[0,1,10,2,10,10,10,10,10,3,9,10,10,8,5,10,10,10,10,10,6,10,7,4,10,10],[0,1,10,2,10,10,10,10,10,3,10,9,10,8,10,6,10,10,10,10,10,7,10,4,5,10],[0,1,10,2,10,10,10,10,10,3,10,10,9,8,10,10,6,10,10,10,10,10,7,10,5,4]]
def aliasMap : List (List Nat) := [[0,1,9,2,10,10,10,10,10,3,10,10,10,8,5,6,10,10,10,7,10,10,10,10,10,4,10,10,10,9,5,5,5,10,6,6,6,10,10,7,7,10,7,7,7,10,10,10,4,10,5,5,5,10,6,6,6,10,10,10,4,10,9,9,9,9,9,9,9,9,10,4,5,5,6,6,7,7],[0,1,10,2,9,10,10,10,10,3,10,10,10,8,5,10,6,4,10,10,10,7,10,10,10,10,5,5,5,10,10,10,10,9,4,4,4,10,6,6,6,10,4,4,4,10,10,7,7,10,5,5,5,10,7,7,7,10,6,6,6,10,9,9,9,9,9,9,9,9,4,4,5,5,6,6,7,7],[0,1,10,2,10,9,10,10,10,3,10,10,10,8,10,6,10,4,5,10,10,10,7,10,10,10,6,6,6,10,10,4,4,10,10,10,10,9,5,5,5,10,4,4,4,10,5,5,5,10,10,7,7,10,6,6,6,10,7,7,7,10,10,9,9,9,9,9,9,9,4,4,5,5,6,6,10,7],[0,1,10,2,10,10,9,10,10,3,10,10,10,8,10,10,6,10,5,7,10,10,10,4,10,10,10,7,7,10,6,6,6,10,10,5,5,10,10,10,10,9,7,7,7,10,5,5,5,10,10,10,4,10,10,4,4,10,6,6,6,10,10,10,9,9,9,9,9,9,4,4,5,5,6,6,7,7],[0,1,10,2,10,10,10,9,10,3,10,10,10,8,10,10,10,4,10,7,6,10,10,10,5,10,10,7,7,10,10,4,4,10,4,4,4,10,10,7,7,10,10,10,10,9,6,6,6,10,6,6,6,10,10,10,5,10,10,5,5,10,10,10,10,9,9,9,9,9,4,4,10,5,10,6,7,7],[0,1,10,2,10,10,10,10,9,3,10,10,10,8,10,10,10,10,5,10,6,7,10,10,10,4,10,10,4,10,10,10,7,10,10,5,5,10,5,5,5,10,10,6,6,10,10,10,10,9,6,6,6,10,7,7,7,10,10,10,4,10,10,10,10,10,9,9,9,9,10,4,5,5,10,6,7,7],[0,1,10,2,10,10,10,10,10,3,9,10,10,8,5,10,10,10,10,10,6,10,7,4,10,10,5,5,5,10,5,5,5,10,10,10,7,10,10,10,4,10,10,6,6,10,6,6,6,10,10,10,10,9,10,4,4,10,7,7,7,10,10,10,10,10,10,9,9,9,4,4,5,5,10,6,10,7],[0,1,10,2,10,10,10,10,10,3,10,9,10,8,10,6,10,10,10,10,10,7,10,4,5,10,6,6,6,10,10,10,7,10,6,6,6,10,10,10,4,10,10,10,5,10,10,7,7,10,10,10,4,10,10,10,10,9,10,5,5,10,10,10,10,10,10,10,9,9,4,4,10,5,6,6,7,7],[0,1,10,2,10,10,10,10,10,3,10,10,9,8,10,10,6,10,10,10,10,10,7,10,5,4,10,10,4,10,6,6,6,10,10,10,7,10,6,6,6,10,10,10,5,10,10,10,4,10,10,7,7,10,10,10,5,10,10,10,10,9,10,10,10,10,10,10,10,9,10,4,10,5,6,6,10,7]]

def raw (r:Fin 9) : List Word := ((rawMap.getD r.val [])).map (fun i=>ports.getD i 0)
def computed (r:Fin 9) := layout.foldl update (raw r)
def aliasIndex (r:Fin 9) (i:Nat) := ((aliasMap.getD r.val []).getD i 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem pencilRows : ∀ (r:Fin 9) (w:Fin 78),w.val∉bad r →
    (computed r).getD w.val 0=ports.getD (aliasIndex r w.val) 0 := by decide +kernel
set_option maxRecDepth 16000 in
theorem boundedAlias : ∀ r:Fin 9, ∀ w:Fin 78, aliasIndex r w.val ≤ 10 := by decide +kernel
theorem fullLength (r:Fin 9) : (computed r).length=78 := by
  fin_cases r <;> decide +kernel
def inputTerm (x:Fin 9→Bool) : Bool := x 0 && (x 4 || x 8) || (x 1 && (x 5 || x 8)) ||
   (x 2 && (x 6 || x 8)) || (x 3 && (x 7 || x 8))
def ptIndex (p:Fin 13) : Fin 26 := Fin.castAdd 13 p
def lineIndex (p:Fin 13) : Fin 26 := Fin.natAdd 13 p
def coInput (r:Fin 9) (t:Nat) (j:Fin 26) : Bool := ((raw r).getD j.val 0).getLsbD t
def trueFlag (v:Fin 26→Bool) := decide (∃ p l : Fin 13, p∈PEqualNP.HeptadCover.singerLines3 l ∧
    v (ptIndex p)=true ∧ v (lineIndex l)=true)
def rawWord (j:Fin 9) (t:Nat):Bool := (ports.getD j.val 0).getLsbD t
def flags : List (Fin 13 × Fin 13) := [(0,0), (1,0), (3,0), (9,0), (1,1), (2,1), (4,1), (10,1), (2,2), (3,2), (5,2), (11,2), (3,3), (4,3), (6,3), (12,3), (0,4), (4,4), (5,4), (7,4), (1,5), (5,5), (6,5), (8,5), (2,6), (6,6), (7,6), (9,6), (3,7), (7,7), (8,7), (10,7), (4,8), (8,8), (9,8), (11,8), (5,9), (9,9), (10,9), (12,9), (0,10), (6,10), (10,10), (11,10), (1,11), (7,11), (11,11), (12,11), (0,12), (2,12), (8,12), (12,12)]
def targetWord : Word := (word [1076022540396789760,1148364920915431182,1080807834049773822,1152868726706475006,1152640025335103486,1148417836258951151,1080862811040513791,1152903912152363007,8589869054])

set_option maxRecDepth 16000 in
theorem flagsExact : ∀ p l:Fin 13,(p,l)∈flags ↔ p∈PEqualNP.HeptadCover.singerLines3 l := by decide +kernel
def pairW (r:Fin 9) (e:Fin 13 × Fin 13) : Word := ((raw r).getD e.1.val 0) &&& ((raw r).getD (13+e.2.val) 0)
def formula (r:Fin 9) : Word := (flags.map (pairW r)).foldl (· ||| ·) 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem geometry : ∀ r:Fin 9,formula r=targetWord := by decide +kernel
def decode (t:Fin 512) (i:Fin 9) := t.val.testBit i.val
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem targetRows : (∀ t:Fin 512, targetWord.getLsbD t.val=inputTerm (decode t)) ∧
    targetWord.getLsbD 512=true := by decide +kernel
end PEqualNP.Outside.Grant1796056475Pencils
