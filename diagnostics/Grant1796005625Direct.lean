import Mathlib
import PEqualNP.Defs

namespace Check19144
open PEqualNP.CircuitLowerBounds PEqualNP.Represents

def codes : List (Nat × Nat × Nat) := [(1,1,40),(1,13,60),(1,2,37),(1,66,65),(1,27,67),(1,15,28),(1,11,30),(1,56,70),(1,65,71),(1,3,4),(1,43,73),(1,1,54),(1,0,47),(1,39,76),(1,41,77),(1,54,78),(1,20,33),(1,5,80),(1,58,81),(1,82,43),(1,46,83),(1,84,79),(1,10,36),(1,23,86),(1,63,87),(0,88,85),(1,26,61),(1,90,89),(1,91,75),(1,92,74),(1,47,93),(0,94,72),(1,6,95),(1,86,96),(1,35,97),(1,91,98),(1,11,99),(1,55,100),(1,59,66),(1,102,101),(1,24,82),(0,104,103),(1,105,52),(1,106,69),(1,31,43),(1,62,108),(1,12,109),(1,34,59),(1,111,110),(1,17,45),(1,113,40),(1,70,114),(1,115,112),(0,116,107),(1,8,117),(1,49,118),(1,58,63),(1,120,119),(1,16,121),(1,65,122),(1,22,123),(1,36,124),(1,92,125),(0,112,126),(1,25,127),(1,128,32),(1,21,129),(1,4,130),(1,131,68),(1,12,118),(1,133,98),(1,18,53),(1,135,134),(1,44,46),(1,52,137),(1,115,138),(1,94,139),(0,140,136),(1,28,141),(1,62,142),(1,143,132),(1,98,79),(0,145,144),(1,51,146),(1,138,147),(1,29,106),(1,77,143),(1,150,149),(1,37,151),(1,68,152),(1,129,150),(1,33,50),(1,45,147),(1,2,156),(1,157,155),(0,158,154),(1,9,159),(1,160,135),(1,161,153),(0,38,162),(1,14,163),(1,48,164),(1,165,148),(0,132,166),(1,167,64),(1,8,34),(1,169,168),(1,24,55),(1,171,42),(1,172,170),(1,6,130),(1,165,174),(0,175,173),(1,21,91),(1,146,172),(1,178,177),(1,57,179),(1,16,152),(0,181,180),(0,27,103),(1,51,149),(1,102,184),(1,74,122),(0,186,185),(1,187,183),(1,75,84),(1,39,160),(1,15,41),(1,191,190),(1,3,192),(1,157,193),(0,194,189),(1,195,188),(1,125,184),(0,162,197),(1,57,80),(1,199,198),(1,35,200),(1,4,50),(1,202,192),(0,203,201),(1,109,114),(1,0,42),(1,19,206),(1,41,207),(1,208,205),(1,44,207),(0,210,139),(1,38,161),(1,212,171),(1,213,211),(0,214,209),(1,215,204),(1,216,196),(1,210,155),(1,7,22),(0,219,218),(1,220,217),(1,221,182),(0,124,200),(1,62,223),(1,19,224),(1,165,202),(1,226,225),(1,135,191),(1,87,129),(1,229,228),(0,230,227),(1,231,222),(1,232,176)]
def rows : List Nat := [4072437107,1493772957,3292776642,492324922,460948155,2827494032,1959853349,267266,1752803493,3596250906,1951792035,609258522,810590224,1751485141,278923061,1582655758,1790444708,11539544,4098338624,11563857,2827756176,1088018364,1076106374,1409646722,1754378169,1356724126,1429242046,683770104,1791536798,2793803392,542149656,284168272]
def board (u v : Fin 32) := (rows.getD u.val 0).testBit v.val
def make (t : Nat × Nat × Nat) : Gate :=
  ⟨if t.1=0 then .and else .or,[t.2.1,t.2.2]⟩
def spur (k : Nat) (side : Bool) : Circuit :=
  let t := codes.getD k (0,0,0)
  let a := if side then t.2.2 else t.2.1
  ⟨(codes.set k (1,a,a)).map make,233⟩
def bad : List Nat := [456,32,28,416,5,70,28,5,5,870,898,482,963,353,363,56,56,60,133,99,99,203,86,34,79,0,0,71,0,329,0,150,65,644,65,164,65,122,107,65,65,78,4,164,4,320,4,737,4,31,68,2,29,833,4,29,34,221,99,35,35,207,11,188,56,192,56,36,36,35,218,189,189,353,189,183,81,123,183,187,183,771,26,27,116,183,482,187,43,996,43,62,43,388,59,34,43,34,205,547,8,205,8,353,187,353,2,52,187,258,187,81,95,218,81,95,81,514,258,316,258,706,258,292,258,34,2,17,34,801,0,34,0,674,0,135,5,0,269,397,35,269,21,582,35,591,14,12,12,20,12,8,204,35,11,3,35,897,35,30,0,30,0,35,2,37,150,19,192,684,116,935,94,1,183,10,10,325,263,70,1,801,18,1,19,45,19,65,1,19,33,2,1,289,21,18,70,277,38,2,70,448,70,48,192,70,64,16,32,70,194,256,32,194,23,768,10,183,32,202,32,194,32,48,16,2,29,677,10,71,29,10,10,25,10,522,2,42,864,3,116,115,115,81,81,101,11,27,867,81,65,39,289,39,41,481,39,41,39,97,39,45,7,11,81,39,307,263,7,145,129,153,263,129,129,291,338,128,263,129,7,3,296,94,234,6,6,614,6,297,94,6,8,236,2,40,18,6,567,6,8,6,38,2,129,6,39,6,225,234,705,225,224,2,1,225,10,1,260,68,277,766,277,608,128,336,277,128,137,149,128,336,137,128,9,16,1,128,32,1]
def rowAt (i : Nat) : Fin 32 := ⟨(bad.getD i 0 / 32)%32, Nat.mod_lt _ (by decide)⟩
def colAt (i : Nat) : Fin 32 := ⟨bad.getD i 0%32, Nat.mod_lt _ (by decide)⟩
def challenge (i : Nat) :=
  let u := rowAt i
  let v := colAt i
  decide ((spur (i/2) (i%2=1)).eval (oneEach u v) ≠ board u v)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part0 : ∀ t : Fin 10, challenge (0+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part1 : ∀ t : Fin 10, challenge (10+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part2 : ∀ t : Fin 10, challenge (20+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part3 : ∀ t : Fin 10, challenge (30+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part4 : ∀ t : Fin 10, challenge (40+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part5 : ∀ t : Fin 10, challenge (50+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part6 : ∀ t : Fin 10, challenge (60+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part7 : ∀ t : Fin 10, challenge (70+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part8 : ∀ t : Fin 10, challenge (80+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part9 : ∀ t : Fin 10, challenge (90+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part10 : ∀ t : Fin 10, challenge (100+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part11 : ∀ t : Fin 10, challenge (110+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part12 : ∀ t : Fin 10, challenge (120+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part13 : ∀ t : Fin 10, challenge (130+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part14 : ∀ t : Fin 10, challenge (140+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part15 : ∀ t : Fin 10, challenge (150+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part16 : ∀ t : Fin 10, challenge (160+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part17 : ∀ t : Fin 10, challenge (170+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part18 : ∀ t : Fin 10, challenge (180+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part19 : ∀ t : Fin 10, challenge (190+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part20 : ∀ t : Fin 10, challenge (200+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part21 : ∀ t : Fin 10, challenge (210+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part22 : ∀ t : Fin 10, challenge (220+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part23 : ∀ t : Fin 10, challenge (230+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part24 : ∀ t : Fin 10, challenge (240+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part25 : ∀ t : Fin 10, challenge (250+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part26 : ∀ t : Fin 10, challenge (260+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part27 : ∀ t : Fin 10, challenge (270+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part28 : ∀ t : Fin 10, challenge (280+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part29 : ∀ t : Fin 10, challenge (290+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part30 : ∀ t : Fin 10, challenge (300+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part31 : ∀ t : Fin 10, challenge (310+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part32 : ∀ t : Fin 10, challenge (320+t.val)=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem part33 : ∀ t : Fin 10, challenge (330+t.val)=true := by decide +kernel

theorem all (i : Fin 340) : challenge i.val=true := by
  let p : Fin 34 := ⟨i.val/10,by omega⟩
  let t : Fin 10 := ⟨i.val%10,by omega⟩
  have how : 10*p.val+t.val=i.val := by dsimp [p,t]; omega
  rw [←how]
  fin_cases p
  · exact part0 t
  · exact part1 t
  · exact part2 t
  · exact part3 t
  · exact part4 t
  · exact part5 t
  · exact part6 t
  · exact part7 t
  · exact part8 t
  · exact part9 t
  · exact part10 t
  · exact part11 t
  · exact part12 t
  · exact part13 t
  · exact part14 t
  · exact part15 t
  · exact part16 t
  · exact part17 t
  · exact part18 t
  · exact part19 t
  · exact part20 t
  · exact part21 t
  · exact part22 t
  · exact part23 t
  · exact part24 t
  · exact part25 t
  · exact part26 t
  · exact part27 t
  · exact part28 t
  · exact part29 t
  · exact part30 t
  · exact part31 t
  · exact part32 t
  · exact part33 t

theorem physical (j : Fin 170) (b : Bool) : ¬Represents board (spur j.val b) := by
  let i : Fin 340 := ⟨2*j.val+(if b then 1 else 0), by cases b <;> simp <;> omega⟩
  have h := all i
  have div : i.val/2=j.val := by cases b <;> simp [i] <;> omega
  have bit : decide (i.val%2=1)=b := by cases b <;> simp [i] <;> omega
  intro rep
  have ne := of_decide_eq_true h
  change (spur (i.val/2) (decide (i.val%2=1))).eval _ ≠ board _ _ at ne
  rw [div,bit] at ne
  exact ne (rep (rowAt i.val) (colAt i.val))

end Check19144
