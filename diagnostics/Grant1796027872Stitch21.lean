import PEqualNP.Defs
namespace Research10009.StitchPrice
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
abbrev V := Fin 31
abbrev T := Fin 21
abbrev D := Fin 31
abbrev Box := Finset V × Finset V
def matrix : V → Nat := ![1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736]
def stock : D → Nat := ![0,3834113,5115916,16818375,27535880,34213928,34408529,125109256,134857226,178274452,271745281,310527750,470155680,482347040,550538272,604304656,604304688,809517128,817905736,840442144,940644373,1074792080,1074792081,1078857732,1080048066,1094734881,1140985914,1417748480,1417748608,1628438945,1829405248]
def row : T → V := ![21,6,4,2,7,26,20,29,10,17,21,6,6,1,16,7,1,21,6,21,8]
def col : T → V := ![13,14,1,30,26,5,16,3,15,14,6,23,11,2,14,3,1,19,28,14,27]
def tagL : T → Nat := ![1025008683,471212569,6291520,8388612,487045649,2023634551,537396226,1484808381,33554432,471212569,1563423153,997326345,1476791707,2048,471212569,1484808381,256,1074150209,1583768049,471212569,102400]
def tagR : T → Nat := ![1026,393216,585122071,33162599,811597824,12288,980402249,114688,586026543,75497476,128,16777216,1073741824,41946231,135266304,8,585122071,512,64,16,1182892389]
def p (v : V) := (1865535 : Nat).testBit v.val
def region (s : Bool) (q : V) := if s then p q else !(p q)
def word (a : D) (q : V) := (stock a).testBit q.val
def bit (s : Bool) (t : T) (a : D) := (if s then tagL t else tagR t).testBit a.val
abbrev Can (s : Bool) (t : T) (a : D) :=
  (region s (row t)=true → word a (row t)=true) ∧
  (∀ q : V,region s q=true → word a q=true → (matrix q).testBit (col t).val=false)
theorem literal : ∀ t : T,(matrix (row t)).testBit (col t).val=false := by decide +kernel
theorem marks_true_0 : ∀ a : D, Can true 0 a → bit true 0 a=true := by decide +kernel
theorem marks_true_1 : ∀ a : D, Can true 1 a → bit true 1 a=true := by decide +kernel
theorem marks_true_2 : ∀ a : D, Can true 2 a → bit true 2 a=true := by decide +kernel
theorem marks_true_3 : ∀ a : D, Can true 3 a → bit true 3 a=true := by decide +kernel
theorem marks_true_4 : ∀ a : D, Can true 4 a → bit true 4 a=true := by decide +kernel
theorem marks_true_5 : ∀ a : D, Can true 5 a → bit true 5 a=true := by decide +kernel
theorem marks_true_6 : ∀ a : D, Can true 6 a → bit true 6 a=true := by decide +kernel
theorem marks_true_7 : ∀ a : D, Can true 7 a → bit true 7 a=true := by decide +kernel
theorem marks_true_8 : ∀ a : D, Can true 8 a → bit true 8 a=true := by decide +kernel
theorem marks_true_9 : ∀ a : D, Can true 9 a → bit true 9 a=true := by decide +kernel
theorem marks_true_10 : ∀ a : D, Can true 10 a → bit true 10 a=true := by decide +kernel
theorem marks_true_11 : ∀ a : D, Can true 11 a → bit true 11 a=true := by decide +kernel
theorem marks_true_12 : ∀ a : D, Can true 12 a → bit true 12 a=true := by decide +kernel
theorem marks_true_13 : ∀ a : D, Can true 13 a → bit true 13 a=true := by decide +kernel
theorem marks_true_14 : ∀ a : D, Can true 14 a → bit true 14 a=true := by decide +kernel
theorem marks_true_15 : ∀ a : D, Can true 15 a → bit true 15 a=true := by decide +kernel
theorem marks_true_16 : ∀ a : D, Can true 16 a → bit true 16 a=true := by decide +kernel
theorem marks_true_17 : ∀ a : D, Can true 17 a → bit true 17 a=true := by decide +kernel
theorem marks_true_18 : ∀ a : D, Can true 18 a → bit true 18 a=true := by decide +kernel
theorem marks_true_19 : ∀ a : D, Can true 19 a → bit true 19 a=true := by decide +kernel
theorem marks_true_20 : ∀ a : D, Can true 20 a → bit true 20 a=true := by decide +kernel
theorem marks_false_0 : ∀ a : D, Can false 0 a → bit false 0 a=true := by decide +kernel
theorem marks_false_1 : ∀ a : D, Can false 1 a → bit false 1 a=true := by decide +kernel
theorem marks_false_2 : ∀ a : D, Can false 2 a → bit false 2 a=true := by decide +kernel
theorem marks_false_3 : ∀ a : D, Can false 3 a → bit false 3 a=true := by decide +kernel
theorem marks_false_4 : ∀ a : D, Can false 4 a → bit false 4 a=true := by decide +kernel
theorem marks_false_5 : ∀ a : D, Can false 5 a → bit false 5 a=true := by decide +kernel
theorem marks_false_6 : ∀ a : D, Can false 6 a → bit false 6 a=true := by decide +kernel
theorem marks_false_7 : ∀ a : D, Can false 7 a → bit false 7 a=true := by decide +kernel
theorem marks_false_8 : ∀ a : D, Can false 8 a → bit false 8 a=true := by decide +kernel
theorem marks_false_9 : ∀ a : D, Can false 9 a → bit false 9 a=true := by decide +kernel
theorem marks_false_10 : ∀ a : D, Can false 10 a → bit false 10 a=true := by decide +kernel
theorem marks_false_11 : ∀ a : D, Can false 11 a → bit false 11 a=true := by decide +kernel
theorem marks_false_12 : ∀ a : D, Can false 12 a → bit false 12 a=true := by decide +kernel
theorem marks_false_13 : ∀ a : D, Can false 13 a → bit false 13 a=true := by decide +kernel
theorem marks_false_14 : ∀ a : D, Can false 14 a → bit false 14 a=true := by decide +kernel
theorem marks_false_15 : ∀ a : D, Can false 15 a → bit false 15 a=true := by decide +kernel
theorem marks_false_16 : ∀ a : D, Can false 16 a → bit false 16 a=true := by decide +kernel
theorem marks_false_17 : ∀ a : D, Can false 17 a → bit false 17 a=true := by decide +kernel
theorem marks_false_18 : ∀ a : D, Can false 18 a → bit false 18 a=true := by decide +kernel
theorem marks_false_19 : ∀ a : D, Can false 19 a → bit false 19 a=true := by decide +kernel
theorem marks_false_20 : ∀ a : D, Can false 20 a → bit false 20 a=true := by decide +kernel
theorem marks : ∀ s t a,Can s t a → bit s t a=true := by
  intro s t
  cases s
  · fin_cases t
    · exact marks_false_0
    · exact marks_false_1
    · exact marks_false_2
    · exact marks_false_3
    · exact marks_false_4
    · exact marks_false_5
    · exact marks_false_6
    · exact marks_false_7
    · exact marks_false_8
    · exact marks_false_9
    · exact marks_false_10
    · exact marks_false_11
    · exact marks_false_12
    · exact marks_false_13
    · exact marks_false_14
    · exact marks_false_15
    · exact marks_false_16
    · exact marks_false_17
    · exact marks_false_18
    · exact marks_false_19
    · exact marks_false_20
  · fin_cases t
    · exact marks_true_0
    · exact marks_true_1
    · exact marks_true_2
    · exact marks_true_3
    · exact marks_true_4
    · exact marks_true_5
    · exact marks_true_6
    · exact marks_true_7
    · exact marks_true_8
    · exact marks_true_9
    · exact marks_true_10
    · exact marks_true_11
    · exact marks_true_12
    · exact marks_true_13
    · exact marks_true_14
    · exact marks_true_15
    · exact marks_true_16
    · exact marks_true_17
    · exact marks_true_18
    · exact marks_true_19
    · exact marks_true_20
theorem separation : ∀ t u : T,
    (∃ a : D, bit true t a=true ∧ bit true u a=true) →
    (∃ b : D, bit false t b=true ∧ bit false u b=true) → t=u := by decide +kernel

theorem physical (bs : List Box)
    (legal : ∀ b∈bs,∀ i∈b.1,∀ j∈b.2, (matrix i).testBit j.val=false)
    (cover : ∀ (i j : V),(matrix i).testBit j.val=false → ∃ b∈bs,i∈b.1 ∧ j∈b.2)
    (source : ∀ b∈bs,∀ s : Bool,∃ a : D, ∀ q,region s q=true → (q∈b.1 ↔ word a q=true)) :
    21 ≤ bs.length := by
  classical
  have owners (t : T) : ∃ i : Fin bs.length,row t∈(bs.get i).1 ∧ col t∈(bs.get i).2 := by
    obtain ⟨b,hb,hr,hc⟩ := cover _ _ (literal t)
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hb
    exact ⟨i,by simpa only [eq] using hr,by simpa only [eq] using hc⟩
  choose own hr hc using owners
  have witness (t u : T) (same : own t=own u) (s : Bool) :
      ∃ a : D,bit s t a=true ∧ bit s u a=true := by
    let b := bs.get (own t)
    have hb : b∈bs := List.get_mem ..
    obtain ⟨a,matchRow⟩ := source b hb s
    have one (x : T) (r : row x∈b.1) (c : col x∈b.2) : bit s x a=true := by
      apply marks
      exact ⟨fun h => (matchRow _ h).1 r,fun q h w => legal b hb q ((matchRow q h).2 w) _ c⟩
    refine ⟨a,one t (hr t) (hc t),one u ?_ ?_⟩
    · change row u∈(bs.get (own t)).1
      simpa only [same] using hr u
    · change col u∈(bs.get (own t)).2
      simpa only [same] using hc u
  have inj : Function.Injective own := fun t u h => separation t u (witness t u h true) (witness t u h false)
  simpa using Fintype.card_le_of_injective own inj
end Research10009.StitchPrice
