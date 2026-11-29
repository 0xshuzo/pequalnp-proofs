import PEqualNP.Outside.L_meta_9825
namespace PEqualNP.Outside.L_meta_9822.FirstDeck
open PEqualNP.Outside.L_meta_9825.Engine
set_option maxRecDepth 16000
def goal : Sig := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0ffffffffffffffffffffffffffffffffffffffffffffffffffffeaeaffffc0c0fffffffffffffffffffffffffffafff0ffffffffffffffffffffffffffeaffc0fffffffffffefcfcfffffffffffaf0f0ffeeeeeeffeeccccffeaeaeaffeac0c0
def raw (i : Nat) := inputs.getD i zero
def withGate (d a b : Nat) := bin d (raw a) (raw b) :: inputs
theorem gp : proper goal := by decide +kernel
theorem dp : proper (graphGoal 767) := proper_of _ (by decide +kernel)
def chart0 := ([128, 97, 98, 131, 84, 133, 150, 151] : List Nat).map swapRows ++ fixRows 1 0
def chart3 := ([16, 82, 131, 100] : List Nat).map swapRows ++ fixRows 8 0

theorem branch {v d a b} (ms : List Move) (p n : Row)
    (h : checkLift ms goal (withGate d a b) (varsX 767) (graphGoal 767)
      [(raw v,p,n)] = true) :
    Lower true (withGate d a b) goal 15 := by
  have z := lift_ok h gp dp h767_14
  simpa only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
    Finset.insert_empty_eq,Finset.card_singleton] using z
theorem first0_1_0 : Lower true (withGate 0 0 1) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_1_1 : Lower true (withGate 1 0 1) goal 15 :=
  branch (v:=0) chart0 18 19 (by decide +kernel)
theorem first0_1_2 : Lower true (withGate 2 0 1) goal 15 :=
  branch (v:=0) chart0 18 19 (by decide +kernel)
theorem first0_1_3 : Lower true (withGate 3 0 1) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_2_0 : Lower true (withGate 0 0 2) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_2_1 : Lower true (withGate 1 0 2) goal 15 :=
  branch (v:=0) chart0 20 21 (by decide +kernel)
theorem first0_2_2 : Lower true (withGate 2 0 2) goal 15 :=
  branch (v:=0) chart0 20 21 (by decide +kernel)
theorem first0_2_3 : Lower true (withGate 3 0 2) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_3_0 : Lower true (withGate 0 0 3) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_3_1 : Lower true (withGate 1 0 3) goal 15 :=
  branch (v:=0) chart0 40 41 (by decide +kernel)
theorem first0_3_2 : Lower true (withGate 2 0 3) goal 15 :=
  branch (v:=0) chart0 40 41 (by decide +kernel)
theorem first0_3_3 : Lower true (withGate 3 0 3) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_4_0 : Lower true (withGate 0 0 4) goal 15 :=
  branch (v:=0) chart0 32 33 (by decide +kernel)
theorem first0_4_1 : Lower true (withGate 1 0 4) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_4_2 : Lower true (withGate 2 0 4) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_4_3 : Lower true (withGate 3 0 4) goal 15 :=
  branch (v:=0) chart0 32 33 (by decide +kernel)
theorem first0_5_0 : Lower true (withGate 0 0 5) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_5_1 : Lower true (withGate 1 0 5) goal 15 :=
  branch (v:=0) chart0 32 33 (by decide +kernel)
theorem first0_5_2 : Lower true (withGate 2 0 5) goal 15 :=
  branch (v:=0) chart0 32 33 (by decide +kernel)
theorem first0_5_3 : Lower true (withGate 3 0 5) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_6_0 : Lower true (withGate 0 0 6) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_6_1 : Lower true (withGate 1 0 6) goal 15 :=
  branch (v:=0) chart0 80 81 (by decide +kernel)
theorem first0_6_2 : Lower true (withGate 2 0 6) goal 15 :=
  branch (v:=0) chart0 80 81 (by decide +kernel)
theorem first0_6_3 : Lower true (withGate 3 0 6) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_7_0 : Lower true (withGate 0 0 7) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_7_1 : Lower true (withGate 1 0 7) goal 15 :=
  branch (v:=0) chart0 144 145 (by decide +kernel)
theorem first0_7_2 : Lower true (withGate 2 0 7) goal 15 :=
  branch (v:=0) chart0 144 145 (by decide +kernel)
theorem first0_7_3 : Lower true (withGate 3 0 7) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_8_0 : Lower true (withGate 0 0 8) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_8_1 : Lower true (withGate 1 0 8) goal 15 :=
  branch (v:=0) chart0 272 273 (by decide +kernel)
theorem first0_8_2 : Lower true (withGate 2 0 8) goal 15 :=
  branch (v:=0) chart0 272 273 (by decide +kernel)
theorem first0_8_3 : Lower true (withGate 3 0 8) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_9_0 : Lower true (withGate 0 0 9) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first0_9_1 : Lower true (withGate 1 0 9) goal 15 :=
  branch (v:=0) chart0 544 545 (by decide +kernel)
theorem first0_9_2 : Lower true (withGate 2 0 9) goal 15 :=
  branch (v:=0) chart0 544 545 (by decide +kernel)
theorem first0_9_3 : Lower true (withGate 3 0 9) goal 15 :=
  branch (v:=0) chart0 16 17 (by decide +kernel)
theorem first1_3_0 : Lower true (withGate 0 1 3) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first1_3_1 : Lower true (withGate 1 1 3) goal 15 :=
  branch (v:=3) chart3 18 26 (by decide +kernel)
theorem first1_3_2 : Lower true (withGate 2 1 3) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first1_3_3 : Lower true (withGate 3 1 3) goal 15 :=
  branch (v:=3) chart3 18 26 (by decide +kernel)
theorem first2_3_0 : Lower true (withGate 0 2 3) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first2_3_1 : Lower true (withGate 1 2 3) goal 15 :=
  branch (v:=3) chart3 20 28 (by decide +kernel)
theorem first2_3_2 : Lower true (withGate 2 2 3) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first2_3_3 : Lower true (withGate 3 2 3) goal 15 :=
  branch (v:=3) chart3 20 28 (by decide +kernel)
theorem first3_4_0 : Lower true (withGate 0 3 4) goal 15 :=
  branch (v:=3) chart3 256 264 (by decide +kernel)
theorem first3_4_1 : Lower true (withGate 1 3 4) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_4_2 : Lower true (withGate 2 3 4) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_4_3 : Lower true (withGate 3 3 4) goal 15 :=
  branch (v:=3) chart3 256 264 (by decide +kernel)
theorem first3_5_0 : Lower true (withGate 0 3 5) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_5_1 : Lower true (withGate 1 3 5) goal 15 :=
  branch (v:=3) chart3 48 56 (by decide +kernel)
theorem first3_5_2 : Lower true (withGate 2 3 5) goal 15 :=
  branch (v:=3) chart3 48 56 (by decide +kernel)
theorem first3_5_3 : Lower true (withGate 3 3 5) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_6_0 : Lower true (withGate 0 3 6) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_6_1 : Lower true (withGate 1 3 6) goal 15 :=
  branch (v:=3) chart3 80 88 (by decide +kernel)
theorem first3_6_2 : Lower true (withGate 2 3 6) goal 15 :=
  branch (v:=3) chart3 80 88 (by decide +kernel)
theorem first3_6_3 : Lower true (withGate 3 3 6) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_7_0 : Lower true (withGate 0 3 7) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_7_1 : Lower true (withGate 1 3 7) goal 15 :=
  branch (v:=3) chart3 144 152 (by decide +kernel)
theorem first3_7_2 : Lower true (withGate 2 3 7) goal 15 :=
  branch (v:=3) chart3 144 152 (by decide +kernel)
theorem first3_7_3 : Lower true (withGate 3 3 7) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_8_0 : Lower true (withGate 0 3 8) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_8_1 : Lower true (withGate 1 3 8) goal 15 :=
  branch (v:=3) chart3 256 264 (by decide +kernel)
theorem first3_8_2 : Lower true (withGate 2 3 8) goal 15 :=
  branch (v:=3) chart3 256 264 (by decide +kernel)
theorem first3_8_3 : Lower true (withGate 3 3 8) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_9_0 : Lower true (withGate 0 3 9) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)
theorem first3_9_1 : Lower true (withGate 1 3 9) goal 15 :=
  branch (v:=3) chart3 768 776 (by decide +kernel)
theorem first3_9_2 : Lower true (withGate 2 3 9) goal 15 :=
  branch (v:=3) chart3 768 776 (by decide +kernel)
theorem first3_9_3 : Lower true (withGate 3 3 9) goal 15 :=
  branch (v:=3) chart3 16 24 (by decide +kernel)

theorem suffixCost {d a b} (floor : Lower true (withGate d a b) goal 15)
    {k S} (run : Live true goal k S)
    (sub : ∀ x ∈ S, x ∈ withGate d a b) : 15 ≤ k := by
  classical
  have run' := list_run run S.toList (Finset.nodup_toList S) (by simp)
  have supplied : supply true ((withGate d a b).map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub _ (Finset.mem_toList.mp hw)))
  obtain ⟨q,bank,reach,hit,paid⟩ := contraction (observe_proper gp) run'
    ((withGate d a b).map observe) (p:=0) Reach.start supplied
  have lb := floor q bank reach hit
  omega

end PEqualNP.Outside.L_meta_9822.FirstDeck
