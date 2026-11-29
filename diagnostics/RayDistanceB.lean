import PEqualNP.Defs
namespace RayCharts
abbrev V := Fin 64
abbrev Ray := Fin 21
def triple : List (Nat × Nat × Nat) := [(1,2,3),(4,8,12),(5,10,15),(6,11,13),(9,7,14),(16,32,48),(17,34,51),(18,35,49),(33,19,50),(20,40,60),(21,42,63),(22,43,61),(41,23,62),(24,44,52),(25,46,55),(26,53,47),(27,45,54),(36,28,56),(38,29,59),(30,39,57),(37,58,31)]
def bit (d x : Nat) : Bool :=
  (((Finset.univ : Finset (Fin 6)).filter (fun i => d.testBit i.val && x.testBit i.val)).card % 2 == 1)
def vals (i : Ray) (d : V) : Bool × Bool × Bool :=
  let s := triple.getD i.val (0,0,0)
  (bit d.val s.1,bit d.val s.2.1,bit d.val s.2.2)
def rich (w : Bool × Bool × Bool) : Bool :=
  (w.1 && w.2.1) || (w.1 && w.2.2) || (w.2.1 && w.2.2)
def on (d : V) := (Finset.univ : Finset Ray).filter (fun i => rich (vals i d))
def keep (skipIndex : Fin 3) (v : Bool × Bool × Bool) : Bool :=
  if skipIndex.val=0 then (v.2.1 || v.2.2) else if skipIndex.val=1 then (v.1 || v.2.2) else (v.1 || v.2.1)
lemma survives (skipIndex : Fin 3) (v : Bool × Bool × Bool) : rich v = true → keep skipIndex v = true := by
  rcases v with ⟨a,b,c⟩
  fin_cases skipIndex <;> cases a <;> cases b <;> cases c <;> decide
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private theorem row1 : (on 1).card=16 := by decide +kernel
private theorem row2 : (on 2).card=16 := by decide +kernel
private theorem row3 : (on 3).card=16 := by decide +kernel
private theorem row4 : (on 4).card=16 := by decide +kernel
private theorem row5 : (on 5).card=16 := by decide +kernel
private theorem row6 : (on 6).card=16 := by decide +kernel
private theorem row7 : (on 7).card=16 := by decide +kernel
private theorem row8 : (on 8).card=16 := by decide +kernel
private theorem row9 : (on 9).card=16 := by decide +kernel
private theorem row10 : (on 10).card=16 := by decide +kernel
private theorem row11 : (on 11).card=16 := by decide +kernel
private theorem row12 : (on 12).card=16 := by decide +kernel
private theorem row13 : (on 13).card=16 := by decide +kernel
private theorem row14 : (on 14).card=16 := by decide +kernel
private theorem row15 : (on 15).card=16 := by decide +kernel
private theorem row16 : (on 16).card=16 := by decide +kernel
private theorem row17 : (on 17).card=16 := by decide +kernel
private theorem row18 : (on 18).card=16 := by decide +kernel
private theorem row19 : (on 19).card=16 := by decide +kernel
private theorem row20 : (on 20).card=16 := by decide +kernel
private theorem row21 : (on 21).card=16 := by decide +kernel
private theorem row22 : (on 22).card=16 := by decide +kernel
private theorem row23 : (on 23).card=16 := by decide +kernel
private theorem row24 : (on 24).card=16 := by decide +kernel
private theorem row25 : (on 25).card=16 := by decide +kernel
private theorem row26 : (on 26).card=16 := by decide +kernel
private theorem row27 : (on 27).card=16 := by decide +kernel
private theorem row28 : (on 28).card=16 := by decide +kernel
private theorem row29 : (on 29).card=16 := by decide +kernel
private theorem row30 : (on 30).card=16 := by decide +kernel
private theorem row31 : (on 31).card=16 := by decide +kernel
private theorem row32 : (on 32).card=16 := by decide +kernel
private theorem row33 : (on 33).card=16 := by decide +kernel
private theorem row34 : (on 34).card=16 := by decide +kernel
private theorem row35 : (on 35).card=16 := by decide +kernel
private theorem row36 : (on 36).card=16 := by decide +kernel
private theorem row37 : (on 37).card=16 := by decide +kernel
private theorem row38 : (on 38).card=16 := by decide +kernel
private theorem row39 : (on 39).card=16 := by decide +kernel
private theorem row40 : (on 40).card=16 := by decide +kernel
private theorem row41 : (on 41).card=16 := by decide +kernel
private theorem row42 : (on 42).card=16 := by decide +kernel
private theorem row43 : (on 43).card=16 := by decide +kernel
private theorem row44 : (on 44).card=16 := by decide +kernel
private theorem row45 : (on 45).card=16 := by decide +kernel
private theorem row46 : (on 46).card=16 := by decide +kernel
private theorem row47 : (on 47).card=16 := by decide +kernel
private theorem row48 : (on 48).card=16 := by decide +kernel
private theorem row49 : (on 49).card=16 := by decide +kernel
private theorem row50 : (on 50).card=16 := by decide +kernel
private theorem row51 : (on 51).card=16 := by decide +kernel
private theorem row52 : (on 52).card=16 := by decide +kernel
private theorem row53 : (on 53).card=16 := by decide +kernel
private theorem row54 : (on 54).card=16 := by decide +kernel
private theorem row55 : (on 55).card=16 := by decide +kernel
private theorem row56 : (on 56).card=16 := by decide +kernel
private theorem row57 : (on 57).card=16 := by decide +kernel
private theorem row58 : (on 58).card=16 := by decide +kernel
private theorem row59 : (on 59).card=16 := by decide +kernel
private theorem row60 : (on 60).card=16 := by decide +kernel
private theorem row61 : (on 61).card=16 := by decide +kernel
private theorem row62 : (on 62).card=16 := by decide +kernel
private theorem row63 : (on 63).card=16 := by decide +kernel
theorem counts : ∀ d : V, d ≠ 0 → (on d).card = 16 := by
  intro d
  fin_cases d
  · simp
  · exact fun _ => row1
  · exact fun _ => row2
  · exact fun _ => row3
  · exact fun _ => row4
  · exact fun _ => row5
  · exact fun _ => row6
  · exact fun _ => row7
  · exact fun _ => row8
  · exact fun _ => row9
  · exact fun _ => row10
  · exact fun _ => row11
  · exact fun _ => row12
  · exact fun _ => row13
  · exact fun _ => row14
  · exact fun _ => row15
  · exact fun _ => row16
  · exact fun _ => row17
  · exact fun _ => row18
  · exact fun _ => row19
  · exact fun _ => row20
  · exact fun _ => row21
  · exact fun _ => row22
  · exact fun _ => row23
  · exact fun _ => row24
  · exact fun _ => row25
  · exact fun _ => row26
  · exact fun _ => row27
  · exact fun _ => row28
  · exact fun _ => row29
  · exact fun _ => row30
  · exact fun _ => row31
  · exact fun _ => row32
  · exact fun _ => row33
  · exact fun _ => row34
  · exact fun _ => row35
  · exact fun _ => row36
  · exact fun _ => row37
  · exact fun _ => row38
  · exact fun _ => row39
  · exact fun _ => row40
  · exact fun _ => row41
  · exact fun _ => row42
  · exact fun _ => row43
  · exact fun _ => row44
  · exact fun _ => row45
  · exact fun _ => row46
  · exact fun _ => row47
  · exact fun _ => row48
  · exact fun _ => row49
  · exact fun _ => row50
  · exact fun _ => row51
  · exact fun _ => row52
  · exact fun _ => row53
  · exact fun _ => row54
  · exact fun _ => row55
  · exact fun _ => row56
  · exact fun _ => row57
  · exact fun _ => row58
  · exact fun _ => row59
  · exact fun _ => row60
  · exact fun _ => row61
  · exact fun _ => row62
  · exact fun _ => row63

theorem distance (skipIndex : Ray → Fin 3) (d : V) (nz : d≠0) :
    16 ≤ ((Finset.univ : Finset Ray).filter (fun i => keep (skipIndex i) (vals i d))).card := by
  rw [← counts d nz]
  apply Finset.card_le_card
  intro i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,survives (skipIndex i) (vals i d) (Finset.mem_filter.mp h).2⟩
end RayCharts
