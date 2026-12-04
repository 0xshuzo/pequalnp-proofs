import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10009.Panels
abbrev I := Fin 31
abbrev Bank := List (Finset I × Finset I)
def board : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def bit (i j : I) := (board.getD i.val 0).testBit j.val
def legal (L : Bank) := ∀ r∈L,∀ i∈r.1,∀ j∈r.2,bit i j=false
def covers (L : Bank) (i j : I) := ∃ r∈L,i∈r.1 ∧ j∈r.2
def requested (pointSide : Bool) (i j : I) := if pointSide then (((545260164:Nat).testBit j.val || j=10) && !(2132056:Nat).testBit i.val) else (545260164:Nat).testBit j.val
def missing : List (I × I) := [(0,24),(1,20),(3,21),(4,23),(5,1),(8,5),(8,22),(9,10),(10,6),(10,18),(11,9),(12,9),(12,12),(13,4),(15,26),(16,28),(19,0),(21,6),(23,1),(23,3),(24,2),(25,13),(28,22),(30,16),(30,28)]
def small : Bank := [({0,4,8,9,16,17},{0,1,2,9,17,18,19,25,27}),
({1,3,14,19,21,30},{1,4,11,12,15,17,22,24,30}),
({6,9,10,11,13,25},{3,7,11,21,22,23,25,27,28}),
({4,5,12,15,19,27},{5,6,13,15,17,20,27,28,29}),
({1,13,23,24,28,29},{6,9,10,11,14,15,16,25,26}),
({6,8,14,15,20},{0,2,6,8,11,16,17,23,25,29,30}),
({6,24,26,27,30},{4,7,8,9,11,14,17,18,20,24,27}),
({0,10,18,27,29},{1,8,10,11,12,15,19,21,23,27,29}),
({3,12,17,22,29},{0,3,8,13,14,15,20,22,25,27,30}),
({7,14,17,23,25},{4,5,7,8,10,15,17,19,25,26,28}),
({7,9,13,15,21,22},{0,1,3,5,7,9,18,23,24,30}),
({4,7,11,19,20,24},{1,4,5,7,12,16,20,21,22,29}),
({0,1,5,13,20,26},{3,10,13,14,16,18,22,23,28,29}),
({3,4,9,18,26,28},{0,5,6,12,14,18,19,20,26,28}),
({1,16,18,19,22,25},{2,3,4,6,9,10,12,16,19,30}),
({0,2,3,15,24,25},{3,5,11,12,15,16,17,18,25,27}),
({5,11,16,21,28},{2,7,8,13,14,19,21,24,26,29,30}),
({2,8,10,12,23,30},{0,2,4,10,13,20,21,23,24,26}),
({2,6,14,17,27,29},{7,11,14,15,17,19,25,27,29,30})]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem smallSound : legal small ∧ ∀ i j : I,(i,j)∉missing → bit i j=false → covers small i j := by
  have good : ∀ k : Fin small.length, ∀ i j : I,i∈(small.get k).1 → j∈(small.get k).2 → bit i j=false := by decide +kernel
  have yes : ∀ i j : I,(i,j)∉missing → bit i j=false → ∃ k : Fin small.length,i∈(small.get k).1 ∧ j∈(small.get k).2 := by decide +kernel
  constructor
  · intro r hr i hi j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    exact good k i j hi hj
  · intro i j ha hb
    obtain ⟨k,hr⟩ := yes i j ha hb
    exact ⟨_,List.get_mem _ _,hr⟩
def stars : Bank := [({0},{0,1,2,3,5,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,25,27,28,29}),
({1},{1,2,3,4,6,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,28,29,30}),
({12},{0,2,3,4,5,6,8,9,10,12,13,14,15,17,20,21,22,23,24,25,26,27,28,29,30}),
({8},{0,1,2,4,5,6,8,9,10,11,13,16,17,18,19,20,21,22,23,24,25,26,27,29,30}),
({18},{0,1,2,3,4,5,6,8,9,10,11,12,14,15,16,18,19,20,21,23,26,27,28,29,30}),
({2},{0,2,3,4,5,7,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,29,30}),
({5},{1,2,3,5,6,7,8,10,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30}),
({14},{0,1,2,4,5,6,7,8,10,11,12,14,15,16,17,19,22,23,24,25,26,27,28,29,30}),
({20},{0,1,2,3,4,5,6,7,8,10,11,12,13,14,16,17,18,20,21,22,23,25,28,29,30}),
({10},{0,1,2,3,4,6,7,8,10,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29}),
({7},{0,1,3,4,5,7,8,9,10,12,15,16,17,18,19,20,21,22,23,24,25,26,28,29,30}),
({27},{1,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23,24,25,27,28,29,30}),
({29},{0,1,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,25,26,27,29,30}),
({26},{0,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,22,23,24,26,27,28,29}),
({13},{0,1,3,4,5,6,7,9,10,11,13,14,15,16,18,21,22,23,24,25,26,27,28,29,30}),
({30},{0,1,2,4,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24,26,27,28,30}),
({25},{2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,22,23,25,26,27,28,30}),
({23},{0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,19,20,21,23,24,25,26,28}),
({9},{0,1,2,3,5,6,7,9,10,11,12,14,17,18,19,20,21,22,23,24,25,26,27,28,30}),
({22},{0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,18,19,20,22,23,24,25,27,30}),
({17},{0,1,2,3,4,5,7,8,9,10,11,13,14,15,17,18,19,20,22,25,26,27,28,29,30}),
({24},{1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,20,21,22,24,25,26,27,29}),
({19},{0,1,2,3,4,5,6,7,9,10,11,12,13,15,16,17,19,20,21,22,24,27,28,29,30}),
({16},{0,1,2,3,4,6,7,8,9,10,12,13,14,16,17,18,19,21,24,25,26,27,28,29,30}),
({28},{0,2,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,25,26,28,29,30}),
({4,6,11},{2,4,7,9,14,16,19,20,21,22,23,25,27,28,29}),
({11,15,21},{1,2,3,5,7,8,9,11,12,13,23,24,26,29,30}),
({3,4,21},{0,1,4,5,6,12,13,14,15,17,18,19,21,22,26}),
({3,6,15},{0,3,6,8,11,15,16,17,18,20,24,25,27,28,30})]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem starsSound : legal stars ∧ ∀ i j : I,True → bit i j=false → covers stars i j := by
  have good : ∀ k : Fin stars.length, ∀ i j : I,i∈(stars.get k).1 → j∈(stars.get k).2 → bit i j=false := by decide +kernel
  have yes : ∀ i j : I,True → bit i j=false → ∃ k : Fin stars.length,i∈(stars.get k).1 ∧ j∈(stars.get k).2 := by decide +kernel
  constructor
  · intro r hr i hi j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    exact good k i j hi hj
  · intro i j ha hb
    obtain ⟨k,hr⟩ := yes i j ha hb
    exact ⟨_,List.get_mem _ _,hr⟩
def panel0 : Bank := [({0,1,2,4,5,6,7,8,10,11,12,13,14,15,18,20,21,26,27,29},{23,29}),
({4,6,7,9,11,13,15,16,17,19,21,22,23,24,25,26,27,28,29,30},{7,9}),
({0,1,4,6,8,11,12,15,16,17,18,19,21,24,28},{2,9,29}),
({2,4,5,6,9,10,11,14,15,20,21,22,23,25,30},{2,7,23})]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem panel0Sound : legal panel0 ∧ ∀ i j : I,requested false i j=true → bit i j=false → covers panel0 i j := by
  have good : ∀ k : Fin panel0.length, ∀ i j : I,i∈(panel0.get k).1 → j∈(panel0.get k).2 → bit i j=false := by decide +kernel
  have yes : ∀ i j : I,requested false i j=true → bit i j=false → ∃ k : Fin panel0.length,i∈(panel0.get k).1 ∧ j∈(panel0.get k).2 := by decide +kernel
  constructor
  · intro r hr i hi j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    exact good k i j hi hj
  · intro i j ha hb
    obtain ⟨k,hr⟩ := yes i j ha hb
    exact ⟨_,List.get_mem _ _,hr⟩
def panel1 : Bank := [({0,1,2,5,7,8,10,12,13,14,18,20,26,27,29},{10,23,29}),
({7,9,13,16,17,19,22,23,24,25,26,27,28,29,30},{7,9,10}),
({0,1,8,12,16,17,18,19,24,28},{2,9,10,29}),
({2,5,9,10,14,20,22,23,25,30},{2,7,10,23})]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem panel1Sound : legal panel1 ∧ ∀ i j : I,requested true i j=true → bit i j=false → covers panel1 i j := by
  have good : ∀ k : Fin panel1.length, ∀ i j : I,i∈(panel1.get k).1 → j∈(panel1.get k).2 → bit i j=false := by decide +kernel
  have yes : ∀ i j : I,requested true i j=true → bit i j=false → ∃ k : Fin panel1.length,i∈(panel1.get k).1 ∧ j∈(panel1.get k).2 := by decide +kernel
  constructor
  · intro r hr i hi j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    exact good k i j hi hj
  · intro i j ha hb
    obtain ⟨k,hr⟩ := yes i j ha hb
    exact ⟨_,List.get_mem _ _,hr⟩
theorem finish (side : Bool) (L : Bank) (size : L.length≤15) (good : legal L)
    (rest : ∀ i j : I,requested side i j=false → bit i j=false → covers L i j) :
    ∃ B : Bank,B.length≤19 ∧ legal B ∧ ∀ i j : I,bit i j=false → covers B i j := by
  let core := if side then panel1 else panel0
  have data : legal core ∧ ∀ i j : I,requested side i j=true → bit i j=false → covers core i j := by
    cases side <;> first | exact panel0Sound | exact panel1Sound
  have four : core.length=4 := by cases side <;> rfl
  refine ⟨core++L,by simp only [List.length_append,four]; omega,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact data.1 r h
    · exact good r h
  · intro i j he
    cases hc : requested side i j with
    | false =>
      obtain ⟨r,hr,hm⟩ := rest i j hc he
      exact ⟨r,List.mem_append.mpr (Or.inr hr),hm⟩
    | true =>
      obtain ⟨r,hr,hm⟩ := data.2 i j hc he
      exact ⟨r,List.mem_append.mpr (Or.inl hr),hm⟩
end PEqualNP.Outside.L_meta_10009.Panels
