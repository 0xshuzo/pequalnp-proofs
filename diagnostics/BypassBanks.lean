import PEqualNP.Defs

namespace BareFront96905
def target : Nat := 4276808928 * 2^32 + 4008241280
def rawWords : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def sig (j : Nat) : Nat :=
  if j<30 then
    let ab := pairs.getD (j/2) (0,0)
    let a := rawWords.getD ab.1 0
    let b := rawWords.getD ab.2 0
    if j%2=0 then a &&& b else a ||| b
  else if j<36 then (rawWords.getD (j-30) 0) ^^^ (2^64-1) else rawWords.getD (j-36) 0

abbrev Row := Nat × Nat
abbrev Weights := List (Row × Nat)
def OK (e : Row) := decide (e.1<64 ∧ e.2<64) && target.testBit e.1 && !target.testBit e.2
def obs (dir : Bool) (j : Nat) (e : Row) : Bool :=
  if dir then (sig j).testBit e.1 && !(sig j).testBit e.2 else (sig j).testBit e.1 != (sig j).testBit e.2
def cover (dir : Bool) (b : Finset Nat) (e : Row) := ∃ i∈b,obs dir i e=true
def Feasible (dir : Bool) (fixed free : Finset Nat) (k : Nat) := ∃ unknown : Finset Nat,
  unknown ⊆ free ∧ unknown.card≤k ∧ ∀ e,OK e=true → cover dir fixed e ∨ cover dir unknown e

def col (d : Bool) (i : Nat) (ws : Weights) : Nat := (ws.map fun ew => if obs d i ew.1 then ew.2 else 0).sum
def mass (ws : Weights) : Nat := (ws.map Prod.snd).sum
def rowOK (d : Bool) (fixed : Finset Nat) (ws : Weights) :=
  ws.all (fun ew => OK ew.1 && decide (∀ i∈fixed,obs d i ew.1=false))
def colOK (d : Bool) (free : Finset Nat) (ws : Weights) (den : Nat) :=
  decide (∀ i∈free,col d i ws≤den)

theorem lowerSum (d : Bool) (S : Finset Nat) (ws : Weights) (hit : ∀ ew∈ws,cover d S ew.1) :
    mass ws ≤ ∑ j ∈ S, col d j ws := by
  induction ws with
  | nil => simp [mass,col]
  | cons w tail ih =>
    obtain ⟨i,ins,oi⟩ := hit w (by simp)
    have one : w.2 ≤ ∑ j ∈ S, (if obs d j w.1 then w.2 else 0) := by
      have hh := Finset.single_le_sum (f:=fun j => if obs d j w.1 then w.2 else 0)
        (fun j (_ : j∈S) => Nat.zero_le _) ins
      simpa only [oi,ite_true] using hh
    have old := ih (fun ew h => hit ew (List.mem_cons_of_mem _ h))
    simp only [mass,List.map_cons,List.sum_cons] at one old ⊢
    change w.2 + (List.map Prod.snd tail).sum ≤
      ∑ j ∈ S, ((if obs d j w.1 then w.2 else 0) + col d j tail)
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add one old

theorem leaf {d fixed free k} (ws : Weights) (den : Nat) (a : rowOK d fixed ws=true)
    (b : colOK d free ws den=true) (c : k*den < mass ws) : ¬Feasible d fixed free k := by
  rintro ⟨S,sub,sz,good⟩
  have hits (ew) (h : ew∈ws) : cover d S ew.1 := by
    have hh := List.all_eq_true.mp a ew h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨ok,none⟩ := hh
    rcases good _ ok with prev|fine
    · obtain ⟨i,mi,v⟩ := prev
      have vv := none i mi
      simp [v] at vv
    · exact fine
  have per (i) (mi : i∈S) : col d i ws≤den :=
    (of_decide_eq_true b) i (sub mi)
  have whole : (∑ i ∈ S,col d i ws) ≤ S.card*den := by
    simpa using (Finset.sum_le_sum per)
  exact (Nat.not_lt_of_ge ((lowerSum d S ws hits).trans (whole.trans (Nat.mul_le_mul_right den sz)))) c

theorem fork {d fixed free k} (g : Nat)
    (left : ¬Feasible d (insert g fixed) (free.erase g) (k-1))
    (right : ¬Feasible d fixed (free.erase g) k) : ¬Feasible d fixed free k := by
  rintro ⟨S,inc,sz,total⟩
  by_cases used : g∈S
  · apply left
    refine ⟨S.erase g,fun j h => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,inc (Finset.mem_erase.mp h).2⟩,?_,?_⟩
    · rw [Finset.card_erase_of_mem used]
      omega
    · intro e ok
      rcases total e ok with ⟨j,h,v⟩|⟨j,h,v⟩
      · exact Or.inl ⟨j,Finset.mem_insert_of_mem h,v⟩
      · by_cases eq : j=g
        · exact Or.inl ⟨j,Finset.mem_insert.mpr (Or.inl eq),v⟩
        · exact Or.inr ⟨j,Finset.mem_erase.mpr ⟨eq,h⟩,v⟩
  · apply right
    exact ⟨S,fun j h => Finset.mem_erase.mpr ⟨fun eq => used (eq ▸ h),inc h⟩,sz,total⟩


theorem B0n0e0x0 : ¬ Feasible false (insert 26 (insert 10 (insert 27 {36}))) ((((Finset.range 30).erase 27).erase 10).erase 26) 3 := leaf [((19,17),3),((26,10),1),((45,41),3),((51,35),1),((60,44),5),((11,35),5),((26,28),1),((37,35),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x1 : ¬ Feasible false (insert 10 (insert 27 {36})) ((((Finset.range 30).erase 27).erase 10).erase 26) 4 := leaf [((19,3),1),((19,17),2),((42,10),3),((42,34),3),((45,41),2),((60,28),1),((60,44),3),((60,52),1),((26,28),1),((37,35),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x2 : ¬ Feasible false (insert 10 (insert 27 {36})) (((Finset.range 30).erase 27).erase 10) 4 := fork 26 B0n0e0x0 B0n0e0x1

theorem B0n0e0x3 : ¬ Feasible false (insert 13 (insert 12 (insert 27 {36}))) (((((Finset.range 30).erase 27).erase 10).erase 12).erase 13) 3 := leaf [((7,3),2),((19,3),1),((21,17),3),((26,10),3),((42,10),1),((60,28),2),((60,44),2),((60,56),1),((38,44),3),((38,50),1),((38,12),1),((54,28),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x4 : ¬ Feasible false (insert 12 (insert 27 {36})) (((((Finset.range 30).erase 27).erase 10).erase 12).erase 13) 4 := leaf [((7,5),2),((14,10),2),((19,3),3),((19,17),5),((22,18),5),((38,36),6),((39,35),1),((54,50),1),((60,52),6),((37,41),2),((38,52),2),((7,17),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x5 : ¬ Feasible false (insert 12 (insert 27 {36})) ((((Finset.range 30).erase 27).erase 10).erase 12) 4 := fork 13 B0n0e0x3 B0n0e0x4

theorem B0n0e0x6 : ¬ Feasible false (insert 14 (insert 21 (insert 27 {36}))) ((((((Finset.range 30).erase 27).erase 10).erase 12).erase 21).erase 14) 3 := leaf [((7,5),7),((46,44),4),((58,50),6),((60,28),2),((60,52),1),((60,56),8),((11,35),4),((14,28),2),((38,52),1),((38,56),1),((14,48),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x7 : ¬ Feasible false (insert 21 (insert 27 {36})) ((((((Finset.range 30).erase 27).erase 10).erase 12).erase 21).erase 14) 4 := leaf [((22,6),1),((30,28),2),((43,41),2),((54,50),1),((60,52),2),((38,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x8 : ¬ Feasible false (insert 21 (insert 27 {36})) (((((Finset.range 30).erase 27).erase 10).erase 12).erase 21) 4 := fork 14 B0n0e0x6 B0n0e0x7

theorem B0n0e0x9 : ¬ Feasible false (insert 14 (insert 27 {36})) ((((((Finset.range 30).erase 27).erase 10).erase 12).erase 21).erase 14) 4 := leaf [((7,3),2),((13,9),1),((14,10),2),((38,34),4),((42,10),1),((43,41),3),((49,33),3),((60,28),1),((60,52),2),((13,41),1),((14,28),4),((37,41),1),((38,52),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x10 : ¬ Feasible false (insert 27 {36}) ((((((Finset.range 30).erase 27).erase 10).erase 12).erase 21).erase 14) 5 := leaf [((7,5),1),((14,10),1),((26,10),1),((39,35),1),((51,35),1),((58,56),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x11 : ¬ Feasible false (insert 27 {36}) (((((Finset.range 30).erase 27).erase 10).erase 12).erase 21) 5 := fork 14 B0n0e0x9 B0n0e0x10

theorem B0n0e0x12 : ¬ Feasible false (insert 27 {36}) ((((Finset.range 30).erase 27).erase 10).erase 12) 5 := fork 21 B0n0e0x8 B0n0e0x11

theorem B0n0e0x13 : ¬ Feasible false (insert 27 {36}) (((Finset.range 30).erase 27).erase 10) 5 := fork 12 B0n0e0x5 B0n0e0x12

theorem B0n0e0x14 : ¬ Feasible false (insert 27 {36}) ((Finset.range 30).erase 27) 5 := fork 10 B0n0e0x2 B0n0e0x13

theorem B0n0e0x15 : ¬ Feasible false (insert 18 (insert 13 (insert 17 {36}))) (((((Finset.range 30).erase 27).erase 17).erase 13).erase 18) 3 := leaf [((25,9),1),((39,35),1),((42,10),1),((54,50),1),((58,56),1),((60,44),1),((26,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x16 : ¬ Feasible false (insert 12 (insert 13 (insert 17 {36}))) ((((((Finset.range 30).erase 27).erase 17).erase 13).erase 18).erase 12) 3 := leaf [((21,17),1),((26,10),1),((42,10),1),((57,41),1),((60,56),1),((38,44),1),((38,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x17 : ¬ Feasible false (insert 13 (insert 17 {36})) ((((((Finset.range 30).erase 27).erase 17).erase 13).erase 18).erase 12) 4 := leaf [((11,3),4),((14,6),4),((14,10),5),((26,10),1),((26,18),2),((38,6),2),((42,10),2),((58,56),4),((60,44),5),((60,56),3),((14,44),3),((26,56),1),((42,50),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x18 : ¬ Feasible false (insert 13 (insert 17 {36})) (((((Finset.range 30).erase 27).erase 17).erase 13).erase 18) 4 := fork 12 B0n0e0x16 B0n0e0x17

theorem B0n0e0x19 : ¬ Feasible false (insert 13 (insert 17 {36})) ((((Finset.range 30).erase 27).erase 17).erase 13) 4 := fork 18 B0n0e0x15 B0n0e0x18

theorem B0n0e0x20 : ¬ Feasible false (insert 10 (insert 16 (insert 17 {36}))) ((((((Finset.range 30).erase 27).erase 17).erase 13).erase 16).erase 10) 3 := leaf [((13,5),1),((21,5),1),((26,10),1),((26,18),1),((60,56),1),((26,56),1),((49,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x21 : ¬ Feasible false (insert 14 (insert 16 (insert 17 {36}))) (((((((Finset.range 30).erase 27).erase 17).erase 13).erase 16).erase 10).erase 14) 3 := leaf [((14,6),1),((54,50),2),((57,41),1),((60,52),1),((11,41),1),((49,3),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x22 : ¬ Feasible false (insert 16 (insert 17 {36})) (((((((Finset.range 30).erase 27).erase 17).erase 13).erase 16).erase 10).erase 14) 4 := leaf [((7,3),1),((13,5),3),((14,10),1),((21,17),1),((22,6),2),((25,9),1),((26,18),3),((60,52),1),((11,41),2),((22,52),5),((23,41),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x23 : ¬ Feasible false (insert 16 (insert 17 {36})) ((((((Finset.range 30).erase 27).erase 17).erase 13).erase 16).erase 10) 4 := fork 14 B0n0e0x21 B0n0e0x22

theorem B0n0e0x24 : ¬ Feasible false (insert 16 (insert 17 {36})) (((((Finset.range 30).erase 27).erase 17).erase 13).erase 16) 4 := fork 10 B0n0e0x20 B0n0e0x23

theorem B0n0e0x25 : ¬ Feasible false (insert 17 {36}) (((((Finset.range 30).erase 27).erase 17).erase 13).erase 16) 5 := leaf [((7,3),1),((13,5),2),((21,17),1),((25,17),1),((38,6),2),((42,10),1),((43,41),2),((51,35),1),((54,52),2),((60,44),1),((60,52),1),((42,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x26 : ¬ Feasible false (insert 17 {36}) ((((Finset.range 30).erase 27).erase 17).erase 13) 5 := fork 16 B0n0e0x24 B0n0e0x25

theorem B0n0e0x27 : ¬ Feasible false (insert 17 {36}) (((Finset.range 30).erase 27).erase 17) 5 := fork 13 B0n0e0x19 B0n0e0x26

theorem B0n0e0x28 : ¬ Feasible false (insert 12 (insert 23 (insert 11 {36}))) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 23).erase 12) 3 := leaf [((7,5),1),((25,17),1),((38,6),1),((51,35),1),((60,28),1),((22,12),1),((29,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x29 : ¬ Feasible false (insert 23 (insert 11 {36})) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 23).erase 12) 4 := leaf [((7,5),6),((11,3),4),((14,6),3),((26,10),2),((26,18),3),((30,28),2),((37,5),6),((60,28),2),((60,44),2),((58,28),4),((42,20),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x30 : ¬ Feasible false (insert 23 (insert 11 {36})) (((((Finset.range 30).erase 27).erase 17).erase 11).erase 23) 4 := fork 12 B0n0e0x28 B0n0e0x29

theorem B0n0e0x31 : ¬ Feasible false (insert 8 (insert 11 {36})) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 23).erase 8) 4 := leaf [((14,6),1),((22,20),1),((25,17),1),((38,6),1),((38,34),1),((42,10),1),((49,33),1),((60,44),1),((26,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x32 : ¬ Feasible false (insert 11 {36}) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 23).erase 8) 5 := leaf [((7,5),2),((14,6),1),((22,18),2),((25,17),1),((37,5),2),((38,6),2),((43,35),1),((49,17),4),((60,52),1),((19,35),2),((25,41),2),((26,28),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x33 : ¬ Feasible false (insert 11 {36}) (((((Finset.range 30).erase 27).erase 17).erase 11).erase 23) 5 := fork 8 B0n0e0x31 B0n0e0x32

theorem B0n0e0x34 : ¬ Feasible false (insert 11 {36}) ((((Finset.range 30).erase 27).erase 17).erase 11) 5 := fork 23 B0n0e0x30 B0n0e0x33

theorem B0n0e0x35 : ¬ Feasible false (insert 20 (insert 13 (insert 12 {36}))) (((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13).erase 20) 3 := leaf [((25,9),2),((37,33),4),((38,6),1),((42,10),1),((49,17),4),((22,28),4),((38,44),2),((49,5),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x36 : ¬ Feasible false (insert 14 (insert 13 (insert 12 {36}))) ((((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13).erase 20).erase 14) 3 := leaf [((21,17),1),((37,5),1),((45,41),1),((49,17),1),((60,44),1),((38,44),1),((25,3),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x37 : ¬ Feasible false (insert 13 (insert 12 {36})) ((((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13).erase 20).erase 14) 4 := leaf [((21,5),2),((21,17),12),((22,6),7),((38,6),2),((51,35),2),((57,41),4),((60,28),3),((60,56),6),((22,28),6),((22,56),1),((22,40),4)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x38 : ¬ Feasible false (insert 13 (insert 12 {36})) (((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13).erase 20) 4 := fork 14 B0n0e0x36 B0n0e0x37

theorem B0n0e0x39 : ¬ Feasible false (insert 13 (insert 12 {36})) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13) 4 := fork 20 B0n0e0x35 B0n0e0x38

theorem B0n0e0x40 : ¬ Feasible false (insert 12 {36}) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 13) 5 := leaf [((13,5),4),((19,17),7),((21,5),2),((21,17),4),((25,17),4),((37,5),4),((38,36),5),((49,17),3),((60,28),3),((60,52),4),((38,52),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x41 : ¬ Feasible false (insert 12 {36}) (((((Finset.range 30).erase 27).erase 17).erase 11).erase 12) 5 := fork 13 B0n0e0x39 B0n0e0x40

theorem B0n0e0x42 : ¬ Feasible false (insert 1 {36}) ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 1) 5 := leaf [((11,3),10),((11,9),10),((13,9),5),((14,6),10),((19,17),13),((22,6),2),((26,10),8),((26,18),13),((38,6),8),((42,10),5),((49,17),13),((60,28),8),((60,44),2),((60,56),8),((21,41),10)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x43 : ¬ Feasible false {36} ((((((Finset.range 30).erase 27).erase 17).erase 11).erase 12).erase 1) 6 := leaf [((11,3),3),((11,9),6),((13,5),3),((13,9),2),((26,18),1),((26,24),6),((37,5),2),((38,6),2),((49,17),4),((58,50),2),((60,28),1),((60,56),1),((14,28),2),((42,56),1),((42,20),3)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n0e0x44 : ¬ Feasible false {36} (((((Finset.range 30).erase 27).erase 17).erase 11).erase 12) 6 := fork 1 B0n0e0x42 B0n0e0x43

theorem B0n0e0x45 : ¬ Feasible false {36} ((((Finset.range 30).erase 27).erase 17).erase 11) 6 := fork 12 B0n0e0x41 B0n0e0x44

theorem B0n0e0x46 : ¬ Feasible false {36} (((Finset.range 30).erase 27).erase 17) 6 := fork 11 B0n0e0x34 B0n0e0x45

theorem B0n0e0x47 : ¬ Feasible false {36} ((Finset.range 30).erase 27) 6 := fork 17 B0n0e0x27 B0n0e0x46

theorem B0n0e0x48 : ¬ Feasible false {36} (Finset.range 30) 6 := fork 27 B0n0e0x14 B0n0e0x47

theorem B0n1e0x0 : ¬ Feasible true (insert 12 {36,30}) ((Finset.range 30).erase 12) 5 := leaf [((13,41),4),((19,35),2),((25,41),2),((38,44),4),((38,50),4),((13,5),2),((19,17),2),((21,17),2),((22,6),4),((25,17),2),((38,6),1),((42,10),3),((49,17),3),((60,28),3),((60,44),2),((60,52),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n1e0x1 : ¬ Feasible true (insert 11 {36,30}) (((Finset.range 30).erase 12).erase 11) 5 := leaf [((22,50),2),((22,52),3),((25,41),1),((26,28),8),((37,35),7),((38,50),3),((49,35),3),((7,5),3),((14,6),9),((14,10),1),((38,6),2),((42,10),10),((49,17),1),((60,44),8),((60,52),2),((26,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n1e0x2 : ¬ Feasible true {36,30} (((Finset.range 30).erase 12).erase 11) 6 := leaf [((11,35),2),((11,41),6),((13,41),2),((22,50),2),((26,50),2),((26,56),2),((37,41),4),((38,52),2),((42,56),2),((22,6),4),((38,6),1),((42,10),1),((49,17),5),((60,28),1),((60,52),4)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n1e0x3 : ¬ Feasible true {36,30} ((Finset.range 30).erase 12) 6 := fork 11 B0n1e0x1 B0n1e0x2

theorem B0n1e0x4 : ¬ Feasible true {36,30} (Finset.range 30) 6 := fork 12 B0n1e0x0 B0n1e0x3

theorem B0n2e0x0 : ¬ Feasible true (insert 10 {36,31}) ((Finset.range 30).erase 10) 5 := leaf [((11,35),4),((19,35),2),((25,41),2),((26,28),2),((42,44),2),((49,41),4),((19,17),2),((22,6),2),((25,17),4),((38,6),1),((42,10),5),((49,17),3),((60,28),1),((60,52),2),((60,56),6)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n2e0x1 : ¬ Feasible true (insert 14 {36,31}) (((Finset.range 30).erase 10).erase 14) 5 := leaf [((7,35),1),((14,28),2),((37,41),1),((38,50),1),((13,5),2),((42,10),2),((60,44),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n2e0x2 : ¬ Feasible true {36,31} (((Finset.range 30).erase 10).erase 14) 6 := leaf [((11,41),37),((13,41),11),((19,35),52),((22,28),29),((22,50),23),((22,52),34),((26,50),11),((38,50),23),((14,6),8),((19,17),2),((22,6),2),((38,6),26),((42,10),34),((49,17),29),((60,28),2),((60,44),26),((60,52),26),((60,56),11),((14,50),5)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n2e0x3 : ¬ Feasible true {36,31} ((Finset.range 30).erase 10) 6 := fork 14 B0n2e0x1 B0n2e0x2

theorem B0n2e0x4 : ¬ Feasible true {36,31} (Finset.range 30) 6 := fork 10 B0n2e0x0 B0n2e0x3

theorem B0n3e0x0 : ¬ Feasible true (insert 19 (insert 10 {36,32})) (((Finset.range 30).erase 10).erase 19) 4 := leaf [((25,41),1),((42,56),2),((49,41),1),((13,5),1),((22,6),1),((37,5),1),((60,28),1),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n3e0x1 : ¬ Feasible true (insert 10 {36,32}) (((Finset.range 30).erase 10).erase 19) 5 := leaf [((11,35),2),((19,35),1),((25,41),1),((37,35),2),((42,50),2),((13,5),1),((19,17),3),((21,17),1),((38,6),2),((42,10),2),((49,17),1),((60,44),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n3e0x2 : ¬ Feasible true (insert 10 {36,32}) ((Finset.range 30).erase 10) 5 := fork 19 B0n3e0x0 B0n3e0x1

theorem B0n3e0x3 : ¬ Feasible true {36,32} ((Finset.range 30).erase 10) 6 := leaf [((11,41),153),((13,41),17),((22,28),136),((22,50),119),((22,52),34),((25,41),51),((26,50),17),((37,41),85),((38,50),119),((38,52),85),((49,35),85),((14,6),85),((14,10),17),((22,6),85),((38,6),51),((42,10),119),((49,17),119),((60,44),51),((60,52),136)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n3e0x4 : ¬ Feasible true {36,32} (Finset.range 30) 6 := fork 10 B0n3e0x2 B0n3e0x3

theorem B0n4e0x0 : ¬ Feasible true (insert 19 (insert 12 {36,33})) (((Finset.range 30).erase 12).erase 19) 4 := leaf [((13,41),1),((19,35),1),((22,52),1),((7,5),1),((38,6),1),((42,10),1),((49,17),1),((60,44),1),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x1 : ¬ Feasible true (insert 10 (insert 12 {36,33})) ((((Finset.range 30).erase 12).erase 19).erase 10) 4 := leaf [((19,35),9),((37,35),2),((19,17),6),((25,17),6),((38,6),2),((42,10),11),((49,17),4),((60,28),2),((60,44),6),((60,52),2),((60,56),9),((13,35),4),((49,5),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x2 : ¬ Feasible true (insert 3 (insert 12 {36,33})) (((((Finset.range 30).erase 12).erase 19).erase 10).erase 3) 4 := leaf [((13,41),1),((22,52),1),((21,17),1),((22,6),1),((38,6),1),((49,17),1),((60,28),1),((60,52),1),((25,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x3 : ¬ Feasible true (insert 12 {36,33}) (((((Finset.range 30).erase 12).erase 19).erase 10).erase 3) 5 := leaf [((7,35),2),((22,50),2),((38,50),2),((38,52),1),((42,10),1),((49,17),1),((60,52),1),((49,5),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x4 : ¬ Feasible true (insert 12 {36,33}) ((((Finset.range 30).erase 12).erase 19).erase 10) 5 := fork 3 B0n4e0x2 B0n4e0x3

theorem B0n4e0x5 : ¬ Feasible true (insert 12 {36,33}) (((Finset.range 30).erase 12).erase 19) 5 := fork 10 B0n4e0x1 B0n4e0x4

theorem B0n4e0x6 : ¬ Feasible true (insert 12 {36,33}) ((Finset.range 30).erase 12) 5 := fork 19 B0n4e0x0 B0n4e0x5

theorem B0n4e0x7 : ¬ Feasible true (insert 15 {36,33}) (((Finset.range 30).erase 12).erase 15) 5 := leaf [((19,35),1),((22,50),1),((22,52),1),((26,50),1),((42,56),1),((49,35),1),((37,5),1),((42,10),1),((49,17),1),((60,52),1),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x8 : ¬ Feasible true {36,33} (((Finset.range 30).erase 12).erase 15) 6 := leaf [((11,41),4),((25,41),2),((38,50),2),((42,44),4),((42,50),2),((14,6),1),((14,10),2),((22,6),3),((37,5),1),((49,17),2),((60,28),1),((60,44),1),((60,52),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n4e0x9 : ¬ Feasible true {36,33} ((Finset.range 30).erase 12) 6 := fork 15 B0n4e0x7 B0n4e0x8

theorem B0n4e0x10 : ¬ Feasible true {36,33} (Finset.range 30) 6 := fork 12 B0n4e0x6 B0n4e0x9

theorem B0n5e13x0 : ¬ Feasible true (insert 11 {36,34}) (((Finset.range 30).erase 12).erase 11) 5 := leaf [((11,35),8),((14,44),8),((26,28),23),((19,35),8),((22,50),14),((37,35),8),((49,35),3),((49,41),3),((7,5),1),((13,5),10),((14,10),7),((38,6),14),((42,10),17),((49,17),7),((60,44),17),((60,52),14)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e13x1 : ¬ Feasible true {36,34} (((Finset.range 30).erase 12).erase 11) 6 := leaf [((11,41),3),((26,28),2),((26,50),2),((26,56),1),((22,50),1),((37,41),1),((49,35),2),((13,5),1),((38,6),1),((42,10),2),((49,17),1),((60,52),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e13x2 : ¬ Feasible true {36,34} ((Finset.range 30).erase 12) 6 := fork 11 B0n5e13x0 B0n5e13x1

theorem B0n5e14x0 : ¬ Feasible true (insert 11 {36,34}) (((Finset.range 30).erase 13).erase 11) 5 := leaf [((22,52),4),((7,5),3),((13,5),6),((22,50),4),((25,41),1),((26,28),8),((26,50),1),((37,35),7),((49,35),3),((60,52),2),((14,6),3),((14,10),1),((38,6),2),((42,10),10),((49,17),1),((60,44),8)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e14x1 : ¬ Feasible true {36,34} (((Finset.range 30).erase 13).erase 11) 6 := leaf [((22,52),3),((11,41),3),((13,5),2),((19,17),3),((22,50),2),((25,17),1),((26,50),2),((37,41),2),((38,36),1),((42,41),1),((49,35),4),((60,52),2),((21,17),1),((37,5),2),((42,10),4),((49,17),1),((60,44),1),((60,56),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e14x2 : ¬ Feasible true {36,34} ((Finset.range 30).erase 13) 6 := fork 11 B0n5e14x0 B0n5e14x1

theorem B0n5e17x0 : ¬ Feasible true (insert 21 {36,34}) (((Finset.range 30).erase 16).erase 21) 5 := leaf [((38,44),2),((11,35),4),((22,28),1),((22,52),1),((38,6),2),((42,10),2),((19,17),1),((49,17),2),((60,44),2),((60,52),2),((60,56),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e17x1 : ¬ Feasible true {36,34} (((Finset.range 30).erase 16).erase 21) 6 := leaf [((42,44),17),((13,41),6),((19,35),8),((22,50),21),((25,41),4),((26,28),6),((37,35),2),((37,41),15),((38,6),6),((42,10),10),((49,35),10),((7,5),2),((13,5),4),((19,17),2),((26,10),6),((49,17),13),((60,52),13)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e17x2 : ¬ Feasible true {36,34} ((Finset.range 30).erase 16) 6 := fork 21 B0n5e17x0 B0n5e17x1

theorem B0n5e18x0 : ¬ Feasible true (insert 10 {36,34}) (((Finset.range 30).erase 17).erase 10) 5 := leaf [((11,35),1),((13,41),1),((19,17),1),((25,41),1),((37,5),1),((37,35),1),((42,44),2),((49,17),2),((60,28),1),((21,17),1),((22,6),2),((60,52),2)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e18x1 : ¬ Feasible true {36,34} (((Finset.range 30).erase 17).erase 10) 6 := leaf [((22,28),3),((7,5),2),((22,50),2),((26,50),1),((37,5),1),((37,41),1),((42,41),1),((49,17),1),((49,35),2),((14,6),1),((42,10),2),((60,52),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e18x2 : ¬ Feasible true {36,34} ((Finset.range 30).erase 17) 6 := fork 10 B0n5e18x0 B0n5e18x1

theorem B0n5e21x0 : ¬ Feasible true (insert 27 {36,34}) (((Finset.range 30).erase 20).erase 27) 5 := leaf [((22,52),1),((26,28),1),((26,50),1),((49,35),1),((60,44),1),((60,56),2),((7,5),1),((21,35),1),((42,10),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e21x1 : ¬ Feasible true (insert 16 {36,34}) ((((Finset.range 30).erase 20).erase 27).erase 16) 5 := leaf [((22,50),1),((11,41),1),((14,44),1),((22,6),2),((37,35),1),((37,41),1),((49,17),2),((60,52),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e21x2 : ¬ Feasible true (insert 18 {36,34}) (((((Finset.range 30).erase 20).erase 27).erase 16).erase 18) 5 := leaf [((11,41),2),((19,35),3),((22,52),1),((26,50),1),((37,41),2),((38,44),3),((22,56),1),((25,17),4),((38,6),3),((49,17),5),((42,6),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e21x3 : ¬ Feasible true {36,34} (((((Finset.range 30).erase 20).erase 27).erase 16).erase 18) 6 := leaf [((22,50),4),((13,41),3),((19,35),2),((21,17),1),((26,28),2),((42,44),2),((60,44),2),((60,56),1),((13,5),2),((14,6),1),((22,44),1),((38,6),4),((42,10),1),((49,17),3),((60,52),3)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n5e21x4 : ¬ Feasible true {36,34} ((((Finset.range 30).erase 20).erase 27).erase 16) 6 := fork 18 B0n5e21x2 B0n5e21x3

theorem B0n5e21x5 : ¬ Feasible true {36,34} (((Finset.range 30).erase 20).erase 27) 6 := fork 16 B0n5e21x1 B0n5e21x4

theorem B0n5e21x6 : ¬ Feasible true {36,34} ((Finset.range 30).erase 20) 6 := fork 27 B0n5e21x0 B0n5e21x5

theorem B0n5e22x0 : ¬ Feasible true {36,34} ((Finset.range 30).erase 21) 6 := leaf [((25,41),1),((37,41),3),((49,35),1),((49,41),1),((22,50),3),((26,10),1),((26,28),2),((42,44),1),((13,5),2),((42,10),2),((49,17),1),((60,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x0 : ¬ Feasible true (insert 1 (insert 26 {36,35})) (((Finset.range 30).erase 26).erase 1) 4 := leaf [((37,35),1),((38,50),2),((42,41),3),((49,35),1),((14,6),1),((14,10),1),((19,17),1),((22,6),2),((22,18),1),((26,10),1),((37,5),1),((49,17),2),((60,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x1 : ¬ Feasible true (insert 26 {36,35}) (((Finset.range 30).erase 26).erase 1) 5 := leaf [((26,28),2),((37,35),1),((38,50),4),((38,52),2),((42,44),3),((42,56),1),((49,35),1),((13,5),2),((13,9),4),((19,17),1),((22,6),3),((25,17),1),((37,5),1),((49,17),2),((60,44),3)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x2 : ¬ Feasible true (insert 26 {36,35}) ((Finset.range 30).erase 26) 5 := fork 1 B0n6e0x0 B0n6e0x1

theorem B0n6e0x3 : ¬ Feasible true (insert 1 {36,35}) (((Finset.range 30).erase 26).erase 1) 5 := leaf [((37,41),25),((38,50),25),((42,35),6),((42,41),25),((42,50),25),((49,35),6),((7,5),12),((14,6),6),((14,10),25),((19,17),12),((22,6),44),((25,9),6),((25,17),6),((38,6),12),((49,17),38),((60,44),19),((60,52),32)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x4 : ¬ Feasible true (insert 20 (insert 10 {36,35})) (((((Finset.range 30).erase 26).erase 1).erase 10).erase 20) 4 := leaf [((37,41),2),((42,35),2),((42,50),1),((42,56),1),((19,3),2),((25,17),1),((42,10),2),((49,17),2),((60,28),2),((60,52),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x5 : ¬ Feasible true (insert 10 {36,35}) (((((Finset.range 30).erase 26).erase 1).erase 10).erase 20) 5 := leaf [((26,28),2),((37,35),1),((37,41),1),((49,41),1),((13,5),2),((21,17),1),((22,6),1),((25,17),1),((42,10),2),((60,44),2),((60,56),1),((42,28),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x6 : ¬ Feasible true (insert 10 {36,35}) ((((Finset.range 30).erase 26).erase 1).erase 10) 5 := fork 20 B0n6e0x4 B0n6e0x5

theorem B0n6e0x7 : ¬ Feasible true (insert 18 {36,35}) (((((Finset.range 30).erase 26).erase 1).erase 10).erase 18) 5 := leaf [((22,28),1),((37,41),3),((38,44),1),((38,52),2),((42,50),3),((22,6),2),((49,17),2),((60,44),1),((25,5),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x8 : ¬ Feasible true {36,35} (((((Finset.range 30).erase 26).erase 1).erase 10).erase 18) 6 := leaf [((14,28),1),((22,28),5),((38,44),1),((38,50),3),((42,50),3),((42,56),1),((49,35),1),((49,41),2),((13,5),4),((13,9),2),((14,6),1),((26,10),1),((42,10),4),((60,44),3),((60,52),2),((60,56),3)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B0n6e0x9 : ¬ Feasible true {36,35} ((((Finset.range 30).erase 26).erase 1).erase 10) 6 := fork 18 B0n6e0x7 B0n6e0x8

theorem B0n6e0x10 : ¬ Feasible true {36,35} (((Finset.range 30).erase 26).erase 1) 6 := fork 10 B0n6e0x6 B0n6e0x9

theorem B0n6e0x11 : ¬ Feasible true {36,35} ((Finset.range 30).erase 26) 6 := fork 1 B0n6e0x3 B0n6e0x10

theorem B0n6e0x12 : ¬ Feasible true {36,35} (Finset.range 30) 6 := fork 26 B0n6e0x2 B0n6e0x11

theorem B1n0e0x0 : ¬ Feasible false (insert 5 (insert 21 (insert 8 {37}))) ((((Finset.range 30).erase 8).erase 21).erase 5) 3 := leaf [((13,5),1),((21,5),1),((21,17),1),((25,17),1),((42,10),2),((60,44),1),((60,56),1),((13,44),1),((21,28),2),((25,56),1),((38,50),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x1 : ¬ Feasible false (insert 2 (insert 21 (insert 8 {37}))) (((((Finset.range 30).erase 8).erase 21).erase 5).erase 2) 3 := leaf [((13,5),1),((21,5),1),((26,18),1),((42,10),1),((60,28),1),((60,56),1),((27,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x2 : ¬ Feasible false (insert 6 (insert 21 (insert 8 {37}))) ((((((Finset.range 30).erase 8).erase 21).erase 5).erase 2).erase 6) 3 := leaf [((11,3),3),((13,12),2),((22,6),1),((22,18),2),((38,6),2),((60,28),1),((60,44),1),((60,52),4),((60,56),2),((13,44),1),((7,18),1),((26,6),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x3 : ¬ Feasible false (insert 21 (insert 8 {37})) ((((((Finset.range 30).erase 8).erase 21).erase 5).erase 2).erase 6) 4 := leaf [((7,6),8),((19,18),2),((21,5),14),((21,17),8),((21,20),13),((26,18),5),((60,52),18),((60,56),1),((13,44),5),((19,50),13),((21,52),3),((38,50),7),((13,17),2),((13,36),2)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x4 : ¬ Feasible false (insert 21 (insert 8 {37})) (((((Finset.range 30).erase 8).erase 21).erase 5).erase 2) 4 := fork 6 B1n0e0x2 B1n0e0x3

theorem B1n0e0x5 : ¬ Feasible false (insert 21 (insert 8 {37})) ((((Finset.range 30).erase 8).erase 21).erase 5) 4 := fork 2 B1n0e0x1 B1n0e0x4

theorem B1n0e0x6 : ¬ Feasible false (insert 21 (insert 8 {37})) (((Finset.range 30).erase 8).erase 21) 4 := fork 5 B1n0e0x0 B1n0e0x5

theorem B1n0e0x7 : ¬ Feasible false (insert 9 (insert 24 (insert 8 {37}))) (((((Finset.range 30).erase 8).erase 21).erase 24).erase 9) 3 := leaf [((7,3),5),((13,5),4),((14,10),5),((19,3),2),((22,6),5),((42,34),2),((51,35),1),((60,56),5),((13,44),3),((21,52),6),((42,50),2),((49,41),5),((22,10),4)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x8 : ¬ Feasible false (insert 24 (insert 8 {37})) (((((Finset.range 30).erase 8).erase 21).erase 24).erase 9) 4 := leaf [((13,5),1),((13,9),1),((13,12),1),((19,18),1),((38,6),1),((42,10),1),((49,33),1),((54,50),1),((42,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x9 : ¬ Feasible false (insert 24 (insert 8 {37})) ((((Finset.range 30).erase 8).erase 21).erase 24) 4 := fork 9 B1n0e0x7 B1n0e0x8

theorem B1n0e0x10 : ¬ Feasible false (insert 7 (insert 8 {37})) (((((Finset.range 30).erase 8).erase 21).erase 24).erase 7) 4 := leaf [((14,10),2),((25,9),1),((26,18),2),((51,35),1),((60,28),1),((13,28),1),((37,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x11 : ¬ Feasible false (insert 2 (insert 8 {37})) ((((((Finset.range 30).erase 8).erase 21).erase 24).erase 7).erase 2) 4 := leaf [((14,6),1),((25,17),1),((25,24),1),((26,10),2),((57,41),1),((58,50),1),((60,28),1),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x12 : ¬ Feasible false (insert 8 {37}) ((((((Finset.range 30).erase 8).erase 21).erase 24).erase 7).erase 2) 5 := leaf [((7,3),2),((7,6),1),((11,10),1),((26,10),2),((57,41),2),((60,52),1),((60,56),1),((37,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x13 : ¬ Feasible false (insert 8 {37}) (((((Finset.range 30).erase 8).erase 21).erase 24).erase 7) 5 := fork 2 B1n0e0x11 B1n0e0x12

theorem B1n0e0x14 : ¬ Feasible false (insert 8 {37}) ((((Finset.range 30).erase 8).erase 21).erase 24) 5 := fork 7 B1n0e0x10 B1n0e0x13

theorem B1n0e0x15 : ¬ Feasible false (insert 8 {37}) (((Finset.range 30).erase 8).erase 21) 5 := fork 24 B1n0e0x9 B1n0e0x14

theorem B1n0e0x16 : ¬ Feasible false (insert 8 {37}) ((Finset.range 30).erase 8) 5 := fork 21 B1n0e0x6 B1n0e0x15

theorem B1n0e0x17 : ¬ Feasible false (insert 2 (insert 26 (insert 19 {37}))) (((((Finset.range 30).erase 8).erase 19).erase 26).erase 2) 3 := leaf [((11,10),1),((13,5),1),((22,6),1),((37,5),1),((57,41),2),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x18 : ¬ Feasible false (insert 26 (insert 19 {37})) (((((Finset.range 30).erase 8).erase 19).erase 26).erase 2) 4 := leaf [((7,6),1),((13,9),1),((37,5),1),((45,44),1),((49,17),1),((49,33),1),((51,50),1),((60,56),1),((13,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x19 : ¬ Feasible false (insert 26 (insert 19 {37})) ((((Finset.range 30).erase 8).erase 19).erase 26) 4 := fork 2 B1n0e0x17 B1n0e0x18

theorem B1n0e0x20 : ¬ Feasible false (insert 4 (insert 22 (insert 19 {37}))) ((((((Finset.range 30).erase 8).erase 19).erase 26).erase 22).erase 4) 3 := leaf [((22,6),2),((37,36),1),((42,10),1),((49,17),2),((51,50),2),((60,44),2),((60,52),2),((13,41),3),((19,35),3),((21,56),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x21 : ¬ Feasible false (insert 22 (insert 19 {37})) ((((((Finset.range 30).erase 8).erase 19).erase 26).erase 22).erase 4) 4 := leaf [((11,10),2),((13,5),3),((22,6),2),((42,10),3),((45,44),2),((49,17),3),((51,50),2),((57,41),2),((57,56),2),((60,52),3),((13,28),1),((37,52),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x22 : ¬ Feasible false (insert 22 (insert 19 {37})) (((((Finset.range 30).erase 8).erase 19).erase 26).erase 22) 4 := fork 4 B1n0e0x20 B1n0e0x21

theorem B1n0e0x23 : ¬ Feasible false (insert 28 (insert 19 {37})) ((((((Finset.range 30).erase 8).erase 19).erase 26).erase 22).erase 28) 4 := leaf [((11,10),2),((13,12),1),((22,6),2),((37,5),3),((37,36),3),((38,6),1),((42,10),2),((57,56),2),((60,52),4),((60,56),4),((19,35),3),((25,41),3),((37,41),2),((37,20),1),((45,28),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x24 : ¬ Feasible false (insert 19 {37}) ((((((Finset.range 30).erase 8).erase 19).erase 26).erase 22).erase 28) 5 := leaf [((37,5),1),((38,6),1),((42,10),2),((45,44),2),((49,17),2),((49,33),2),((51,50),2),((60,28),1),((60,44),2),((60,52),2),((60,56),2),((37,41),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x25 : ¬ Feasible false (insert 19 {37}) (((((Finset.range 30).erase 8).erase 19).erase 26).erase 22) 5 := fork 28 B1n0e0x23 B1n0e0x24

theorem B1n0e0x26 : ¬ Feasible false (insert 19 {37}) ((((Finset.range 30).erase 8).erase 19).erase 26) 5 := fork 22 B1n0e0x22 B1n0e0x25

theorem B1n0e0x27 : ¬ Feasible false (insert 19 {37}) (((Finset.range 30).erase 8).erase 19) 5 := fork 26 B1n0e0x19 B1n0e0x26

theorem B1n0e0x28 : ¬ Feasible false (insert 5 (insert 2 (insert 23 {37}))) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 5) 3 := leaf [((25,17),1),((26,10),2),((38,34),1),((43,35),5),((54,50),4),((57,41),2),((60,56),1),((30,35),1),((49,12),4)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x29 : ¬ Feasible false (insert 3 (insert 2 (insert 23 {37}))) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 5).erase 3) 3 := leaf [((13,5),1),((22,6),2),((26,10),1),((26,18),3),((42,34),1),((60,28),1),((38,35),1),((49,41),2),((49,52),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x30 : ¬ Feasible false (insert 2 (insert 23 {37})) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 5).erase 3) 4 := leaf [((11,10),4),((13,5),1),((22,6),1),((25,17),1),((26,10),2),((26,18),2),((38,34),4),((42,34),4),((49,48),8),((60,52),2),((60,56),3),((22,50),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x31 : ¬ Feasible false (insert 2 (insert 23 {37})) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 5) 4 := fork 3 B1n0e0x29 B1n0e0x30

theorem B1n0e0x32 : ¬ Feasible false (insert 2 (insert 23 {37})) (((((Finset.range 30).erase 8).erase 19).erase 23).erase 2) 4 := fork 5 B1n0e0x28 B1n0e0x31

theorem B1n0e0x33 : ¬ Feasible false (insert 7 (insert 4 (insert 23 {37}))) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 4).erase 7) 3 := leaf [((21,5),2),((21,20),5),((37,5),2),((37,33),4),((38,34),5),((60,52),6),((13,41),5),((22,50),7),((37,52),4),((49,56),3),((49,5),4),((37,28),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x34 : ¬ Feasible false (insert 4 (insert 23 {37})) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 4).erase 7) 4 := leaf [((7,6),3),((37,5),1),((38,6),1),((49,48),1),((54,50),2),((57,41),2),((60,44),2),((7,35),2),((37,44),3),((42,35),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x35 : ¬ Feasible false (insert 4 (insert 23 {37})) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 4) 4 := fork 7 B1n0e0x33 B1n0e0x34

theorem B1n0e0x36 : ¬ Feasible false (insert 23 {37}) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 2).erase 4) 5 := leaf [((7,6),2),((13,5),1),((21,5),1),((25,17),4),((29,28),3),((37,33),3),((43,35),3),((45,44),2),((51,50),1),((54,50),2),((60,44),1),((13,41),2),((15,50),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x37 : ¬ Feasible false (insert 23 {37}) (((((Finset.range 30).erase 8).erase 19).erase 23).erase 2) 5 := fork 4 B1n0e0x35 B1n0e0x36

theorem B1n0e0x38 : ¬ Feasible false (insert 23 {37}) ((((Finset.range 30).erase 8).erase 19).erase 23) 5 := fork 2 B1n0e0x32 B1n0e0x37

theorem B1n0e0x39 : ¬ Feasible false (insert 2 (insert 21 (insert 4 {37}))) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 21).erase 2) 3 := leaf [((22,18),5),((38,6),5),((49,17),3),((51,50),1),((58,50),4),((60,44),1),((42,35),1),((19,6),2),((49,44),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x40 : ¬ Feasible false (insert 21 (insert 4 {37})) (((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 21).erase 2) 4 := leaf [((7,6),2),((21,17),9),((22,18),2),((37,5),3),((42,10),8),((49,17),6),((51,50),3),((53,52),6),((37,44),3),((38,50),6),((37,17),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x41 : ¬ Feasible false (insert 21 (insert 4 {37})) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 21) 4 := fork 2 B1n0e0x39 B1n0e0x40

theorem B1n0e0x42 : ¬ Feasible false (insert 4 {37}) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 21) 5 := leaf [((13,9),2),((14,10),2),((21,17),2),((22,6),2),((38,6),1),((42,10),1),((49,17),2),((51,50),1),((57,41),1),((58,50),1),((60,28),1),((19,35),1),((25,41),1),((38,35),2),((26,35),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x43 : ¬ Feasible false (insert 4 {37}) (((((Finset.range 30).erase 8).erase 19).erase 23).erase 4) 5 := fork 21 B1n0e0x41 B1n0e0x42

theorem B1n0e0x44 : ¬ Feasible false (insert 2 {37}) ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 2) 5 := leaf [((11,10),10),((14,10),3),((22,18),14),((25,17),24),((42,10),21),((43,35),21),((49,17),39),((57,41),7),((57,56),28),((60,28),3),((60,44),7),((60,52),17),((60,56),7),((11,35),42),((25,28),28),((38,35),46),((60,41),7)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x45 : ¬ Feasible false {37} ((((((Finset.range 30).erase 8).erase 19).erase 23).erase 4).erase 2) 6 := leaf [((7,3),1),((21,17),1),((25,17),1),((45,44),1),((51,50),1),((60,28),1),((11,35),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n0e0x46 : ¬ Feasible false {37} (((((Finset.range 30).erase 8).erase 19).erase 23).erase 4) 6 := fork 2 B1n0e0x44 B1n0e0x45

theorem B1n0e0x47 : ¬ Feasible false {37} ((((Finset.range 30).erase 8).erase 19).erase 23) 6 := fork 4 B1n0e0x43 B1n0e0x46

theorem B1n0e0x48 : ¬ Feasible false {37} (((Finset.range 30).erase 8).erase 19) 6 := fork 23 B1n0e0x38 B1n0e0x47

theorem B1n0e0x49 : ¬ Feasible false {37} ((Finset.range 30).erase 8) 6 := fork 19 B1n0e0x27 B1n0e0x48

theorem B1n0e0x50 : ¬ Feasible false {37} (Finset.range 30) 6 := fork 8 B1n0e0x16 B1n0e0x49

theorem B1n1e0x0 : ¬ Feasible true (insert 2 {37,30}) ((Finset.range 30).erase 2) 5 := leaf [((11,35),1),((19,35),1),((25,28),1),((25,41),1),((26,50),1),((42,50),2),((49,52),1),((11,10),1),((13,5),1),((22,6),1),((26,10),2),((42,10),1),((49,17),3),((60,28),1),((60,56),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n1e0x1 : ¬ Feasible true (insert 4 {37,30}) (((Finset.range 30).erase 2).erase 4) 5 := leaf [((7,35),1),((21,28),2),((37,41),1),((38,50),1),((22,6),2),((49,17),2),((60,52),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n1e0x2 : ¬ Feasible true {37,30} (((Finset.range 30).erase 2).erase 4) 6 := leaf [((11,35),52),((13,28),29),((13,41),23),((13,44),29),((19,50),40),((22,50),11),((25,41),11),((37,41),23),((37,44),5),((13,5),5),((21,5),5),((37,5),26),((42,10),32),((49,17),32),((60,28),2),((60,44),29),((60,52),23),((60,56),11),((21,41),5)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n1e0x3 : ¬ Feasible true {37,30} ((Finset.range 30).erase 2) 6 := fork 4 B1n1e0x1 B1n1e0x2

theorem B1n1e0x4 : ¬ Feasible true {37,30} (Finset.range 30) 6 := fork 2 B1n1e0x0 B1n1e0x3

theorem B1n2e0x0 : ¬ Feasible true (insert 2 {37,31}) ((Finset.range 30).erase 2) 5 := leaf [((11,35),1),((22,50),1),((25,28),1),((25,41),1),((25,56),1),((38,35),2),((49,52),1),((11,10),1),((14,10),1),((22,6),3),((38,6),1),((49,17),3),((60,28),1),((60,52),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n2e0x1 : ¬ Feasible true {37,31} ((Finset.range 30).erase 2) 6 := leaf [((13,28),136),((13,41),119),((13,44),34),((19,50),153),((22,50),17),((25,41),17),((26,50),51),((37,41),119),((37,44),85),((38,50),85),((42,35),85),((13,5),85),((21,5),85),((21,17),17),((37,5),51),((42,10),119),((49,17),119),((60,44),136),((60,52),51)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n2e0x2 : ¬ Feasible true {37,31} (Finset.range 30) 6 := fork 2 B1n2e0x0 B1n2e0x1

theorem B1n3e0x0 : ¬ Feasible true (insert 6 {37,32}) ((Finset.range 30).erase 6) 5 := leaf [((11,35),2),((13,28),1),((22,50),2),((37,41),2),((37,52),1),((11,10),1),((14,10),1),((22,6),2),((26,10),1),((38,6),1),((49,17),3),((60,28),1),((60,52),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n3e0x1 : ¬ Feasible true (insert 19 {37,32}) (((Finset.range 30).erase 6).erase 19) 5 := leaf [((13,28),1),((13,44),2),((19,35),2),((19,50),2),((25,41),2),((37,44),1),((14,6),1),((21,5),1),((37,5),1),((42,10),2),((49,17),2),((60,28),1),((60,44),1),((60,52),1),((60,56),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n3e0x2 : ¬ Feasible true {37,32} (((Finset.range 30).erase 6).erase 19) 6 := leaf [((11,35),12),((19,35),2),((19,50),12),((21,28),9),((22,50),2),((25,41),2),((37,44),12),((38,35),14),((38,50),7),((42,50),12),((49,41),4),((49,56),2),((21,5),7),((21,17),2),((22,6),2),((25,17),12),((38,6),2),((42,10),12),((49,17),9),((60,44),9)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n3e0x3 : ¬ Feasible true {37,32} ((Finset.range 30).erase 6) 6 := fork 19 B1n3e0x1 B1n3e0x2

theorem B1n3e0x4 : ¬ Feasible true {37,32} (Finset.range 30) 6 := fork 6 B1n3e0x0 B1n3e0x3

theorem B1n4e7x0 : ¬ Feasible true (insert 1 {37,33}) (((Finset.range 30).erase 6).erase 1) 5 := leaf [((19,50),1),((25,41),1),((11,35),2),((13,41),1),((7,6),1),((37,5),1),((42,10),1),((49,17),1),((60,44),1),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e7x1 : ¬ Feasible true {37,33} (((Finset.range 30).erase 6).erase 1) 6 := leaf [((19,50),3),((21,52),3),((25,28),4),((25,41),4),((13,41),1),((13,44),2),((38,35),1),((38,50),1),((42,35),4),((22,6),2),((37,5),2),((42,10),2),((49,17),4),((60,44),2),((60,56),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e7x2 : ¬ Feasible true {37,33} ((Finset.range 30).erase 6) 6 := fork 1 B1n4e7x0 B1n4e7x1

theorem B1n4e8x0 : ¬ Feasible true (insert 21 {37,33}) (((Finset.range 30).erase 7).erase 21) 5 := leaf [((13,44),1),((7,6),2),((19,50),1),((22,6),1),((38,50),1),((42,35),2),((60,44),1),((25,44),2),((37,5),1),((42,10),1),((49,17),2),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e8x1 : ¬ Feasible true {37,33} (((Finset.range 30).erase 7).erase 21) 6 := leaf [((13,44),2),((7,6),1),((11,10),3),((13,41),2),((22,6),4),((25,41),4),((26,10),1),((38,35),3),((42,50),2),((49,52),1),((14,6),1),((14,10),1),((49,17),4),((60,28),1),((60,56),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e8x2 : ¬ Feasible true {37,33} ((Finset.range 30).erase 7) 6 := fork 21 B1n4e8x0 B1n4e8x1

theorem B1n4e9x0 : ¬ Feasible true (insert 18 {37,33}) (((Finset.range 30).erase 8).erase 18) 5 := leaf [((37,52),2),((11,35),1),((19,35),1),((22,50),1),((25,41),1),((37,5),1),((49,17),1),((11,10),1),((42,10),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e9x1 : ¬ Feasible true (insert 19 {37,33}) ((((Finset.range 30).erase 8).erase 18).erase 19) 5 := leaf [((49,50),2),((49,52),2),((13,41),4),((13,44),2),((25,28),2),((37,5),3),((49,17),1),((13,5),2),((14,10),2),((42,10),3),((60,28),1),((60,44),4),((60,52),2),((60,56),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e9x2 : ¬ Feasible true {37,33} ((((Finset.range 30).erase 8).erase 18).erase 19) 6 := leaf [((49,52),17),((11,35),8),((13,41),21),((22,50),6),((25,28),6),((26,50),4),((37,5),6),((38,35),2),((38,50),15),((42,35),10),((49,17),10),((7,6),2),((11,10),2),((22,6),4),((25,17),6),((42,10),13),((60,44),13)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e9x3 : ¬ Feasible true {37,33} (((Finset.range 30).erase 8).erase 18) 6 := fork 19 B1n4e9x1 B1n4e9x2

theorem B1n4e9x4 : ¬ Feasible true {37,33} ((Finset.range 30).erase 8) 6 := fork 18 B1n4e9x0 B1n4e9x3

theorem B1n4e10x0 : ¬ Feasible true (insert 4 {37,33}) (((Finset.range 30).erase 9).erase 4) 5 := leaf [((7,6),1),((13,41),1),((19,18),1),((25,41),2),((37,52),1),((38,6),1),((38,50),1),((42,10),1),((42,35),2),((22,6),1),((49,17),2),((60,44),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e10x1 : ¬ Feasible true {37,33} (((Finset.range 30).erase 9).erase 4) 6 := leaf [((13,28),2),((25,28),4),((11,10),6),((11,35),2),((13,41),4),((19,35),4),((26,50),6),((37,52),2),((38,6),1),((42,10),5),((60,28),3),((13,5),2),((37,5),2),((49,17),3),((60,44),2),((60,56),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e10x2 : ¬ Feasible true {37,33} ((Finset.range 30).erase 9) 6 := fork 4 B1n4e10x0 B1n4e10x1

theorem B1n4e19x0 : ¬ Feasible true (insert 4 {37,33}) (((Finset.range 30).erase 18).erase 4) 5 := leaf [((13,41),1),((19,50),1),((25,41),2),((37,52),1),((38,50),1),((42,35),2),((60,56),1),((7,6),1),((22,6),1),((38,6),1),((42,10),1),((49,17),2),((60,44),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e19x1 : ¬ Feasible true {37,33} (((Finset.range 30).erase 18).erase 4) 6 := leaf [((13,41),8),((11,35),10),((13,5),2),((13,44),4),((14,10),4),((19,50),4),((25,28),6),((42,50),2),((49,52),2),((60,52),4),((60,56),4),((37,5),7),((42,10),5),((49,17),3),((60,28),1),((60,44),8)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n4e19x2 : ¬ Feasible true {37,33} ((Finset.range 30).erase 18) 6 := fork 4 B1n4e19x0 B1n4e19x1

theorem B1n4e20x0 : ¬ Feasible true {37,33} ((Finset.range 30).erase 19) 6 := leaf [((26,50),1),((38,50),3),((42,35),1),((42,50),1),((13,41),3),((25,17),1),((25,28),2),((49,52),1),((22,6),2),((42,10),1),((49,17),2),((60,44),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n5e0x0 : ¬ Feasible true (insert 18 (insert 19 {37,34})) (((Finset.range 30).erase 19).erase 18) 4 := leaf [((25,56),1),((37,41),3),((49,50),1),((11,10),1),((22,6),1),((42,10),1),((49,17),2),((60,44),1),((25,52),1),((42,6),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n5e0x1 : ¬ Feasible true (insert 19 {37,34}) (((Finset.range 30).erase 19).erase 18) 5 := leaf [((13,41),13),((13,44),5),((19,50),8),((25,28),16),((37,41),2),((37,44),2),((13,5),2),((14,10),8),((22,6),8),((37,5),10),((42,10),5),((49,17),10),((60,28),2),((60,44),8),((60,52),16),((60,56),8)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n5e0x2 : ¬ Feasible true (insert 19 {37,34}) ((Finset.range 30).erase 19) 5 := fork 18 B1n5e0x0 B1n5e0x1

theorem B1n5e0x3 : ¬ Feasible true {37,34} ((Finset.range 30).erase 19) 6 := leaf [((11,35),18),((19,50),18),((21,28),6),((21,52),9),((22,50),27),((26,50),36),((37,44),48),((38,35),36),((42,35),9),((49,41),27),((13,5),33),((21,5),3),((25,17),12),((38,6),3),((42,10),48),((49,17),15),((60,28),6),((60,44),15),((60,56),18)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n5e0x4 : ¬ Feasible true {37,34} (Finset.range 30) 6 := fork 19 B1n5e0x2 B1n5e0x3

theorem B1n6e0x0 : ¬ Feasible true (insert 1 (insert 22 {37,35})) (((Finset.range 30).erase 22).erase 1) 4 := leaf [((42,50),1),((49,41),1),((49,50),1),((13,5),2),((21,17),1),((26,10),1),((42,10),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x1 : ¬ Feasible true (insert 22 {37,35}) (((Finset.range 30).erase 22).erase 1) 5 := leaf [((13,28),2),((37,44),1),((37,52),1),((42,35),1),((42,50),1),((49,41),2),((49,56),2),((13,5),2),((14,6),1),((14,10),1),((22,18),1),((26,10),1),((26,18),1),((42,10),2),((60,44),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x2 : ¬ Feasible true (insert 22 {37,35}) ((Finset.range 30).erase 22) 5 := fork 1 B1n6e0x0 B1n6e0x1

theorem B1n6e0x3 : ¬ Feasible true (insert 6 {37,35}) (((Finset.range 30).erase 22).erase 6) 5 := leaf [((37,41),2),((37,52),2),((38,35),2),((38,50),2),((11,10),1),((13,5),1),((14,6),1),((22,6),2),((37,5),1),((42,10),1),((49,17),1),((60,28),2),((60,44),1),((60,52),1),((60,56),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x4 : ¬ Feasible true (insert 18 {37,35}) ((((Finset.range 30).erase 22).erase 6).erase 18) 5 := leaf [((25,28),3),((37,41),5),((38,50),1),((42,35),1),((42,50),3),((49,50),1),((49,56),2),((19,18),1),((22,6),2),((38,6),1),((49,17),2),((60,44),3),((25,5),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x5 : ¬ Feasible true (insert 4 {37,35}) (((((Finset.range 30).erase 22).erase 6).erase 18).erase 4) 5 := leaf [((21,28),4),((37,44),2),((38,35),3),((38,50),3),((42,35),2),((13,9),2),((14,6),1),((19,3),3),((22,6),1),((38,6),3),((49,17),4),((60,44),2),((60,52),6),((60,56),5),((49,44),2),((19,6),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x6 : ¬ Feasible true (insert 1 {37,35}) ((((((Finset.range 30).erase 22).erase 6).erase 18).erase 4).erase 1) 5 := leaf [((37,41),2),((38,35),1),((38,50),2),((49,50),1),((7,6),1),((13,5),2),((21,5),1),((42,10),2),((49,17),1),((60,44),2),((60,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x7 : ¬ Feasible true {37,35} ((((((Finset.range 30).erase 22).erase 6).erase 18).erase 4).erase 1) 6 := leaf [((25,28),6),((37,41),4),((37,44),2),((38,50),4),((42,35),1),((42,50),1),((49,41),2),((13,5),2),((14,6),1),((21,5),1),((22,6),1),((37,5),3),((60,44),2),((60,52),4),((60,56),2),((49,44),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B1n6e0x8 : ¬ Feasible true {37,35} (((((Finset.range 30).erase 22).erase 6).erase 18).erase 4) 6 := fork 1 B1n6e0x6 B1n6e0x7

theorem B1n6e0x9 : ¬ Feasible true {37,35} ((((Finset.range 30).erase 22).erase 6).erase 18) 6 := fork 4 B1n6e0x5 B1n6e0x8

theorem B1n6e0x10 : ¬ Feasible true {37,35} (((Finset.range 30).erase 22).erase 6) 6 := fork 18 B1n6e0x4 B1n6e0x9

theorem B1n6e0x11 : ¬ Feasible true {37,35} ((Finset.range 30).erase 22) 6 := fork 6 B1n6e0x3 B1n6e0x10

theorem B1n6e0x12 : ¬ Feasible true {37,35} (Finset.range 30) 6 := fork 22 B1n6e0x2 B1n6e0x11

theorem B2n0e0x0 : ¬ Feasible false (insert 4 (insert 16 (insert 5 {38}))) ((((Finset.range 30).erase 5).erase 16).erase 4) 3 := leaf [((7,5),1),((21,5),1),((26,10),1),((49,17),1),((21,28),1),((26,56),1),((42,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x1 : ¬ Feasible false (insert 16 (insert 5 {38})) ((((Finset.range 30).erase 5).erase 16).erase 4) 4 := leaf [((11,10),1),((21,5),1),((25,17),2),((30,28),1),((45,44),1),((51,35),1),((60,28),1),((11,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x2 : ¬ Feasible false (insert 16 (insert 5 {38})) (((Finset.range 30).erase 5).erase 16) 4 := fork 4 B2n0e0x0 B2n0e0x1

theorem B2n0e0x3 : ¬ Feasible false (insert 4 (insert 8 (insert 5 {38}))) (((((Finset.range 30).erase 5).erase 16).erase 8).erase 4) 3 := leaf [((19,17),1),((38,6),1),((49,33),1),((54,52),1),((57,41),1),((42,3),1),((46,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x4 : ¬ Feasible false (insert 8 (insert 5 {38})) (((((Finset.range 30).erase 5).erase 16).erase 8).erase 4) 4 := leaf [((13,12),1),((25,17),2),((42,10),1),((43,41),2),((51,35),2),((13,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x5 : ¬ Feasible false (insert 8 (insert 5 {38})) ((((Finset.range 30).erase 5).erase 16).erase 8) 4 := fork 4 B2n0e0x3 B2n0e0x4

theorem B2n0e0x6 : ¬ Feasible false (insert 0 (insert 28 (insert 5 {38}))) ((((((Finset.range 30).erase 5).erase 16).erase 8).erase 28).erase 0) 3 := leaf [((14,12),1),((21,5),1),((22,20),2),((25,17),1),((26,10),1),((38,6),2),((43,35),2),((19,35),1),((25,41),1),((42,41),1),((49,56),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x7 : ¬ Feasible false (insert 28 (insert 5 {38})) ((((((Finset.range 30).erase 5).erase 16).erase 8).erase 28).erase 0) 4 := leaf [((7,5),1),((19,17),1),((38,6),1),((42,10),1),((43,41),1),((45,44),1),((57,56),1),((19,35),1),((42,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x8 : ¬ Feasible false (insert 28 (insert 5 {38})) (((((Finset.range 30).erase 5).erase 16).erase 8).erase 28) 4 := fork 0 B2n0e0x6 B2n0e0x7

theorem B2n0e0x9 : ¬ Feasible false (insert 5 {38}) (((((Finset.range 30).erase 5).erase 16).erase 8).erase 28) 5 := leaf [((11,10),18),((25,17),18),((26,10),91),((38,6),73),((42,10),73),((43,35),91),((43,41),128),((49,17),164),((51,35),36),((54,52),128),((57,56),109),((60,28),91),((60,44),128),((11,35),18),((42,56),18),((49,35),109)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x10 : ¬ Feasible false (insert 5 {38}) ((((Finset.range 30).erase 5).erase 16).erase 8) 5 := fork 28 B2n0e0x8 B2n0e0x9

theorem B2n0e0x11 : ¬ Feasible false (insert 5 {38}) (((Finset.range 30).erase 5).erase 16) 5 := fork 8 B2n0e0x5 B2n0e0x10

theorem B2n0e0x12 : ¬ Feasible false (insert 5 {38}) ((Finset.range 30).erase 5) 5 := fork 16 B2n0e0x2 B2n0e0x11

theorem B2n0e0x13 : ¬ Feasible false (insert 1 (insert 0 (insert 24 {38}))) (((((Finset.range 30).erase 5).erase 24).erase 0).erase 1) 3 := leaf [((13,5),1),((14,6),1),((19,3),1),((37,5),1),((38,6),1),((60,28),2),((42,41),2),((42,50),1),((49,41),1),((49,50),1),((22,5),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x14 : ¬ Feasible false (insert 0 (insert 24 {38})) (((((Finset.range 30).erase 5).erase 24).erase 0).erase 1) 4 := leaf [((11,3),2),((13,5),2),((13,12),8),((14,6),6),((22,6),9),((30,28),6),((38,36),17),((42,10),6),((49,17),5),((49,48),16),((13,44),6),((21,52),5),((26,56),8),((37,52),2),((49,41),2),((13,20),1)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x15 : ¬ Feasible false (insert 0 (insert 24 {38})) ((((Finset.range 30).erase 5).erase 24).erase 0) 4 := fork 1 B2n0e0x13 B2n0e0x14

theorem B2n0e0x16 : ¬ Feasible false (insert 6 (insert 8 (insert 24 {38}))) ((((((Finset.range 30).erase 5).erase 24).erase 0).erase 8).erase 6) 3 := leaf [((11,9),6),((13,5),5),((13,12),4),((19,17),5),((22,6),1),((38,6),5),((42,10),2),((42,34),4),((15,44),1),((54,44),4),((7,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x17 : ¬ Feasible false (insert 8 (insert 24 {38})) ((((((Finset.range 30).erase 5).erase 24).erase 0).erase 8).erase 6) 4 := leaf [((7,6),1),((11,10),1),((14,6),3),((19,3),1),((19,17),3),((19,18),2),((21,5),2),((21,20),2),((43,41),2),((54,52),1),((13,44),3),((19,50),3),((42,50),1),((49,41),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x18 : ¬ Feasible false (insert 8 (insert 24 {38})) (((((Finset.range 30).erase 5).erase 24).erase 0).erase 8) 4 := fork 6 B2n0e0x16 B2n0e0x17

theorem B2n0e0x19 : ¬ Feasible false (insert 24 {38}) (((((Finset.range 30).erase 5).erase 24).erase 0).erase 8) 5 := leaf [((7,6),2),((13,5),1),((19,17),1),((22,6),1),((38,6),1),((43,35),1),((43,41),1),((45,44),1),((49,17),2),((51,50),4),((54,52),2),((60,28),1),((11,41),2),((37,52),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x20 : ¬ Feasible false (insert 24 {38}) ((((Finset.range 30).erase 5).erase 24).erase 0) 5 := fork 8 B2n0e0x18 B2n0e0x19

theorem B2n0e0x21 : ¬ Feasible false (insert 24 {38}) (((Finset.range 30).erase 5).erase 24) 5 := fork 0 B2n0e0x15 B2n0e0x20

theorem B2n0e0x22 : ¬ Feasible false (insert 1 (insert 0 (insert 12 {38}))) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 1) 3 := leaf [((22,6),1),((25,17),2),((42,10),1),((51,35),1),((60,44),1),((25,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x23 : ¬ Feasible false (insert 0 (insert 12 {38})) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 1) 4 := leaf [((13,5),2),((25,24),1),((26,10),3),((37,36),1),((38,6),1),((38,36),2),((49,48),2),((60,28),2),((22,28),1),((25,56),1),((37,52),1),((38,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x24 : ¬ Feasible false (insert 0 (insert 12 {38})) (((((Finset.range 30).erase 5).erase 24).erase 12).erase 0) 4 := fork 1 B2n0e0x22 B2n0e0x23

theorem B2n0e0x25 : ¬ Feasible false (insert 6 (insert 8 (insert 12 {38}))) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8).erase 6) 3 := leaf [((11,10),2),((19,17),3),((25,17),5),((26,10),2),((42,10),5),((60,44),4),((13,28),1),((22,28),3),((38,44),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x26 : ¬ Feasible false (insert 8 (insert 12 {38})) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8).erase 6) 4 := leaf [((7,6),4),((19,17),3),((19,18),2),((21,5),3),((22,6),3),((25,9),4),((29,28),5),((57,41),2),((60,52),8),((19,50),7),((22,28),4),((29,44),2),((57,35),2),((25,34),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x27 : ¬ Feasible false (insert 8 (insert 12 {38})) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8) 4 := fork 6 B2n0e0x25 B2n0e0x26

theorem B2n0e0x28 : ¬ Feasible false (insert 17 (insert 12 {38})) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8).erase 17) 4 := leaf [((13,5),1),((37,36),1),((38,6),1),((42,10),1),((51,50),2),((60,44),1),((60,52),1),((37,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x29 : ¬ Feasible false (insert 12 {38}) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8).erase 17) 5 := leaf [((7,5),2),((7,6),4),((19,17),6),((22,6),2),((37,5),5),((42,10),1),((45,44),2),((49,17),3),((51,50),8),((60,28),3),((37,52),2),((38,44),4)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x30 : ¬ Feasible false (insert 12 {38}) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 0).erase 8) 5 := fork 17 B2n0e0x28 B2n0e0x29

theorem B2n0e0x31 : ¬ Feasible false (insert 12 {38}) (((((Finset.range 30).erase 5).erase 24).erase 12).erase 0) 5 := fork 8 B2n0e0x27 B2n0e0x30

theorem B2n0e0x32 : ¬ Feasible false (insert 12 {38}) ((((Finset.range 30).erase 5).erase 24).erase 12) 5 := fork 0 B2n0e0x24 B2n0e0x31

theorem B2n0e0x33 : ¬ Feasible false (insert 16 (insert 18 {38})) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16) 4 := leaf [((11,9),1),((11,10),7),((19,3),3),((21,20),4),((25,17),4),((26,10),4),((30,28),5),((37,36),1),((42,34),8),((49,17),6),((57,41),5),((11,41),4),((13,28),1),((37,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x34 : ¬ Feasible false (insert 0 (insert 19 (insert 18 {38}))) ((((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16).erase 19).erase 0) 3 := leaf [((13,12),1),((19,3),2),((37,5),2),((37,36),1),((42,10),2),((57,41),3),((58,56),4),((60,28),3),((25,41),1),((42,41),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x35 : ¬ Feasible false (insert 19 (insert 18 {38})) ((((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16).erase 19).erase 0) 4 := leaf [((7,5),1),((7,6),6),((19,17),1),((22,6),2),((30,28),1),((37,5),4),((42,10),4),((43,41),10),((49,17),1),((51,50),6),((54,52),7),((60,28),1),((13,44),1),((19,50),6),((38,52),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x36 : ¬ Feasible false (insert 19 (insert 18 {38})) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16).erase 19) 4 := fork 0 B2n0e0x34 B2n0e0x35

theorem B2n0e0x37 : ¬ Feasible false (insert 18 {38}) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16).erase 19) 5 := leaf [((11,9),1),((26,10),1),((26,18),1),((49,48),1),((58,50),1),((26,50),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x38 : ¬ Feasible false (insert 18 {38}) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 16) 5 := fork 19 B2n0e0x36 B2n0e0x37

theorem B2n0e0x39 : ¬ Feasible false (insert 18 {38}) (((((Finset.range 30).erase 5).erase 24).erase 12).erase 18) 5 := fork 16 B2n0e0x33 B2n0e0x38

theorem B2n0e0x40 : ¬ Feasible false (insert 28 {38}) ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 28) 5 := leaf [((11,9),1),((14,6),1),((19,18),1),((21,20),1),((26,10),1),((26,18),1),((30,28),1),((60,52),2),((11,35),1),((42,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x41 : ¬ Feasible false (insert 14 {38}) (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 28).erase 14) 5 := leaf [((11,9),1),((14,6),2),((51,50),1),((57,56),1),((60,44),1),((60,52),2),((14,28),1),((26,50),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x42 : ¬ Feasible false {38} (((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 28).erase 14) 6 := leaf [((11,9),1),((14,6),4),((19,3),1),((26,10),3),((26,18),1),((30,28),4),((51,50),4),((60,44),2),((60,52),5),((13,28),1),((26,50),4),((58,41),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n0e0x43 : ¬ Feasible false {38} ((((((Finset.range 30).erase 5).erase 24).erase 12).erase 18).erase 28) 6 := fork 14 B2n0e0x41 B2n0e0x42

theorem B2n0e0x44 : ¬ Feasible false {38} (((((Finset.range 30).erase 5).erase 24).erase 12).erase 18) 6 := fork 28 B2n0e0x40 B2n0e0x43

theorem B2n0e0x45 : ¬ Feasible false {38} ((((Finset.range 30).erase 5).erase 24).erase 12) 6 := fork 18 B2n0e0x39 B2n0e0x44

theorem B2n0e0x46 : ¬ Feasible false {38} (((Finset.range 30).erase 5).erase 24) 6 := fork 12 B2n0e0x32 B2n0e0x45

theorem B2n0e0x47 : ¬ Feasible false {38} ((Finset.range 30).erase 5) 6 := fork 24 B2n0e0x21 B2n0e0x46

theorem B2n0e0x48 : ¬ Feasible false {38} (Finset.range 30) 6 := fork 5 B2n0e0x12 B2n0e0x47

theorem B2n1e0x0 : ¬ Feasible true (insert 6 {38,30}) ((Finset.range 30).erase 6) 5 := leaf [((11,35),4),((11,41),2),((22,52),1),((37,52),2),((38,44),3),((7,6),1),((11,10),1),((13,5),1),((19,17),1),((22,6),1),((26,10),2),((38,6),1),((42,10),2),((49,17),4),((60,28),1),((60,44),1),((60,52),3)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n1e0x1 : ¬ Feasible true {38,30} ((Finset.range 30).erase 6) 6 := leaf [((11,35),46),((11,41),93),((13,44),23),((19,35),139),((19,50),46),((21,28),69),((25,41),46),((25,56),93),((38,52),46),((42,50),93),((42,56),23),((49,35),69),((49,50),116),((19,17),116),((25,17),93),((37,5),69),((38,6),23),((42,10),162),((49,17),69),((60,44),116)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n1e0x2 : ¬ Feasible true {38,30} (Finset.range 30) 6 := fork 6 B2n1e0x0 B2n1e0x1

theorem B2n2e0x0 : ¬ Feasible true (insert 6 {38,31}) ((Finset.range 30).erase 6) 5 := leaf [((11,35),3),((11,41),2),((13,28),1),((37,52),2),((38,44),3),((42,35),1),((11,10),2),((19,17),2),((22,6),2),((26,10),1),((38,6),2),((42,10),1),((49,17),4),((60,44),1),((60,52),4)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n2e0x1 : ¬ Feasible true {38,31} ((Finset.range 30).erase 6) 6 := leaf [((11,35),78),((19,35),98),((19,50),216),((21,28),59),((25,56),19),((37,44),137),((38,52),19),((42,35),19),((42,41),157),((49,41),98),((49,56),19),((19,17),39),((22,6),59),((25,17),157),((26,10),59),((37,5),59),((42,10),78),((49,17),39),((60,28),118),((60,52),39)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n2e0x2 : ¬ Feasible true {38,31} (Finset.range 30) 6 := fork 6 B2n2e0x0 B2n2e0x1

theorem B2n3e0x0 : ¬ Feasible true (insert 1 {38,32}) ((Finset.range 30).erase 1) 5 := leaf [((11,35),1),((11,41),1),((19,35),1),((19,50),1),((42,41),2),((49,50),2),((11,10),1),((19,17),1),((22,6),2),((25,17),2),((42,10),2),((49,17),2),((60,28),1),((60,44),1),((60,52),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n3e0x1 : ¬ Feasible true {38,32} ((Finset.range 30).erase 1) 6 := leaf [((11,41),2),((13,28),1),((19,50),1),((22,28),1),((25,56),1),((37,44),1),((37,52),1),((38,44),1),((38,52),1),((42,35),1),((49,35),1),((13,5),1),((26,10),2),((38,6),1),((49,17),1),((60,28),1),((60,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n3e0x2 : ¬ Feasible true {38,32} (Finset.range 30) 6 := fork 1 B2n3e0x0 B2n3e0x1

theorem B2n4e7x0 : ¬ Feasible true {38,33} ((Finset.range 30).erase 6) 6 := leaf [((19,35),2),((19,50),13),((25,41),28),((25,56),4),((49,35),26),((49,50),46),((11,41),15),((13,44),44),((22,52),13),((26,50),4),((26,56),2),((42,35),30),((42,41),11),((19,17),35),((22,6),4),((25,17),15),((26,10),6),((38,6),30),((42,10),22),((49,17),17),((60,28),11),((60,44),8)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e8x0 : ¬ Feasible true (insert 5 {38,33}) (((Finset.range 30).erase 7).erase 5) 5 := leaf [((13,44),9),((11,10),18),((11,41),9),((19,35),9),((22,52),9),((25,41),9),((26,10),9),((38,52),13),((42,35),18),((42,41),4),((49,35),4),((60,44),9),((19,17),4),((25,17),4),((37,5),9),((42,10),13),((49,17),18)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e8x1 : ¬ Feasible true {38,33} (((Finset.range 30).erase 7).erase 5) 6 := leaf [((13,44),22),((7,6),9),((11,10),9),((19,35),13),((19,50),4),((22,6),18),((26,50),4),((38,52),9),((42,41),9),((42,50),18),((49,50),13),((60,44),13),((7,5),9),((38,6),13),((49,17),18),((60,52),13)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e8x2 : ¬ Feasible true {38,33} ((Finset.range 30).erase 7) 6 := fork 5 B2n4e8x0 B2n4e8x1

theorem B2n4e9x0 : ¬ Feasible true (insert 6 {38,33}) (((Finset.range 30).erase 8).erase 6) 5 := leaf [((37,52),64),((11,35),19),((11,41),14),((37,5),9),((42,35),19),((42,41),4),((49,17),19),((11,10),14),((13,5),14),((19,17),34),((22,6),4),((25,17),14),((38,6),4),((42,10),44),((60,44),44),((26,35),4)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e9x1 : ¬ Feasible true {38,33} (((Finset.range 30).erase 8).erase 6) 6 := leaf [((49,50),7),((11,41),3),((13,44),5),((19,35),2),((22,52),2),((25,41),3),((26,50),1),((37,5),1),((42,35),3),((42,56),1),((49,17),3),((49,35),3),((11,10),1),((19,17),4),((25,17),2),((38,6),2),((42,10),5),((60,44),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e9x2 : ¬ Feasible true {38,33} ((Finset.range 30).erase 8) 6 := fork 6 B2n4e9x0 B2n4e9x1

theorem B2n4e10x0 : ¬ Feasible true (insert 12 {38,33}) (((Finset.range 30).erase 9).erase 12) 5 := leaf [((11,10),1),((19,35),1),((25,41),1),((37,52),2),((38,6),1),((42,10),1),((60,28),1),((13,5),1),((19,17),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e10x1 : ¬ Feasible true {38,33} (((Finset.range 30).erase 9).erase 12) 6 := leaf [((13,28),16),((7,6),1),((11,10),15),((11,41),15),((14,28),5),((19,35),7),((22,52),6),((25,41),2),((26,50),12),((26,56),2),((38,6),16),((38,52),1),((42,35),19),((42,41),14),((49,35),5),((49,50),16),((60,28),11),((26,10),15),((49,17),15),((60,52),1)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e10x2 : ¬ Feasible true {38,33} ((Finset.range 30).erase 9) 6 := fork 12 B2n4e10x0 B2n4e10x1

theorem B2n4e13x0 : ¬ Feasible true {38,33} ((Finset.range 30).erase 12) 6 := leaf [((11,41),2),((14,28),2),((26,50),1),((42,35),1),((42,41),2),((42,50),1),((22,52),2),((49,35),2),((49,50),2),((11,10),2),((13,5),1),((25,17),1),((26,10),2),((42,10),2),((49,17),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e14x0 : ¬ Feasible true (insert 6 {38,33}) (((Finset.range 30).erase 13).erase 6) 5 := leaf [((22,52),10),((38,52),3),((11,35),13),((11,41),6),((13,5),6),((19,17),10),((37,52),10),((42,41),3),((60,52),10),((7,6),3),((11,10),3),((22,6),3),((37,5),3),((38,6),3),((42,10),13),((49,17),10),((60,44),13)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e14x1 : ¬ Feasible true {38,33} (((Finset.range 30).erase 13).erase 6) 6 := leaf [((22,52),28),((38,52),14),((11,41),28),((13,44),14),((14,28),7),((19,17),21),((19,50),7),((25,17),42),((25,41),21),((42,35),7),((42,41),14),((42,50),7),((49,35),42),((49,50),49),((11,10),7),((22,6),14),((37,5),14),((38,6),7),((42,10),28),((60,28),21)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n4e14x2 : ¬ Feasible true {38,33} ((Finset.range 30).erase 13) 6 := fork 6 B2n4e14x0 B2n4e14x1

theorem B2n5e7x0 : ¬ Feasible true {38,34} ((Finset.range 30).erase 6) 6 := leaf [((19,50),2),((21,28),2),((25,41),1),((49,35),1),((49,41),1),((49,50),2),((13,44),2),((42,35),2),((42,41),2),((19,17),2),((22,6),1),((25,17),2),((26,10),1),((42,10),2),((49,17),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e8x0 : ¬ Feasible true (insert 1 {38,34}) (((Finset.range 30).erase 7).erase 1) 5 := leaf [((7,6),1),((11,10),10),((11,35),2),((19,35),4),((19,50),2),((22,6),3),((26,10),6),((42,35),2),((42,41),12),((49,35),2),((49,41),4),((49,50),4),((13,5),3),((19,17),3),((25,17),1),((37,5),3),((42,10),4),((49,17),9),((60,28),1),((60,52),9)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e8x1 : ¬ Feasible true {38,34} (((Finset.range 30).erase 7).erase 1) 6 := leaf [((13,44),10),((37,44),5),((11,10),2),((11,41),1),((19,50),8),((22,6),2),((22,28),2),((22,52),7),((26,50),6),((38,44),6),((42,35),8),((49,35),2),((49,56),5),((60,44),8),((13,5),3),((19,17),4),((37,5),4),((38,6),7),((42,10),2),((49,17),1),((60,28),4),((60,52),1)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e8x2 : ¬ Feasible true {38,34} ((Finset.range 30).erase 7) 6 := fork 1 B2n5e8x0 B2n5e8x1

theorem B2n5e13x0 : ¬ Feasible true {38,34} ((Finset.range 30).erase 12) 6 := leaf [((11,35),2),((11,41),13),((26,50),28),((26,56),4),((42,35),26),((42,41),46),((13,44),13),((19,50),15),((22,52),44),((25,41),4),((25,56),2),((49,35),30),((49,50),11),((11,10),35),((13,5),4),((25,17),6),((26,10),15),((37,5),30),((42,10),17),((49,17),22),((60,28),11),((60,52),8)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e14x0 : ¬ Feasible true (insert 12 {38,34}) (((Finset.range 30).erase 13).erase 12) 5 := leaf [((22,52),6),((7,5),3),((13,5),7),((13,44),1),((19,17),6),((25,17),2),((37,44),2),((38,36),2),((49,35),3),((49,50),7),((60,52),2),((7,6),2),((37,5),2),((42,10),9),((60,44),6),((25,35),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e14x1 : ¬ Feasible true {38,34} (((Finset.range 30).erase 13).erase 12) 6 := leaf [((22,52),4),((11,41),1),((13,44),1),((19,50),1),((25,17),1),((26,50),2),((42,35),2),((42,41),4),((49,35),3),((49,50),1),((60,52),1),((11,10),3),((26,10),1),((37,5),3),((42,10),1),((49,17),1),((60,28),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e14x2 : ¬ Feasible true {38,34} ((Finset.range 30).erase 13) 6 := fork 12 B2n5e14x0 B2n5e14x1

theorem B2n5e17x0 : ¬ Feasible true (insert 1 {38,34}) (((Finset.range 30).erase 16).erase 1) 5 := leaf [((42,41),3),((11,35),1),((19,35),2),((19,50),1),((42,10),2),((49,50),1),((11,10),2),((19,17),1),((22,6),1),((25,17),1),((37,5),1),((49,17),2),((60,44),1),((60,52),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e17x1 : ¬ Feasible true {38,34} (((Finset.range 30).erase 16).erase 1) 6 := leaf [((38,44),4),((11,35),1),((13,44),3),((19,35),1),((26,50),2),((26,56),1),((37,44),1),((38,6),2),((42,10),2),((49,35),2),((49,56),1),((19,17),2),((49,17),2),((60,52),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e17x2 : ¬ Feasible true {38,34} ((Finset.range 30).erase 16) 6 := fork 1 B2n5e17x0 B2n5e17x1

theorem B2n5e18x0 : ¬ Feasible true (insert 6 {38,34}) (((Finset.range 30).erase 17).erase 6) 5 := leaf [((11,35),1),((19,17),1),((26,50),1),((37,5),1),((38,44),2),((49,17),1),((60,28),1),((11,10),1),((22,6),1),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e18x1 : ¬ Feasible true {38,34} (((Finset.range 30).erase 17).erase 6) 6 := leaf [((22,28),16),((7,5),1),((11,35),7),((13,44),8),((19,17),15),((19,50),15),((21,28),5),((25,41),12),((26,50),2),((37,5),16),((37,44),1),((42,35),5),((42,41),16),((49,35),19),((49,50),14),((60,28),11),((25,17),15),((42,10),15),((60,44),1)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n5e18x2 : ¬ Feasible true {38,34} ((Finset.range 30).erase 17) 6 := fork 6 B2n5e18x0 B2n5e18x1

theorem B2n6e0x0 : ¬ Feasible true (insert 17 {38,35}) ((Finset.range 30).erase 17) 5 := leaf [((13,28),3),((37,44),3),((37,52),4),((38,52),2),((42,35),8),((42,41),4),((49,41),8),((49,50),4),((11,10),3),((13,5),2),((22,6),2),((25,17),4),((26,10),4),((38,6),6),((60,52),4)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n6e0x1 : ¬ Feasible true (insert 6 (insert 13 {38,35})) ((((Finset.range 30).erase 17).erase 13).erase 6) 4 := leaf [((22,28),1),((38,44),1),((42,41),1),((42,50),1),((7,6),1),((22,6),1),((37,5),1),((49,17),1),((60,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n6e0x2 : ¬ Feasible true (insert 13 {38,35}) ((((Finset.range 30).erase 17).erase 13).erase 6) 5 := leaf [((22,28),4),((42,41),1),((49,35),3),((49,50),2),((7,6),1),((11,3),1),((11,9),1),((11,10),2),((25,9),1),((26,18),1),((37,5),2),((42,10),1),((60,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n6e0x3 : ¬ Feasible true (insert 13 {38,35}) (((Finset.range 30).erase 17).erase 13) 5 := fork 6 B2n6e0x1 B2n6e0x2

theorem B2n6e0x4 : ¬ Feasible true {38,35} (((Finset.range 30).erase 17).erase 13) 6 := leaf [((13,28),12),((14,28),12),((21,28),3),((37,44),9),((38,52),25),((42,41),38),((42,50),12),((49,35),30),((49,50),30),((7,5),25),((7,6),3),((11,10),11),((13,5),27),((19,17),24),((22,6),6),((25,17),12),((26,10),33),((37,5),24),((60,28),33),((60,52),17)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B2n6e0x5 : ¬ Feasible true {38,35} ((Finset.range 30).erase 17) 6 := fork 13 B2n6e0x3 B2n6e0x4

theorem B2n6e0x6 : ¬ Feasible true {38,35} (Finset.range 30) 6 := fork 17 B2n6e0x0 B2n6e0x5

theorem B3n0e0x0 : ¬ Feasible false (insert 0 (insert 17 (insert 2 {39}))) ((((Finset.range 30).erase 2).erase 17).erase 0) 3 := leaf [((14,10),2),((22,6),1),((25,9),3),((38,6),2),((42,10),2),((46,44),4),((51,35),3),((60,44),1),((60,56),4),((25,28),2),((26,56),2),((38,50),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x1 : ¬ Feasible false (insert 3 (insert 17 (insert 2 {39}))) (((((Finset.range 30).erase 2).erase 17).erase 0).erase 3) 3 := leaf [((21,5),2),((42,10),2),((43,41),1),((51,35),1),((54,52),1),((60,44),1),((26,56),2),((38,35),3),((49,52),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x2 : ¬ Feasible false (insert 17 (insert 2 {39})) (((((Finset.range 30).erase 2).erase 17).erase 0).erase 3) 4 := leaf [((11,10),2),((19,3),1),((22,18),1),((38,34),4),((42,10),2),((51,50),5),((54,52),1),((58,56),2),((60,44),4),((60,56),1),((11,41),1),((26,56),2),((42,44),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x3 : ¬ Feasible false (insert 17 (insert 2 {39})) ((((Finset.range 30).erase 2).erase 17).erase 0) 4 := fork 3 B3n0e0x1 B3n0e0x2

theorem B3n0e0x4 : ¬ Feasible false (insert 17 (insert 2 {39})) (((Finset.range 30).erase 2).erase 17) 4 := fork 0 B3n0e0x0 B3n0e0x3

theorem B3n0e0x5 : ¬ Feasible false (insert 3 (insert 8 (insert 2 {39}))) (((((Finset.range 30).erase 2).erase 17).erase 8).erase 3) 3 := leaf [((19,17),2),((38,6),1),((49,33),2),((14,28),1),((46,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x6 : ¬ Feasible false (insert 8 (insert 2 {39})) (((((Finset.range 30).erase 2).erase 17).erase 8).erase 3) 4 := leaf [((11,9),1),((11,10),1),((26,10),1),((42,10),1),((54,50),2),((57,41),1),((58,56),1),((25,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x7 : ¬ Feasible false (insert 8 (insert 2 {39})) ((((Finset.range 30).erase 2).erase 17).erase 8) 4 := fork 3 B3n0e0x5 B3n0e0x6

theorem B3n0e0x8 : ¬ Feasible false (insert 0 (insert 3 (insert 2 {39}))) ((((((Finset.range 30).erase 2).erase 17).erase 8).erase 3).erase 0) 3 := leaf [((14,12),8),((22,6),7),((37,5),4),((49,17),2),((57,41),2),((60,28),6),((19,35),3),((25,28),3),((22,17),1),((38,17),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x9 : ¬ Feasible false (insert 3 (insert 2 {39})) ((((((Finset.range 30).erase 2).erase 17).erase 8).erase 3).erase 0) 4 := leaf [((7,5),2),((11,9),1),((19,17),2),((22,6),1),((25,9),1),((30,28),1),((37,5),1),((42,10),1),((49,17),3),((60,28),1),((38,35),1),((49,52),1),((43,28),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x10 : ¬ Feasible false (insert 3 (insert 2 {39})) (((((Finset.range 30).erase 2).erase 17).erase 8).erase 3) 4 := fork 0 B3n0e0x8 B3n0e0x9

theorem B3n0e0x11 : ¬ Feasible false (insert 1 (insert 2 {39})) ((((((Finset.range 30).erase 2).erase 17).erase 8).erase 3).erase 1) 4 := leaf [((11,10),5),((14,10),2),((19,17),3),((22,18),4),((37,5),7),((38,34),1),((42,10),1),((49,33),4),((60,44),3),((22,50),1),((49,50),4),((26,41),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x12 : ¬ Feasible false (insert 2 {39}) ((((((Finset.range 30).erase 2).erase 17).erase 8).erase 3).erase 1) 5 := leaf [((11,10),5),((14,10),8),((19,17),4),((22,20),7),((26,24),3),((37,5),11),((42,10),3),((42,40),5),((49,17),4),((49,48),11),((57,56),4),((60,28),1),((60,44),9),((60,56),1),((43,28),5)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x13 : ¬ Feasible false (insert 2 {39}) (((((Finset.range 30).erase 2).erase 17).erase 8).erase 3) 5 := fork 1 B3n0e0x11 B3n0e0x12

theorem B3n0e0x14 : ¬ Feasible false (insert 2 {39}) ((((Finset.range 30).erase 2).erase 17).erase 8) 5 := fork 3 B3n0e0x10 B3n0e0x13

theorem B3n0e0x15 : ¬ Feasible false (insert 2 {39}) (((Finset.range 30).erase 2).erase 17) 5 := fork 8 B3n0e0x7 B3n0e0x14

theorem B3n0e0x16 : ¬ Feasible false (insert 2 {39}) ((Finset.range 30).erase 2) 5 := fork 17 B3n0e0x4 B3n0e0x15

theorem B3n0e0x17 : ¬ Feasible false (insert 20 (insert 3 (insert 0 (insert 1 {39})))) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 20) 2 := leaf [((7,3),2),((25,9),1),((42,10),2),((51,35),2),((60,28),4),((19,35),2),((38,5),2),((38,17),1),((49,6),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x18 : ¬ Feasible false (insert 3 (insert 0 (insert 1 {39}))) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 20) 3 := leaf [((21,17),4),((22,6),3),((38,6),3),((60,28),3),((60,44),3),((19,35),1),((25,41),1),((23,35),2),((29,41),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x19 : ¬ Feasible false (insert 3 (insert 0 (insert 1 {39}))) (((((Finset.range 30).erase 2).erase 1).erase 0).erase 3) 3 := fork 20 B3n0e0x17 B3n0e0x18

theorem B3n0e0x20 : ¬ Feasible false (insert 20 (insert 16 (insert 0 (insert 1 {39})))) (((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 20) 2 := leaf [((7,3),1),((13,9),2),((37,5),1),((49,17),2),((38,50),3),((25,10),1),((26,9),2),((37,6),1),((37,18),1),((49,6),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x21 : ¬ Feasible false (insert 16 (insert 0 (insert 1 {39}))) (((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 20) 3 := leaf [((22,6),1),((22,18),2),((37,5),1),((51,35),1),((60,44),1),((60,56),1),((29,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x22 : ¬ Feasible false (insert 16 (insert 0 (insert 1 {39}))) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16) 3 := fork 20 B3n0e0x20 B3n0e0x21

theorem B3n0e0x23 : ¬ Feasible false (insert 6 (insert 0 (insert 1 {39}))) (((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 6) 3 := leaf [((22,18),2),((26,10),1),((38,6),1),((60,28),1),((42,41),1),((58,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x24 : ¬ Feasible false (insert 20 (insert 0 (insert 1 {39}))) ((((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 6).erase 20) 3 := leaf [((14,10),1),((42,10),1),((51,35),1),((60,28),1),((42,41),1),((49,50),1),((38,5),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x25 : ¬ Feasible false (insert 0 (insert 1 {39})) ((((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 6).erase 20) 4 := leaf [((14,10),1),((21,5),2),((22,18),2),((26,10),1),((60,28),2),((60,44),1),((60,56),1),((49,50),2),((21,34),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x26 : ¬ Feasible false (insert 0 (insert 1 {39})) (((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16).erase 6) 4 := fork 20 B3n0e0x24 B3n0e0x25

theorem B3n0e0x27 : ¬ Feasible false (insert 0 (insert 1 {39})) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 3).erase 16) 4 := fork 6 B3n0e0x23 B3n0e0x26

theorem B3n0e0x28 : ¬ Feasible false (insert 0 (insert 1 {39})) (((((Finset.range 30).erase 2).erase 1).erase 0).erase 3) 4 := fork 16 B3n0e0x22 B3n0e0x27

theorem B3n0e0x29 : ¬ Feasible false (insert 0 (insert 1 {39})) ((((Finset.range 30).erase 2).erase 1).erase 0) 4 := fork 3 B3n0e0x19 B3n0e0x28

theorem B3n0e0x30 : ¬ Feasible false (insert 10 (insert 7 (insert 1 {39}))) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 7).erase 10) 3 := leaf [((11,9),1),((19,17),2),((21,5),1),((21,17),6),((37,5),2),((42,10),6),((51,50),7),((57,41),3),((60,28),3),((13,41),2),((37,35),6)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x31 : ¬ Feasible false (insert 7 (insert 1 {39})) ((((((Finset.range 30).erase 2).erase 1).erase 0).erase 7).erase 10) 4 := leaf [((7,3),2),((7,5),16),((14,10),2),((19,17),7),((21,17),9),((22,18),7),((38,6),19),((42,10),2),((43,41),2),((51,35),9),((51,50),14),((15,41),2),((54,35),4),((30,41),2)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x32 : ¬ Feasible false (insert 7 (insert 1 {39})) (((((Finset.range 30).erase 2).erase 1).erase 0).erase 7) 4 := fork 10 B3n0e0x30 B3n0e0x31

theorem B3n0e0x33 : ¬ Feasible false (insert 1 {39}) (((((Finset.range 30).erase 2).erase 1).erase 0).erase 7) 5 := leaf [((7,5),1),((7,6),2),((11,10),2),((21,17),1),((22,6),3),((37,5),1),((39,35),3),((43,41),3),((49,17),2),((51,35),1),((51,50),1),((19,50),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x34 : ¬ Feasible false (insert 1 {39}) ((((Finset.range 30).erase 2).erase 1).erase 0) 5 := fork 7 B3n0e0x32 B3n0e0x33

theorem B3n0e0x35 : ¬ Feasible false (insert 1 {39}) (((Finset.range 30).erase 2).erase 1) 5 := fork 0 B3n0e0x29 B3n0e0x34

theorem B3n0e0x36 : ¬ Feasible false (insert 7 (insert 11 (insert 8 {39}))) ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 11).erase 7) 3 := leaf [((19,3),2),((21,5),1),((22,18),2),((38,36),2),((42,10),1),((51,35),1),((60,28),3),((26,28),1),((42,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x37 : ¬ Feasible false (insert 11 (insert 8 {39})) ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 11).erase 7) 4 := leaf [((7,3),1),((7,6),5),((13,12),2),((21,20),1),((22,6),2),((22,18),3),((49,33),5),((54,52),4),((60,44),1),((13,44),6),((19,50),2),((26,28),2),((37,35),1),((42,44),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x38 : ¬ Feasible false (insert 11 (insert 8 {39})) (((((Finset.range 30).erase 2).erase 1).erase 8).erase 11) 4 := fork 7 B3n0e0x36 B3n0e0x37

theorem B3n0e0x39 : ¬ Feasible false (insert 8 {39}) (((((Finset.range 30).erase 2).erase 1).erase 8).erase 11) 5 := leaf [((13,9),1),((13,12),3),((19,17),1),((19,18),1),((21,5),1),((21,17),2),((22,6),1),((26,24),1),((42,40),2),((45,41),3),((46,44),1),((54,52),1),((21,52),1),((25,56),1),((7,48),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x40 : ¬ Feasible false (insert 8 {39}) ((((Finset.range 30).erase 2).erase 1).erase 8) 5 := fork 11 B3n0e0x38 B3n0e0x39

theorem B3n0e0x41 : ¬ Feasible false (insert 16 (insert 4 {39})) ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 4).erase 16) 4 := leaf [((22,18),1),((22,20),1),((26,10),1),((45,41),1),((51,50),1),((53,52),1),((60,28),1),((60,44),1),((11,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x42 : ¬ Feasible false (insert 4 {39}) ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 4).erase 16) 5 := leaf [((37,5),2),((37,36),16),((38,6),2),((38,36),9),((42,10),11),((46,44),6),((49,17),4),((51,35),9),((58,56),6),((60,28),2),((60,56),9),((21,35),6)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x43 : ¬ Feasible false (insert 4 {39}) (((((Finset.range 30).erase 2).erase 1).erase 8).erase 4) 5 := fork 16 B3n0e0x41 B3n0e0x42

theorem B3n0e0x44 : ¬ Feasible false (insert 10 {39}) ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 4).erase 10) 5 := leaf [((19,17),2),((37,5),1),((42,10),4),((45,41),4),((45,44),6),((49,17),2),((51,50),2),((57,56),4),((13,28),1),((37,35),1),((37,52),4),((43,28),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x45 : ¬ Feasible false {39} ((((((Finset.range 30).erase 2).erase 1).erase 8).erase 4).erase 10) 6 := leaf [((7,3),1),((13,9),1),((14,12),1),((45,44),2),((53,52),2),((54,50),1),((54,52),2),((60,28),1),((13,28),1),((15,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n0e0x46 : ¬ Feasible false {39} (((((Finset.range 30).erase 2).erase 1).erase 8).erase 4) 6 := fork 10 B3n0e0x44 B3n0e0x45

theorem B3n0e0x47 : ¬ Feasible false {39} ((((Finset.range 30).erase 2).erase 1).erase 8) 6 := fork 4 B3n0e0x43 B3n0e0x46

theorem B3n0e0x48 : ¬ Feasible false {39} (((Finset.range 30).erase 2).erase 1) 6 := fork 8 B3n0e0x40 B3n0e0x47

theorem B3n0e0x49 : ¬ Feasible false {39} ((Finset.range 30).erase 2) 6 := fork 1 B3n0e0x35 B3n0e0x48

theorem B3n0e0x50 : ¬ Feasible false {39} (Finset.range 30) 6 := fork 2 B3n0e0x16 B3n0e0x49

theorem B3n1e0x0 : ¬ Feasible true (insert 3 {39,30}) ((Finset.range 30).erase 3) 5 := leaf [((7,35),4),((11,41),8),((19,35),6),((25,28),1),((37,35),2),((38,52),6),((49,52),5),((7,5),2),((7,6),2),((21,17),4),((22,6),6),((38,6),5),((42,10),1),((49,17),7),((60,28),3),((60,44),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n1e0x1 : ¬ Feasible true {39,30} ((Finset.range 30).erase 3) 6 := leaf [((11,41),12),((13,28),12),((13,41),48),((19,35),3),((19,50),38),((22,50),19),((26,28),9),((38,50),41),((42,44),41),((49,50),22),((11,10),12),((14,10),3),((22,6),32),((26,10),9),((42,10),22),((49,17),38),((60,28),16),((60,44),9),((60,56),3),((37,50),3)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n1e0x2 : ¬ Feasible true {39,30} (Finset.range 30) 6 := fork 3 B3n1e0x0 B3n1e0x1

theorem B3n2e0x0 : ¬ Feasible true (insert 11 {39,31}) ((Finset.range 30).erase 11) 5 := leaf [((13,28),1),((19,35),2),((19,50),1),((22,50),1),((38,35),1),((38,50),1),((42,44),2),((7,6),1),((22,6),1),((37,5),1),((42,10),1),((49,17),2),((60,44),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n2e0x1 : ¬ Feasible true {39,31} ((Finset.range 30).erase 11) 6 := leaf [((11,41),30),((13,41),50),((19,35),10),((19,50),10),((22,50),6),((25,28),30),((38,35),3),((38,50),47),((38,52),6),((42,41),20),((42,56),13),((49,52),13),((7,6),10),((19,17),13),((21,17),3),((22,6),40),((38,6),13),((42,10),10),((49,17),50),((60,44),13)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n2e0x2 : ¬ Feasible true {39,31} (Finset.range 30) 6 := fork 11 B3n2e0x0 B3n2e0x1

theorem B3n3e0x0 : ¬ Feasible true (insert 2 {39,32}) ((Finset.range 30).erase 2) 5 := leaf [((11,41),2),((19,50),1),((22,52),2),((25,41),3),((38,35),2),((38,50),1),((42,56),3),((49,50),1),((11,10),2),((22,6),3),((38,6),1),((42,10),1),((49,17),4),((60,28),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n3e0x1 : ¬ Feasible true {39,32} ((Finset.range 30).erase 2) 6 := leaf [((11,41),13),((13,28),107),((13,41),80),((19,35),26),((19,50),134),((22,50),26),((22,52),80),((37,35),148),((38,50),80),((38,52),67),((42,41),161),((49,50),13),((7,6),107),((21,5),80),((22,6),148),((38,6),13),((42,10),13),((49,17),242),((60,28),13)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n3e0x2 : ¬ Feasible true {39,32} (Finset.range 30) 6 := fork 2 B3n3e0x0 B3n3e0x1

theorem B3n4e0x0 : ¬ Feasible true (insert 1 {39,33}) ((Finset.range 30).erase 1) 5 := leaf [((7,35),2),((11,41),6),((13,41),2),((19,35),10),((19,50),6),((22,50),6),((37,35),8),((38,50),4),((42,41),13),((49,50),6),((7,5),2),((7,6),8),((21,17),2),((22,6),13),((38,6),6),((42,10),4),((49,17),17),((60,28),4),((60,44),2)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n4e0x1 : ¬ Feasible true {39,33} ((Finset.range 30).erase 1) 6 := leaf [((11,41),2),((13,28),1),((19,50),1),((25,28),1),((25,56),1),((26,28),1),((37,35),1),((37,52),1),((38,35),1),((38,52),2),((22,6),1),((26,10),1),((42,10),1),((49,17),2),((60,44),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n4e0x2 : ¬ Feasible true {39,33} (Finset.range 30) 6 := fork 1 B3n4e0x0 B3n4e0x1

theorem B3n5e0x0 : ¬ Feasible true (insert 3 {39,34}) ((Finset.range 30).erase 3) 5 := leaf [((11,41),5),((19,35),2),((21,52),1),((22,52),8),((26,28),3),((37,35),2),((38,35),14),((42,41),13),((42,44),3),((49,35),13),((49,52),14),((7,5),9),((7,6),15),((21,17),13),((22,6),16),((38,6),14),((42,10),1),((49,17),17),((60,28),1),((19,52),1)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n5e0x1 : ¬ Feasible true {39,34} ((Finset.range 30).erase 3) 6 := leaf [((11,41),25),((13,41),16),((13,44),18),((19,50),32),((22,50),34),((22,52),25),((26,28),20),((37,35),29),((42,41),18),((49,50),32),((11,10),6),((14,10),4),((22,6),4),((26,10),13),((38,6),18),((42,10),27),((49,17),32),((60,28),11),((60,44),20),((60,56),4)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n5e0x2 : ¬ Feasible true {39,34} (Finset.range 30) 6 := fork 3 B3n5e0x0 B3n5e0x1

theorem B3n6e0x0 : ¬ Feasible true (insert 1 (insert 17 {39,35})) (((Finset.range 30).erase 17).erase 1) 4 := leaf [((38,50),4),((42,41),2),((49,35),3),((49,50),1),((7,6),2),((13,9),2),((21,5),1),((21,17),1),((22,6),1),((38,6),1),((42,10),2),((60,44),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n6e0x1 : ¬ Feasible true (insert 17 {39,35}) (((Finset.range 30).erase 17).erase 1) 5 := leaf [((13,28),3),((38,50),2),((42,44),1),((42,56),2),((49,52),3),((14,10),1),((22,6),1),((26,10),1),((60,44),1),((60,41),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n6e0x2 : ¬ Feasible true (insert 17 {39,35}) ((Finset.range 30).erase 17) 5 := fork 1 B3n6e0x0 B3n6e0x1

theorem B3n6e0x3 : ¬ Feasible true (insert 9 {39,35}) (((Finset.range 30).erase 17).erase 9) 5 := leaf [((14,28),1),((37,35),4),((38,50),2),((38,52),3),((42,44),1),((42,56),1),((49,35),2),((49,50),4),((11,9),3),((19,17),2),((22,6),4),((49,17),2),((60,44),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n6e0x4 : ¬ Feasible true {39,35} (((Finset.range 30).erase 17).erase 9) 6 := leaf [((13,28),42),((26,28),21),((38,35),42),((42,41),35),((49,35),21),((49,50),42),((7,5),21),((7,6),7),((11,9),7),((11,10),21),((19,17),7),((21,17),14),((22,6),35),((42,10),28),((49,17),21),((60,28),21)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B3n6e0x5 : ¬ Feasible true {39,35} ((Finset.range 30).erase 17) 6 := fork 9 B3n6e0x3 B3n6e0x4

theorem B3n6e0x6 : ¬ Feasible true {39,35} (Finset.range 30) 6 := fork 17 B3n6e0x2 B3n6e0x5

theorem B4n0e0x0 : ¬ Feasible false (insert 17 (insert 4 (insert 1 {40}))) ((((Finset.range 30).erase 1).erase 4).erase 17) 3 := leaf [((7,3),1),((7,6),1),((13,9),2),((14,6),1),((38,6),3),((38,34),1),((60,52),1),((11,41),1),((42,35),2),((49,50),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x1 : ¬ Feasible false (insert 27 (insert 4 (insert 1 {40}))) (((((Finset.range 30).erase 1).erase 4).erase 17).erase 27) 3 := leaf [((14,10),1),((39,35),1),((43,41),2),((60,28),1),((60,52),1),((21,18),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x2 : ¬ Feasible false (insert 4 (insert 1 {40})) (((((Finset.range 30).erase 1).erase 4).erase 17).erase 27) 4 := leaf [((14,6),1),((14,10),1),((19,17),2),((38,6),1),((42,34),1),((49,17),1),((60,28),1),((7,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x3 : ¬ Feasible false (insert 4 (insert 1 {40})) ((((Finset.range 30).erase 1).erase 4).erase 17) 4 := fork 27 B4n0e0x1 B4n0e0x2

theorem B4n0e0x4 : ¬ Feasible false (insert 4 (insert 1 {40})) (((Finset.range 30).erase 1).erase 4) 4 := fork 17 B4n0e0x0 B4n0e0x3

theorem B4n0e0x5 : ¬ Feasible false (insert 18 (insert 16 (insert 0 (insert 1 {40})))) ((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 18) 2 := leaf [((22,18),2),((39,35),2),((43,35),3),((49,17),4),((60,28),3),((37,41),4),((25,18),3),((49,18),3),((37,10),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x6 : ¬ Feasible false (insert 16 (insert 0 (insert 1 {40}))) ((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 18) 3 := leaf [((11,3),1),((14,6),1),((14,10),2),((21,17),1),((43,35),1),((45,41),2),((49,17),1),((54,50),1),((60,52),3),((60,56),1),((14,5),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x7 : ¬ Feasible false (insert 16 (insert 0 (insert 1 {40}))) (((((Finset.range 30).erase 1).erase 4).erase 0).erase 16) 3 := fork 18 B4n0e0x5 B4n0e0x6

theorem B4n0e0x8 : ¬ Feasible false (insert 19 (insert 0 (insert 1 {40}))) ((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 19) 3 := leaf [((14,6),1),((14,10),1),((38,6),2),((42,10),1),((49,17),1),((60,28),1),((60,52),2),((42,41),3),((38,9),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x9 : ¬ Feasible false (insert 2 (insert 0 (insert 1 {40}))) (((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 19).erase 2) 3 := leaf [((14,6),2),((22,18),4),((25,17),4),((42,10),1),((58,50),1),((60,28),4),((26,50),1),((49,50),2),((46,41),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x10 : ¬ Feasible false (insert 0 (insert 1 {40})) (((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 19).erase 2) 4 := leaf [((7,3),2),((11,3),2),((13,5),1),((21,17),2),((25,17),1),((39,35),2),((43,35),1),((60,28),2),((60,52),1),((42,41),1),((49,50),1),((29,50),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x11 : ¬ Feasible false (insert 0 (insert 1 {40})) ((((((Finset.range 30).erase 1).erase 4).erase 0).erase 16).erase 19) 4 := fork 2 B4n0e0x9 B4n0e0x10

theorem B4n0e0x12 : ¬ Feasible false (insert 0 (insert 1 {40})) (((((Finset.range 30).erase 1).erase 4).erase 0).erase 16) 4 := fork 19 B4n0e0x8 B4n0e0x11

theorem B4n0e0x13 : ¬ Feasible false (insert 0 (insert 1 {40})) ((((Finset.range 30).erase 1).erase 4).erase 0) 4 := fork 16 B4n0e0x7 B4n0e0x12

theorem B4n0e0x14 : ¬ Feasible false (insert 2 (insert 1 {40})) (((((Finset.range 30).erase 1).erase 4).erase 0).erase 2) 4 := leaf [((11,3),1),((13,5),1),((14,10),1),((19,17),1),((42,10),1),((43,41),1),((51,50),1),((60,28),1),((38,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x15 : ¬ Feasible false (insert 1 {40}) (((((Finset.range 30).erase 1).erase 4).erase 0).erase 2) 5 := leaf [((7,5),36),((7,6),18),((11,10),18),((13,5),27),((39,35),27),((42,10),27),((43,35),36),((43,41),27),((45,41),36),((49,17),27),((51,50),36),((19,50),9)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x16 : ¬ Feasible false (insert 1 {40}) ((((Finset.range 30).erase 1).erase 4).erase 0) 5 := fork 2 B4n0e0x14 B4n0e0x15

theorem B4n0e0x17 : ¬ Feasible false (insert 1 {40}) (((Finset.range 30).erase 1).erase 4) 5 := fork 0 B4n0e0x13 B4n0e0x16

theorem B4n0e0x18 : ¬ Feasible false (insert 1 {40}) ((Finset.range 30).erase 1) 5 := fork 4 B4n0e0x4 B4n0e0x17

theorem B4n0e0x19 : ¬ Feasible false (insert 3 (insert 11 (insert 2 {40}))) (((((Finset.range 30).erase 1).erase 2).erase 11).erase 3) 3 := leaf [((13,5),3),((14,12),2),((37,5),1),((42,10),3),((58,50),1),((38,35),2),((27,28),1),((51,52),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x20 : ¬ Feasible false (insert 11 (insert 2 {40})) (((((Finset.range 30).erase 1).erase 2).erase 11).erase 3) 4 := leaf [((7,5),2),((11,10),2),((13,5),1),((14,10),1),((26,18),2),((37,5),1),((38,34),1),((42,10),2),((49,48),2),((25,56),1),((42,44),2),((49,56),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x21 : ¬ Feasible false (insert 11 (insert 2 {40})) ((((Finset.range 30).erase 1).erase 2).erase 11) 4 := fork 3 B4n0e0x19 B4n0e0x20

theorem B4n0e0x22 : ¬ Feasible false (insert 12 (insert 4 (insert 2 {40}))) ((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 12) 3 := leaf [((19,17),1),((19,18),3),((22,18),3),((37,5),5),((42,10),3),((54,52),5),((60,28),1),((60,52),2),((49,52),2),((49,20),1),((19,56),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x23 : ¬ Feasible false (insert 4 (insert 2 {40})) ((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 12) 4 := leaf [((14,10),8),((19,18),1),((26,18),8),((26,24),4),((42,40),1),((43,41),7),((58,56),3),((60,28),6),((60,52),1),((60,56),1),((11,41),3),((22,52),3),((49,52),1),((49,56),1),((49,28),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x24 : ¬ Feasible false (insert 4 (insert 2 {40})) (((((Finset.range 30).erase 1).erase 2).erase 11).erase 4) 4 := fork 12 B4n0e0x22 B4n0e0x23

theorem B4n0e0x25 : ¬ Feasible false (insert 8 (insert 9 (insert 2 {40}))) (((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9).erase 8) 3 := leaf [((13,5),8),((14,10),2),((19,17),7),((38,34),4),((42,40),8),((58,50),6),((60,56),3),((22,24),1),((19,56),4),((38,9),6)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x26 : ¬ Feasible false (insert 9 (insert 2 {40})) (((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9).erase 8) 4 := leaf [((13,5),1),((19,17),1),((43,35),1),((49,17),2),((54,52),1),((57,56),2),((58,56),1),((60,56),1),((11,41),1),((38,35),1),((38,44),1),((49,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x27 : ¬ Feasible false (insert 9 (insert 2 {40})) ((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9) 4 := fork 8 B4n0e0x25 B4n0e0x26

theorem B4n0e0x28 : ¬ Feasible false (insert 16 (insert 2 {40})) (((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9).erase 16) 4 := leaf [((11,3),1),((11,10),1),((13,5),2),((22,20),1),((25,24),3),((26,24),1),((49,17),1),((60,28),1),((60,52),1),((25,28),1),((26,56),2),((38,35),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x29 : ¬ Feasible false (insert 2 {40}) (((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9).erase 16) 5 := leaf [((11,10),16),((22,20),3),((38,6),6),((42,10),9),((42,40),14),((49,17),3),((54,52),11),((58,56),1),((60,28),3),((60,52),1),((25,28),3),((38,44),1),((49,52),6),((49,20),6)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x30 : ¬ Feasible false (insert 2 {40}) ((((((Finset.range 30).erase 1).erase 2).erase 11).erase 4).erase 9) 5 := fork 16 B4n0e0x28 B4n0e0x29

theorem B4n0e0x31 : ¬ Feasible false (insert 2 {40}) (((((Finset.range 30).erase 1).erase 2).erase 11).erase 4) 5 := fork 9 B4n0e0x27 B4n0e0x30

theorem B4n0e0x32 : ¬ Feasible false (insert 2 {40}) ((((Finset.range 30).erase 1).erase 2).erase 11) 5 := fork 4 B4n0e0x24 B4n0e0x31

theorem B4n0e0x33 : ¬ Feasible false (insert 2 {40}) (((Finset.range 30).erase 1).erase 2) 5 := fork 11 B4n0e0x21 B4n0e0x32

theorem B4n0e0x34 : ¬ Feasible false (insert 12 (insert 9 (insert 8 {40}))) ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 9).erase 12) 3 := leaf [((7,3),1),((13,9),6),((19,17),1),((25,17),2),((37,33),1),((54,52),3),((60,52),2),((13,44),6),((19,50),1),((21,52),1),((23,50),4)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x35 : ¬ Feasible false (insert 4 (insert 9 (insert 8 {40}))) (((((((Finset.range 30).erase 1).erase 2).erase 8).erase 9).erase 12).erase 4) 3 := leaf [((14,6),1),((14,12),2),((21,17),1),((22,20),1),((39,35),1),((43,41),2),((60,52),2),((60,56),1),((26,20),1),((42,3),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x36 : ¬ Feasible false (insert 9 (insert 8 {40})) (((((((Finset.range 30).erase 1).erase 2).erase 8).erase 9).erase 12).erase 4) 4 := leaf [((13,5),1),((13,9),1),((14,12),1),((26,18),1),((43,35),1),((46,44),1),((58,56),1),((13,44),1),((27,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x37 : ¬ Feasible false (insert 9 (insert 8 {40})) ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 9).erase 12) 4 := fork 4 B4n0e0x35 B4n0e0x36

theorem B4n0e0x38 : ¬ Feasible false (insert 9 (insert 8 {40})) (((((Finset.range 30).erase 1).erase 2).erase 8).erase 9) 4 := fork 12 B4n0e0x34 B4n0e0x37

theorem B4n0e0x39 : ¬ Feasible false (insert 8 {40}) (((((Finset.range 30).erase 1).erase 2).erase 8).erase 9) 5 := leaf [((13,12),2),((14,12),1),((21,17),1),((21,20),1),((26,18),1),((42,10),1),((54,52),1),((60,28),1),((60,56),1),((21,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x40 : ¬ Feasible false (insert 8 {40}) ((((Finset.range 30).erase 1).erase 2).erase 8) 5 := fork 9 B4n0e0x38 B4n0e0x39

theorem B4n0e0x41 : ¬ Feasible false (insert 10 (insert 4 {40})) ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 4).erase 10) 4 := leaf [((13,9),1),((37,36),1),((42,40),1),((49,17),1),((49,48),1),((60,28),1),((21,28),1),((37,35),1),((42,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x42 : ¬ Feasible false (insert 4 {40}) ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 4).erase 10) 5 := leaf [((7,6),1),((14,10),1),((14,12),2),((21,17),1),((38,6),1),((39,35),1),((53,52),1),((54,52),1),((37,44),1),((23,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x43 : ¬ Feasible false (insert 4 {40}) (((((Finset.range 30).erase 1).erase 2).erase 8).erase 4) 5 := fork 10 B4n0e0x41 B4n0e0x42

theorem B4n0e0x44 : ¬ Feasible false (insert 10 {40}) ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 4).erase 10) 5 := leaf [((13,5),1),((13,9),1),((25,17),1),((45,44),2),((49,48),2),((58,56),1),((60,28),2),((11,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x45 : ¬ Feasible false {40} ((((((Finset.range 30).erase 1).erase 2).erase 8).erase 4).erase 10) 6 := leaf [((13,5),1),((22,18),2),((30,28),1),((45,41),1),((45,44),2),((46,44),1),((53,52),2),((54,52),1),((60,28),1),((7,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n0e0x46 : ¬ Feasible false {40} (((((Finset.range 30).erase 1).erase 2).erase 8).erase 4) 6 := fork 10 B4n0e0x44 B4n0e0x45

theorem B4n0e0x47 : ¬ Feasible false {40} ((((Finset.range 30).erase 1).erase 2).erase 8) 6 := fork 4 B4n0e0x43 B4n0e0x46

theorem B4n0e0x48 : ¬ Feasible false {40} (((Finset.range 30).erase 1).erase 2) 6 := fork 8 B4n0e0x40 B4n0e0x47

theorem B4n0e0x49 : ¬ Feasible false {40} ((Finset.range 30).erase 1) 6 := fork 2 B4n0e0x33 B4n0e0x48

theorem B4n0e0x50 : ¬ Feasible false {40} (Finset.range 30) 6 := fork 1 B4n0e0x18 B4n0e0x49

theorem B4n1e0x0 : ¬ Feasible true (insert 2 {40,30}) ((Finset.range 30).erase 2) 5 := leaf [((11,35),3),((11,41),3),((19,50),1),((22,50),2),((25,28),2),((38,44),2),((49,52),2),((7,5),1),((14,10),1),((19,17),1),((25,17),1),((37,5),2),((38,6),1),((42,10),3),((49,17),2),((60,52),3),((60,56),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n1e0x1 : ¬ Feasible true {40,30} ((Finset.range 30).erase 2) 6 := leaf [((11,35),69),((11,41),23),((13,41),69),((13,44),69),((19,50),93),((22,50),116),((26,28),11),((26,50),46),((37,35),23),((37,41),162),((37,44),139),((42,44),34),((49,50),46),((7,5),139),((13,5),116),((14,6),69),((37,5),34),((42,10),221),((49,17),34),((60,28),34)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n1e0x2 : ¬ Feasible true {40,30} (Finset.range 30) 6 := fork 2 B4n1e0x0 B4n1e0x1

theorem B4n2e0x0 : ¬ Feasible true (insert 0 {40,31}) ((Finset.range 30).erase 0) 5 := leaf [((13,44),2),((22,50),2),((26,50),1),((37,41),1),((42,41),2),((49,52),1),((13,5),1),((14,10),1),((37,5),1),((42,10),1),((49,17),1),((60,28),1),((60,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n2e0x1 : ¬ Feasible true {40,31} ((Finset.range 30).erase 0) 6 := leaf [((11,35),2),((11,41),3),((13,41),2),((19,50),6),((26,28),1),((37,44),4),((38,35),4),((38,44),1),((7,5),1),((13,5),4),((19,17),1),((37,5),1),((42,10),5),((49,17),1),((60,28),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n2e0x2 : ¬ Feasible true {40,31} (Finset.range 30) 6 := fork 0 B4n2e0x0 B4n2e0x1

theorem B4n3e0x0 : ¬ Feasible true (insert 26 {40,32}) ((Finset.range 30).erase 26) 5 := leaf [((11,35),3),((13,41),2),((19,50),1),((22,28),1),((22,52),1),((37,44),1),((49,50),2),((7,5),1),((19,17),1),((38,6),3)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n3e0x1 : ¬ Feasible true {40,32} ((Finset.range 30).erase 26) 6 := leaf [((11,41),102),((13,41),119),((13,44),102),((19,50),102),((22,52),51),((25,56),34),((37,41),34),((38,35),85),((38,44),68),((42,35),153),((49,50),119),((7,5),51),((13,5),102),((25,17),17),((37,5),68),((42,10),187),((49,17),68),((60,28),68),((60,52),34)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n3e0x2 : ¬ Feasible true {40,32} (Finset.range 30) 6 := fork 26 B4n3e0x0 B4n3e0x1

theorem B4n4e0x0 : ¬ Feasible true (insert 1 {40,33}) ((Finset.range 30).erase 1) 5 := leaf [((7,35),2),((11,35),1),((11,41),1),((13,41),1),((19,50),1),((42,41),1),((49,50),2),((7,5),1),((13,5),2),((42,10),2),((49,17),1),((60,28),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n4e0x1 : ¬ Feasible true {40,33} ((Finset.range 30).erase 1) 6 := leaf [((13,41),2),((13,44),2),((19,50),2),((22,52),2),((25,28),1),((38,35),2),((42,35),2),((42,44),2),((49,52),1),((11,10),1),((19,17),1),((38,6),1),((42,10),1),((49,17),3),((60,52),1),((60,56),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n4e0x2 : ¬ Feasible true {40,33} (Finset.range 30) 6 := fork 1 B4n4e0x0 B4n4e0x1

theorem B4n5e0x0 : ¬ Feasible true (insert 19 {40,34}) ((Finset.range 30).erase 19) 5 := leaf [((11,41),2),((13,44),2),((14,44),1),((22,28),1),((26,28),1),((37,41),4),((42,44),1),((49,50),5),((7,5),2),((13,5),4),((14,6),1),((14,10),1),((37,5),1),((42,10),5),((60,28),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n5e0x1 : ¬ Feasible true {40,34} ((Finset.range 30).erase 19) 6 := leaf [((11,35),6),((13,41),4),((19,50),6),((22,50),9),((25,28),3),((26,50),3),((37,35),7),((37,44),3),((38,35),4),((38,44),3),((42,35),7),((49,52),7),((19,17),10),((21,17),1),((25,17),6),((38,6),4),((42,10),9),((49,17),6),((60,56),1),((13,35),1)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n5e0x2 : ¬ Feasible true {40,34} (Finset.range 30) 6 := fork 19 B4n5e0x0 B4n5e0x1

theorem B4n6e0x0 : ¬ Feasible true (insert 1 (insert 9 {40,35})) (((Finset.range 30).erase 9).erase 1) 4 := leaf [((37,35),2),((37,41),2),((38,50),1),((42,35),1),((42,41),3),((49,50),2),((7,5),2),((13,5),1),((14,6),1),((14,10),1),((22,18),1),((49,17),3),((60,52),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n6e0x1 : ¬ Feasible true (insert 9 {40,35}) (((Finset.range 30).erase 9).erase 1) 5 := leaf [((22,28),3),((37,41),2),((42,44),3),((49,52),2),((49,56),1),((13,5),2),((21,17),1),((25,17),1),((60,50),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n6e0x2 : ¬ Feasible true (insert 9 {40,35}) ((Finset.range 30).erase 9) 5 := fork 1 B4n6e0x0 B4n6e0x1

theorem B4n6e0x3 : ¬ Feasible true (insert 1 {40,35}) (((Finset.range 30).erase 9).erase 1) 5 := leaf [((38,35),2),((42,35),2),((42,41),4),((49,50),4),((7,3),2),((7,5),2),((7,6),2),((11,10),2),((13,5),4),((13,9),2),((38,6),1),((42,10),1),((49,17),1),((60,28),3)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n6e0x4 : ¬ Feasible true {40,35} (((Finset.range 30).erase 9).erase 1) 6 := leaf [((13,28),2),((22,28),5),((25,28),46),((26,28),11),((37,41),11),((37,44),49),((38,35),11),((38,44),5),((42,35),23),((49,52),14),((11,10),14),((14,10),40),((19,17),46),((19,18),2),((26,18),29),((38,6),34),((42,10),23),((60,52),17),((60,56),5)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B4n6e0x5 : ¬ Feasible true {40,35} ((Finset.range 30).erase 9) 6 := fork 1 B4n6e0x3 B4n6e0x4

theorem B4n6e0x6 : ¬ Feasible true {40,35} (Finset.range 30) 6 := fork 9 B4n6e0x2 B4n6e0x5

theorem B5n0e0x0 : ¬ Feasible false (insert 11 (insert 0 (insert 18 {41}))) ((((Finset.range 30).erase 18).erase 0).erase 11) 3 := leaf [((19,3),1),((26,10),1),((29,28),1),((30,28),1),((37,36),2),((43,35),2),((54,50),2),((57,41),2),((60,44),1),((22,5),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x1 : ¬ Feasible false (insert 1 (insert 0 (insert 18 {41}))) (((((Finset.range 30).erase 18).erase 0).erase 11).erase 1) 3 := leaf [((21,17),1),((51,35),1),((58,50),1),((60,44),1),((37,41),1),((42,41),1),((49,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x2 : ¬ Feasible false (insert 0 (insert 18 {41})) (((((Finset.range 30).erase 18).erase 0).erase 11).erase 1) 4 := leaf [((22,6),1),((25,24),1),((26,18),1),((38,34),1),((38,36),1),((53,52),1),((58,56),1),((60,44),1),((37,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x3 : ¬ Feasible false (insert 0 (insert 18 {41})) ((((Finset.range 30).erase 18).erase 0).erase 11) 4 := fork 1 B5n0e0x1 B5n0e0x2

theorem B5n0e0x4 : ¬ Feasible false (insert 0 (insert 18 {41})) (((Finset.range 30).erase 18).erase 0) 4 := fork 11 B5n0e0x0 B5n0e0x3

theorem B5n0e0x5 : ¬ Feasible false (insert 4 (insert 5 (insert 18 {41}))) (((((Finset.range 30).erase 18).erase 0).erase 5).erase 4) 3 := leaf [((21,5),2),((22,18),2),((22,20),2),((26,10),2),((43,41),2),((42,35),1),((42,56),1),((49,35),1),((49,56),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x6 : ¬ Feasible false (insert 5 (insert 18 {41})) (((((Finset.range 30).erase 18).erase 0).erase 5).erase 4) 4 := leaf [((7,5),1),((11,3),5),((11,10),6),((19,3),5),((19,17),7),((25,17),2),((29,28),1),((38,36),1),((39,35),5),((43,41),3),((57,56),6),((60,44),6),((37,41),1),((15,28),4),((39,41),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x7 : ¬ Feasible false (insert 5 (insert 18 {41})) ((((Finset.range 30).erase 18).erase 0).erase 5) 4 := fork 4 B5n0e0x5 B5n0e0x6

theorem B5n0e0x8 : ¬ Feasible false (insert 15 (insert 2 (insert 18 {41}))) ((((((Finset.range 30).erase 18).erase 0).erase 5).erase 2).erase 15) 3 := leaf [((11,10),5),((22,20),3),((25,24),2),((26,10),2),((58,50),5),((58,56),2),((49,35),5),((49,52),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x9 : ¬ Feasible false (insert 2 (insert 18 {41})) ((((((Finset.range 30).erase 18).erase 0).erase 5).erase 2).erase 15) 4 := leaf [((19,17),2),((19,18),3),((26,10),1),((38,34),1),((38,36),2),((42,40),2),((43,35),2),((49,33),1),((60,44),3),((22,3),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x10 : ¬ Feasible false (insert 2 (insert 18 {41})) (((((Finset.range 30).erase 18).erase 0).erase 5).erase 2) 4 := fork 15 B5n0e0x8 B5n0e0x9

theorem B5n0e0x11 : ¬ Feasible false (insert 6 (insert 18 {41})) ((((((Finset.range 30).erase 18).erase 0).erase 5).erase 2).erase 6) 4 := leaf [((7,3),2),((7,5),1),((7,6),5),((19,17),3),((26,10),1),((26,18),4),((30,28),2),((13,28),1),((37,41),2),((37,52),3),((39,41),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x12 : ¬ Feasible false (insert 18 {41}) ((((((Finset.range 30).erase 18).erase 0).erase 5).erase 2).erase 6) 5 := leaf [((7,5),1),((7,6),1),((19,18),1),((21,5),1),((21,17),1),((26,10),1),((26,18),1),((30,28),1),((51,50),1),((53,52),1),((49,35),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x13 : ¬ Feasible false (insert 18 {41}) (((((Finset.range 30).erase 18).erase 0).erase 5).erase 2) 5 := fork 6 B5n0e0x11 B5n0e0x12

theorem B5n0e0x14 : ¬ Feasible false (insert 18 {41}) ((((Finset.range 30).erase 18).erase 0).erase 5) 5 := fork 2 B5n0e0x10 B5n0e0x13

theorem B5n0e0x15 : ¬ Feasible false (insert 18 {41}) (((Finset.range 30).erase 18).erase 0) 5 := fork 5 B5n0e0x7 B5n0e0x14

theorem B5n0e0x16 : ¬ Feasible false (insert 18 {41}) ((Finset.range 30).erase 18) 5 := fork 0 B5n0e0x4 B5n0e0x15

theorem B5n0e0x17 : ¬ Feasible false (insert 0 (insert 10 (insert 4 {41}))) (((((Finset.range 30).erase 18).erase 4).erase 10).erase 0) 3 := leaf [((22,6),6),((26,10),1),((37,33),3),((37,36),1),((42,40),6),((49,33),5),((58,50),2),((60,52),5),((60,56),1),((42,50),1),((49,56),3),((53,50),2),((21,10),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x18 : ¬ Feasible false (insert 15 (insert 10 (insert 4 {41}))) ((((((Finset.range 30).erase 18).erase 4).erase 10).erase 0).erase 15) 3 := leaf [((7,6),1),((13,9),3),((19,3),5),((26,18),2),((58,50),4),((60,56),5),((21,28),1),((26,28),2),((37,44),3),((49,56),1),((51,52),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x19 : ¬ Feasible false (insert 13 (insert 10 (insert 4 {41}))) (((((((Finset.range 30).erase 18).erase 4).erase 10).erase 0).erase 15).erase 13) 3 := leaf [((7,6),2),((14,6),2),((22,6),1),((57,41),3),((58,56),1),((60,56),3),((26,3),1),((19,12),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x20 : ¬ Feasible false (insert 10 (insert 4 {41})) (((((((Finset.range 30).erase 18).erase 4).erase 10).erase 0).erase 15).erase 13) 4 := leaf [((19,17),5),((42,34),2),((42,40),1),((43,41),2),((49,33),3),((51,50),4),((60,44),5),((60,52),2),((26,28),3),((37,35),5),((37,44),3),((49,56),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x21 : ¬ Feasible false (insert 10 (insert 4 {41})) ((((((Finset.range 30).erase 18).erase 4).erase 10).erase 0).erase 15) 4 := fork 13 B5n0e0x19 B5n0e0x20

theorem B5n0e0x22 : ¬ Feasible false (insert 10 (insert 4 {41})) (((((Finset.range 30).erase 18).erase 4).erase 10).erase 0) 4 := fork 15 B5n0e0x18 B5n0e0x21

theorem B5n0e0x23 : ¬ Feasible false (insert 10 (insert 4 {41})) ((((Finset.range 30).erase 18).erase 4).erase 10) 4 := fork 0 B5n0e0x17 B5n0e0x22

theorem B5n0e0x24 : ¬ Feasible false (insert 3 (insert 20 (insert 4 {41}))) ((((((Finset.range 30).erase 18).erase 4).erase 10).erase 20).erase 3) 3 := leaf [((7,6),1),((14,6),3),((19,17),1),((38,36),2),((39,35),3),((43,41),1),((51,35),1),((54,52),1),((19,12),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x25 : ¬ Feasible false (insert 20 (insert 4 {41})) ((((((Finset.range 30).erase 18).erase 4).erase 10).erase 20).erase 3) 4 := leaf [((14,10),2),((42,40),1),((43,41),1),((51,50),1),((60,52),1),((21,28),1),((38,50),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x26 : ¬ Feasible false (insert 20 (insert 4 {41})) (((((Finset.range 30).erase 18).erase 4).erase 10).erase 20) 4 := fork 3 B5n0e0x24 B5n0e0x25

theorem B5n0e0x27 : ¬ Feasible false (insert 4 {41}) (((((Finset.range 30).erase 18).erase 4).erase 10).erase 20) 5 := leaf [((7,3),6),((7,5),2),((7,6),1),((14,6),2),((14,10),1),((21,5),4),((21,17),1),((22,6),2),((30,28),4),((54,52),2),((60,44),2),((60,52),4),((60,56),7),((14,28),2),((38,35),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x28 : ¬ Feasible false (insert 4 {41}) ((((Finset.range 30).erase 18).erase 4).erase 10) 5 := fork 20 B5n0e0x26 B5n0e0x27

theorem B5n0e0x29 : ¬ Feasible false (insert 4 {41}) (((Finset.range 30).erase 18).erase 4) 5 := fork 10 B5n0e0x23 B5n0e0x28

theorem B5n0e0x30 : ¬ Feasible false (insert 3 (insert 1 (insert 0 {41}))) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 1).erase 3) 3 := leaf [((7,3),1),((13,5),1),((14,6),1),((21,17),1),((60,44),1),((60,52),1),((46,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x31 : ¬ Feasible false (insert 1 (insert 0 {41})) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 1).erase 3) 4 := leaf [((13,5),6),((14,6),3),((14,10),8),((22,18),2),((25,17),1),((26,10),4),((43,35),3),((54,50),2),((60,44),2),((60,52),5),((60,56),6),((42,41),6),((45,50),4)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x32 : ¬ Feasible false (insert 1 (insert 0 {41})) (((((Finset.range 30).erase 18).erase 4).erase 0).erase 1) 4 := fork 3 B5n0e0x30 B5n0e0x31

theorem B5n0e0x33 : ¬ Feasible false (insert 2 (insert 0 {41})) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 1).erase 2) 4 := leaf [((13,5),4),((25,24),3),((26,10),4),((38,34),2),((42,34),2),((42,40),2),((46,44),2),((60,52),2),((60,56),1),((25,28),3),((22,12),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x34 : ¬ Feasible false (insert 0 {41}) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 1).erase 2) 5 := leaf [((13,5),1),((13,9),1),((29,28),2),((39,35),1),((43,35),1),((45,44),2),((60,52),1),((60,56),1),((22,28),1),((26,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x35 : ¬ Feasible false (insert 0 {41}) (((((Finset.range 30).erase 18).erase 4).erase 0).erase 1) 5 := fork 2 B5n0e0x33 B5n0e0x34

theorem B5n0e0x36 : ¬ Feasible false (insert 0 {41}) ((((Finset.range 30).erase 18).erase 4).erase 0) 5 := fork 1 B5n0e0x32 B5n0e0x35

theorem B5n0e0x37 : ¬ Feasible false (insert 3 (insert 2 (insert 7 {41}))) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2).erase 3) 3 := leaf [((13,5),2),((14,12),1),((25,9),1),((25,17),1),((43,41),1),((51,35),1),((54,52),1),((58,50),2),((25,28),2),((22,3),1),((22,9),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x38 : ¬ Feasible false (insert 2 (insert 7 {41})) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2).erase 3) 4 := leaf [((13,5),1),((14,10),1),((57,56),1),((58,50),1),((60,56),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x39 : ¬ Feasible false (insert 2 (insert 7 {41})) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2) 4 := fork 3 B5n0e0x37 B5n0e0x38

theorem B5n0e0x40 : ¬ Feasible false (insert 11 (insert 7 {41})) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2).erase 11) 4 := leaf [((7,5),19),((13,5),19),((14,6),12),((14,10),19),((25,9),19),((29,28),25),((39,35),25),((43,35),32),((51,50),19),((60,52),25),((13,28),19),((26,28),19),((45,50),6)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x41 : ¬ Feasible false (insert 7 {41}) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2).erase 11) 5 := leaf [((11,3),1),((11,9),1),((13,5),4),((13,9),1),((19,17),4),((21,17),7),((25,24),2),((29,28),1),((43,41),6),((45,41),7),((51,50),5),((22,28),2),((38,44),1),((7,28),1),((39,56),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x42 : ¬ Feasible false (insert 7 {41}) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 2) 5 := fork 11 B5n0e0x40 B5n0e0x41

theorem B5n0e0x43 : ¬ Feasible false (insert 7 {41}) (((((Finset.range 30).erase 18).erase 4).erase 0).erase 7) 5 := fork 2 B5n0e0x39 B5n0e0x42

theorem B5n0e0x44 : ¬ Feasible false (insert 1 (insert 13 {41})) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 1) 4 := leaf [((7,6),1),((11,9),1),((11,10),1),((22,6),1),((26,10),1),((37,33),1),((43,35),1),((51,50),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x45 : ¬ Feasible false (insert 2 (insert 13 {41})) ((((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 1).erase 2) 4 := leaf [((11,3),2),((11,10),2),((22,6),1),((26,10),2),((42,40),2),((57,56),2),((60,44),1),((22,28),1),((25,28),2),((38,35),2),((38,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x46 : ¬ Feasible false (insert 13 {41}) ((((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 1).erase 2) 5 := leaf [((11,9),1),((13,12),4),((14,6),3),((14,10),1),((22,18),1),((45,41),3),((45,44),4),((60,44),3),((22,28),1),((38,50),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x47 : ¬ Feasible false (insert 13 {41}) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 1) 5 := fork 2 B5n0e0x45 B5n0e0x46

theorem B5n0e0x48 : ¬ Feasible false (insert 13 {41}) ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13) 5 := fork 1 B5n0e0x44 B5n0e0x47

theorem B5n0e0x49 : ¬ Feasible false (insert 9 {41}) (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 9) 5 := leaf [((13,5),1),((14,6),1),((14,10),1),((19,17),2),((45,44),2),((54,50),1),((60,44),1),((60,52),1),((49,41),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x50 : ¬ Feasible false {41} (((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13).erase 9) 6 := leaf [((7,5),18),((7,6),21),((11,10),24),((13,5),16),((19,17),5),((25,17),8),((26,10),16),((43,35),8),((45,44),2),((54,52),2),((25,28),18),((38,35),2),((49,41),5)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n0e0x51 : ¬ Feasible false {41} ((((((Finset.range 30).erase 18).erase 4).erase 0).erase 7).erase 13) 6 := fork 9 B5n0e0x49 B5n0e0x50

theorem B5n0e0x52 : ¬ Feasible false {41} (((((Finset.range 30).erase 18).erase 4).erase 0).erase 7) 6 := fork 13 B5n0e0x48 B5n0e0x51

theorem B5n0e0x53 : ¬ Feasible false {41} ((((Finset.range 30).erase 18).erase 4).erase 0) 6 := fork 7 B5n0e0x43 B5n0e0x52

theorem B5n0e0x54 : ¬ Feasible false {41} (((Finset.range 30).erase 18).erase 4) 6 := fork 0 B5n0e0x36 B5n0e0x53

theorem B5n0e0x55 : ¬ Feasible false {41} ((Finset.range 30).erase 18) 6 := fork 4 B5n0e0x29 B5n0e0x54

theorem B5n0e0x56 : ¬ Feasible false {41} (Finset.range 30) 6 := fork 18 B5n0e0x16 B5n0e0x55

theorem B5n1e0x0 : ¬ Feasible true (insert 5 (insert 3 {41,30})) (((Finset.range 30).erase 3).erase 5) 4 := leaf [((11,35),1),((14,28),1),((21,28),1),((49,41),1),((13,5),1),((19,17),1),((21,17),1),((26,10),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n1e0x1 : ¬ Feasible true (insert 3 {41,30}) (((Finset.range 30).erase 3).erase 5) 5 := leaf [((13,41),9),((22,28),13),((26,50),4),((37,41),4),((38,44),4),((42,50),18),((49,35),13),((49,41),4),((49,52),13),((7,5),9),((7,6),9),((14,6),9),((19,17),9),((21,17),9),((22,6),9),((60,44),13),((60,52),13)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n1e0x2 : ¬ Feasible true (insert 3 {41,30}) ((Finset.range 30).erase 3) 5 := fork 5 B5n1e0x0 B5n1e0x1

theorem B5n1e0x3 : ¬ Feasible true (insert 5 {41,30}) (((Finset.range 30).erase 3).erase 5) 5 := leaf [((11,41),11),((25,41),1),((26,28),17),((37,35),2),((37,41),2),((38,50),19),((49,35),14),((49,56),14),((11,10),10),((13,5),11),((14,10),12),((19,17),10),((21,5),2),((22,6),4),((25,17),10),((60,44),17),((60,56),8)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n1e0x4 : ¬ Feasible true (insert 1 {41,30}) ((((Finset.range 30).erase 3).erase 5).erase 1) 5 := leaf [((22,50),1),((37,41),2),((42,50),1),((49,50),2),((7,5),1),((11,10),1),((14,6),1),((60,44),1),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n1e0x5 : ¬ Feasible true {41,30} ((((Finset.range 30).erase 3).erase 5).erase 1) 6 := leaf [((19,50),2),((22,28),5),((37,52),12),((38,44),6),((42,44),4),((42,50),6),((49,35),9),((11,10),6),((19,17),2),((22,6),1),((25,17),5),((26,10),2),((60,44),1),((60,52),2),((60,56),9),((42,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n1e0x6 : ¬ Feasible true {41,30} (((Finset.range 30).erase 3).erase 5) 6 := fork 1 B5n1e0x4 B5n1e0x5

theorem B5n1e0x7 : ¬ Feasible true {41,30} ((Finset.range 30).erase 3) 6 := fork 5 B5n1e0x3 B5n1e0x6

theorem B5n1e0x8 : ¬ Feasible true {41,30} (Finset.range 30) 6 := fork 3 B5n1e0x2 B5n1e0x7

theorem B5n2e0x0 : ¬ Feasible true (insert 11 (insert 3 {41,31})) (((Finset.range 30).erase 3).erase 11) 4 := leaf [((26,28),1),((38,35),2),((7,6),1),((13,5),1),((21,5),1),((60,44),1),((60,52),1),((19,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n2e0x1 : ¬ Feasible true (insert 3 {41,31}) (((Finset.range 30).erase 3).erase 11) 5 := leaf [((22,28),1),((25,28),2),((37,41),1),((38,35),2),((42,41),1),((7,6),1),((13,5),1),((14,6),2),((19,17),2),((21,17),1),((60,44),2)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n2e0x2 : ¬ Feasible true (insert 3 {41,31}) ((Finset.range 30).erase 3) 5 := fork 11 B5n2e0x0 B5n2e0x1

theorem B5n2e0x3 : ¬ Feasible true (insert 5 {41,31}) (((Finset.range 30).erase 3).erase 5) 5 := leaf [((21,28),3),((22,50),1),((25,41),2),((26,28),3),((37,41),2),((38,50),3),((42,35),2),((11,10),3),((13,5),3),((14,10),2),((19,17),3),((21,5),1),((60,44),3),((60,56),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n2e0x4 : ¬ Feasible true (insert 1 {41,31}) ((((Finset.range 30).erase 3).erase 5).erase 1) 5 := leaf [((19,50),3),((22,50),1),((37,41),2),((38,50),2),((42,41),2),((42,50),1),((49,41),1),((11,10),1),((14,6),1),((22,6),2),((26,10),1),((60,52),3),((22,5),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n2e0x5 : ¬ Feasible true {41,31} ((((Finset.range 30).erase 3).erase 5).erase 1) 6 := leaf [((19,50),1),((22,28),1),((37,52),2),((38,52),1),((42,35),1),((42,44),1),((49,41),1),((11,10),1),((25,17),1),((26,10),1),((60,56),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n2e0x6 : ¬ Feasible true {41,31} (((Finset.range 30).erase 3).erase 5) 6 := fork 1 B5n2e0x4 B5n2e0x5

theorem B5n2e0x7 : ¬ Feasible true {41,31} ((Finset.range 30).erase 3) 6 := fork 5 B5n2e0x3 B5n2e0x6

theorem B5n2e0x8 : ¬ Feasible true {41,31} (Finset.range 30) 6 := fork 3 B5n2e0x2 B5n2e0x7

theorem B5n3e0x0 : ¬ Feasible true (insert 3 (insert 1 (insert 7 {41,32}))) ((((Finset.range 30).erase 7).erase 1).erase 3) 3 := leaf [((19,35),1),((26,50),2),((37,41),1),((7,5),1),((19,17),1),((21,5),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x1 : ¬ Feasible true (insert 1 (insert 7 {41,32})) ((((Finset.range 30).erase 7).erase 1).erase 3) 4 := leaf [((11,35),2),((11,41),1),((37,35),1),((37,41),1),((49,50),3),((7,5),2),((13,5),1),((14,10),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x2 : ¬ Feasible true (insert 1 (insert 7 {41,32})) (((Finset.range 30).erase 7).erase 1) 4 := fork 3 B5n3e0x0 B5n3e0x1

theorem B5n3e0x3 : ¬ Feasible true (insert 7 {41,32}) (((Finset.range 30).erase 7).erase 1) 5 := leaf [((11,41),1),((13,28),1),((22,28),3),((25,56),1),((37,52),3),((38,44),1),((42,35),1),((42,56),2),((49,41),2),((49,56),1),((13,5),1),((19,17),1),((25,17),1),((60,52),1),((60,35),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x4 : ¬ Feasible true (insert 7 {41,32}) ((Finset.range 30).erase 7) 5 := fork 1 B5n3e0x2 B5n3e0x3

theorem B5n3e0x5 : ¬ Feasible true (insert 0 (insert 25 {41,32})) ((((Finset.range 30).erase 7).erase 25).erase 0) 4 := leaf [((13,28),2),((22,28),9),((22,50),2),((37,41),8),((42,41),1),((42,50),3),((49,41),3),((49,50),8),((21,17),1),((25,17),4),((60,44),7),((60,56),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x6 : ¬ Feasible true (insert 25 {41,32}) ((((Finset.range 30).erase 7).erase 25).erase 0) 5 := leaf [((14,28),1),((37,41),1),((37,44),4),((38,35),1),((42,50),4),((49,41),2),((11,10),5),((19,17),4),((26,10),1),((60,44),3),((60,52),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x7 : ¬ Feasible true (insert 25 {41,32}) (((Finset.range 30).erase 7).erase 25) 5 := fork 0 B5n3e0x5 B5n3e0x6

theorem B5n3e0x8 : ¬ Feasible true {41,32} (((Finset.range 30).erase 7).erase 25) 6 := leaf [((37,44),1),((38,44),1),((38,50),1),((42,35),1),((42,41),1),((49,35),2),((7,6),1),((11,10),1),((13,5),1),((22,6),2),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n3e0x9 : ¬ Feasible true {41,32} ((Finset.range 30).erase 7) 6 := fork 25 B5n3e0x7 B5n3e0x8

theorem B5n3e0x10 : ¬ Feasible true {41,32} (Finset.range 30) 6 := fork 7 B5n3e0x4 B5n3e0x9

theorem B5n4e0x0 : ¬ Feasible true (insert 9 (insert 3 {41,33})) (((Finset.range 30).erase 3).erase 9) 4 := leaf [((13,44),4),((14,28),4),((19,35),6),((37,52),3),((42,41),2),((42,50),5),((49,35),5),((7,5),2),((19,17),4),((21,17),4),((25,17),2),((60,44),6),((60,52),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x1 : ¬ Feasible true (insert 5 (insert 3 {41,33})) ((((Finset.range 30).erase 3).erase 9).erase 5) 4 := leaf [((13,28),1),((13,41),1),((25,28),1),((38,35),1),((42,35),1),((7,5),1),((19,17),1),((22,6),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x2 : ¬ Feasible true (insert 3 {41,33}) ((((Finset.range 30).erase 3).erase 9).erase 5) 5 := leaf [((37,52),1),((38,35),3),((42,41),2),((49,52),2),((7,6),2),((14,6),1),((19,17),1),((21,5),1),((22,6),1),((60,52),2)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x3 : ¬ Feasible true (insert 3 {41,33}) (((Finset.range 30).erase 3).erase 9) 5 := fork 5 B5n4e0x1 B5n4e0x2

theorem B5n4e0x4 : ¬ Feasible true (insert 3 {41,33}) ((Finset.range 30).erase 3) 5 := fork 9 B5n4e0x0 B5n4e0x3

theorem B5n4e0x5 : ¬ Feasible true (insert 13 {41,33}) (((Finset.range 30).erase 3).erase 13) 5 := leaf [((13,28),1),((19,50),1),((37,52),1),((38,50),1),((42,35),1),((42,41),1),((11,10),1),((14,10),1),((21,5),1),((26,10),1),((60,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x6 : ¬ Feasible true (insert 7 {41,33}) ((((Finset.range 30).erase 3).erase 13).erase 7) 5 := leaf [((13,28),1),((19,50),1),((37,35),1),((38,50),1),((38,52),1),((42,41),1),((42,44),1),((49,35),1),((49,50),1),((13,5),1),((14,10),1),((19,17),2),((25,17),1),((60,52),1),((26,5),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x7 : ¬ Feasible true {41,33} ((((Finset.range 30).erase 3).erase 13).erase 7) 6 := leaf [((13,41),5),((26,28),4),((37,35),1),((38,50),4),((38,52),4),((42,35),3),((42,41),1),((49,35),1),((49,50),7),((7,6),1),((11,10),5),((13,5),3),((19,17),2),((22,6),1),((26,10),1),((60,44),7)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n4e0x8 : ¬ Feasible true {41,33} (((Finset.range 30).erase 3).erase 13) 6 := fork 7 B5n4e0x6 B5n4e0x7

theorem B5n4e0x9 : ¬ Feasible true {41,33} ((Finset.range 30).erase 3) 6 := fork 13 B5n4e0x5 B5n4e0x8

theorem B5n4e0x10 : ¬ Feasible true {41,33} (Finset.range 30) 6 := fork 3 B5n4e0x4 B5n4e0x9

theorem B5n5e0x0 : ¬ Feasible true (insert 11 (insert 3 {41,34})) (((Finset.range 30).erase 3).erase 11) 4 := leaf [((26,28),2),((37,35),1),((38,35),1),((7,6),1),((13,5),1),((21,5),1),((60,44),1),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n5e0x1 : ¬ Feasible true (insert 3 {41,34}) (((Finset.range 30).erase 3).erase 11) 5 := leaf [((11,41),2),((22,28),1),((25,28),2),((37,41),1),((38,35),1),((42,41),1),((49,35),1),((7,6),1),((21,17),1),((22,6),2),((25,17),1),((60,52),2)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n5e0x2 : ¬ Feasible true (insert 3 {41,34}) ((Finset.range 30).erase 3) 5 := fork 11 B5n5e0x0 B5n5e0x1

theorem B5n5e0x3 : ¬ Feasible true (insert 11 {41,34}) (((Finset.range 30).erase 3).erase 11) 5 := leaf [((22,50),1),((26,28),2),((37,35),2),((42,44),1),((49,50),2),((7,5),1),((11,10),2),((13,5),1),((14,10),1),((21,5),1),((22,6),1),((60,52),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n5e0x4 : ¬ Feasible true {41,34} (((Finset.range 30).erase 3).erase 11) 6 := leaf [((13,41),1),((22,28),1),((22,50),1),((37,41),2),((38,44),1),((42,35),1),((42,41),2),((49,50),2),((49,56),1),((11,10),2),((19,17),1),((22,6),1),((25,17),1),((60,52),1),((60,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n5e0x5 : ¬ Feasible true {41,34} ((Finset.range 30).erase 3) 6 := fork 11 B5n5e0x3 B5n5e0x4

theorem B5n5e0x6 : ¬ Feasible true {41,34} (Finset.range 30) 6 := fork 3 B5n5e0x2 B5n5e0x5

theorem B5n6e0x0 : ¬ Feasible true (insert 7 (insert 3 {41,35})) (((Finset.range 30).erase 3).erase 7) 4 := leaf [((13,28),1),((38,35),2),((42,41),3),((42,50),1),((13,5),1),((19,3),2),((21,5),1),((21,17),1),((60,52),3),((7,28),2),((19,28),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n6e0x1 : ¬ Feasible true (insert 3 {41,35}) (((Finset.range 30).erase 3).erase 7) 5 := leaf [((14,28),2),((25,28),13),((37,44),8),((38,35),8),((42,35),2),((42,41),5),((42,50),13),((49,35),5),((7,6),10),((13,5),10),((13,9),5),((19,17),13),((22,6),5),((26,10),5),((60,44),18)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n6e0x2 : ¬ Feasible true (insert 3 {41,35}) ((Finset.range 30).erase 3) 5 := fork 7 B5n6e0x0 B5n6e0x1

theorem B5n6e0x3 : ¬ Feasible true (insert 11 {41,35}) (((Finset.range 30).erase 3).erase 11) 5 := leaf [((13,28),1),((26,28),2),((37,35),2),((38,50),1),((49,50),1),((7,5),1),((13,5),2),((14,10),1),((19,18),2),((22,6),1),((60,44),2)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n6e0x4 : ¬ Feasible true {41,35} (((Finset.range 30).erase 3).erase 11) 6 := leaf [((22,28),2),((37,41),1),((42,35),1),((42,41),2),((49,35),1),((49,50),2),((11,10),2),((14,10),1),((19,17),1),((21,17),1),((25,17),1),((60,44),1),((60,52),1),((60,56),1),((37,56),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem B5n6e0x5 : ¬ Feasible true {41,35} ((Finset.range 30).erase 3) 6 := fork 11 B5n6e0x3 B5n6e0x4

theorem B5n6e0x6 : ¬ Feasible true {41,35} (Finset.range 30) 6 := fork 3 B5n6e0x2 B5n6e0x5

theorem required {d fixed S k g} (sub : S⊆Finset.range 30) (sz : S.card ≤ k)
    (cov : ∀ e,OK e=true → cover d fixed e ∨ cover d S e)
    (ex : ¬ Feasible d fixed ((Finset.range 30).erase g) k) : g∈S := by
  by_contra hn
  apply ex
  exact ⟨S,fun j hj => Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hj),sub hj⟩,sz,cov⟩

theorem unique04 {S : Finset Nat} (sub : S⊆Finset.range 30) (sz : S.card≤6)
    (cov : ∀ e,OK e=true → cover true {36,34} e ∨ cover true S e) : S={12,13,16,17,20,21} := by
  have h12 := required sub sz cov B0n5e13x2
  have h13 := required sub sz cov B0n5e14x2
  have h16 := required sub sz cov B0n5e17x2
  have h17 := required sub sz cov B0n5e18x2
  have h20 := required sub sz cov B0n5e21x6
  have h21 := required sub sz cov B0n5e22x0
  have inside : ({12,13,16,17,20,21} : Finset Nat) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have os : ({12,13,16,17,20,21} : Finset Nat).card=6 := by decide
  exact (Finset.eq_of_subset_of_card_le inside (os.symm ▸ sz)).symm

theorem unique13 {S : Finset Nat} (sub : S⊆Finset.range 30) (sz : S.card≤6)
    (cov : ∀ e,OK e=true → cover true {37,33} e ∨ cover true S e) : S={6,7,8,9,18,19} := by
  have h6 := required sub sz cov B1n4e7x2
  have h7 := required sub sz cov B1n4e8x2
  have h8 := required sub sz cov B1n4e9x4
  have h9 := required sub sz cov B1n4e10x2
  have h18 := required sub sz cov B1n4e19x2
  have h19 := required sub sz cov B1n4e20x0
  have inside : ({6,7,8,9,18,19} : Finset Nat) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have os : ({6,7,8,9,18,19} : Finset Nat).card=6 := by decide
  exact (Finset.eq_of_subset_of_card_le inside (os.symm ▸ sz)).symm

theorem unique23 {S : Finset Nat} (sub : S⊆Finset.range 30) (sz : S.card≤6)
    (cov : ∀ e,OK e=true → cover true {38,33} e ∨ cover true S e) : S={6,7,8,9,12,13} := by
  have h6 := required sub sz cov B2n4e7x0
  have h7 := required sub sz cov B2n4e8x2
  have h8 := required sub sz cov B2n4e9x2
  have h9 := required sub sz cov B2n4e10x2
  have h12 := required sub sz cov B2n4e13x0
  have h13 := required sub sz cov B2n4e14x2
  have inside : ({6,7,8,9,12,13} : Finset Nat) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have os : ({6,7,8,9,12,13} : Finset Nat).card=6 := by decide
  exact (Finset.eq_of_subset_of_card_le inside (os.symm ▸ sz)).symm

theorem unique24 {S : Finset Nat} (sub : S⊆Finset.range 30) (sz : S.card≤6)
    (cov : ∀ e,OK e=true → cover true {38,34} e ∨ cover true S e) : S={6,7,12,13,16,17} := by
  have h6 := required sub sz cov B2n5e7x0
  have h7 := required sub sz cov B2n5e8x2
  have h12 := required sub sz cov B2n5e13x0
  have h13 := required sub sz cov B2n5e14x2
  have h16 := required sub sz cov B2n5e17x2
  have h17 := required sub sz cov B2n5e18x2
  have inside : ({6,7,12,13,16,17} : Finset Nat) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have os : ({6,7,12,13,16,17} : Finset Nat).card=6 := by decide
  exact (Finset.eq_of_subset_of_card_le inside (os.symm ▸ sz)).symm

end BareFront96905
