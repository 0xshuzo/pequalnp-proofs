import PEqualNP.Defs

namespace Cut9815
abbrev Code := Fin 16
def leBits (a b : Nat) : Prop := a &&& b = a
instance (a b : Nat) : Decidable (leBits a b) := inferInstanceAs (Decidable (_ = _))
def upper (s : Finset Nat) (p : Nat) := s.filter (leBits p)
def lower (s : Finset Nat) (p : Nat) := s.filter (fun q => leBits q p)
def ranks (s : Finset Nat) := s.filter (fun p => 8 ≤ (upper s p).card ∧ 2 ≤ (lower s p).card)

theorem saturated {s : Finset Nat} (dec : Code → Nat)
    (covered : s ⊆ Finset.univ.image dec) (large : 16 ≤ s.card)
    (mono : ∀ a b : Code, leBits a.val b.val → leBits (dec a) (dec b)) :
    2 ≤ (ranks s).card := by
  classical
  have top : (Finset.univ.image dec).card ≤ 16 := by
    simpa using (Finset.card_image_le (f := dec) (s := (Finset.univ : Finset Code)))
  have eq := Finset.eq_of_subset_of_card_le covered (le_trans top large)
  have full : (Finset.univ.image dec).card = (Finset.univ : Finset Code).card := by
    rw [← eq]
    have small := le_trans (Finset.card_le_card covered) top
    simpa using Nat.le_antisymm small large
  have inj : Function.Injective dec := by
    have f := Finset.card_image_iff.mp full
    intro a b h
    exact f (Finset.mem_univ a) (Finset.mem_univ b) h
  have inside (a : Code) : dec a ∈ s := by rw [eq]; exact Finset.mem_image_of_mem dec (Finset.mem_univ a)
  have count (a : Code) (up dn : Finset Code)
      (up8 : 8 ≤ up.card) (dn2 : 2 ≤ dn.card)
      (hu : ∀ b ∈ up, leBits a.val b.val) (hd : ∀ b ∈ dn, leBits b.val a.val) : dec a ∈ ranks s := by
    have U : up.image dec ⊆ upper s (dec a) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨inside b,mono _ _ (hu _ hb)⟩
    have D : dn.image dec ⊆ lower s (dec a) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨inside b,mono _ _ (hd _ hb)⟩
    have u := Finset.card_le_card U
    have d := Finset.card_le_card D
    rw [Finset.card_image_of_injective _ inj] at u
    rw [Finset.card_image_of_injective _ inj] at d
    exact Finset.mem_filter.mpr ⟨inside _, le_trans up8 u, le_trans dn2 d⟩
  have a : dec 1 ∈ ranks s := count 1 {1,3,5,7,9,11,13,15} {0,1}
    (by decide) (by decide) (by decide) (by decide)
  have b : dec 2 ∈ ranks s := count 2 {2,3,6,7,10,11,14,15} {0,2}
    (by decide) (by decide) (by decide) (by decide)
  have different : dec 1 ≠ dec 2 := fun h => (by decide : (1 : Code) ≠ 2) (inj h)
  have sub : ({dec 1,dec 2} : Finset Nat) ⊆ ranks s := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact a
    · exact b
  simpa [different] using Finset.card_le_card sub
end Cut9815

namespace RawBoard9815
open Cut9815
abbrev Point := Fin 128
abbrev ID := Bool × Fin 7 × Fin 7
def which : Fin 42 → ID := ![(false,0,1),(false,0,2),(false,0,3),(false,0,4),(false,0,5),(false,0,6),(false,1,2),(false,1,3),(false,1,4),(false,1,5),(false,1,6),(false,2,3),(false,2,4),(false,2,5),(false,2,6),(false,3,4),(false,3,5),(false,3,6),(false,4,5),(false,4,6),(false,5,6),(true,0,1),(true,0,2),(true,0,3),(true,0,4),(true,0,5),(true,0,6),(true,1,2),(true,1,3),(true,1,4),(true,1,5),(true,1,6),(true,2,3),(true,2,4),(true,2,5),(true,2,6),(true,3,4),(true,3,5),(true,3,6),(true,4,5),(true,4,6),(true,5,6)]
def rows : Fin 42 → List Point := ![[0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 64, 68],[0, 2, 8, 10, 16, 18, 24, 26, 32, 34, 40, 48, 64, 66, 72, 74, 80],[0, 2, 4, 6, 16, 18, 20, 22, 32, 34, 36, 38, 48, 50, 52, 54, 64],[0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 64, 66],[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 64],[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32],[0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 41, 48, 49, 56, 57, 64],[0, 1, 4, 5, 16, 17, 32, 33, 36, 48, 49, 64, 65, 68, 69, 96],[0, 1, 4, 5, 8, 9, 12, 13, 32, 33, 36, 40, 41, 44, 64, 65, 68],[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 24, 64, 65, 68, 69, 72, 73],[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 24, 32, 33, 36, 40, 41, 44],[0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 51, 64],[0, 1, 2, 3, 8, 9, 10, 11, 32, 33, 34, 35, 40, 41, 42, 64, 65],[0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 64, 65],[0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 32, 33],[0, 1, 2, 3, 4, 5, 6, 32, 33, 34, 35, 36, 64, 65, 66, 67, 68],[0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 64, 65, 66, 68, 69],[0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 32, 33, 34, 35, 36, 48],[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 64, 65, 66],[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 32, 33, 34],[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18],[0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 48, 64, 68, 72, 76, 80],[0, 2, 8, 10, 16, 18, 24, 26, 32, 34, 40, 48, 64, 66, 72, 74, 80],[0, 2, 4, 6, 16, 18, 20, 22, 32, 34, 36, 38, 48, 50, 64, 66, 68],[0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46, 64],[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 64, 66],[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 34],[0, 1, 8, 9, 16, 17, 24, 25, 32, 33, 40, 48, 49, 64, 65, 72, 73],[0, 1, 4, 5, 16, 17, 20, 32, 33, 48, 64, 65, 68, 69, 80, 96],[0, 1, 4, 5, 8, 9, 12, 13, 32, 33, 40, 64, 65, 68, 69, 72, 73],[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 24, 64, 65, 68, 69, 72],[0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 24, 32, 33, 40, 48],[0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 51, 64],[0, 1, 2, 3, 8, 9, 10, 11, 32, 33, 34, 35, 40, 42, 64, 65, 66],[0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 64, 65],[0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 32, 33],[0, 1, 2, 3, 4, 5, 6, 7, 32, 33, 34, 64, 65, 66, 67, 68, 69],[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 22, 64, 65, 66],[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 22, 32, 33, 34],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 64, 65],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 32, 33],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17]]
def shore (s : Bool) (x : Point) : Nat :=
  (if x.val.testBit 0 then (if s then 10 else 10) else 0) |||
   (if x.val.testBit 1 then (if s then 69 else 69) else 0) |||
   (if x.val.testBit 2 then (if s then 98 else 66) else 0) |||
   (if x.val.testBit 3 then (if s then 49 else 49) else 0) |||
   (if x.val.testBit 4 then (if s then 88 else 88) else 0) |||
   (if x.val.testBit 5 then (if s then 40 else 44) else 0) |||
   (if x.val.testBit 6 then (if s then 22 else 22) else 0)
def sample (k : Fin 42) := (rows k).toFinset.image (shore (which k).1)
def zeroRow (k : Fin 42) (x : Point) : Bool :=
  !(x.val.testBit (which k).2.1.val || x.val.testBit (which k).2.2.val)
def rowGood (k : Fin 42) : Bool := (rows k).all (zeroRow k) &&
  decide (17 ≤ (sample k).card ∨ (16 ≤ (sample k).card ∧ (ranks (sample k)).card < 2))

set_option maxRecDepth 16384
set_option maxHeartbeats 800000
private theorem test0 : rowGood 0 = true := by decide +kernel
private theorem test1 : rowGood 1 = true := by decide +kernel
private theorem test2 : rowGood 2 = true := by decide +kernel
private theorem test3 : rowGood 3 = true := by decide +kernel
private theorem test4 : rowGood 4 = true := by decide +kernel
private theorem test5 : rowGood 5 = true := by decide +kernel
private theorem test6 : rowGood 6 = true := by decide +kernel
private theorem test7 : rowGood 7 = true := by decide +kernel
private theorem test8 : rowGood 8 = true := by decide +kernel
private theorem test9 : rowGood 9 = true := by decide +kernel
private theorem test10 : rowGood 10 = true := by decide +kernel
private theorem test11 : rowGood 11 = true := by decide +kernel
private theorem test12 : rowGood 12 = true := by decide +kernel
private theorem test13 : rowGood 13 = true := by decide +kernel
private theorem test14 : rowGood 14 = true := by decide +kernel
private theorem test15 : rowGood 15 = true := by decide +kernel
private theorem test16 : rowGood 16 = true := by decide +kernel
private theorem test17 : rowGood 17 = true := by decide +kernel
private theorem test18 : rowGood 18 = true := by decide +kernel
private theorem test19 : rowGood 19 = true := by decide +kernel
private theorem test20 : rowGood 20 = true := by decide +kernel
private theorem test21 : rowGood 21 = true := by decide +kernel
private theorem test22 : rowGood 22 = true := by decide +kernel
private theorem test23 : rowGood 23 = true := by decide +kernel
private theorem test24 : rowGood 24 = true := by decide +kernel
private theorem test25 : rowGood 25 = true := by decide +kernel
private theorem test26 : rowGood 26 = true := by decide +kernel
private theorem test27 : rowGood 27 = true := by decide +kernel
private theorem test28 : rowGood 28 = true := by decide +kernel
private theorem test29 : rowGood 29 = true := by decide +kernel
private theorem test30 : rowGood 30 = true := by decide +kernel
private theorem test31 : rowGood 31 = true := by decide +kernel
private theorem test32 : rowGood 32 = true := by decide +kernel
private theorem test33 : rowGood 33 = true := by decide +kernel
private theorem test34 : rowGood 34 = true := by decide +kernel
private theorem test35 : rowGood 35 = true := by decide +kernel
private theorem test36 : rowGood 36 = true := by decide +kernel
private theorem test37 : rowGood 37 = true := by decide +kernel
private theorem test38 : rowGood 38 = true := by decide +kernel
private theorem test39 : rowGood 39 = true := by decide +kernel
private theorem test40 : rowGood 40 = true := by decide +kernel
private theorem test41 : rowGood 41 = true := by decide +kernel
theorem table (k : Fin 42) : rowGood k = true := by
  fin_cases k <;> first
    | exact test0
    | exact test1
    | exact test2
    | exact test3
    | exact test4
    | exact test5
    | exact test6
    | exact test7
    | exact test8
    | exact test9
    | exact test10
    | exact test11
    | exact test12
    | exact test13
    | exact test14
    | exact test15
    | exact test16
    | exact test17
    | exact test18
    | exact test19
    | exact test20
    | exact test21
    | exact test22
    | exact test23
    | exact test24
    | exact test25
    | exact test26
    | exact test27
    | exact test28
    | exact test29
    | exact test30
    | exact test31
    | exact test32
    | exact test33
    | exact test34
    | exact test35
    | exact test36
    | exact test37
    | exact test38
    | exact test39
    | exact test40
    | exact test41

theorem everyPair : ∀ s : Bool, ∀ i j : Fin 7, i < j →
    ∃ k : Fin 42, which k = (s,i,j) := by decide +kernel

theorem noSix {s : Bool} {i j : Fin 7} (ij : i < j)
    (tag : Point → Code) (read : Code → Nat)
    (works : ∀ x : Point, x.val.testBit i.val = false → x.val.testBit j.val = false →
      shore s x = read (tag x))
    (mono : ∀ a b : Code, leBits a.val b.val → leBits (read a) (read b)) : False := by
  obtain ⟨k,hk⟩ := everyPair s i j ij
  have q := table k
  rw [rowGood,Bool.and_eq_true] at q
  have r := of_decide_eq_true q.2
  have cover : sample k ⊆ Finset.univ.image read := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have hm : x ∈ rows k := List.mem_toFinset.mp hx
    have z := List.all_eq_true.mp q.1 x hm
    have z' : (!(x.val.testBit i.val || x.val.testBit j.val)) = true := by
      simpa only [zeroRow,hk] using z
    have h0 : x.val.testBit i.val = false := by
      cases v : x.val.testBit i.val <;> simp_all
    have h1 : x.val.testBit j.val = false := by
      cases v : x.val.testBit j.val <;> simp_all
    exact Finset.mem_image.mpr ⟨tag x,Finset.mem_univ _,by simpa only [hk] using (works x h0 h1).symm⟩
  rcases r with more|tight
  · have h := Finset.card_le_card cover
    have lim : (Finset.univ.image read).card ≤ 16 := by
      simpa using (Finset.card_image_le (f:=read) (s:=(Finset.univ : Finset Code)))
    omega
  · exact (Nat.not_le_of_gt tight.2) (saturated read cover tight.1 mono)
end RawBoard9815
