import PEqualNP.Defs

namespace Grant1796022446.NineProfiles
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def hit (x m : Nat) : Bool := (x &&& m) != 0

def rawMask (i : Fin 7) : Nat := 2^i.val

def tripleMask (side : Bool) (i : Fin 5) : Nat :=
  (if side then [69,98,49,88,22] else [69,49,88,44,22]).getD i.val 0

def curve (side : Bool) (x : Nat) : Nat :=
  (if hit x (tripleMask side 0) then 1 else 0) +
  (if hit x (tripleMask side 1) then 2 else 0) +
  (if hit x (tripleMask side 2) then 4 else 0) +
  (if hit x (tripleMask side 3) then 8 else 0) +
  (if hit x (tripleMask side 4) then 16 else 0)

def cut (k : Fin 35) : Nat := [7, 11, 19, 35, 67, 13, 21, 37, 69, 25, 41, 73, 49, 81, 97, 14, 22, 38, 70, 26, 42, 74, 50, 82, 98, 28, 44, 76, 52, 84, 100, 56, 88, 104, 112].getD k.val 0

def rows (side : Bool) (k : Fin 35) : List Nat :=
  (if side then [[0, 8, 16, 32, 40, 48, 64, 80, 96], [0, 4, 16, 20, 32, 36, 48, 52, 64], [0, 4, 8, 12, 32, 36, 40, 44, 64], [0, 4, 8, 12, 16, 20, 64, 68, 80], [0, 4, 8, 12, 16, 20, 32, 36, 40], [0, 2, 16, 18, 32, 34, 64, 66, 80], [0, 2, 8, 10, 32, 34, 40, 42, 64], [0, 2, 8, 10, 16, 18, 64, 66, 80], [0, 2, 8, 10, 16, 18, 32, 34, 40], [0, 2, 4, 6, 32, 34, 36, 64, 66], [0, 2, 4, 6, 16, 18, 20, 22, 64], [0, 2, 4, 6, 16, 18, 20, 22, 32], [0, 2, 4, 6, 8, 10, 12, 14, 64], [0, 2, 4, 6, 8, 10, 12, 14, 32], [0, 2, 4, 6, 8, 10, 12, 14, 16], [0, 1, 16, 17, 32, 33, 48, 49, 64], [0, 1, 8, 9, 32, 33, 40, 41, 64], [0, 1, 8, 9, 16, 17, 64, 65, 80], [0, 1, 8, 9, 16, 17, 32, 33, 40], [0, 1, 4, 5, 32, 33, 36, 64, 65], [0, 1, 4, 5, 16, 17, 64, 65, 68], [0, 1, 4, 5, 16, 17, 32, 33, 36], [0, 1, 4, 5, 8, 9, 12, 13, 64], [0, 1, 4, 5, 8, 9, 12, 13, 32], [0, 1, 4, 5, 8, 9, 12, 13, 16], [0, 1, 2, 3, 32, 33, 34, 64, 65], [0, 1, 2, 3, 16, 17, 18, 19, 64], [0, 1, 2, 3, 16, 17, 18, 19, 32], [0, 1, 2, 3, 8, 9, 10, 11, 64], [0, 1, 2, 3, 8, 9, 10, 11, 32], [0, 1, 2, 3, 8, 9, 10, 11, 16], [0, 1, 2, 3, 4, 5, 6, 64, 65], [0, 1, 2, 3, 4, 5, 6, 32, 33], [0, 1, 2, 3, 4, 5, 6, 16, 17], [0, 1, 2, 3, 4, 5, 6, 8, 9]] else [[0, 8, 16, 24, 32, 40, 64, 72, 80], [0, 4, 16, 20, 32, 36, 48, 64, 68], [0, 4, 8, 12, 32, 36, 40, 44, 64], [0, 4, 8, 12, 16, 20, 24, 64, 72], [0, 4, 8, 12, 16, 20, 24, 32, 36], [0, 2, 16, 32, 34, 48, 64, 66, 80], [0, 2, 8, 10, 32, 34, 40, 42, 64], [0, 2, 8, 10, 16, 24, 64, 66, 72], [0, 2, 8, 10, 16, 24, 32, 34, 40], [0, 2, 4, 32, 34, 36, 64, 66, 68], [0, 2, 4, 16, 20, 64, 66, 68, 80], [0, 2, 4, 16, 20, 32, 34, 36, 48], [0, 2, 4, 8, 10, 12, 64, 66, 72], [0, 2, 4, 8, 10, 12, 32, 34, 36], [0, 2, 4, 8, 10, 12, 16, 20, 24], [0, 1, 16, 17, 32, 33, 48, 49, 64], [0, 1, 8, 9, 32, 33, 40, 64, 65], [0, 1, 8, 9, 16, 17, 24, 25, 64], [0, 1, 8, 9, 16, 17, 24, 25, 32], [0, 1, 4, 5, 32, 33, 64, 65, 68], [0, 1, 4, 5, 16, 17, 20, 64, 65], [0, 1, 4, 5, 16, 17, 20, 32, 33], [0, 1, 4, 5, 8, 9, 12, 13, 64], [0, 1, 4, 5, 8, 9, 12, 13, 32], [0, 1, 4, 5, 8, 9, 12, 13, 16], [0, 1, 2, 3, 32, 33, 34, 35, 64], [0, 1, 2, 3, 16, 17, 64, 65, 66], [0, 1, 2, 3, 16, 17, 32, 33, 34], [0, 1, 2, 3, 8, 9, 10, 11, 64], [0, 1, 2, 3, 8, 9, 10, 11, 32], [0, 1, 2, 3, 8, 9, 10, 11, 16], [0, 1, 2, 3, 4, 5, 64, 65, 66], [0, 1, 2, 3, 4, 5, 32, 33, 34], [0, 1, 2, 3, 4, 5, 16, 17, 20], [0, 1, 2, 3, 4, 5, 8, 9, 10]]).getD k.val []

theorem nine :
    ∀ (s : Bool) (k : Fin 35),
      (rows s k).length = 9 ∧
      ((rows s k).map (curve s)).Nodup ∧
      (rows s k).all (fun x => decide (x < 128) && !hit x (cut k)) = true := by
  decide +kernel

theorem cover_three : ∀ a b c : Fin 7, ∃ i : Fin 35,
    hit (cut i) (rawMask a) = true ∧
    hit (cut i) (rawMask b) = true ∧
    hit (cut i) (rawMask c) = true := by
  decide +kernel

theorem clear_rows : ∀ (k : Fin 35) (u : Fin 7),
    hit (cut k) (rawMask u) = true → ∀ s : Bool,
    (rows s k).all (fun x => !hit x (rawMask u)) = true := by
  decide +kernel

theorem no_three_bit_factor (s : Bool) (a b c : Fin 7)
    (enc : Nat → Fin 8) (dec : Fin 8 → Nat)
    (rep : ∀ x, x < 128 → hit x (rawMask a) = false →
      hit x (rawMask b) = false → hit x (rawMask c) = false →
      curve s x = dec (enc x)) : False := by
  classical
  obtain ⟨k,ha,hb,hc⟩ := cover_three a b c
  obtain ⟨hlen,huniq,hlegal⟩ := nine s k
  have sub : ((rows s k).map (curve s)).toFinset ⊆ Finset.univ.image dec := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have z := List.all_eq_true.mp hlegal x hx
    have bound : x < 128 := by
      have eq := (Bool.and_eq_true_iff.mp z).1
      simpa using eq
    have clean (u : Fin 7) (hu : hit (cut k) (rawMask u) = true) :
        hit x (rawMask u) = false := by
      have h := List.all_eq_true.mp (clear_rows k u hu s) x hx
      simpa using h
    rw [rep x bound (clean a ha) (clean b hb) (clean c hc)]
    exact Finset.mem_image_of_mem dec (Finset.mem_univ _)
  have hi : (Finset.univ.image dec).card ≤ 8 := by
    simpa using (Finset.card_image_le (f := dec) (s := (Finset.univ : Finset (Fin 8))))
  have lo := le_trans (Finset.card_le_card sub) hi
  rw [List.toFinset_card_of_nodup huniq,List.length_map,hlen] at lo
  omega

end Grant1796022446.NineProfiles
