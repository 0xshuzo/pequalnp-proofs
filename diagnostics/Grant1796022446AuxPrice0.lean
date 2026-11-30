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


namespace Grant1796022446.LastParent
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def hit (x m : Nat) : Bool := (x &&& m) != 0
def bit (i : Fin 7) : Nat := 2^i.val
def output (s : Bool) (i : Nat) : Nat :=
  (if s then [10, 40, 69, 98, 49, 88, 22] else [10,66,69,49,88,44,22]).getD i 0
def target (s : Bool) (i : Fin 5) := output s (i.val + 2)
def known (s : Bool) (k : Fin 14) : Nat :=
  if k.val < 7 then 2^k.val else output s (k.val - 7)
def probe (i : Fin 9) : Nat := [0,127,1,2,4,8,16,32,64].getD i.val 0

theorem forced : ∀ (s : Bool) (i : Fin 5) (k : Fin 14) (c b : Bool),
    known s k ≠ target s i →
    (∀ z : Fin 9, hit (probe z) (known s k) = c →
      hit (probe z) (target s i) = b) →
    k.val < 7 ∧ c = true ∧ b = true ∧ hit (2^k.val) (target s i) = true := by
  decide +kernel

theorem exclusive : ∀ (s : Bool) (i j : Fin 5) (a b : Fin 7), i ≠ j →
    hit (bit a) (target s i) = true → hit (bit b) (target s j) = true →
    ∃ k : Fin 7, k ≠ a ∧ k ≠ b ∧
      hit (bit k) (target s i) = true ∧ hit (bit k) (target s j) = false := by
  decide +kernel

/-- Three distinct output pairs cannot each be a function of a common bit. -/
theorem three (u v : Bool → Bool) (p q r : Bool)
    (p₀ : u p = false) (p₁ : v p = false)
    (q₀ : u q = true)  (q₁ : v q = false)
    (r₀ : u r = false) (r₁ : v r = true) : False := by
  cases p <;> cases q <;> cases r <;> simp_all

end Grant1796022446.LastParent


namespace Grant1796022446.AuxPrice

open LastParent

theorem bit_separate : ∀ a b : Fin 7, a ≠ b → hit (bit a) (bit b) = false := by
  decide +kernel

theorem same_guard (s : Bool) (i l : Fin 5) (a b : Fin 7) (aux : Nat → Bool)
    (u v : Bool → Bool) (ha : hit (bit a) (target s i) = true)
    (hb : hit (bit b) (target s l) = true)
    (first : ∀ x, hit x (bit a) = false → hit x (target s i) = u (aux x))
    (second : ∀ x, hit x (bit b) = false → hit x (target s l) = v (aux x)) :
    i = l := by
  by_contra neq
  obtain ⟨p,pa,pb,pi,pl⟩ := exclusive s i l a b neq ha hb
  obtain ⟨q,qb,qa,ql,qi⟩ := exclusive s l i b a (Ne.symm neq) hb ha
  have z (m : Nat) : hit 0 m = false := by simp [hit]
  exact three u v (aux 0) (aux (bit p)) (aux (bit q))
    ((first 0 (z _)).symm.trans (z _))
    ((second 0 (z _)).symm.trans (z _))
    ((first (bit p) (bit_separate p a pa)).symm.trans pi)
    ((second (bit p) (bit_separate p b pb)).symm.trans pl)
    ((first (bit q) (bit_separate q a qa)).symm.trans qi)
    ((second (bit q) (bit_separate q b qb)).symm.trans ql)

def pack (b : Fin 5 → Bool) : Nat :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
  (if b 3 then 8 else 0) + (if b 4 then 16 else 0)

theorem packed (s : Bool) (x : Nat) :
    NineProfiles.curve s x = pack (fun i => hit x (target s i)) := by
  cases s <;> rfl

theorem no_three_auxiliaries (s : Bool) (enc : Nat → Fin 8)
    (tag : Fin 5 → Option (Fin 3 × Fin 7))
    (aux : Fin 3 → Fin 8 → Bool) (pair : Fin 5 → Fin 8 → Bool)
    (one : Fin 5 → Bool → Bool)
    (both : ∀ i, tag i = none → ∀ x, hit x (target s i) = pair i (enc x))
    (single : ∀ i j a, tag i = some (j,a) → hit (bit a) (target s i) = true ∧
      ∀ x, hit x (bit a) = false → hit x (target s i) = one i (aux j (enc x))) :
    False := by
  classical
  have pick : ∀ j : Fin 3, ∃ a : Fin 7, ∀ i b, tag i = some (j,b) → a = b := by
    intro j
    by_cases h : ∃ i a, tag i = some (j,a)
    · obtain ⟨i,a,hi⟩ := h
      refine ⟨a,?_⟩
      intro l b hl
      have p := single i j a hi
      have q := single l j b hl
      have eq := same_guard s i l a b (fun x => aux j (enc x))
        (one i) (one l) p.1 q.1 p.2 q.2
      subst l
      rw [hi] at hl
      simpa using hl
    · exact ⟨0,fun i b hi => (h ⟨i,b,hi⟩).elim⟩
  choose w hw using pick
  let word (v : Fin 8) (i : Fin 5) : Bool :=
    match tag i with
    | none => pair i v
    | some (j,_) => one i (aux j v)
  apply NineProfiles.no_three_bit_factor s (w 0) (w 1) (w 2) enc (fun v => pack (word v))
  intro x _ z0 z1 z2
  rw [packed]
  apply congrArg pack
  funext i
  cases e : tag i with
  | none => simpa only [word,e] using both i e x
  | some t =>
    obtain ⟨j,a⟩ := t
    have zero (k : Fin 3) : hit x (bit (w k)) = false := by
      fin_cases k <;> first | exact z0 | exact z1 | exact z2
    have za := zero j
    rw [hw j i a e] at za
    simpa only [word,e] using (single i j a e).2 x za

end Grant1796022446.AuxPrice
