import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27459_aux

def force {α : Type} (x : ℕ) (g : ℕ → α) : α :=
  match x with
  | 0 => g 0
  | k + 1 => g (k + 1)

theorem force_eq {α : Type} (x : ℕ) (g : ℕ → α) : force x g = g x := by
  cases x <;> rfl

def blocked (nb : List (List ℕ)) (m v : ℕ) : Bool := (nb.getD v []).any fun u => m.testBit u

def dead (nb : List (List ℕ)) (pick : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, m0, m1, m2 => force (pick m0 m1 m2) fun v =>
      (blocked nb m0 v || force (m0 ||| 2 ^ v) fun m => dead nb pick f m m1 m2) &&
      (blocked nb m1 v || force (m1 ||| 2 ^ v) fun m => dead nb pick f m0 m m2) &&
      (blocked nb m2 v || force (m2 ||| 2 ^ v) fun m => dead nb pick f m0 m1 m)

def valid (E : List (ℕ × ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | v, l :: ls => (l.all fun u => E.contains (v, u) || E.contains (u, v)) && valid E (v + 1) ls

theorem valid_spec (E : List (ℕ × ℕ)) : ∀ (ls : List (List ℕ)) (v0 : ℕ), valid E v0 ls = true →
    ∀ k u, u ∈ ls.getD k [] → (E.contains (v0 + k, u) || E.contains (u, v0 + k)) = true := by
  intro ls
  induction ls with
  | nil =>
    intro v0 _ k u hu
    simp at hu
  | cons l ls ih =>
    intro v0 h k u hu
    rw [valid, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hu' : u ∈ l := by simpa using hu
      exact List.all_eq_true.mp h.1 u hu'
    | succ k =>
      have hu' : u ∈ ls.getD k [] := by simpa using hu
      have h2 := ih (v0 + 1) h.2 k u hu'
      have e : v0 + 1 + k = v0 + (k + 1) := by omega
      rw [e] at h2
      exact h2

theorem step (E : List (ℕ × ℕ)) (nb : List (List ℕ)) (hv : valid E 0 nb = true) (col : ℕ → Fin 3)
    (hc : ∀ e ∈ E, col e.1 ≠ col e.2) (v m : ℕ) (c : Fin 3)
    (hm : ∀ i, m.testBit i = true → col i = c) (hcv : col v = c) :
    blocked nb m v = false ∧ ∀ i, (m ||| 2 ^ v).testBit i = true → col i = c := by
  constructor
  · by_contra hb
    have hb' : blocked nb m v = true := by simpa using hb
    unfold blocked at hb'
    rw [List.any_eq_true] at hb'
    obtain ⟨u, hu, hmu⟩ := hb'
    have hcu := hm u hmu
    have hadj := valid_spec E nb 0 hv v u hu
    rw [Nat.zero_add, Bool.or_eq_true] at hadj
    rcases hadj with h1 | h1
    · exact hc (v, u) (by simpa using h1) (hcv.trans hcu.symm)
    · exact hc (u, v) (by simpa using h1) (hcu.trans hcv.symm)
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hm i hi
    · rw [Nat.testBit_two_pow] at hi
      have hvi : v = i := by simpa using hi
      subst hvi
      exact hcv

theorem sound (E : List (ℕ × ℕ)) (nb : List (List ℕ)) (hv : valid E 0 nb = true) (pick : ℕ → ℕ → ℕ → ℕ)
    (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (f m0 m1 m2 : ℕ), (∀ i, m0.testBit i = true → col i = 0) → (∀ i, m1.testBit i = true → col i = 1) →
      (∀ i, m2.testBit i = true → col i = 2) → dead nb pick f m0 m1 m2 = false := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro m0 m1 m2 h0 h1 h2
    have h3 : col (pick m0 m1 m2) = 0 ∨ col (pick m0 m1 m2) = 1 ∨ col (pick m0 m1 m2) = 2 := by
      generalize col (pick m0 m1 m2) = x
      revert x
      decide
    rcases h3 with h | h | h
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m0 0 h0 h
      have hd := ih (m0 ||| 2 ^ pick m0 m1 m2) m1 m2 hm h1 h2
      simp [dead, force_eq, hb, hd]
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m1 1 h1 h
      have hd := ih m0 (m1 ||| 2 ^ pick m0 m1 m2) m2 h0 hm h2
      simp [dead, force_eq, hb, hd]
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m2 2 h2 h
      have hd := ih m0 m1 (m2 ||| 2 ^ pick m0 m1 m2) h0 h1 hm
      simp [dead, force_eq, hb, hd]

def ren (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem ren_inj : ∀ a b x y : Fin 3, a ≠ b → ren a b x = ren a b y → x = y := by decide

theorem ren_a : ∀ a b : Fin 3, ren a b a = 0 := by decide

theorem ren_b : ∀ a b : Fin 3, a ≠ b → ren a b b = 1 := by decide

theorem main (E : List (ℕ × ℕ)) (nb : List (List ℕ)) (hv : valid E 0 nb = true) (pick : ℕ → ℕ → ℕ → ℕ)
    (u v : ℕ) (huv : (u, v) ∈ E) (f : ℕ) (hd : dead nb pick f (2 ^ u) (2 ^ v) 0 = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : col u ≠ col v := hc (u, v) huv
  have hs := sound E nb hv pick (fun i => ren (col u) (col v) (col i))
    (fun e he h => hc e he (ren_inj _ _ _ _ hne h)) f (2 ^ u) (2 ^ v) 0
    (fun i hi => by
      rw [Nat.testBit_two_pow] at hi
      have hui : u = i := by simpa using hi
      rw [← hui]
      exact ren_a _ _)
    (fun i hi => by
      rw [Nat.testBit_two_pow] at hi
      have hvi : v = i := by simpa using hi
      rw [← hvi]
      exact ren_b _ _ hne)
    (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs

def deadO (nb : List (List ℕ)) (pick : ℕ → ℕ → ℕ → ℕ) (known : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, m0, m1, m2 => known.contains (f + 1, m0, m1, m2) || force (pick m0 m1 m2) fun v =>
      (blocked nb m0 v || force (m0 ||| 2 ^ v) fun m => deadO nb pick known f m m1 m2) &&
      (blocked nb m1 v || force (m1 ||| 2 ^ v) fun m => deadO nb pick known f m0 m m2) &&
      (blocked nb m2 v || force (m2 ||| 2 ^ v) fun m => deadO nb pick known f m0 m1 m)

theorem soundO (E : List (ℕ × ℕ)) (nb : List (List ℕ)) (hv : valid E 0 nb = true) (pick : ℕ → ℕ → ℕ → ℕ)
    (known : List (ℕ × ℕ × ℕ × ℕ)) (hk : ∀ k ∈ known, dead nb pick k.1 k.2.1 k.2.2.1 k.2.2.2 = true)
    (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (f m0 m1 m2 : ℕ), (∀ i, m0.testBit i = true → col i = 0) → (∀ i, m1.testBit i = true → col i = 1) →
      (∀ i, m2.testBit i = true → col i = 2) → deadO nb pick known f m0 m1 m2 = false := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro m0 m1 m2 h0 h1 h2
    have hkn : known.contains (f + 1, m0, m1, m2) = false := by
      by_contra hcon
      have hmem : (f + 1, m0, m1, m2) ∈ known := by simpa using hcon
      have ht : dead nb pick (f + 1) m0 m1 m2 = true := hk _ hmem
      have hf := sound E nb hv pick col hc (f + 1) m0 m1 m2 h0 h1 h2
      exact Bool.false_ne_true (hf.symm.trans ht)
    have h3 : col (pick m0 m1 m2) = 0 ∨ col (pick m0 m1 m2) = 1 ∨ col (pick m0 m1 m2) = 2 := by
      generalize col (pick m0 m1 m2) = x
      revert x
      decide
    rw [deadO, hkn, Bool.false_or]
    rcases h3 with h | h | h
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m0 0 h0 h
      have hd := ih (m0 ||| 2 ^ pick m0 m1 m2) m1 m2 hm h1 h2
      simp [force_eq, hb, hd]
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m1 1 h1 h
      have hd := ih m0 (m1 ||| 2 ^ pick m0 m1 m2) m2 h0 hm h2
      simp [force_eq, hb, hd]
    · obtain ⟨hb, hm⟩ := step E nb hv col hc (pick m0 m1 m2) m2 2 h2 h
      have hd := ih m0 m1 (m2 ||| 2 ^ pick m0 m1 m2) h0 h1 hm
      simp [force_eq, hb, hd]

theorem mainO (E : List (ℕ × ℕ)) (nb : List (List ℕ)) (hv : valid E 0 nb = true) (pick : ℕ → ℕ → ℕ → ℕ)
    (known : List (ℕ × ℕ × ℕ × ℕ)) (hk : ∀ k ∈ known, dead nb pick k.1 k.2.1 k.2.2.1 k.2.2.2 = true)
    (u v : ℕ) (huv : (u, v) ∈ E) (f : ℕ) (hd : deadO nb pick known f (2 ^ u) (2 ^ v) 0 = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : col u ≠ col v := hc (u, v) huv
  have hs := soundO E nb hv pick known hk (fun i => ren (col u) (col v) (col i))
    (fun e he h => hc e he (ren_inj _ _ _ _ hne h)) f (2 ^ u) (2 ^ v) 0
    (fun i hi => by
      rw [Nat.testBit_two_pow] at hi
      have hui : u = i := by simpa using hi
      rw [← hui]
      exact ren_a _ _)
    (fun i hi => by
      rw [Nat.testBit_two_pow] at hi
      have hvi : v = i := by simpa using hi
      rw [← hvi]
      exact ren_b _ _ hne)
    (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs

def cnt (nb : List (List ℕ)) (m0 m1 m2 v : ℕ) : ℕ :=
  (bif blocked nb m0 v then 0 else 1) + (bif blocked nb m1 v then 0 else 1) + (bif blocked nb m2 v then 0 else 1)

def pickL (nb : List (List ℕ)) (m0 m1 m2 used : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], bv, _ => bv
  | v :: vs, bv, ba =>
    bif used.testBit v then pickL nb m0 m1 m2 used vs bv ba
    else force (cnt nb m0 m1 m2 v) fun a =>
      bif Nat.beq a 0 then v
      else bif Nat.blt a ba then pickL nb m0 m1 m2 used vs v a else pickL nb m0 m1 m2 used vs bv ba

def pick (nb : List (List ℕ)) (order : List ℕ) (m0 m1 m2 : ℕ) : ℕ :=
  force (m0 ||| m1 ||| m2) fun used => pickL nb m0 m1 m2 used order 0 4

def nb : List (List ℕ) :=
  [[19, 24, 28, 36], [15, 17, 21, 34], [10, 17, 34, 35], [4, 9, 19], [3, 6, 16, 22, 23, 27, 28, 32, 35, 36, 37], [10, 12, 18, 25, 35], [4, 31, 33], [10, 17, 18, 30], [14, 17, 21, 30], [3, 13, 20, 22], [2, 5, 7], [13, 22, 23, 31], [5, 14, 21], [9, 11, 14, 16], [8, 12, 13, 34], [1, 18, 25, 30], [4, 13, 20], [1, 2, 7, 8], [5, 7, 15], [0, 3, 20, 27], [9, 16, 19, 28], [1, 8, 12, 25], [4, 9, 11], [4, 11, 26], [0, 27, 29, 32], [5, 15, 21], [23, 31, 33, 37], [4, 19, 24], [0, 4, 20], [24, 33, 36, 37], [7, 8, 15, 34], [6, 11, 26, 35], [4, 24, 33], [6, 26, 29, 32], [1, 2, 14, 30], [2, 4, 5, 31], [0, 4, 29], [4, 26, 29]]

def order : List ℕ :=
  [4, 5, 19, 0, 20, 15, 14, 31, 26, 29, 34, 8, 33, 11, 1, 13, 30, 9, 7, 2, 21, 17, 35, 24, 28, 32, 36, 18, 10, 22, 23, 25, 16, 12, 27, 37, 3, 6]

def known : List (ℕ × ℕ × ℕ × ℕ) :=
  [(36, 160, 1073742848, 0), (36, 160, 1024, 1073741824), (37, 128, 1024, 32)]

set_option maxHeartbeats 4000000 in
theorem c0 : dead nb (pick nb order) 36 160 1073742848 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c1 : dead nb (pick nb order) 36 160 1024 1073741824 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem c2 : dead nb (pick nb order) 37 128 1024 32 = true := by decide +kernel

theorem hk : ∀ k ∈ known, dead nb (pick nb order) k.1 k.2.1 k.2.2.1 k.2.2.2 = true :=
  List.forall_mem_cons.mpr ⟨c0, List.forall_mem_cons.mpr ⟨c1, List.forall_mem_cons.mpr ⟨c2, fun _ h => by simp at h⟩⟩⟩

end PEqualNP.Outside.L_lib_27459_aux

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27459 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 19), (0, 24), (0, 28), (0, 36), (1, 15), (1, 17), (1, 21), (1, 34), (2, 10), (2, 17), (2, 34), (2, 35), (3, 4), (3, 9), (3, 19), (4, 6), (4, 16), (4, 22), (4, 23), (4, 27), (4, 28), (4, 32), (4, 35), (4, 36), (4, 37), (5, 10), (5, 12), (5, 18), (5, 25), (5, 35), (6, 31), (6, 33), (7, 10), (7, 17), (7, 18), (7, 30), (8, 14), (8, 17), (8, 21), (8, 30), (9, 13), (9, 20), (9, 22), (11, 13), (11, 22), (11, 23), (11, 31), (12, 14), (12, 21), (13, 14), (13, 16), (14, 34), (15, 18), (15, 25), (15, 30), (16, 20), (19, 20), (19, 27), (20, 28), (21, 25), (23, 26), (24, 27), (24, 29), (24, 32), (26, 31), (26, 33), (26, 37), (29, 33), (29, 36), (29, 37), (30, 34), (31, 35), (32, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27459_aux.mainO _ PEqualNP.Outside.L_lib_27459_aux.nb (by decide +kernel) (PEqualNP.Outside.L_lib_27459_aux.pick PEqualNP.Outside.L_lib_27459_aux.nb PEqualNP.Outside.L_lib_27459_aux.order) PEqualNP.Outside.L_lib_27459_aux.known PEqualNP.Outside.L_lib_27459_aux.hk 7 10 (by decide) 38 (by decide +kernel)
