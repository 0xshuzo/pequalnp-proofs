import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26130

abbrev Form := List (List ℕ)

def base : Form :=
  [[0, 2, 4, 14, 16, 19], [0, 2, 4, 17, 18], [0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10], [6, 14, 18], [6, 15, 16], [6, 17, 19]]

def val (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

def good (F : Form) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
    val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

def used (F : Form) (Y : Finset ℕ) :=
  Y.biUnion fun c => (Finset.range (F.getD c []).length).image fun p => (F.getD c []).getD p 0 / 2

def zero (F : Form) : Prop :=
  ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧
    (¬ ∃ A, ∀ c ∈ X, good F A c) ∧ ∀ Y ⊆ X, Y.card ≤ (used F Y).card

def merge (u v s : ℕ) (F : Form) : Form :=
  F.map fun C => C.map fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l

def game : ℕ → Form → Prop :=
  Nat.rec (motive := fun _ => Form → Prop) zero
    fun _ ih F => zero F ∨ ∃ u v, u ≠ v ∧ ih (merge u v 0 F) ∧ ih (merge u v 1 F)

theorem allFin {n : ℕ} {P : ℕ → Prop} :
    (∀ i, i < n → P i) ↔ ∀ i : Fin n, P i := ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem exFin {n : ℕ} {P : ℕ → Prop} :
    (∃ i, i < n ∧ P i) ↔ ∃ i : Fin n, P i :=
  ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

def pack (A : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => (pack (fun j => A (j+1)) k) * 2 + (A 0).toNat

theorem pack_spec (A : ℕ → Bool) (k : ℕ) :
    pack A k < 2^k ∧ ∀ i < k, (pack A k).testBit i = A i := by
  induction k generalizing A with
  | zero => simp [pack]
  | succ k ih =>
    obtain ⟨hb,hi⟩ := ih (fun j => A (j+1))
    constructor
    · rw [pack, pow_succ]; cases h : A 0 <;> simp [Bool.toNat] <;> omega
    · intro i h
      cases i with
      | zero => rw [pack]; cases hh : A 0 <;> simp [Bool.toNat, Nat.testBit_zero, Nat.add_mod]
      | succ i =>
        rw [pack, Nat.testBit_succ]
        have ht : (A 0).toNat < 2 := by cases A 0 <;> decide
        rw [show (pack (fun j => A (j+1)) k * 2 + (A 0).toNat) / 2 =
          pack (fun j => A (j+1)) k by omega]
        exact hi i (by omega)

def rowAny (F : Form) (a c : ℕ) :=
  let C := F.getD c []
  C.any (fun l => val a.testBit l != val a.testBit (C.getD 0 0))

theorem rowAny_iff (F : Form) {a c : ℕ} : rowAny F a c = true ↔ good F a.testBit c := by
  let C := F.getD c []
  change C.any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hd⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hl
    have hi0 : 0 < C.length := by omega
    refine ⟨i,hi,0,hi0,?_⟩
    change val a.testBit (C.getD i 0) ≠ _
    rw [List.getD_eq_getElem C 0 hi, he]
    exact bne_iff_ne.mp hd
  · rintro ⟨p,hp,q,hq,hne⟩
    change p < C.length at hp
    change q < C.length at hq
    have mem (i : ℕ) (hi : i < C.length) : C.getD i 0 ∈ C := by
      rw [List.getD_eq_getElem C 0 hi]; exact List.getElem_mem ..
    by_cases h : val a.testBit (C.getD p 0) = val a.testBit (C.getD 0 0)
    · exact ⟨_,mem q hq,bne_iff_ne.mpr (fun hq' => hne (h.trans hq'.symm))⟩
    · exact ⟨_,mem p hp,bne_iff_ne.mpr h⟩


theorem zeroTable (F : Form) (rows : List ℕ)
  (bounds : rows.all (fun c => decide (c<F.length ∧ ∀ p : Fin (F.getD c []).length,
    (F.getD c []).getD p 0 / 2 < 10))=true)
  (covered : (List.range 1024).all (fun a => rows.any (fun c => !rowAny F a c))=true)
  (hall : ∀ Y∈rows.toFinset.powerset, Y.card ≤ (used F Y).card) : zero F := by
  have localBounds {c : ℕ} (hc : c∈rows) : c<F.length ∧ ∀ p : Fin (F.getD c []).length, (F.getD c []).getD p 0/2<10 := of_decide_eq_true (List.all_eq_true.mp bounds c hc)
  refine ⟨rows.toFinset,?_,?_,fun Y hy => hall Y (Finset.mem_powerset.mpr hy)⟩
  · intro c hc; exact Finset.mem_range.mpr (localBounds (List.mem_toFinset.mp hc)).1
  · rintro ⟨A,hA⟩
    obtain ⟨hb,hi⟩ := pack_spec A 10
    obtain ⟨c,hc,hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered (pack A 10) (List.mem_range.mpr hb))
    obtain ⟨p,hp,q,hq,hne⟩ := hA c (List.mem_toFinset.mpr hc)
    have ev (j : ℕ) (hj : j<(F.getD c []).length) :
      val (pack A 10).testBit ((F.getD c []).getD j 0)=val A ((F.getD c []).getD j 0) := by
      unfold val;rw [hi _ ((localBounds hc).2 ⟨j,hj⟩)]
    have hgood := (rowAny_iff F).2 (show good F (pack A 10).testBit c from
      ⟨p,hp,q,hq,fun he => hne ((ev p hp).symm.trans (he.trans (ev q hq)))⟩)
    simp [hgood] at hn

set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem pair7x8At0x0 : zero (merge 7 9 0 (merge 7 8 0 base)) := zeroTable _ [8, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair7x8At0x1 : zero (merge 7 9 1 (merge 7 8 0 base)) := zeroTable _ [0, 1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair7x8At0 : game 1 (merge 7 8 0 base) := Or.inr ⟨7,9,by decide,pair7x8At0x0,pair7x8At0x1⟩
theorem pair7x8At1 : game 1 (merge 7 8 1 base) := Or.inl (zeroTable _ [8, 9, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem pair7x8 : game 1 (merge 7 8 0 base) ∧ game 1 (merge 7 8 1 base) := ⟨pair7x8At0,pair7x8At1⟩
theorem pair7x9At0 : game 1 (merge 7 9 0 base) := Or.inl (zeroTable _ [8, 9, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem pair7x9At1x0 : zero (merge 7 8 0 (merge 7 9 1 base)) := zeroTable _ [0, 1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair7x9At1x1 : zero (merge 7 8 1 (merge 7 9 1 base)) := zeroTable _ [9, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair7x9At1 : game 1 (merge 7 9 1 base) := Or.inr ⟨7,8,by decide,pair7x9At1x0,pair7x9At1x1⟩
theorem pair7x9 : game 1 (merge 7 9 0 base) ∧ game 1 (merge 7 9 1 base) := ⟨pair7x9At0,pair7x9At1⟩
theorem pair8x9At0 : game 1 (merge 8 9 0 base) := Or.inl (zeroTable _ [8, 9, 10] (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem pair8x9At1x0 : zero (merge 7 8 0 (merge 8 9 1 base)) := zeroTable _ [0, 1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair8x9At1x1 : zero (merge 7 8 1 (merge 8 9 1 base)) := zeroTable _ [8, 9] (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pair8x9At1 : game 1 (merge 8 9 1 base) := Or.inr ⟨7,8,by decide,pair8x9At1x0,pair8x9At1x1⟩
theorem pair8x9 : game 1 (merge 8 9 0 base) ∧ game 1 (merge 8 9 1 base) := ⟨pair8x9At0,pair8x9At1⟩
theorem winsTwo : game 2 base := Or.inr ⟨7,8,by decide,pair7x8.1,pair7x8.2⟩
end PEqualNP.Outside.L_lib_26130
