import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_28425_aux
noncomputable section

abbrev Clause := Finset (ℕ × Bool)

def derive (F : List Clause) (w : ℕ) (C : Clause) : Prop :=
  ∀ R : Clause → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Clause) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def formula (N : List (List ℕ)) (s t : ℕ) : List Clause :=
  ([{(s, true)}, {(t, false)}] : List Clause) ++
    (List.range N.length).map (fun w => insert (w, false)
      ((N.getD w []).toFinset.image (fun y => (y, true)))) ++
    (List.range N.length).map (fun w => insert (w, true)
      ((N.getD w []).toFinset.image (fun y => (y, false))))

def ring (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def encodeLit (l : ℕ × Bool) : ℕ := 2 * l.1 + if l.2 then 0 else 1
def decodeLit (n : ℕ) : ℕ × Bool := (n / 2, n % 2 == 0)

theorem decode_encode (l : ℕ × Bool) : decodeLit (encodeLit l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [encodeLit, decodeLit, show 2 * v / 2 = v by omega,
    show (2 * v + 1) / 2 = v by omega, show (2 * v) % 2 = 0 by omega,
    show (2 * v + 1) % 2 = 1 by omega]

theorem encode_decode (n : ℕ) : encodeLit (decodeLit n) = n := by
  unfold encodeLit decodeLit
  simp only [beq_iff_eq]
  split <;> omega

def litEquiv : (ℕ × Bool) ≃ ℕ :=
  ⟨encodeLit, decodeLit, decode_encode, encode_decode⟩

def toCodes (C : Clause) : Finset ℕ := C.map litEquiv.toEmbedding
def ofCodes (xs : List ℕ) : Clause := xs.toFinset.map litEquiv.symm.toEmbedding

theorem code_mem (C : Clause) (l : ℕ × Bool) :
    encodeLit l ∈ toCodes C ↔ l ∈ C := by
  change litEquiv.toEmbedding l ∈ C.map litEquiv.toEmbedding ↔ _
  simp

theorem decode_mem (C : Clause) (n : ℕ) :
    n ∈ toCodes C ↔ decodeLit n ∈ C := by
  simpa only [encode_decode] using code_mem C (decodeLit n)

theorem codes_of (xs : List ℕ) : toCodes (ofCodes xs) = xs.toFinset := by
  ext n
  rw [decode_mem]
  change litEquiv.symm.toEmbedding n ∈ xs.toFinset.map litEquiv.symm.toEmbedding ↔ _
  simp

theorem codes_card (C : Clause) : (toCodes C).card = C.card := Finset.card_map _

def resolvent (A B : Clause) (x : ℕ) : Clause :=
  A.erase (x, true) ∪ B.erase (x, false)

def clean (C : Clause) : Prop := ¬ ∃ y : ℕ, (y, true) ∈ C ∧ (y, false) ∈ C

def codeFlip (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem flip_encode (v : ℕ) (s : Bool) :
    codeFlip (encodeLit (v,s)) = encodeLit (v,!s) := by
  cases s <;> simp [codeFlip, encodeLit, show (2 * v) % 2 = 0 by omega,
    show (2 * v + 1) % 2 = 1 by omega]

theorem code_resolvent (A B : Clause) (x : ℕ) :
    toCodes (resolvent A B x) = (toCodes A).erase (2*x) ∪ (toCodes B).erase (2*x+1) := by
  ext n
  rw [decode_mem, resolvent, Finset.mem_union, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_erase, decode_mem, decode_mem]
  have e (s : Bool) : decodeLit n = (x,s) ↔ n = encodeLit (x,s) := by
    constructor
    · intro h
      exact (encode_decode n).symm.trans (congrArg encodeLit h)
    · intro h
      rw [h, decode_encode]
  have et : decodeLit n ≠ (x,true) ↔ n ≠ 2*x := not_congr (e true)
  have ef : decodeLit n ≠ (x,false) ↔ n ≠ 2*x+1 := not_congr (e false)
  simp only [et, ef]

def cleanCheck (xs : List ℕ) : Bool :=
  xs.all (fun l => !(xs.contains (codeFlip l)))

theorem cleanCheck_spec (xs : List ℕ) : cleanCheck xs = true ↔ clean (ofCodes xs) := by
  have member (l : ℕ × Bool) : l ∈ ofCodes xs ↔ encodeLit l ∈ xs := by
    rw [← code_mem (ofCodes xs) l, codes_of, List.mem_toFinset]
  constructor
  · intro h
    rintro ⟨y, a, b⟩
    have m := List.all_eq_true.mp h _ ((member _).mp a)
    rw [flip_encode] at m
    change (!xs.contains (encodeLit (y, false))) = true at m
    rw [List.contains_iff_mem.mpr ((member _).mp b)] at m
    cases m
  · intro h
    apply List.all_eq_true.mpr
    intro l hl
    cases hDec : decodeLit l with
    | mk v b =>
      have z : encodeLit (v,b) = l := by rw [← hDec, encode_decode]
      change (!xs.contains (codeFlip l)) = true
      rw [← z, flip_encode]
      cases hp : xs.contains (encodeLit (v,!b))
      · rfl
      · exfalso
        have h1 := (member (v,b)).mpr (z.symm ▸ hl)
        have h2 := (member (v,!b)).mpr (List.contains_iff_mem.mp hp)
        cases b
        · exact h ⟨v, h2, h1⟩
        · exact h ⟨v, h1, h2⟩

def remove (l : ℕ) (xs : List ℕ) : List ℕ := xs.filter (fun n => n != l)

theorem remove_spec (l : ℕ) (xs : List ℕ) :
    (remove l xs).toFinset = xs.toFinset.erase l := by
  ext v
  simp [remove, and_comm]

def join (x : ℕ) (A B : List ℕ) : List ℕ := (remove (2*x) A ++ remove (2*x+1) B).dedup

theorem join_spec (x : ℕ) (A B : List ℕ) :
    ofCodes (join x A B) = resolvent (ofCodes A) (ofCodes B) x := by
  apply Finset.map_injective litEquiv.toEmbedding
  change toCodes _ = toCodes _
  rw [code_resolvent, codes_of, codes_of, codes_of]
  simp only [join, List.toFinset_dedup, List.toFinset_append, remove_spec]

theorem join_card (x : ℕ) (A B : List ℕ) :
    (ofCodes (join x A B)).card = (join x A B).length := by
  rw [ofCodes, Finset.card_map]
  exact List.toFinset_card_of_nodup (List.nodup_dedup _)


-- Negative resolution certificates close the upward closure of a finite basis.

abbrev Rows := List (List ℕ)

def mask : List ℕ → ℕ
  | [] => 0
  | i :: tail => (1 <<< i) ||| mask tail

lemma mask_bit (xs : List ℕ) (i : ℕ) : (mask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons a xs ih =>
    have equal : (1 : ℕ) <<< a = 2 ^ a := by simp [Nat.shiftLeft_eq]
    simp only [mask, equal, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor <;> rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
    · exact Or.inl h.symm
    · exact Or.inr h

lemma mask_eq_iff (xs ys : List ℕ) : mask xs = mask ys ↔ xs.toFinset = ys.toFinset := by
  constructor
  · intro h
    ext i
    simp only [List.mem_toFinset, ← mask_bit, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [mask_bit, mask_bit, ← List.mem_toFinset, ← List.mem_toFinset, h]

def invariant (db : Rows) (C : Clause) : Prop :=
  ∃ row ∈ db, row.toFinset ⊆ toCodes C

lemma common_signature {as bs : List ℕ} {w : ℕ}
    (ha : as.Nodup) (hb : bs.Nodup) (h : (as.toFinset ∪ bs.toFinset).card ≤ w) :
    ∃ a ∈ as.sublistsLen (as.length + bs.length - w),
      ∃ b ∈ bs.sublistsLen (as.length + bs.length - w), mask a = mask b := by
  have E := Finset.card_union_add_card_inter as.toFinset bs.toFinset
  rw [List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hb] at E
  have H : as.length + bs.length - w ≤ (as.toFinset ∩ bs.toFinset).card := by omega
  obtain ⟨I, hi, hc⟩ := Finset.exists_subset_card_eq H
  let a := as.filter (fun x => decide (x ∈ I))
  let b := bs.filter (fun x => decide (x ∈ I))
  have eq (l : List ℕ) (hl : I ⊆ l.toFinset) :
      (l.filter (fun x => decide (x ∈ I))).toFinset = I := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun e => ⟨List.mem_toFinset.mp (hl e),e⟩⟩
  have ea : a.toFinset = I := eq _ (fun x hx => (Finset.mem_inter.mp (hi hx)).1)
  have eb : b.toFinset = I := eq _ (fun x hx => (Finset.mem_inter.mp (hi hx)).2)
  have la : a.length = as.length + bs.length - w := by
    rw [← List.toFinset_card_of_nodup (ha.filter _), ea, hc]
  have lb : b.length = as.length + bs.length - w := by
    rw [← List.toFinset_card_of_nodup (hb.filter _), eb, hc]
  exact ⟨a, List.mem_sublistsLen.mpr ⟨List.filter_sublist,la⟩, b,
    List.mem_sublistsLen.mpr ⟨List.filter_sublist,lb⟩, (mask_eq_iff _ _).mpr (ea.trans eb.symm)⟩

def posRows (db : Rows) (x : ℕ) : Rows :=
  (db.filter (fun r => r.contains (2*x))).map (remove (2*x))

def negRows (db : Rows) (x : ℕ) : Rows :=
  (db.filter (fun r => r.contains (2*x+1))).map (remove (2*x+1))

def basisShape (db : Rows) (n maxLen : ℕ) : Bool :=
  db.all fun r => decide (r ≠ []) && decide (r.length ≤ maxLen) &&
    r.all (fun l => decide (l < 2*n))

theorem no_derivation_of (F : Rows) (w n maxLen : ℕ) (db : Rows)
    (hShape : basisShape db n maxLen = true)
    (fNodup : ∀ a ∈ db, List.Nodup a)
    (hBase : ∀ A ∈ F, invariant db (ofCodes A))
    (hClosed : ∀ x < n, ∀ (A B : List ℕ), A ∈ db → B ∈ db →
      A.Nodup → B.Nodup → A.length ≤ maxLen → B.length ≤ maxLen →
      2*x ∈ A → 2*x+1 ∈ B → clean (ofCodes (join x A B)) →
      (ofCodes (join x A B)).card ≤ w → invariant db (ofCodes (join x A B))) :
    ¬ derive (F.map ofCodes) w ∅ := by
  intro derivation
  have fShape (a : List ℕ) (ha : a ∈ db) :
      (a ≠ [] ∧ a.length ≤ maxLen) ∧ ∀ l ∈ a, l < 2*n := by
    have h := List.all_eq_true.mp hShape a ha
    simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h
  have init (A : Clause) (ha : A ∈ F.map ofCodes) : invariant db A := by
    obtain ⟨a, hrow, rfl⟩ := List.mem_map.mp ha
    exact hBase a hrow
  have closed (A B : Clause) (x : ℕ) (ia : invariant db A) (ib : invariant db B)
      (_ : (x,true) ∈ A) (_ : (x,false) ∈ B)
      (cr : clean (resolvent A B x)) (wr : (resolvent A B x).card ≤ w) :
      invariant db (resolvent A B x) := by
    obtain ⟨a, ha, sa⟩ := ia
    obtain ⟨b, hb, sb⟩ := ib
    by_cases hp : 2*x ∈ a
    · by_cases hn : 2*x+1 ∈ b
      · have nx : x < n := by have := (fShape a ha).2 _ hp; omega
        have inc : ofCodes (join x a b) ⊆ resolvent A B x := by
          rw [join_spec]
          intro l hl
          simp only [resolvent, Finset.mem_union, Finset.mem_erase] at hl ⊢
          rcases hl with ⟨h,k⟩|⟨h,k⟩
          · exact Or.inl ⟨h, (code_mem A l).mp (sa (by
              rw [← codes_of a]; exact (code_mem (ofCodes a) l).mpr k))⟩
          · exact Or.inr ⟨h, (code_mem B l).mp (sb (by
              rw [← codes_of b]; exact (code_mem (ofCodes b) l).mpr k))⟩
        have clr : clean (ofCodes (join x a b)) := by
          rintro ⟨v,p,q⟩
          exact cr ⟨v,inc p,inc q⟩
        obtain ⟨r, hr, hs⟩ := hClosed x nx a b ha hb (fNodup a ha) (fNodup b hb)
          (fShape a ha).1.2 (fShape b hb).1.2 hp hn clr ((Finset.card_le_card inc).trans wr)
        refine ⟨r,hr,fun i hi => ?_⟩
        exact (decode_mem _ _).mpr (inc ((decode_mem _ _).mp (hs hi)))
      · refine ⟨b,hb,fun i hi => ?_⟩
        rw [code_resolvent, Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
        exact Or.inr ⟨fun eq => hn (List.mem_toFinset.mp (eq ▸ hi)), sb hi⟩
    · refine ⟨a,ha,fun i hi => ?_⟩
      rw [code_resolvent, Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
      exact Or.inl ⟨fun eq => hp (List.mem_toFinset.mp (eq ▸ hi)), sa hi⟩
  obtain ⟨r,hr,hs⟩ := derivation (invariant db) init closed
  cases r with
  | nil => exact (fShape [] hr).1.1 rfl
  | cons a as =>
    have h : a ∈ toCodes (∅ : Clause) := hs (by simp)
    simp [toCodes] at h


-- Check all possible right parents at once using a bit for each row.

def unpackRow (slots digit value i : ℕ) : List ℕ :=
  (List.range slots).filterMap fun j =>
    let x := (value / 2^(digit * (slots*i+j))) % (2^digit)
    if x = 0 then none else some (x-1)

def packedGet (slots digit block count : ℕ) (data : List ℕ) (i : ℕ) : Option (List ℕ) :=
  if i < count then some ((unpackRow slots digit (data.getD (i / block) 0) (i % block)).dedup) else none

def collectRows (read : ℕ → Option (List ℕ)) (count : ℕ) : Rows :=
  (List.range count).filterMap read

lemma collectRows_mem {read : ℕ → Option (List ℕ)} {n i : ℕ} {r : List ℕ}
    (hi : i < n) (hr : read i = some r) : r ∈ collectRows read n :=
  List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, hr⟩

def unpackPlan (lenBits idBits : ℕ) : ℕ → ℕ → Rows
  | 0, _ => []
  | n+1, value =>
    let count := value % (2^lenBits)
    let row := (List.range count).map fun i =>
      (value / 2^(lenBits + idBits*i)) % (2^idBits)
    row :: unpackPlan lenBits idBits n (value / 2^(lenBits + idBits*count))

def anyBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| anyBits f xs

lemma anyBits_read {α : Type} (f : α → ℕ) (xs : List α) (i : ℕ) :
    (anyBits f xs).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [anyBits]
  | cons x xs ih =>
    simp only [anyBits, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (a|⟨y,hy,h⟩)
      · exact ⟨x,Or.inl rfl,a⟩
      · exact ⟨y,Or.inr hy,h⟩
    · rintro ⟨y,rfl|hy,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y,hy,h⟩

def allBits (initial : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => initial
  | x :: xs => f x &&& allBits initial f xs

lemma allBits_read (base : ℕ) (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (allBits base f xs).testBit i = true ↔ base.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [allBits]
  | cons x xs ih =>
    simp only [allBits, Nat.testBit_and, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨b,fun y h => ?_⟩
      rcases h with rfl|h
      · exact a
      · exact c _ h
    · rintro ⟨b,c⟩
      exact ⟨c _ (Or.inl rfl),b,fun y h => c _ (Or.inr h)⟩

def narrowBits (sizes occ : ℕ → ℕ) (w maxLen : ℕ) (as : List ℕ) : ℕ :=
  anyBits (fun q => anyBits (allBits (sizes q) occ) (as.sublistsLen (as.length + q - w)))
    (List.range (maxLen+1))

def eligibleBits (sizes occ : ℕ → ℕ) (w maxLen : ℕ) (as : List ℕ) : ℕ :=
  let left := narrowBits sizes occ w maxLen as
  left ^^^ (left &&& anyBits (fun l => occ (codeFlip l)) as)

def witnesses (read : ℕ → Option (List ℕ)) (full : ℕ) (occ : ℕ → ℕ) (as : List ℕ) (c : List ℕ) : ℕ :=
  anyBits (fun i => match read i with
    | none => 0
    | some row => allBits full occ (row.filter (fun l => !(as.contains l)))) c

def rowKeys (maxLen : ℕ) (row : List ℕ) : List ℕ :=
  row.length :: row.map (fun l => maxLen + 1 + l)

def packMasks (stride maxLen : ℕ) : ℕ → Rows → ℕ
  | _, [] => 0
  | i, row :: rest =>
    anyBits (fun k => 2^(stride*k+i)) (rowKeys maxLen row) |||
      packMasks stride maxLen (i+1) rest

lemma packMasks_read (stride maxLen start p : ℕ) (rs : Rows) :
    (packMasks stride maxLen start rs).testBit p = true ↔
      ∃ j < rs.length, ∃ k ∈ rowKeys maxLen (rs.getD j []), stride*k+(start+j) = p := by
  induction rs generalizing start with
  | nil => simp [packMasks]
  | cons row rs ih =>
    simp only [packMasks, Nat.testBit_or, Bool.or_eq_true, anyBits_read, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨k,hk,he⟩|⟨j,hj,k,hk,he⟩)
      · exact ⟨0,by simp,k,by simpa using hk,by simpa using he⟩
      · exact ⟨j+1,by simpa using Nat.succ_lt_succ hj,k,by simpa using hk,by omega⟩
    · rintro ⟨j,hj,k,hk,he⟩
      cases j with
      | zero => exact Or.inl ⟨k,by simpa using hk,by simpa using he⟩
      | succ j =>
        exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj,k,by simpa using hk,by omega⟩

def bitsContext (maxLen : ℕ) (bs : Rows) : ℕ × ℕ :=
  (bs.length, packMasks bs.length maxLen 0 bs)

def packColumns (stride : ℕ) (cols : List (ℕ × ℕ)) : ℕ :=
  cols.foldl (fun acc c => acc + (c.2 <<< (stride*c.1))) 0

def getBits (c : ℕ × ℕ) (k : ℕ) : ℕ :=
  (c.2 / 2^(c.1*k)) % 2^c.1

lemma context_read (maxLen : ℕ) (rs : Rows) (q j : ℕ) (hj : j < rs.length) :
    (getBits (bitsContext maxLen rs) q).testBit j = true ↔ q ∈ rowKeys maxLen (rs.getD j []) := by
  simp only [getBits,bitsContext,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,decide_eq_true hj,
    Bool.true_and,packMasks_read,Nat.zero_add]
  constructor
  · rintro ⟨i,hi,k,hk,he⟩
    have column (a b : ℕ) (h : b < rs.length) : (rs.length*a+b)/rs.length = a := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]
    rw [Nat.add_comm j (rs.length * q)] at he
    have eq := congrArg (fun v : ℕ => v / rs.length) he
    rw [column _ _ hi, column _ _ hj] at eq
    subst k
    have e : i = j := by omega
    exact e ▸ hk
  · intro h
    exact ⟨j,hj,q,h,Nat.add_comm _ _⟩

def checkPairs (f : List ℕ → List ℕ → Bool) : Rows → Rows → Bool
  | [], _ => true
  | a :: as, [] => f a [] && checkPairs f as []
  | a :: as, p :: ps => f a p && checkPairs f as ps

lemma checkPairs_at {f : List ℕ → List ℕ → Bool} {left queue : Rows}
    (h : checkPairs f left queue = true) {i : ℕ} (hi : i < left.length) :
    f (left.getD i []) (queue.getD i []) = true := by
  induction left generalizing queue i with
  | nil => simp at hi
  | cons a as ih =>
    cases queue <;> cases i
    · exact (Bool.and_eq_true_iff.mp h).1
    · exact ih (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ hi)
    · exact (Bool.and_eq_true_iff.mp h).1
    · exact ih (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ hi)

def bitClosureFrom (read : ℕ → Option (List ℕ)) (w maxLen full : ℕ)
    (left queue : Rows) (table : ℕ × ℕ) : Bool :=
  checkPairs (fun row choices =>
    let occ := fun l => getBits table (maxLen+1+l)
    let need := eligibleBits (getBits table) occ w maxLen row
    let haveBits := witnesses read full occ row choices
    (need &&& haveBits) == need) left queue

def pivotContext (db : Rows) (maxLen x : ℕ) : ℕ × ℕ :=
  bitsContext maxLen (negRows db x)

def bitClosureAt (read : ℕ → Option (List ℕ)) (db : Rows) (w maxLen : ℕ)
    (queue : Rows) (x : ℕ) : Bool :=
  let c := pivotContext db maxLen x
  bitClosureFrom read w maxLen (2^c.1-1) (posRows db x) queue c

lemma codeFlip_decode (l : ℕ) :
    decodeLit (codeFlip l) = ((decodeLit l).1, !(decodeLit l).2) := by
  cases h : decodeLit l with
  | mk v b =>
    have e : encodeLit (v,b) = l := by rw [← h, encode_decode]
    rw [← e, flip_encode, decode_encode]

lemma bitClosure_sound {read : ℕ → Option (List ℕ)} {db queue : Rows} {w maxLen x : ℕ}
    (hRead : ∀ i r, read i = some r → r ∈ db)
    (h : bitClosureAt read db w maxLen queue x = true)
    {A B : List ℕ} (hA : A ∈ db) (hB : B ∈ db) (aN : A.Nodup) (bN : B.Nodup)
    (boundB : B.length ≤ maxLen) (ap : 2*x ∈ A) (bn : 2*x+1 ∈ B)
    (cleanR : clean (ofCodes (join x A B))) (width : (ofCodes (join x A B)).card ≤ w) :
    invariant db (ofCodes (join x A B)) := by
  let as := remove (2*x) A
  let bs := remove (2*x+1) B
  let rows := negRows db x
  let table := bitsContext maxLen rows
  let sz := getBits table
  let occ := fun l => getBits table (maxLen+1+l)
  have ua : as ∈ posRows db x := List.mem_map.mpr ⟨A,
    List.mem_filter.mpr ⟨hA, List.contains_iff_mem.mpr ap⟩, rfl⟩
  have ub : bs ∈ rows := List.mem_map.mpr ⟨B,
    List.mem_filter.mpr ⟨hB, List.contains_iff_mem.mpr bn⟩, rfl⟩
  obtain ⟨i,hi,iread⟩ := List.mem_iff_getElem.mp ua
  obtain ⟨j,hj,jread⟩ := List.mem_iff_getElem.mp ub
  have getA : (posRows db x).getD i [] = as := (List.getD_eq_getElem _ _ hi).trans iread
  have getB : rows.getD j [] = bs := (List.getD_eq_getElem _ _ hj).trans jread
  have szBound : bs.length ≤ maxLen :=
    (List.filter_sublist (l := B) (p := fun l => l != 2*x+1)).length_le.trans boundB
  have readSz : (sz bs.length).testBit j = true := by
    change (getBits (bitsContext maxLen rows) bs.length).testBit j = true
    rw [context_read _ _ _ _ hj, getB]
    exact List.mem_cons_self
  have readLit (l : ℕ) : (occ l).testBit j = true ↔ l ∈ bs := by
    change (getBits (bitsContext maxLen rows) (maxLen+1+l)).testBit j = true ↔ _
    rw [context_read _ _ _ _ hj, getB]
    simp only [rowKeys,List.mem_cons,List.mem_map]
    constructor
    · rintro (e|⟨y,h,eq⟩)
      · omega
      · have eq' : y=l := by omega
        exact eq' ▸ h
    · intro h
      exact Or.inr ⟨l,h,rfl⟩
  have nClash (l : ℕ) (hl : l ∈ as) : codeFlip l ∉ bs := by
    intro hb
    have h1 : decodeLit l ∈ ofCodes (join x A B) := by
      rw [← decode_mem,codes_of,List.mem_toFinset]
      exact List.mem_dedup.mpr (List.mem_append_left _ hl)
    have h2 : decodeLit (codeFlip l) ∈ ofCodes (join x A B) := by
      rw [← decode_mem,codes_of,List.mem_toFinset]
      exact List.mem_dedup.mpr (List.mem_append_right _ hb)
    rw [codeFlip_decode] at h2
    cases e : (decodeLit l).2
    · exact cleanR ⟨(decodeLit l).1, by simpa [e] using h2, by
        rw [← Prod.eta (decodeLit l), e] at h1; exact h1⟩
    · exact cleanR ⟨(decodeLit l).1, by
        rw [← Prod.eta (decodeLit l), e] at h1; exact h1, by simpa [e] using h2⟩
  have hwidth : (as.toFinset ∪ bs.toFinset).card ≤ w := by
    rw [join_card] at width
    rw [← List.toFinset_append, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact width
  obtain ⟨u,hu,v,hv,eq⟩ := common_signature (aN.filter _) (bN.filter _) hwidth
  have nb : (narrowBits sz occ w maxLen as).testBit j = true := by
    apply (anyBits_read _ _ _).mpr
    refine ⟨bs.length,List.mem_range.mpr (by omega),?_⟩
    apply (anyBits_read _ _ _).mpr
    refine ⟨u,hu,(allBits_read _ _ _ _).mpr ⟨readSz,?_⟩⟩
    intro l hl
    have hv' : List.Sublist v bs := (List.mem_sublistsLen.mp hv).1
    have yes : l ∈ v := by
      rw [← List.mem_toFinset, ← (mask_eq_iff _ _).mp eq, List.mem_toFinset]
      exact hl
    exact (readLit l).mpr (hv'.subset yes)
  have blocked : (anyBits (fun l => occ (codeFlip l)) as).testBit j = false := by
    apply Bool.eq_false_iff.mpr
    rintro h'
    obtain ⟨l,hl,hflip⟩ := (anyBits_read _ _ _).mp h'
    exact nClash l hl ((readLit _).mp hflip)
  have need : (eligibleBits sz occ w maxLen as).testBit j = true := by
    simp only [eligibleBits,Nat.testBit_xor,Nat.testBit_and,nb,blocked]
    rfl
  have got := checkPairs_at h hi
  simp only [getA] at got
  have eqBits : (eligibleBits sz occ w maxLen as &&&
      witnesses read (2^rows.length-1) occ as (queue.getD i [])) =
      eligibleBits sz occ w maxLen as := beq_iff_eq.mp got
  have obtained : (witnesses read (2^rows.length-1) occ as (queue.getD i [])).testBit j = true := by
    have ep := congrArg (fun a : ℕ => a.testBit j) eqBits
    simpa only [Nat.testBit_and, need, Bool.true_and] using ep
  obtain ⟨q,_,hq⟩ := (anyBits_read _ _ _).mp obtained
  change (match read q with
    | none => 0
    | some row => allBits (2^rows.length-1) occ (row.filter (fun l => !(as.contains l)))).testBit j = true at hq
  cases hqarr : read q with
  | none => rw [hqarr] at hq; simp at hq
  | some r =>
    refine ⟨r,hRead _ _ hqarr,?_⟩
    rw [codes_of]
    intro l hl
    have hm := List.mem_toFinset.mp hl
    simp only [List.mem_toFinset,join,List.mem_dedup,List.mem_append]
    by_cases ha' : l ∈ as
    · exact Or.inl ha'
    · apply Or.inr
      have hq' : (allBits (2^rows.length-1) occ (r.filter (fun v => !(as.contains v)))).testBit j = true := by
        simpa only [hqarr] using hq
      have got := (allBits_read _ _ _ _).mp hq'
      exact (readLit _).mp (got.2 l (List.mem_filter.mpr ⟨hm,by simpa using ha'⟩))

def baseHintsCheck (F : Rows) (read : ℕ → Option (List ℕ)) (hints : Array ℕ) : Bool :=
  (List.range F.length).all (fun i => match read (hints[i]?.getD 0) with
    | none => false
    | some row => row.all (F.getD i []).contains)

lemma baseHints_sound {F db : Rows} {read : ℕ → Option (List ℕ)} {hints : Array ℕ}
    (hRead : ∀ i r, read i = some r → r ∈ db) (h : baseHintsCheck F read hints = true)
    (C : List ℕ) (hc : C ∈ F) : invariant db (ofCodes C) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
  have e : F.getD i [] = C := (List.getD_eq_getElem _ _ hi).trans he
  have tr := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  cases eq : read (hints[i]?.getD 0) with
  | none =>
    change (match read (hints[i]?.getD 0) with
      | none => false
      | some r => r.all (F.getD i []).contains) = true at tr
    rw [eq] at tr
    cases tr
  | some r =>
    refine ⟨r,hRead _ _ eq,?_⟩
    rw [codes_of]
    intro l hl
    change (match read (hints[i]?.getD 0) with
      | none => false
      | some r => r.all (F.getD i []).contains) = true at tr
    rw [eq, e] at tr
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp tr l (List.mem_toFinset.mp hl)))

theorem no_derivation_mask (F : Rows) (w n maxLen slots digit block count : ℕ) (data : List ℕ)
    (hShape : basisShape (collectRows (packedGet slots digit block count data) count) n maxLen = true)
    (hints : Array ℕ) (hBase : baseHintsCheck F (packedGet slots digit block count data) hints = true)
    (P : ℕ → Rows)
    (hClosed : ∀ x < n, bitClosureAt (packedGet slots digit block count data)
      (collectRows (packedGet slots digit block count data) count) w maxLen (P x) x = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  let read := packedGet slots digit block count data
  let db := collectRows read count
  have hRead (i : ℕ) (r : List ℕ) (h : read i = some r) : r ∈ db := by
    have hi : i < count := by
      by_contra hn
      simp only [read,packedGet,ite_eq_right hn] at h
      cases h
    exact collectRows_mem hi h
  have hDup (r : List ℕ) (hr : r ∈ db) : r.Nodup := by
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hr
    simp only [read,packedGet,ite_eq_left (List.mem_range.mp hi),Option.some.injEq] at h
    rw [← h]
    exact List.nodup_dedup _
  apply no_derivation_of F w n maxLen db hShape hDup (baseHints_sound hRead hBase)
  intro x hx A B ha hb aN bN _ bound ap bn cl wd
  exact bitClosure_sound hRead (hClosed x hx) ha hb aN bN bound ap bn cl wd


-- Identifying variables cannot increase the width of a refutation.

def projectClause (f : ℕ → ℕ) (C : Clause) : Clause :=
  C.image (fun l => (f l.1, l.2))

lemma clean_mono {A B : Clause} (h : A ⊆ B) (hc : clean B) : clean A := by
  rintro ⟨v,p,q⟩
  exact hc ⟨v,h p,h q⟩

lemma derive_seed {F : List Clause} {w : ℕ} {A : Clause} (h : A ∈ F) : derive F w A := by
  intro R init _
  exact init A h

lemma derive_step {F : List Clause} {w x : ℕ} {A B : Clause} (a : derive F w A) (b : derive F w B)
    (pa : (x,true) ∈ A) (pb : (x,false) ∈ B)
    (hc : clean (resolvent A B x)) (hw : (resolvent A B x).card ≤ w) :
    derive F w (resolvent A B x) := by
  intro R init close
  exact close A B x (a R init close) (b R init close) pa pb hc hw

lemma project_erase_insert (f : ℕ → ℕ) (C : Clause) (x : ℕ) (b : Bool) :
    projectClause f C ⊆ insert (f x,b) (projectClause f (C.erase (x,b))) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  by_cases h : a = (x,b)
  · subst a
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,ha⟩))

lemma image_mono {f : ℕ → ℕ} {A B : Clause} (h : A ⊆ B) : projectClause f A ⊆ projectClause f B := by
  intro l hl
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
  exact Finset.mem_image_of_mem _ (h hk)

lemma project_resolvent (f : ℕ → ℕ) (A B : Clause) (x : ℕ) :
    projectClause f (resolvent A B x) =
      projectClause f (A.erase (x,true)) ∪ projectClause f (B.erase (x,false)) := by
  exact Finset.image_union _ _

lemma projected_clean_insert (C : Clause) (v : ℕ) (b : Bool)
    (h : clean C) (hb : (v,!b) ∉ C) : clean (insert (v,b) C) := by
  rintro ⟨y,p,q⟩
  rcases Finset.mem_insert.mp p with ep|hp <;> rcases Finset.mem_insert.mp q with eq|hq
  · cases b <;> simp_all
  · have e := congrArg Prod.fst ep
    cases b
    · have en := congrArg Prod.snd ep
      simp at en
    · have en : y = v := e
      subst y
      exact hb hq
  · have e := congrArg Prod.fst eq
    cases b
    · have en : y = v := e
      subst y
      exact hb hp
    · have en := congrArg Prod.snd eq
      simp at en
  · exact h ⟨y,hp,hq⟩

theorem project_lower (F G : List Clause) (f : ℕ → ℕ) (w : ℕ)
    (base : ∀ C ∈ F, clean (projectClause f C) → ∃ D ∈ G, D ⊆ projectClause f C)
    (non : ¬ derive G w ∅) : ¬ derive F w ∅ := by
  intro d
  let R (C : Clause) : Prop := clean (projectClause f C) →
    ∃ D : Clause, derive G w D ∧ D ⊆ projectClause f C
  have init (C : Clause) (hC : C ∈ F) : R C := by
    intro hc
    obtain ⟨D, hd, hs⟩ := base C hC hc
    exact ⟨D,derive_seed hd,hs⟩
  have closed (A B : Clause) (x : ℕ) (a : R A) (b : R B)
      (_ : (x,true) ∈ A) (_ : (x,false) ∈ B)
      (_ : clean (resolvent A B x)) (hw : (resolvent A B x).card ≤ w) :
      R (resolvent A B x) := by
    intro cleanS
    let S := projectClause f (resolvent A B x)
    have ma : projectClause f A ⊆ insert (f x,true) S := by
      intro l hl
      rcases Finset.mem_insert.mp (project_erase_insert f A x true hl) with he|h
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem (by
          change l ∈ projectClause f (resolvent A B x)
          rw [project_resolvent]
          exact Finset.mem_union_left _ h)
    have mb : projectClause f B ⊆ insert (f x,false) S := by
      intro l hl
      rcases Finset.mem_insert.mp (project_erase_insert f B x false hl) with he|h
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem (by
          change l ∈ projectClause f (resolvent A B x)
          rw [project_resolvent]
          exact Finset.mem_union_right _ h)
    by_cases hp : (f x,true) ∈ S
    · have sb : projectClause f A ⊆ S := fun l h => by
        have e : insert (f x,true) S = S := Finset.insert_eq_of_mem hp
        exact e ▸ ma h
      obtain ⟨Q,hq,hQ⟩ := a (clean_mono sb cleanS)
      exact ⟨Q,hq,hQ.trans sb⟩
    · by_cases hn : (f x,false) ∈ S
      · have sb : projectClause f B ⊆ S := fun l h => by
          have e : insert (f x,false) S = S := Finset.insert_eq_of_mem hn
          exact e ▸ mb h
        obtain ⟨Q,hq,hQ⟩ := b (clean_mono sb cleanS)
        exact ⟨Q,hq,hQ.trans sb⟩
      · obtain ⟨P,hpD,Psub⟩ := a (clean_mono ma (projected_clean_insert S (f x) true cleanS hn))
        obtain ⟨Q,hqD,Qsub⟩ := b (clean_mono mb (projected_clean_insert S (f x) false cleanS hp))
        have ps : P ⊆ insert (f x,true) S := Psub.trans ma
        have qs : Q ⊆ insert (f x,false) S := Qsub.trans mb
        have left : P.erase (f x,true) ⊆ S := by
          intro l hl
          exact (Finset.mem_insert.mp (ps (Finset.mem_of_mem_erase hl))).resolve_left
            (Finset.ne_of_mem_erase hl)
        have right : Q.erase (f x,false) ⊆ S := by
          intro l hl
          exact (Finset.mem_insert.mp (qs (Finset.mem_of_mem_erase hl))).resolve_left
            (Finset.ne_of_mem_erase hl)
        by_cases px : (f x,true) ∈ P
        · by_cases nx : (f x,false) ∈ Q
          · have sub : resolvent P Q (f x) ⊆ S := Finset.union_subset left right
            have hWidth : (resolvent P Q (f x)).card ≤ w :=
              (Finset.card_le_card sub).trans (Finset.card_image_le.trans hw)
            exact ⟨_,derive_step hpD hqD px nx (clean_mono sub cleanS) hWidth,sub⟩
          · exact ⟨Q,hqD,fun l hl => right (Finset.mem_erase.mpr ⟨fun e => nx (e ▸ hl),hl⟩)⟩
        · exact ⟨P,hpD,fun l hl => left (Finset.mem_erase.mpr ⟨fun e => px (e ▸ hl),hl⟩)⟩
  obtain ⟨Q,hq,hs⟩ := d R init closed (by simp [projectClause,clean])
  have eq : Q = ∅ := by simpa [projectClause] using hs
  exact non (eq ▸ hq)

def projectionCheck (F G : List Clause) (f : ℕ → ℕ) : Bool :=
  F.all fun C =>
    let E := projectClause f C
    decide (∃ l ∈ E, (l.1,!l.2) ∈ E) || G.any (fun D => decide (D ⊆ E))

lemma projection_sound {F G : List Clause} {f : ℕ → ℕ}
    (h : projectionCheck F G f = true) (C : Clause) (hc : C ∈ F)
    (hClean : clean (projectClause f C)) :
    ∃ D ∈ G, D ⊆ projectClause f C := by
  have test := List.all_eq_true.mp h C hc
  rcases Bool.or_eq_true_iff.mp test with bad|good
  · obtain ⟨l,hl,hr⟩ := of_decide_eq_true bad
    obtain ⟨v,b⟩ := l
    cases b
    · exact (hClean ⟨v,hr,hl⟩).elim
    · exact (hClean ⟨v,hl,hr⟩).elim
  · obtain ⟨D,hD,hs⟩ := List.any_eq_true.mp good
    exact ⟨D,hD,of_decide_eq_true hs⟩


inductive RowIndex where
  | block (rs : Rows)
  | fork (leftSize : ℕ) (left right : RowIndex)

def RowIndex.rows : RowIndex → Rows
  | .block rs => rs
  | .fork _ l r => l.rows ++ r.rows

def RowIndex.get : RowIndex → ℕ → Option (List ℕ)
  | .block rs, i =>
    if i < rs.length then some (rs.getD i []) else none
  | .fork k l r, i => if i < k then l.get i else r.get (i-k)

def packWords (stride : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: bs => a + 2^stride * packWords stride bs

lemma readWords (stride : ℕ) (words : List ℕ)
    (ok : ∀ a ∈ words, a < 2^stride) (k : ℕ) :
    getBits (stride, packWords stride words) k = words.getD k 0 := by
  induction words generalizing k with
  | nil => simp [getBits, packWords]
  | cons a tail ih =>
    have ha := ok a List.mem_cons_self
    have ht (b : ℕ) (hb : b ∈ tail) : b < 2^stride :=
      ok b (List.mem_cons_of_mem _ hb)
    cases k with
    | zero =>
      change (a + 2^stride * packWords stride tail) / 2^(stride*0) % 2^stride = a
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ k =>
      have exp : stride*(k+1) = stride + stride*k := by simp [Nat.mul_add, Nat.add_comm]
      have div : (a + 2^stride * packWords stride tail) / 2^stride =
          packWords stride tail := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
      change (a + 2^stride * packWords stride tail) / 2^(stride*(k+1)) % 2^stride =
        tail.getD k 0
      rw [exp, Nat.pow_add, ← Nat.div_div_eq_div_mul, div]
      exact ih ht k

def closureUsingWords (read : ℕ → Option (List ℕ)) (w maxLen full : ℕ)
    (left queue : Rows) (words : List ℕ) : Bool :=
  checkPairs (fun row choices =>
    let get := fun j => words.getD j 0
    let occ := fun l => get (maxLen+1+l)
    let need := eligibleBits get occ w maxLen row
    let available := witnesses read full occ row choices
    (need &&& available) == need) left queue

lemma closureFromWords {read : ℕ → Option (List ℕ)} {w maxLen full stride : ℕ}
    {left queue : Rows} (words : List ℕ)
    (ok : words.all (fun a => decide (a < 2^stride)) = true)
    (checked : closureUsingWords read w maxLen full left queue words = true) :
    bitClosureFrom read w maxLen full left queue (stride, packWords stride words) = true := by
  have hr : getBits (stride, packWords stride words) = fun j => words.getD j 0 :=
    funext (readWords stride words (fun a ha => of_decide_eq_true (List.all_eq_true.mp ok a ha)))
  unfold bitClosureFrom
  rw [hr]
  exact checked

def forceWord {α : Sort u} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) (fun p => f (p+1))

lemma forceWord_eq {α : Sort u} (n : ℕ) (f : ℕ → α) : forceWord n f = f n := by
  cases n <;> rfl

def columnOf (bound key : ℕ) : Rows → ℕ
  | [] => 0
  | r :: rs => Nat.bit ((rowKeys bound r).contains key) (columnOf bound key rs)

lemma columnOf_read (bound key : ℕ) (rs : Rows) (j : ℕ) :
    (columnOf bound key rs).testBit j =
      (rs[j]?.map (fun r => (rowKeys bound r).contains key)).getD false := by
  induction rs generalizing j with
  | nil => simp [columnOf]
  | cons r rs ih =>
    cases j with
    | zero => simp [columnOf]
    | succ j => simpa [columnOf, Nat.testBit_bit_succ] using ih j

lemma columnOf_eq_context (bound key : ℕ) (rs : Rows) :
    columnOf bound key rs = getBits (bitsContext bound rs) key := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < rs.length
  · apply Bool.eq_iff_iff.mpr
    rw [columnOf_read, context_read _ _ _ _ hj, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, List.contains_iff_mem, List.getD_eq_getElem _ _ hj]
  · rw [columnOf_read, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    symm
    apply Nat.testBit_eq_false_of_lt
    have h : getBits (bitsContext bound rs) key < 2^rs.length :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))

def columnsMatch (bound : ℕ) (rs : Rows) : ℕ → List ℕ → Bool
  | first, [] =>
    rs.all (fun r => (rowKeys bound r).all (fun k => k < first))
  | first, word :: words =>
    (columnOf bound first rs == word) && columnsMatch bound rs (first+1) words

lemma columnsMatch_read {bound : ℕ} {rs : Rows} {first : ℕ} {words : List ℕ}
    (h : columnsMatch bound rs first words = true) (i : ℕ) :
    columnOf bound (first+i) rs = words.getD i 0 := by
  induction words generalizing first i with
  | nil =>
    have bounded : ∀ r ∈ rs, ∀ k ∈ rowKeys bound r, k < first := by
      simpa only [columnsMatch, List.all_eq_true, decide_eq_true_eq] using h
    change columnOf bound (first+i) rs = 0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [columnOf_read]
    cases e : rs[j]? with
    | none => simp
    | some r =>
      have mem : r ∈ rs := List.mem_of_getElem? e
      have notHere : first+i ∉ rowKeys bound r := by
        intro hx
        have := bounded r mem _ hx
        omega
      simpa [notHere]
  | cons word words ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using (beq_iff_eq.mp a)
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih b i

def closureUsingColumns (read : ℕ → Option (List ℕ)) (w maxLen full : ℕ)
    (left queue : Rows) (words : List ℕ) : Bool :=
  checkPairs (fun row choices =>
    let get := fun j => words.getD j 0
    let occ := fun l => get (maxLen+1+l)
    forceWord (narrowBits get occ w maxLen row) fun narrow =>
    forceWord (narrow ^^^ (narrow &&& anyBits (fun l => occ (codeFlip l)) row)) fun need =>
      if need = 0 then true else
        (need &&& witnesses read full occ row choices) == need) left queue

lemma closureUsingColumns_eq (read : ℕ → Option (List ℕ)) (w maxLen full : ℕ)
    (left queue : Rows) (words : List ℕ) :
    closureUsingColumns read w maxLen full left queue words =
      closureUsingWords read w maxLen full left queue words := by
  unfold closureUsingColumns closureUsingWords
  congr 1
  funext row choices
  simp only [forceWord_eq, eligibleBits]
  split
  · rename_i h
    simp only [h, Nat.zero_and, beq_self_eq_true]
  · rfl

lemma closureFromColumns {read : ℕ → Option (List ℕ)} {db queue : Rows}
    {w maxLen x stride : ℕ} (words : List ℕ)
    (hlen : (negRows db x).length = stride)
    (hcols : columnsMatch maxLen (negRows db x) 0 words = true)
    (hcheck : closureUsingColumns read w maxLen (2^stride-1) (posRows db x) queue words = true) :
    bitClosureAt read db w maxLen queue x = true := by
  have ext : getBits (bitsContext maxLen (negRows db x)) = fun j => words.getD j 0 := by
    funext j
    rw [← columnOf_eq_context]
    simpa only [Nat.zero_add] using columnsMatch_read hcols j
  change bitClosureFrom read w maxLen (2^(negRows db x).length-1)
    (posRows db x) queue (bitsContext maxLen (negRows db x)) = true
  rw [hlen]
  unfold bitClosureFrom
  rw [ext]
  rw [closureUsingColumns_eq] at hcheck
  exact hcheck

lemma closureFromGivenRows {read : ℕ → Option (List ℕ)} {db queue : Rows}
    {w maxLen x stride : ℕ} (rows : Rows) (words : List ℕ)
    (hright : negRows db x = rows) (hlen : rows.length = stride)
    (hcols : columnsMatch maxLen rows 0 words = true)
    (hcheck : closureUsingColumns read w maxLen (2^stride-1) (posRows db x) queue words = true) :
    bitClosureAt read db w maxLen queue x = true := by
  apply closureFromColumns words ((congrArg List.length hright).trans hlen) _ hcheck
  simpa only [hright] using hcols

lemma RowIndex.sound (tree : RowIndex) (i : ℕ) (r : List ℕ)
    (h : tree.get i = some r) : r ∈ tree.rows := by
  induction tree generalizing i with
  | block rs =>
    by_cases hi : i < rs.length
    · simp only [RowIndex.get, if_pos hi, Option.some.injEq] at h
      rw [RowIndex.rows, ← h]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · simp [RowIndex.get, hi] at h
  | fork k l r' ihl ihr =>
    simp only [RowIndex.get] at h
    rw [RowIndex.rows, List.mem_append]
    split at h
    · exact Or.inl (ihl i h)
    · exact Or.inr (ihr (i-k) h)

theorem no_derivation_index (F : Rows) (w n maxLen : ℕ) (data : RowIndex)
    (hShape : basisShape data.rows n maxLen = true)
    (hNodup : data.rows.all (fun r => decide r.Nodup) = true)
    (hints : Array ℕ) (hBase : baseHintsCheck F data.get hints = true)
    (P : ℕ → Rows) (hClosed : ∀ x < n,
      bitClosureAt data.get data.rows w maxLen (P x) x = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  have hn (r : List ℕ) (hr : r ∈ data.rows) : r.Nodup :=
    of_decide_eq_true (List.all_eq_true.mp hNodup r hr)
  apply no_derivation_of F w n maxLen data.rows hShape hn (baseHints_sound data.sound hBase)
  intro x hx A B ha hb aN bN _ bound ap bn cl wd
  exact bitClosure_sound data.sound (hClosed x hx) ha hb aN bN bound ap bn cl wd

def formulaZip (N : List (List ℕ)) (s t : ℕ) : List Clause :=
  ([{(s,true)}, {(t,false)}] : List Clause) ++
    N.zipIdx.map (fun p => insert (p.2,false) (p.1.toFinset.image fun y => (y,true))) ++
    N.zipIdx.map (fun p => insert (p.2,true) (p.1.toFinset.image fun y => (y,false)))

lemma formulaZip_eq (N : List (List ℕ)) (s t : ℕ) : formulaZip N s t = formula N s t := by
  have zipMap (g : ℕ → List ℕ → Clause) :
      N.zipIdx.map (fun p => g p.2 p.1) =
        (List.range N.length).map (fun i => g i (N.getD i [])) := by
    apply List.ext_getElem
    · simp
    · intro i li ri
      have hi : i < N.length := by simpa using ri
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        List.getElem_range, List.getD_eq_getElem _ _ hi]
  unfold formulaZip formula
  rw [zipMap (fun i r => insert (i,false) (r.toFinset.image fun y => (y,true))),
    zipMap (fun i r => insert (i,true) (r.toFinset.image fun y => (y,false)))]

def projectionHintOne (G : List Clause) (f : ℕ → ℕ) (C : Clause) (j : ℕ) : Bool :=
  let E := projectClause f C
  if j < G.length then decide (G.getD j ∅ ⊆ E)
  else decide (∃ l ∈ E, (l.1,!l.2) ∈ E)

def projectionHintCheck (G : List Clause) (f : ℕ → ℕ) : List Clause → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | C :: F, j :: hs => projectionHintOne G f C j && projectionHintCheck G f F hs

lemma projectionHint_sound {F G : List Clause} {f : ℕ → ℕ} {hints : List ℕ}
    (h : projectionHintCheck G f F hints = true) (C : Clause) (hc : C ∈ F)
    (cleanC : clean (projectClause f C)) :
    ∃ D ∈ G, D ⊆ projectClause f C := by
  induction F generalizing hints with
  | nil => simp at hc
  | cons A F ih =>
    cases hints with
    | nil => simp [projectionHintCheck] at h
    | cons j hs =>
      obtain ⟨hit, tail⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl | hC
      · unfold projectionHintOne at hit
        by_cases hj : j < G.length
        · rw [if_pos hj] at hit
          exact ⟨G.getD j ∅, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj,
            of_decide_eq_true hit⟩
        · rw [if_neg hj] at hit
          obtain ⟨⟨v,b⟩,h1,h2⟩ := of_decide_eq_true hit
          cases b
          · exact (cleanC ⟨v,h2,h1⟩).elim
          · exact (cleanC ⟨v,h1,h2⟩).elim
      · exact ih tail hC


inductive GroupPages where
  | page (size value : ℕ)
  | pair (leftSize : ℕ) (left right : GroupPages)

def digitsRow (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, word =>
    if word = 0 then [] else
      let d := word % radix
      if d = 0 then digitsRow radix k (word / radix)
      else (d-1) :: digitsRow radix k (word / radix)

def GroupPages.rows (slots digit : ℕ) : GroupPages → Rows
  | .page n word =>
    (List.range n).map fun i =>
      digitsRow (2^digit) slots (word / 2^(digit*slots*i) % 2^(digit*slots))
  | .pair _ left right => left.rows slots digit ++ right.rows slots digit

def GroupPages.read (slots digit : ℕ) : GroupPages → ℕ → Option (List ℕ)
  | .page n word, i =>
    if i < n then some (digitsRow (2^digit) slots (word / 2^(digit*slots*i) % 2^(digit*slots)))
    else none
  | .pair k left right, i =>
    if i < k then left.read slots digit i else right.read slots digit (i-k)

lemma GroupPages.read_mem (p : GroupPages) {slots digit i : ℕ} {a : List ℕ}
    (h : p.read slots digit i = some a) : a ∈ p.rows slots digit := by
  induction p generalizing i with
  | page n word =>
    by_cases hi : i < n
    · simp only [GroupPages.read, if_pos hi, Option.some.injEq] at h
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h⟩
    · simp [GroupPages.read, hi] at h
  | pair k left right ihL ihR =>
    rw [GroupPages.read] at h
    change a ∈ left.rows slots digit ++ right.rows slots digit
    split at h
    · exact List.mem_append_left _ (ihL h)
    · exact List.mem_append_right _ (ihR h)

def smallWindow (sz occ : ℕ → ℕ) (w bound : ℕ) (as : List ℕ) : ℕ :=
  if w = 4 ∧ bound = 4 then
    match as with
    | [] => sz 0 ||| sz 1 ||| sz 2 ||| sz 3 ||| sz 4
    | [a] => sz 0 ||| sz 1 ||| sz 2 ||| sz 3 ||| (sz 4 &&& occ a)
    | [a,b] =>
      sz 0 ||| sz 1 ||| sz 2 ||| (sz 3 &&& (occ a ||| occ b)) |||
        (sz 4 &&& occ a &&& occ b)
    | [a,b,c] =>
      sz 0 ||| sz 1 ||| (sz 2 &&& (occ a ||| occ b ||| occ c)) |||
        (sz 3 &&& ((occ a &&& occ b) ||| (occ a &&& occ c) ||| (occ b &&& occ c))) |||
        (sz 4 &&& occ a &&& occ b &&& occ c)
    | _ => narrowBits sz occ w bound as
  else narrowBits sz occ w bound as

lemma smallWindow_eq (sz occ : ℕ → ℕ) (w bound : ℕ) (as : List ℕ) :
    smallWindow sz occ w bound as = narrowBits sz occ w bound as := by
  by_cases h : w = 4 ∧ bound = 4
  · obtain ⟨rfl,rfl⟩ := h
    have ranges : List.range 5 = [0,1,2,3,4] := by decide
    apply Nat.eq_of_testBit_eq
    intro i
    cases as with
    | nil =>
      simp [smallWindow, narrowBits, ranges, anyBits, allBits, Nat.testBit_or, Bool.or_assoc]
    | cons a as =>
      cases as with
      | nil =>
        simp [smallWindow, narrowBits, ranges, anyBits, allBits, List.sublistsLen,
          List.sublistsLenAux, Nat.testBit_or, Nat.testBit_and, Bool.or_assoc]
        <;> ac_rfl
      | cons b as =>
        cases as with
        | nil =>
          simp [smallWindow, narrowBits, ranges, anyBits, allBits, List.sublistsLen,
            List.sublistsLenAux, Nat.testBit_or, Nat.testBit_and, Bool.or_assoc,
            Bool.and_assoc, Bool.and_or_distrib_left, Bool.or_comm]
          <;> ac_rfl
        | cons c as =>
          cases as with
          | nil =>
            simp [smallWindow, narrowBits, ranges, anyBits, allBits, List.sublistsLen,
              List.sublistsLenAux, Nat.testBit_or, Nat.testBit_and, Bool.or_assoc,
              Bool.and_assoc, Bool.and_or_distrib_left, Bool.or_comm, Bool.or_left_comm]
            <;> ac_rfl
          | cons d as => simp [smallWindow]
  · simp [smallWindow,h]

def groupCandidate (get occ : ℕ → ℕ) (w bound : ℕ) (as : List ℕ) : ℕ :=
  forceWord (smallWindow get occ w bound as) fun window =>
    window ^^^ (window &&& anyBits (fun l => occ (codeFlip l)) as)

lemma groupCandidate_eq (get occ : ℕ → ℕ) (w bound : ℕ) (as : List ℕ) :
    groupCandidate get occ w bound as = eligibleBits get occ w bound as := by
  simp only [groupCandidate, forceWord_eq, smallWindow_eq, eligibleBits]

def coveredBy (read : ℕ → Option (List ℕ)) (full : ℕ) (occ : ℕ → ℕ)
    (a : List ℕ) (j : ℕ) : ℕ :=
  match read j with
  | none => 0
  | some r => allBits full occ (r.filter fun v => !a.contains v)

-- Each step eliminates every remaining partner covered by the selected basis row.
def eraseGroups (cover : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], need => need == 0
  | j :: js, need =>
    forceWord need fun left =>
      if left = 0 then true else
        eraseGroups cover js (left ^^^ (left &&& cover j))

lemma eraseGroups_sound {cover : ℕ → ℕ} {js : List ℕ} {need i : ℕ}
    (h : eraseGroups cover js need = true) (hi : need.testBit i = true) :
    (anyBits cover js).testBit i = true := by
  induction js generalizing need with
  | nil =>
    have hz : need = 0 := beq_iff_eq.mp h
    simp [hz] at hi
  | cons j js ih =>
    have hn : need ≠ 0 := by rintro rfl; simp at hi
    simp only [eraseGroups, forceWord_eq, if_neg hn] at h
    cases hj : (cover j).testBit i with
    | false =>
      have hn' : (need ^^^ (need &&& cover j)).testBit i = true := by
        simp [Nat.testBit_xor,Nat.testBit_and,hi,hj]
      simp [anyBits, Nat.testBit_or, hj, ih h hn']
    | true => simp [anyBits, Nat.testBit_or, hj]

lemma columnCoverage {read : ℕ → Option (List ℕ)} {full need : ℕ}
    {occ : ℕ → ℕ} {a js : List ℕ}
    (h : eraseGroups (coveredBy read full occ a) js need = true) :
    ((need &&& witnesses read full occ a js) == need) = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hi : need.testBit i
  · rfl
  · change (anyBits (coveredBy read full occ a) js).testBit i = true
    exact eraseGroups_sound h hi

lemma pairChecker_mono {f g : List ℕ → List ℕ → Bool}
    (h : ∀ a q, f a q = true → g a q = true) {as tape : Rows}
    (yes : checkPairs f as tape = true) : checkPairs g as tape = true := by
  induction as generalizing tape with
  | nil => rfl
  | cons a as ih =>
    cases tape <;>
      simp only [checkPairs, Bool.and_eq_true_iff] at yes ⊢ <;>
      exact ⟨h _ _ yes.1, ih yes.2⟩

def groupClosure (read : ℕ → Option (List ℕ)) (w bound full : ℕ)
    (left tape : Rows) (words : List ℕ) : Bool :=
  checkPairs (fun a js =>
    let get := fun j => words.getD j 0
    let occ := fun l => get (bound+1+l)
    eraseGroups (coveredBy read full occ a) js (groupCandidate get occ w bound a)) left tape

lemma groupClosure_sound {read : ℕ → Option (List ℕ)} {db tape : Rows}
    {w bound x stride : ℕ} (right : Rows) (words : List ℕ)
    (same : negRows db x = right) (hlen : right.length = stride)
    (cols : columnsMatch bound right 0 words = true)
    (run : groupClosure read w bound (2^stride-1) (posRows db x) tape words = true) :
    bitClosureAt read db w bound tape x = true := by
  apply closureFromGivenRows right words same hlen cols
  rw [closureUsingColumns_eq]
  unfold closureUsingWords
  apply pairChecker_mono _ run
  intro a js yes
  simp only [groupCandidate_eq] at yes
  exact columnCoverage yes

theorem no_derivation_groups (F : Rows) (w n bound slots digit : ℕ) (data : GroupPages)
    (hShape : basisShape (data.rows slots digit) n bound = true)
    (hNodup : (data.rows slots digit).all (fun r => decide r.Nodup) = true)
    (hints : Array ℕ) (hBase : baseHintsCheck F (data.read slots digit) hints = true)
    (P : ℕ → Rows) (hClosed : ∀ x < n,
      bitClosureAt (data.read slots digit) (data.rows slots digit) w bound (P x) x = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  refine no_derivation_of F w n bound (data.rows slots digit) hShape ?_
    (baseHints_sound (fun _ _ h => data.read_mem h) hBase) ?_
  · exact fun r hr => of_decide_eq_true (List.all_eq_true.mp hNodup r hr)
  · intro x hx A B ha hb aN bN _ len ap bn cl wd
    exact bitClosure_sound (fun _ _ h => data.read_mem h) (hClosed x hx) ha hb aN bN len ap bn cl wd


set_option maxRecDepth 12000 in
def negativeBasePart0 : Rows := [
  [0], [3], [0, 5, 11], [1, 4, 10], [2, 5, 11], [3, 4, 10], [4, 7, 13], [5, 6, 12],
  [6, 9, 17], [7, 8, 16], [8, 11, 29], [8, 17, 26], [9, 10, 28], [9, 16, 27], [10, 13, 35], [10, 31, 32],
  [11, 12, 34], [11, 30, 33], [12, 15, 19], [13, 14, 18], [14, 17, 23], [14, 21, 22], [15, 16, 22], [15, 20, 23],
  [16, 25, 26], [17, 24, 27], [18, 21, 37], [18, 35, 50], [19, 20, 36], [19, 34, 51], [20, 39, 40], [21, 38, 41],
  [22, 25, 41], [23, 24, 40], [24, 43, 44], [25, 42, 45], [26, 29, 45], [27, 28, 44], [28, 31, 49], [28, 47, 48],
  [29, 30, 48], [29, 46, 49], [32, 35, 51], [33, 34, 50], [36, 39, 55], [36, 51, 54], [37, 38, 54], [37, 50, 55],
  [40, 43, 55], [41, 42, 54], [44, 47, 55], [45, 46, 54], [46, 52, 55], [47, 53, 54], [48, 51, 53], [49, 50, 52],
  [50, 53, 54], [51, 52, 55]
]

def negativeBase : Rows := negativeBasePart0

set_option maxRecDepth 12000 in
def negativeImagePart0 : List ℕ := [
  0, 1, 58, 58, 5, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 3, 58,
  7, 58, 58, 58, 9, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 16, 58, 19, 58, 22, 58,
  11, 58, 12, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 27, 58,
  28, 21, 33, 24, 37, 58, 40, 15,
  43, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart1 : List ℕ := [
  58, 58, 45, 58, 46, 30, 49, 34,
  51, 39, 55, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 52, 58, 56,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  4, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart2 : List ℕ := [
  58, 58, 2, 58, 6, 58, 58, 58,
  8, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 14, 58,
  18, 58, 20, 58, 13, 58, 10, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 29, 58, 26, 23, 32, 25,
  36, 58, 38, 17, 42, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 47, 58,
  44, 31, 48, 35, 50, 41, 54, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart3 : List ℕ := [
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 53, 58, 57, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58
]

def negativeImage : List ℕ := negativeImagePart0 ++ negativeImagePart1 ++ negativeImagePart2 ++ negativeImagePart3

def negativeRename (v : ℕ) : ℕ := (0xdef7bdef7bdef5adef7bdef7bdef7bdef7bdef5adef7bdef7bce739ce739ce738bdab49ca598c6318c6318c1ee7358b52531294a5294a5294a422107398c50000000000014a420c63188400000000000014a5294a528420 / 2^(5*v)) % 2^5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem negativeProject : projectionHintCheck (negativeBase.map ofCodes) negativeRename
    (formulaZip (ring 7 20) 0 1) negativeImage = true := by decide +kernel

def basisPage0 : GroupPages := .page 16 0x2180602438601d2860241c600d1c60227c502334501e24502320500e205000df6000e350003060002c5000004000001
def basisPage1 : GroupPages := .page 16 0x1a44802438802330800e30801b24801924801124801b68701b4870194870233470242c700d2c701c28701a287012287
def basisPage2 : GroupPages := .page 16 0x133ce01440d0227cc02334c02180b02438b01c64a01c44a01a44a01d2ca01b68901b48901948901e30901c64801c448
def basisPage3 : GroupPages := .page 16 0x3485402555403391303389302485302659301c65201855201b69101759101855001745001545001758f01848f01648f
def basisPage4 : GroupPages := .page 16 0x32bde0317de02f7de031c1d03281d03081d02d75c02e79b02eada02db1902965802a69702a9d6029a150348d4023894
def basisPage5 : GroupPages := .page 16 0x359e60339e60319e6037d25035d25037ca5035ca5034c65038a25036a25034a25032a250338e2034921032be0031c1f
def basisPage6 : GroupPages := .page 16 0x38ce8036ce8033ca8038c68036c68037d27035d27037ca7035ca7034c67038ce6036ce6033ca6038c66036c660379e6
def basisPage7 : GroupPages := .page 16 0x79a1c5b521c5ad21c57921c5037cf2035cf2038d31036d31037bee035bee038c2d036c2d037aea035aea038b29036b29
def basisPage8 : GroupPages := .page 16 0xcd32058532057d3205cd02058502057d0205510205b49205ac9205b6c1c5b9e1c5b1e1c5b5c1c579c1c5b5a1c5ada1c5
def basisPage9 : GroupPages := .page 16 0x70e28568e28548e285c70245b6c245ca2245c22245ca0245c20245b5c245b5a245ada245b52245ad2245d21205d1f205
def basisPage10 : GroupPages := .page 16 0xb52385ad23857923856d2385652385d21345d1f345cd33458533457d3345cd03458503457d03458dc2858da2858d2285
def basisPage11 : GroupPages := .page 16 0x8e23c5d213c5d1f3c5cd33c58d33c58533c57d33c5b6c385b9e385b1e385b5c38579c385b5a385ada38579a3856da385
def basisPage12 : GroupPages := .page 16 0xd1f50591f4c5b63485ae34858de4858db4858d9485b6c445b9e445b1e445b5c44579c445b5a445ada44579a445d233c5
def basisPage13 : GroupPages := .page 16 0xd247c5bab785ba3785b23785ca2745c22745b637058de705b63685ae36858de6858db685b9e645b1e645b5c64579c645
def basisPage14 : GroupPages := .page 16 0xb91206b11206751206ce21c6ce01c6d141c68941c68141c6d0f1c688f1c680f1c64cf1c6b8a1c6b0a1c6b6c8c5caf885
def basisPage15 : GroupPages := .page 16 0xb91286b1128691b2469192469112466cd24664d24644d246bab206b5d206add206b9b20675b206b99206b19206759206
def basisPage16 : GroupPages := .page 16 0x759346719346b91346b11346751346711346691346caf286bab286c61286be1286c5f286bdf286b9b286b99286b19286
def basisPage17 : GroupPages := .page 16 0x814406ce2386ce0386d14386894386814386d0f38688f38680f386bab346b5d346add346b9b34675b346b99346b19346
def basisPage18 : GroupPages := .page 16 0x75b486b99486b19486759486ba4446b2444691d44691c44691a446ce4406ce2406921406ce0406d14406914406894406
def basisPage19 : GroupPages := .page 16 0xba46c691d6c6b5d686add686b9b68675b686ba4646b2464691d64691c6468e0506ce04c6bab486b5d486add486b9b486
def basisPage20 : GroupPages := .page 16 0xa502879d02875d0287550287b8b287b0b28791e24778d247bab906c70846ce3806c61786be1786b6c746b64746ae4746
def basisPage21 : GroupPages := .page 16 0xce02c7d142c78942c78142c7d0f2c788f2c780f2c74cf2c7b6c287a68287b9e287b1e287a58287a562879d62875d6287
def basisPage22 : GroupPages := .page 16 0x792347cd03478503477d0347b6c307b9e307b1e307b5c30779c307b5a307ada30779a307b52307ad2307792307ce22c7
def basisPage23 : GroupPages := .page 16 0xb6c347d21347d1f34789f347b9e347b1e347b5c34779c347b5a347ada34779a347cd33478533477d3347b52347ad2347
def basisPage24 : GroupPages := .page 16 0x657407a95407a154076d5407655407d233c78e23c7d213c7d1f3c789f3c7cd33c78d33c78533c77d33c7a923c7a123c7
def basisPage25 : GroupPages := .page 16 0xaa7487b64487ae448791e487b5d487add487a97487a95487a15487aa7407a5b4079db407a594079d9407a974076d7407
def basisPage26 : GroupPages := .page 16 0x91e687b5d687add687a68647a5b607a5b5879db587a595879d9587a975876d7587657587d1f50789f50791f4c7bab487
def basisPage27 : GroupPages := .page 16 0xb4c248acc248b6c907d247c7ce27c79227c7ba4787b24787b6c747b6470791e707b6c6c7a686c7b1e6c7b64687ae4687
def basisPage28 : GroupPages := .page 16 0xb112c87512c88dd28874e288bab248aa7248b5d248add248a97248a95248a15248615248a8f248a0f24860f24858f248
def basisPage29 : GroupPages := .page 16 0xcd33088533087d3308cd03088503087d0308510308bab2c8b5d2c8add2c8b9b2c875b2c8b992c8b192c87592c8b912c8
def basisPage30 : GroupPages := .page 16 0xb9b38875b388b99388b19388759388d14388894388814388b91388b11388751388d0f38888f38880f388d21308d1f308
def basisPage31 : GroupPages := .page 16 0xa1c3c8a9a3c8a1a3c8a583c87183c86983c8a563c89d63c87163c86963c8bab388ce2388ce0388860388b5d388add388
def basisPage32 : GroupPages := .page 16 0xa58448a564489d6448ce4408ce2408921408ce0408860408d14408914408894408814408a514089d1408a683c8a9c3c8
def basisPage33 : GroupPages := .page 16 0xa1c548a9a548a1a548a585487185486985488e0508ce04c88604c8b6c448a68448ba3448b23448b9e448b1e4488dd448
def basisPage34 : GroupPages := .page 16 0xbab788b63748ae3748bab708aa7708add708ba36c88dd6c8aa7688ba3648b23648b9e648b1e6488dd648a9c5c8a9c548
def basisPage35 : GroupPages := .page 16 0xc20309b5c309b5a309ada309b52309ad230991b2c99192c99112c96cd2c964d2c944d2c9bab8c8ce3808d218088e1808
def basisPage36 : GroupPages := .page 16 0x6d5409655409a923c9a123c991e3898db34979b3498d93497993498d1349791349c70309b6c309ca2309c22309ca0309
def basisPage37 : GroupPages := .page 16 0xb5d489add489a97489a95489a1548991e449aa7409a5b4099db409a594099d9409a974096d7409657409a95409a15409
def basisPage38 : GroupPages := .page 16 0xb1e6c991e6c9b5d689add689a6864991e649a5b609a5b5899db589a595899d9589a975896d7589657589bab489aa7489
def basisPage39 : GroupPages := .page 16 0xc5f2cabdf2cab9b2cab992cab192cab912cab112cac70849ca1809c21809c61789be1789860789b6c749b6c6c9a686c9
def basisPage40 : GroupPages := .page 16 0x75c38a91a38a75a38a91238a75238a8dd34a8dc30a8da30a8d230a70e30a68e30a48e30acaf2cabab2cac612cabe12ca
def basisPage41 : GroupPages := .page 16 0x9d644aa5140a9d140aa683caa9c3caa1c3caa9a3caa1a3caa583ca7183ca6983caa563ca9d63ca7163ca6963ca91c38a
def basisPage42 : GroupPages := .page 16 0xb1e64aa9c5caa9c54aa1c54aa9a54aa1a54aa5854a71854a69854a8dd48ab6c44aa6844ab9e44ab1e44aa5844aa5644a
def basisPage43 : GroupPages := .page 16 0x71134b69134bcaf88ac627cabe27cabab78aca274ac2274a89f74abab70aaa770aadd70a8dd70aaa768a8dd68ab9e64a
def basisPage44 : GroupPages := .page 16 0x81438bd0f38b88f38b80f38bbab34bb5d34badd34bb9b34b75b34bb9934bb1934b75934b71934bb9134bb1134b75134b
def basisPage45 : GroupPages := .page 16 0xb2444b91d44b91c44b91a44bce440bce240b92140bce040bd1440b91440b89440b81440bce238bce038bd1438b89438b
def basisPage46 : GroupPages := .page 16 0x75b68bba464bb2464b91d64b91c64b8e050bce04cbbab48bb5d48badd48bb9b48b75b48bb9948bb1948b75948bba444b
def basisPage47 : GroupPages := .page 16 0xcd034c85034c7d034cbab90bc7084bce380bc6178bbe178bb6c74bb6474bae474bba46cb91d6cbb5d68badd68bb9b68b
def basisPage48 : GroupPages := .page 16 0xb5c38c79c38cb5a38cada38c79a38c6da38cb5238cad238c79238c6d238c65238cd2134cd1f34ccd334c85334c7d334c
def basisPage49 : GroupPages := .page 16 0xb5c44c79c44cb5a44cada44c79a44cd233cc8e23ccd213ccd1f3cccd33cc8d33cc8533cc7d33ccb6c38cb9e38cb1e38c
def basisPage50 : GroupPages := .page 16 0x8de68c8db68cb9e64cb1e64cb5c64c79c64cd1f50c91f4ccb6348cae348c8de48c8db48c8d948cb6c44cb9e44cb1e44c
def basisPage51 : GroupPages := .page 16 0x86040d99840d99640d99140db6c8cccaf88cd247ccbab78cba378cb2378cca274cc2274cb6370c8de70cb6368cae368c
def basisPage52 : GroupPages := .page 16 0xba344db2344db9e44db1e44d8dd44db5c44d8dc44d79c44db5a44dada44d8da44d79a44dce440dce240d92140dce040d
def basisPage53 : GroupPages := .page 16 0x8dd64db5c64d8dc64d79c64d99758d8e050d95750d5d650dce04cd8604cd99848d99648d95448d61448d59448db6c44d
def basisPage54 : GroupPages := .page 16 0x9573ce9553ce9523cebab8cdce380dd2180d8e180dbab78db6374dae374dba36cd8dd6cdba364db2364db9e64db1e64d
def basisPage55 : GroupPages := .page 16 0x91b48e75b48eb9948eb1948e91948e75948e95744e95544e99344e5d344e55344ed233ce8e23ced213ced1f3ce89f3ce
def basisPage56 : GroupPages := .page 16 0xb9b68e91b68e75b68e95854ed1f50e89f50e91f4ce9984ce6154cebab48eb6448eae448e91e48eb5d48eadd48eb9b48e
def basisPage57 : GroupPages := .page 16 0xa1a48f95448fb6c90ed247cece27ce9227ceba478eb2478eb6c74eb6470e91e70eb6468eae468e91e68eb5d68eadd68e
def basisPage58 : GroupPages := .page 16 0xa5b60f6da60fa685cfa1a5cfa5b58f9db58f6da58fa5958f9d958f95750fce04cf8604cfa6848fa9c48fa1c48fa9a48f
def basisPage59 : GroupPages := .page 16 0xa1a550719550d1f51089f5109984d0aa7450a5b4509db450a594509d9450993450d2180fa686cfa9b68fa1b68fa6864f
def basisPage60 : GroupPages := .page 16 0x9db591a595919d9591957511ce27d0aa7710aa7690a5c6509dc650aa76109d9610a9c5d07195d0a9c550a1c550a9a550
def basisPage61 : GroupPages := .page 16 0xb6c751b6471191e711b6c6d1a686d1b1e6d1b64691ae469191e691b5d691add691a68651a5b611a685d1a1a5d1a5b591
def basisPage62 : GroupPages := .page 16 0xba3652b23652b9e652b1e6528dd652aa76129d9612a9c5d2a9c552a1c552a9a552a1a5529984d2b6c911ba4791b24791
def basisPage63 : GroupPages := .page 16 0xde2593d62593c62593b22593aa2593a22593bab8d2bab792b63752ae3752bab712aa7712add712ba36d28dd6d2aa7692
def basisPage64 : GroupPages := .page 16 0xcac593e2a593daa593d2a593caa593aea593e28593da8593d28593ca8593de4593d64593c64593b24593aa4593a24593
def basisPage65 : GroupPages := .page 16 0xa68893de7893d67893c67893de5893d65893c65893a25893df4593d74593df2593d72593d31593e2c593dac593d2c593
def basisPage66 : GroupPages := .page 16 0xde7913d67913c67913de5913d65913c65913a25913e31893db1893deb893d6b893c6b893de9893d69893c69893b29893
def basisPage67 : GroupPages := .page 16 0xde9993d69993ce9993c69993b29993a68993e31913db1913deb913d6b913c6b913de9913d69913c69913b29913a68913
def basisPage68 : GroupPages := .page 16 0xd31ad3df4a53d74a53df2a53d72a53d31a53d2ca53caca53e29a13da9a13d29a13ca9a13deb993d6b993ceb993c6b993
def basisPage69 : GroupPages := .page 16 0xe23554da3554ca3554ae3554a635549e3554e21554da1554ca1554ae1554a615549e1554df4ad3d74ad3df2ad3d72ad3
def basisPage70 : GroupPages := .page 16 0xcf2554e31554db1554deb554d6b554ceb554c6b554de9554d69554ce9554c69554b29554de7554d67554ce7554c67554
def basisPage71 : GroupPages := .page 16 0xdac854cac854e2a854daa854caa854aea854e28854da8854ca8854aa7854e26854da6854ca68549e6854e33554db3554
def basisPage72 : GroupPages := .page 16 0xcac8d4e2a8d4daa8d4caa8d4aea8d4e288d4da88d4ca88d4aa78d4e268d4da68d4ca68d49e68d4df2854d72854e2c854
def basisPage73 : GroupPages := .page 16 0xcea9d4c6a9d4e2c954dac954d2c954cac954e2a954daa954d2a954caa954aea954aa7954df28d4d728d4e2c8d4dac8d4
def basisPage74 : GroupPages := .page 16 0x6da615a1a5d5e33b14db3b14cf2b14e31b14db1b14e33a94db3a94cf2a94e31a94db1a94ceba94c6ba94dea9d4d6a9d4
def basisPage75 : GroupPages := .page 16 0xc67895de5895d65895ce5895c65895a25895e24855da4855ca4855ae4855a648559e4855964855a9b695a1b695a5b615
def basisPage76 : GroupPages := .page 16 0xdb3895cf2895e31895db1895deb895d6b895ceb895c6b895de9895d69895ce9895c69895b29895de7895d67895ce7895
def basisPage77 : GroupPages := .page 16 0xc6b915de9915d69915ce9915c69915b29915de7915d67915ce7915c67915de5915d65915ce5915c65915a25915e33895
def basisPage78 : GroupPages := .page 16 0xceb995c6b995de9995d69995ce9995c69995b29995ae8955e33915db3915cf2915e31915db1915deb915d6b915ceb915
def basisPage79 : GroupPages := .page 16 0xdf2ad5d72ad5d31ad5df4a55d74a55df2a55d72a55d31a55d2ca55caca55deba15d6ba15ceba15c6ba15deb995d6b995
def basisPage80 : GroupPages := .page 16 0xe28856da8856d28856ca8856e26856da6856d26856ca68569e6856a5c6569dc6569d9616a9c5d67195d6df4ad5d74ad5
def basisPage81 : GroupPages := .page 16 0xa238969a3896df4856d74856df2856d72856d31856e2c856dac856d2c856cac856e2a856daa856d2a856caa856aea856
def basisPage82 : GroupPages := .page 16 0xcaa8d6aea8d6e288d6da88d6d288d6ca88d6e268d6da68d6d268d6ca68d69e68d6de3896d63896c63896b23896aa3896
def basisPage83 : GroupPages := .page 16 0xdaa956d2a956caa956aea956df48d6d748d6df28d6d728d6d318d6e2c8d6dac8d6d2c8d6cac8d6e2a8d6daa8d6d2a8d6
def basisPage84 : GroupPages := .page 16 0xdb3a96cf2a96e31a96db1a96ceba96c6ba96e2c9d6dac9d6d2c9d6cac9d6b27996e2c956dac956d2c956cac956e2a956
def basisPage85 : GroupPages := .page 16 0xd6da97c2da97b6ca97e30697db0697e2e697dae697bee697e2c697dac697e33b16db3b16cf2b16e31b16db1b16e33a96
def basisPage86 : GroupPages := .page 16 0xe2ea58daea58beea58baba58def658d6f658ded658d6d658c2d658deb658d6b658e2db17dadb17defa97d6fa97deda97
def basisPage87 : GroupPages := .page 16 0xdefa99d6fa99deda99d6da99c2da99beca59ba4799b24799a68719b6471991e719b1e6d9deead8d6ead8e30a58db0a58
def basisPage88 : GroupPages := .page 16 0xe30adadb0adac2ba9ae30a5adb0a5ae2ea5adaea5abeea5ab6375aae375aadd71aaa76daba36da8dd6dadefb19d6fb19
def basisPage89 : GroupPages := .page 16 0xe3079bdb079be2879bda879bd2779bca779be2679bda679b9e679bd2579bca579be1f79bd9f79bcdf79b9df79b95f79b
def basisPage90 : GroupPages := .page 16 0xe2881bda881bba881bd2781bca781be2681bda681bba681b9e681bd2581bca581be3479bdb479be3279bdb279bcf279b
def basisPage91 : GroupPages := .page 16 0xc6e99bdee95bd6e95bba895be3481bdb481be3281bdb281bcf281be3081bdb081bdee81bd6e81bd2e81bcae81bc2e81b
def basisPage92 : GroupPages := .page 16 0xd2075ca2075c9a075ce31c1bdb1c1bdf3b9bd73b9bdf1b9bd71b9bd31b9bc70b9bceea1bc6ea1bdee9dbd6e9dbcee99b
def basisPage93 : GroupPages := .page 16 0xdf175cd7175cd3175cdef75cd6f75cce875cc6875cde775cd6775cce675cc6675cde575cd6575ca2575cde075cd6075c
def basisPage94 : GroupPages := .page 16 0xced7dcc6d7dcbed7dcce87dcc687dcde77dcd677dcb677dcce67dcc667dcde57dcd657dcb657dca257dcdf375cd7375c
def basisPage95 : GroupPages := .page 16 0xd2d9dccad9dce2d99cdad99cb6799cd2d95ccad95cdf37dcd737dcdf17dcd717dcd317dcdef7dcd6f7dce2d7dcdad7dc
def basisPage96 : GroupPages := .page 16 0xd2781de2681dda681dba681d9e681dd2581ddf2bdcd72bdce34b5cdb4b5ce32b5cdb2b5ccf2b5ccafb5ce2da1cdada1c
def basisPage97 : GroupPages := .page 16 0xdf095dd7095ddee95dd6e95dc2d95dc2895dba895db6c8dde3481ddb481ddee81dd6e81dd2e81de2881dda881dba881d
def basisPage98 : GroupPages := .page 16 0xd73b9ddf1b9dd71b9dd31b9dcf0b5dcf0a1dceea1dc6ea1ddf09ddd709dddee9ddd6e9ddc2d9ddcf099dcee99dc6e99d
def basisPage99 : GroupPages := .page 16 0xd737dee2d7dedad7deced7dece87dede77ded677deb677dece67dede57ded657deb657dea257dedf3c1dd73c1ddf3b9d
def basisPage100 : GroupPages := .page 16 0xdada1ed2f9ded2d9decad9dee2f99edaf99ebee99ee2d99edad99ebe799eb6799ed2f95ed2d95ecad95ebab91edf37de
def basisPage101 : GroupPages := .page 16 0xd6e95fc2d95fc2895fba895fe34bdedb4bded2fb9ee34b5edb4b5ee32b5edb2b5ecf2b5ee2fa1edafa1ebeea1ee2da1e
def basisPage102 : GroupPages := .page 16 0xd31b9fcf0b5fcf0a1fceea1fc6ea1fdf09dfd709dfdee9dfd6e9dfc2d9dfcf099fcee99fc6e99fdf095fd7095fdee95f
def basisPage103 : GroupPages := .page 16 0xe2f9a0daf9a0bee9a0e2d9a0dad9a0be79a0b679a0d2f960d2d960cad960df3c1fd73c1fdf3b9fd73b9fdf1b9fd71b9f
def basisPage104 : GroupPages := .page 16 0xe34be0db4be0d2fba0e34b60db4b60e32b60db2b60cf2b60e2fa20dafa20beea20e2da20dada20d2f9e0d2d9e0cad9e0
def basisPage105 : GroupPages := .page 16 0xd72921e2c921dac921cac921e2a921daa921caa921aea921e28921da8921ca8921aa7921e26921da6921ca69219e6921
def basisPage106 : GroupPages := .page 16 0xd74ae1df2ae1d72ae1d31ae1df4a61d74a61df2a61d72a61d31a61d2ca61caca61e29a21da9a21d29a21ca9a21df2921
def basisPage107 : GroupPages := .page 16 0xdeb8e2d6b8e2c6b8e2de98e2d698e2c698e2b298e2a688e2de78e2d678e2c678e2de58e2d658e2c658e2a258e2df4ae1
def basisPage108 : GroupPages := .page 16 0xcf2b22e31b22db1b22e33aa2db3aa2cf2aa2e31aa2db1aa2cebaa2c6baa2dea9e2d6a9e2cea9e2c6a9e2e318e2db18e2
def basisPage109 : GroupPages := .page 16 0xdf2ae3d72ae3d31ae3df4a63d74a63df2a63d72a63d31a63d2ca63caca63e29a23da9a23d29a23ca9a23e33b22db3b22
def basisPage110 : GroupPages := .page 16 0xcf2b24e31b24db1b24e33aa4db3aa4cf2aa4e31aa4db1aa4cebaa4c6baa4dea9e4d6a9e4cea9e4c6a9e4df4ae3d74ae3
def basisPage111 : GroupPages := .page 16 0xd2ca67caca67cefba6c6fba6cebaa6c6baa6c2d9e6b299e6d30b65cb0b65d2ca65caca65beea25aeaa25e33b24db3b24
def basisPage112 : GroupPages := .page 12 0xd31beecf2c2dd31aeac2daeacf2b29beeb29cefba8c6fba8cebaa8c6baa8d30b67cb0b67
def negativeIndex : GroupPages := (.pair 896 (.pair 448 (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage0 (.pair 16 basisPage1 basisPage2)) (.pair 32 (.pair 16 basisPage3 basisPage4) (.pair 16 basisPage5 basisPage6))) (.pair 48 (.pair 16 basisPage7 (.pair 16 basisPage8 basisPage9)) (.pair 32 (.pair 16 basisPage10 basisPage11) (.pair 16 basisPage12 basisPage13)))) (.pair 112 (.pair 48 (.pair 16 basisPage14 (.pair 16 basisPage15 basisPage16)) (.pair 32 (.pair 16 basisPage17 basisPage18) (.pair 16 basisPage19 basisPage20))) (.pair 48 (.pair 16 basisPage21 (.pair 16 basisPage22 basisPage23)) (.pair 32 (.pair 16 basisPage24 basisPage25) (.pair 16 basisPage26 basisPage27))))) (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage28 (.pair 16 basisPage29 basisPage30)) (.pair 32 (.pair 16 basisPage31 basisPage32) (.pair 16 basisPage33 basisPage34))) (.pair 48 (.pair 16 basisPage35 (.pair 16 basisPage36 basisPage37)) (.pair 32 (.pair 16 basisPage38 basisPage39) (.pair 16 basisPage40 basisPage41)))) (.pair 112 (.pair 48 (.pair 16 basisPage42 (.pair 16 basisPage43 basisPage44)) (.pair 32 (.pair 16 basisPage45 basisPage46) (.pair 16 basisPage47 basisPage48))) (.pair 48 (.pair 16 basisPage49 (.pair 16 basisPage50 basisPage51)) (.pair 32 (.pair 16 basisPage52 basisPage53) (.pair 16 basisPage54 basisPage55)))))) (.pair 448 (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage56 (.pair 16 basisPage57 basisPage58)) (.pair 32 (.pair 16 basisPage59 basisPage60) (.pair 16 basisPage61 basisPage62))) (.pair 48 (.pair 16 basisPage63 (.pair 16 basisPage64 basisPage65)) (.pair 32 (.pair 16 basisPage66 basisPage67) (.pair 16 basisPage68 basisPage69)))) (.pair 112 (.pair 48 (.pair 16 basisPage70 (.pair 16 basisPage71 basisPage72)) (.pair 32 (.pair 16 basisPage73 basisPage74) (.pair 16 basisPage75 basisPage76))) (.pair 48 (.pair 16 basisPage77 (.pair 16 basisPage78 basisPage79)) (.pair 32 (.pair 16 basisPage80 basisPage81) (.pair 16 basisPage82 basisPage83))))) (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage84 (.pair 16 basisPage85 basisPage86)) (.pair 32 (.pair 16 basisPage87 basisPage88) (.pair 16 basisPage89 basisPage90))) (.pair 48 (.pair 16 basisPage91 (.pair 16 basisPage92 basisPage93)) (.pair 32 (.pair 16 basisPage94 basisPage95) (.pair 16 basisPage96 basisPage97)))) (.pair 112 (.pair 48 (.pair 16 basisPage98 (.pair 16 basisPage99 basisPage100)) (.pair 32 (.pair 16 basisPage101 basisPage102) (.pair 16 basisPage103 basisPage104))) (.pair 64 (.pair 32 (.pair 16 basisPage105 basisPage106) (.pair 16 basisPage107 basisPage108)) (.pair 32 (.pair 16 basisPage109 basisPage110) (.pair 16 basisPage111 basisPage112)))))))

set_option maxRecDepth 22000 in
def negativePlanPivot0 : Rows := ([(1, 0x0)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot1 : Rows := ([] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot2 : Rows := ([(56, 0xe0d8382700df9bfb0608df5be37a6f6c142b6a2fcc10197d60609ab9746040dab1736020cb930004d0da13402dcbfc2b4167e5b57f042d8bf412b35120958a8804a994382520a3d430351ca354283518a2d42034f09101272486092101482053ba40049d91f8247c0536a3d049b11e024be8ec12614bc8e81a313c208f00143077c12173bc08ee8141882d049dc08829041db067680a0740c815021d90a724df82396720df0336e55cde97f2d614aa9b92f65a821543705e8b48436c5e4b40336a5e0b38335c6c4bb966086b4d81762ca10d79752c80ccd99e2e258c21a0334674b81620a670b796106f2dde39b714dc15e2bb376688c339a56e6e8be02d1edadad36c6ced99b2b646c6d89afb5d69ed39a5b4968a929242466d2a280a82c2e9d53a26e4d496924a4748a9cd259492900886a324328cd1722d4528a11322544485109a104607340e903e87ccf51e93d0790f19e23ea7c4f81ef3dc7b4f61eb3ce798f29f203c7300e175f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1580afd5f283504a054027f4fc9f53e27b4f49e51ca3846e8d91aa343b075ceb1d53a874ce91d13a073ce71602be578ae95c2b6568ac9582965281582a04c05009eb),
    (52, 0x618676095eb3a04e70de33907905fc3685748bd9c0666e059b01572cd412b866809998166406c3b3105619980265e06c1d8265c0ebcbed6c2ac11232d0d5e1f636055e88d9606aecd799583aead71950377ae2cd1b2908e24d0b2806fdd93827f2fd9930364a05f93f16480df7bee7d6c8c23df7c4d4152a1664419f0b4d54684990857c0d315121164015ef34a63e0deeb4863c0deb3d968ec7423d57b0d198e047aed118d836e86298d036e66258c836e4621da31808dc4c3b1706e94c2b16066118a82306e918a03304c4c139773ac481b9962209cc31004e59878272ac381391728c341b90726c301b9261609c7b8d71cc28238270ac241b86702e118404)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot3 : Rows := ([(64, 0x8f58eb3161a111e31c660c30231b65ec2c1a3b64ec241a3a64cc201b2560e096d2d304be974ad85a4116bad104b5568025d4b51678359c0566815980402a502a914e02574ac1518355ea8812a9542a5c1aa0528094fa9304014f0153a040005049f53e27a089ed3c824969b93525a0892523a45064948f0228a4d09191d084888e0224046c113523e46819190246009170200839022023fc21001fc086409b1c22e020de1a631c6e8b70a348630dc16c104b0d118a3645a851a03106c0b408254618d7166104a0c21ac2c820c11aa2c4189319a2bc18921982b818cb15a0ac1d82b092ca58caf764ec5d73a971ee35782ef2764e9c732e6140946a0b006e5df93f1700df972ae42604bdbfb2460c328560241cfbdf73ed7d8fadbeb7c6f4b8d712e125c4b4960396f6c8d828c915608cab6c6d6da5b3b666cad91b1b626bed69a7b4e696a29aeb4968a0b12524848c024badb5b2b597e2f65eabd179aee5dabb1702df5bcbad6eadc4728e11b82a2ab2d652c9590b1d632c5588b0960ac0586afd5f23646a8d0049256cad55a2ae55aab15429b534a59492b351e0a54828950c2884f82828ac955aaa54ea654c295522ac546a8e510a145089e04e415328b052a3143a841402744126248484a39412804fc9f1392704dc9592a2524d8941271fa3f07d80e2a4588a9142264488891021e4348610b21c4288482c1f43e47c12),
    (87, 0xf89ce8267237dce03796e6c139a03906bcbe173212bc3e07300f0c3df72ebdd391420d5d9ef396075d5eeb9506f7138827b6ecd3803ae8f6937837b2e5013d872609ebb920561dc8af24da4f5eb06b0d615c82f14d84f1ea877a8ec2bba6b092c1e9baf4d211e83ab4d00de7baa4ce0de73a8a0c99823cd74f4153284a06990126303409310277ae2d948cf08ef1c502650339c4837f2fe1fab865d098499877e8fc1300370a05c20170605fbb825ce97c99057ecfcdc0ae64bc4c433e84ba09f3be54b80df33e44b60de53c977496423b94b009dc25704edde425606ed9e3a5506f112a024a605e1a5204f09e025106f05dfa500693c0bbe49c09ba31a1800db9b1917e0dda3726302f8237162e2f41b7002e958b0bc06c545d82748c505d036262e413a27409341ba3742e7d26046a005b53041540d818a90401b436169a0db034c04d79a5026b8d20134702d180b4402d5d810a806d59808a706c00530200000343684d017f8a50ad059fafe148117e8a304c8921b3b624119c32d642cdd8885658c819b310088f995b1f666c3c2b2a63ccc98704)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot4 : Rows := ([(82, 0xf85f03dd7ae11e53c977465823b932a09dc19404edcc9bc806ed8c93c706f10c88232004c7bc304f09e018e06f05df98d06630098b77c09d13a03020dd1ba173e6002395724e0c1b640201afb5d04d85b035c06d2da4b4506d35a63486881003222d6099d33504cd008000ccd87b2b63e5a02b3161ac74b304660c318e16508c9d8496306c998416206bd179825dcbb575aec08b816fadd5b8b782ac858e09632c5586b1022c2582afd5f2c00a8bd161d81ee1115a27048b8f89d71ec111522d3e07587a85442051021e0487d0e8243886d0d034007f812013fe7f419fc3f67e819f93f07dcfb040000dc9b836a6bcce052f65e8bc1752de149f93e044e49c13626e109592a25049c94852264481111220438878421a430851092161400c810c08700db04368080003645a8d118a20c28d716630c40841ac2c861080083345787e063305707d06000584b052ca58caf764ec5d73a971ce359730a5e04ec6a0b006ebbc9d0182afc5bfb7e648c19729301942b17212f02e31f6bec7d6dedbd32360ab8d7112e25a32455ae10724b00b11670cb596321640cc997b2561cc2d8396a2d2ca98f31b2ce590b0933aa8a0f70f403e750798744888ce99d24447ac790f13a23c0108b42c8550921141e83906a03404740e7a103ca3bc7701f39c3b410131bc34c690c718c214420d81aa32c5a0b115a340620c11041fc3e13),
    (30, 0x17d946040002f9288097c1430401ef9b75ee50823dc36809edbb33660eba3da3640c0587722f59791ae27a1ac2d86720f55789ad2781dea3b03595dc2579af15d41cb07a6ebcd5847a0eacd50379eea8d48379cea0d450608f35d39a7a0a12819a60469409a4a0409fc3f55d04ccd0057e8fc0cf837eee097399b26415f9bf6702b98cd1310cfa0cc827cef94cc037ccf90cb83)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot5 : Rows := ([(57, 0x36622809b291304d9089026c2d8c88836c0d8888036be43c135e6b8d74870469ad3c86836a0d31a710c08d2c8582694d21a490a08d1da334468a4242abd210095d10704418090502af0820257640c110202ac0808255e40012a31fe0952aa21fc0d370fd049a87e024b43ec124a4923e81a4848e3e41a4648a3e01a2f3968ccfa8f70a725171f11ec10e422d3e03d422293de3d01a283dc3cc1a2444c7b47904446894f60f108888f58f0068490a1e71de110b211426798770542079476833763b010eb0268c75023443a410e802628c41871ce10c49861cc0c728130a610c19821c814aa8e30455caa0e206ed1d236a6accfd3ba7646285d043694e68c0f900f1ee71c4b9d732e61cb395728e4dc938e70ae11c1b7f6f6a414728c73492c0f00e2eae55c2b3562a9947a8d516add451cd39803469bc3426f4dc9b836c6d4d89b035e678ce99c37452406102fc5f4ba1732e45b8b696c2fe5ecbd1792f05dcbb1752e25c0b797c02a52005971c23806f8de1ba3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005f8be17a2f05d8ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa1522a0538a614a290518a21422804f89e13a2704d89a1322604b89612a250498921222404788e11a2304588a1122204388610a210418821022003f87e0fa1f00500901001c036b),
    (51, 0x1904a3824f0518136b4645141a75288093a14305861efb974e46dca10628204a00127e049f01b0ef59c8a6d35c4f435867aae41361ad2781ac1b8f2760ec138d2740ebc939055e09c0226e06bb57526c0dad21926a0dd2b574304d023f87f2e19309a026619fbb824be66c99057ece052f19a26215f93802600df8b7e25e0df6bef6fa4b823ec7dcdf096847d6de896037c24ac13e27c04a8192902f79ee92806f65ec3d724e11a1a0c24c0da120b79649423414144901b4041248c1bbd40e4881a062420902bbc2400d0211f04e6cfa11e067cc8e827167a88e037147a48d833d046813746e4dc4f21190adcdb81e323010f111704da1b611606d9c8a82)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot6 : Rows := ([(107, 0x7c4f7d91216190150a0142605f0b2142431c23e0640844630442005ef31f18a0c03dd63c3101bd97acc7461847b0f558e0c20801ebb1b1820d6da0c24c0de5ada41649422d94144901ad841248c1a0802eec08076a058c1e104ce594b173c0118b1df04c50ef02650c4cee833b804ed813b405741d85f80d7baf25ce75d7b055e2b98eb2f508bc1729d55e81177ae43a8bcc22e33a6bb81ae23a4bb41ae13a2bb01aeb02741700239eb7c11ce5bc096e815b80559ab154c7342004dc04026a02012d01472051c0146e04de9b72d62182188026f0d1987066ecdd1a230c10dc96a10a0cdc1691080cdb1681060cda9671040cd89ae2cc20421b035a594400435e5903f8330a04c181342608119e33658c3f04340674cd1620fa14ce1610f80c0000052409331ee51c194227a4c87b1410a4f0988f5280109d9301e84fc213a25e3cc9f0425c3c89c8325a3c49c032583c09b8326c047792b043b895021da4a411280249c08fd023f008fb022f848821be33c5e890082f0478217423810ce172234188c0222c088a02ef5de2d75aab5103a054084889011f5ac818ec921112418d319676cdd9b333664cc59832f65cc9d93325648c8d44a8850ec540e95314624c2032c057caf15d2b856cad1592b005050ec1d63a8748e81ce398728e401828600bf1c23746e0d91b035c6b0d51a8334660cb194324510a11402ec0395),
    (26, 0xfe519825f48c8a2837688c4123003905fc33845e3782e18b0efdd1704b0cfd91683b06fc91483b04fc514037de89813ee44a0abcbed65a8906985af0fb1962231a415f5a22055d9958d10602bab2a1a00c02ea4324d41bcc74c0802e94304d1d28442ee9013e30201cf01)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot7 : Rows := ([(109, 0x36a46209eda703660ec24b2052c40d777a89acd6047a69a4d5cb0092bc0bd2032b9e8827a09a0d50379e99cd48301419e72663501282d0479a994d385798d6413575d28609a046ac85c1007e8fa1f3837cc05f83e504f900b53020000071605cdb8a04de40b8c6f00800000c10f082652c0cf00360477c10060277813003ba0968815a6b4012d259e095215604ad5572ad06ab00ab255609550154254d5483550055381540548129f2a2080004c09752e034b6050a81456885100343e0513a1e048740a0f438090d8143405070141a040003d404fa1e9047ccf91e806728e39c60671409c402000002fc04d197d046ecd117c065d00802e604b90133e664cc0332e04af012c0574115f2b808011c024788d8223a46810ea023b074821d63a01000000550910433c54890062a047820029c470214c2341503a04d6d322634c4698d29a42a00d9ac0c7d4fa5f1b55070d4833546a209c437770edd9ba85)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot8 : Rows := ([(84, 0xcb19b3102d21199b0f47c5a19585664c38b3b2a08cc586a3d2cc119830c478594232f6165901afc5e8bb81aed02bd97aaf35d811758100b2d642c606b140aca592b1d620458604015702a70ab02574ac0aa8355e55012a952e54c1a942a409499510453c094e02a093ea7c296113d94a0492ca4a6e4d411252480452124a47068e51c0246c8d41004020519a2944c0d128145e8901223028b916a284447342a1c3f808fc813f0040003ea7bcf6833d804f89f03dc7ace6053b0754e9833a404eb9d63a8744214727e4e4193802504a013e26e109b010045889911064400915228448878421c040107204404718420038810fd1f8087d0f9043dc7a0f2063c408f61ea3cc78041c22e04d88608378698dd16e21428d21b82d842041b22d44b0831a2146c0b410434020d716625440841ac2c84a080083545887f0760ec15849652c5d93b171ee39c6b2e614bc17793b274350584af75cea4128182f40dadb584c869a810324c6988d29a42a031e2254322f0d29a5232063ca689784f05e03bf4a2940c718d77c0d527a4e31862ca60f56cad55a2ae55aab14da9a566a4147a8950c2884faa852ca481481228ac955aaa532a6158a8e51aa21428a113ca9d4aa91022411622b4548851021f4007fd0d9fb3ee084622743c874ff1fd4347e8fb01b1272ce51c939071ce31c5386708df9be11021ce21c138006c0d12),
    (50, 0x1ce9bd05906bcb9937212bc3983700f0c3975ee9c8db9420ce58db57606e54dad75069c4da027669c0d983ae89bcd9037286c4139336009c91af0561dc8af24da6b89e86b0d615c82f14d86b49e077615dd359ac092c1d7a6935611d68195ceb013ab4d06a81baa4ce6a41d06750998d404a09415d3a6534e15d335904f29e4bc64b26582a5832a092b99404f212b19306f15e3a5532411dd816de05b738c04e2008070e04bf816d8d95b1836c405b43612f60db017a04d9db33646bea2829796bc09ae812f0d701177025d80802ea059f33d04ced892432d6119c32d66ec44b505)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot9 : Rows := ([(111, 0x9b6066d0101b966c82dc936016e29ac0a6a819a80669019a207676c999bb0426cdd913336004997afc14cad7c0b634c8d7a0e63ebc0531b5d82989ae814c3d720b5c01d8b30b5b83d893075b03d852ff5a83d692f816b397a0b594bb05ac65d02a77474153aa380a9cd1b054e28d02a6f4641555aa55129b5180b552a8d43a6b45c2d42a694581d53a834ce8a84aa1536a0532a2816a7d4ca7f4c68985a7d4c28903a9d4f697d110952ea553ca5d4402d2da1e0a9650e054ae8682a554301000000000014900d23034880d21034800d1f02d540b3e02cf008076805ce39a0401c60100de40b7802dada0026d2da99f8367204031a632098c0162e057f81608bf813035fa097d2d85a457c22324127cc1a304107c918843b804ed9e104780ed023786e810031462411880261cc3022dc04bf16d045f4be16c0656cad159065149191d1d610738e61ca0c6f81003005f8217c045e8114a04550a4042a451821180445891042404502de3bc377eecdd7bab73ee39cf39a72ce09b935d6da0c24d34da193da3b4367eccd97b2b63ec39a133e674c998b301e5b9b5b4b4d059f43765809291e1d814e5e34239a834fe9ed3ba734de9ad33a634be96d2ba5349e92d23a425ccb896f2da5acb45b282892052966d04ed29a5149a92d0ba1542283b5b6a949e8f50967a39b7b6d6e2dc1672cd598790f19e22324608bb746e6dc9b711),
    (33, 0xa03b875803a01b835783dbfaba7f83dbdab67f03e133f76eeac093f36e6ab073ef6deaa07b6b54cfa07b67544f9073e36c6a707bd67bed7d4c1383ef4dada967b05daba9016d4d460b69ea205b4b50829e2067801df73bc16fa9dc0a76819d80675819d406748101bbb74ce407bb7744e3073880ce103b9a6f829bc066e81)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot10 : Rows := ([(131, 0x10d80ee703b9a1a82868061981010c80c31030bf728285db9016e3030b77102858061581010a80c2903b476602da1b2c16cfd940b676c9d830a026cdd91b021384d7f09816be84a0b6381d8daf61203d7908c16bb8440806ba8420b5cc2005ade0f6c507ada0eec407b0c0eb5839b081eb48360b59c1a04035941905ac60c02d3da6f4be9309a774d696d24135069fd39a674ae910da60080d21a5010076561013b102f4dd7a6935611d7017a2eb014ad9500a564a7052ae530295529414a9948080009460651010000000012840ca00327c0c9e032464748a90c124848d913214249392523e464889081a45810120e43829011f63cc75091fe3e4788e812414818fd1ee3bc730d1e80808e51d813e87e8e881ba102fc1d00273e05e23ca0401e48100f21e3bc30601c4016f205bbb7604dbdb68255ca6d5a83534054cab204a600aa152e54c1a9602a540a5d4c09341a4c029512c82009612ba53069592aa52068850022b067fc09fe44e08fe8141e7f011fb027e809c738672819c202704099933e604198002644cb0200654ca1900664cc918f0653ca714d07b576a6d3da5ae3526a3d45a86bbc4788d1162243083ef6dea3b3760a914e2704d6855009b335855a1d3d275ae8d0c9d93926e4d49993125e4b4956b2d4e4a3cc74ce787be96aad49f53e306219e2b3e78ceec23b9770edddb33c53ca7501a02774ed41a0c),
    (32, 0x370eb08a60f706af8a40f6feae8a20f6f6ad8a00f84eddd5913c26dcd571381edbd551341edad531301ed9d5112c1ed8d4f1281effdebb5f534490bc1f7f6f4dada96240600038181e04062181884077dc4105bea200287e061f0187a061e01df10ec16f203bc77602de1bac16efdd40b776e98720f76ee88700e1b81)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot11 : Rows := ([(56, 0x2bf81afc06be81af806bd81016300d8b036280d8903620080000282d06052c55521d7c8efc2bf47cee881bdb548855ea040001e53c204f1de43be06ecd4e201760e8c2bb15307f5cf8473c05bc016eedd4136e6da09aa33d04d4c0b5102ab54d82009a00a654cc093025c49a0d2ca510496127824aa959270344080011c63860801aa0269cd40233e660c08332c638119531808c91933160ca90129e53014b27e0f25d92ab532878ff3e5780e805bcd7a0a81073ce0aee5dd3b676acf14f20376e0cc4ba7756ea54a2925227e4fb9f6380ea0180c)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot12 : Rows := ([(78, 0xb7c0af65eabcd6f045ba0572ae8040173ae65c80d642c25960d6081594b2563ac008afc0aba5465541aa22a8093ea824f452c22792940938014b492ca4a6e089a00a670299131824b0052ca570495129824a2941278348c92812452909241a37472091a236048a519a140684c0a2f42409088145c8b5141cd42014f79f53ce0cf3013e27c0f71cc3ca14ea9d83a00ce7813ae758ea1ce086ccab0235454811a92a208d31a52a00cca94f04658ca14e06644c814d06638c698c298109f92b28e0c95012825009f129084a009302660801322624bc191321a458190c024548a11221610850120441c7f8e3083f871021f63f410f81f4087a0f71de0c77011ec3d4798ed08374638b710a37828dc18c2d842041b23145a896106146c0c416820820cd19832c650a00a2bc570ad1582742e18ac958df13df73ae5da833b644c497ba724866f4db97f2d6508708c817026c4355d7b8a9538a1636855cfd71ae15beb756d960ebd54a974387f2b63d35429a5079ab2a649f9bf47cef99d13a17eafa00809568ad559aad558aa14da9a52ca494828f512a185109f56cab809028289812e25b49a9312fa5e4768e8498924c2974120e4548ad1021f436800ff9fb3ee8b11082018724e41bf37c728e31c538870ce11c1380220439cb38e06c0c9233e660cb981300678ce99c336668b89702de58cb11610fc1f43e1a03320400b97),
    (63, 0x562035840d600357c0f08abc0b83017c2e64dce4108f81cc1b80601ef39636c0deeb9536a0ded26f3640c00000000573035c8080000281817e4fe41007f00403f77ecfc553047d405e93db54885423d05408381bcf53e83418079405e30178805e13c104ee54f20306ee9dc29d40411d9bad746a710085756a50fc83754a4cfc03700e1810070ae11c1b7f51815c13816fca2c236569edb01b4e02d34bdb6806d30bd026ced99b234b51415a517904d240b482f0099bb216225a99c0566cc818816908ccd8fb0f47c5a02b3263cc38b38464ec9992b2450e1584b0860ec1942055e8b817e03)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot13 : Rows := ([(86, 0x1d83a353880423a05327f81b9f5307f41a973f8094a9fa04ea14a1f906e9d499f806a44fb0200e51c928e06e4146b9106e19be8270ae0d4637b08e0545b826f411b1b4f04d7da5a8a6ce1198b2f5100d93b2550ec8c230d616a141b0960ea1182845dcb8012ec5bcbd81805e2bc812e85c609732e75c20d632c204b11602ca06a093e27a296112189b4e40d3581009a92d24b292100266029940a644c4092b014b295412544a40928a5049c0d242460491d22948068e11b8246a8d0123344c85019cd45a8b9112100a7d4f69e706730f81f13d679429d83a674019d63ae744e70437a5fcb588636e55c31ac2ac08dc17a2d2210aa052a604d41520469ca88234c690a80332653c1196324538199131e534198e31a62ca6042724ac11372525041802784f4113325c08989322580c8890d0443c859150641c808ff1c6107e0fb043e47c021ee3c877831ea3d8780ed0835c6a8a106334658a019210598b113c0c578ad13a2ac25797f0f85ccb6169acdd96b21622ae9179b92f65a86e8d318e2dc42bed560a8d122122aa69eabd97aed1da2b4463ac6d6e2be24e424618c17ac07c13914d88f44aa6d0321530a604bc9752e25b49a9311d8934be08c61bf396728e41c738c714e21c3384704e00883920640d1035a6c4d79772ea598b20810fe6b8088b34067ccd19933065cc098033c670b896f2c65843f07c3360580813),
    (79, 0xce78c01672c5e0b38e2e059c31682cdf8b0100cd98a4166bc500b346250599f1202cc98841663c400b3061d0597f0e02cb9864168cc2e0b45e1605a280e8903a20080018540e140384c08001a130902d07844161003a070782d00073e60e059ef0682c18073ce0b059df0502cec072c01cae072b01caa072a0100032801c9e072681c98072401c8e072281c86072101c7c071e81c818ff1e63bc6e171d639c700f1b635c698cc23f0792ac913840161958d87075e1b032c1a4fb157a230ef95e02ab43c11f23bf55487422a94380953a1a04fe5f7827eca99fbbeb08f89a8322190f7d52a160ef515221506f81a632018ca89088654283c13ce5408381bcd53e8341bb753c80c1bba76ca750104)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot14 : Rows := ([(108, 0x3e27b8d41912a542c3203bd968ec7461847b0d198e0c208e75890b806e51868b306e4d860b206e39850b071e11c2b0915e0dc33846102b8237f60c2b1c0046fadf1bdb0515614036c02929b2826c6d89aea4808d3da734968a9182b3a48409208100017e01472bd010000bc00aee5dabad1c0400ba00ae502b8d71025c0b7d6eadc46e1402cb028d9640258cb1561a3508b0960abf57c8d02abd02015e2bb04ad80a8914409440a104a1c5002520a184f8351ca144f03518a104e83009c52189b068f44a82478250123b1260930a3a1240c0233028b00a2902899128242884c1003ea04f7813da7b011e73cc0801d80275409d33a408e81cf040001bf11008e59be10e0cde9b42fe5acab8860c6c4bb96610210d81762ca200219e2e258c3f04340674b81620fa1400028e047e93f0400013b024e49c1361f8100133024c0092e25a089592a25049c7d850045808fa226088891021c3e4210d218428848f80a007b811e804790f1043bc77021c0268109903732e5afb4f0518285c54882704e8ad13a2340676b736e2dbdabb4a9dc28db14802607db6b6a9dad823f12e1b03e06c0b81301e01c017feff5fdbf97eefd5f9be37c2f7de8bc75d9ef3966bcd2999b2b63ec3cdb1792d0364688c516a20f015eebda8f84b29502a014127c4f69e93c94b294a0d3fa7e4fa34839012003fc7f0e31c44188290820840c810d),
    (71, 0x33a81ce80739dca059cae482ce37201670b8e0b85e6fb8c0f8566e059b40f05cd97101f04cd770c1e6a039a40e68b840b33dc105c07806f9ccc133281dfb992e003df998edf83cc4073081cc16f8165fb7a0b7bef6cbc0f2e81de7972de03676384168fd196ec1e8ed176e81db4036cc0e8db640b43e84b5e0f43683b5c0f42dad05a0b40dac079ff3e5aa079fb3dda9079f6d402cf59e6d383cf19ded303bf006fb81bec06fa81be80704df305822f902bd806f581bd406f481bce06f301bca06f201bc404000000003311ae09980d60401970d4b060d938cd04fe5930cc06fd40b24194fc81bef7dcc8c6484)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot15 : Rows := ([(126, 0x31901c6207185ca058bee482c5d720162db8e0b85e2cb8c0f8562b058a80f05c537101f04c5170c1e27038980e25b840b125c105c07806f9c46131101dfb886e003df9882df83c3e070f01c3b6f8161cb7a0b7bef6c360f0d01de7866de0300032c656ca19202657cab93f2384ca80400001937266450600000c87908100bc206f001bbe06ef01bba06ee6090576f0402c0f81700dfd0981b02600bf8130181018080dda037640dd80375c0dffbfd7ec1dd6037540dd40374c0dfabf20ae901b4968acfd9db3216d1da1b3d672cc05b4006cdd9ab2e0ecb59504d096d20b24a116ba072440d6aa052400c02d33e84781805a27a88e035a07a48d8300dc9671e423211669e32300c00000c600b16628098201604c0412ff5fc0802bd02ae55c025020541a800478409df3bc08ee1db3b20c01601d808015e1d408ae8e90400c415b1ce0cad0e604614c19581c810bf01005d0b9822dc5b41106024208282000000be022f05d0215404540a7042945202122044788e042304588907732e5dc54f09104e04c5f65184a755f25101e5bcb596729e52ca393b25e4ac9391b2227409ebe0a1904849059d335668144d0991c036c6d05)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot16 : Rows := ([(122, 0x1baf7402dd40773ee60400000dcbb9371ee20800000014ee0b82a75058153982a0a9c414054de0982aab54a9b41209552a8d35822129a4100554e99c0f07542a6d3281c12a7d4ca6303425308180aa752f8160ea5d4aa5d028252d8120a96408054ae0382a550181529034a00d27034980d250339e72029cd38c14e50338a70ce09be126f4dd9b936e6d059b33626bcd6093566a4d39a53442c93032480cad9552441cac9532401cab91e0a544a591c0e53ca491a0e5348c0528e5148b072280c89032200ca194127e4f4870b2180c85032100c83031c63745f071c236c5e071be2e828d91ae354698b816344678cd1963245b0d18e314618c116828074a05ba37159c7908c8500dadad026ae05a181680058d31704c558b31306c0c0b02600097fafd04000005b6b58127f02a0d3f024882701240130091f8970400000008c90c8243005062060482502023e67a0f1033c004ef9dd04770ec9da06628c395b1ce10c21822b0390c2852fa04b9174045b8b6020000012624208820121040c10c017a085d8bc1720c548115029810a514608480111e234108c1122281b9c378ce46f8477ae2d6bad140e7a8d195e2444707504165233c74398710de1b4358690ce194318610be1742d8590ae1542980b01201c02803001c49a107aca0671c5b0b51692cf59857cae1595f4ba9748b24647c8e91a22e3ac740e528a4d49a0b),
    (22, 0x1b8680c5307b828045207b7e7fc5107b7a7f45007c276ecfd89e136e4fc89c0f6dcfb89a0f6d4fa8980f6ccf98960f6c4f88940f6bcf78920f83ed69ed12026d588e0b6a44605b4e2282da511010001bc77702de1bb416ef03bb37482)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot17 : Rows := ([(87, 0x1b0ac62220db02c52200d6210f04d79ae2c321c10034d5844341b50698b04860458042c134a690afc850468ed19a22be21215913122d60d9c32d642c44b505658c818816908cad8fb0f2d0119531e61c59c231d61a5981b1c6185941b1b6165901b0a02c24b18261058813072c209830160a058bb18040189b166280d6c2e95a457c22d459e5701a8f02a340a8b0201430150a0542014928d87d0348e8d47c8348a8d07c0345e7607b9f5088250c1f30682118a173e410eb8f63e20ceb0f53e00cea8f43de0cea0f33dc0d121d31e47b422233a43c4f6043a23c0f5834087a012123a03bcf38442c844e78ee3cc14e70ed3ca0ce60130e620ad8e708618ad0e606608c29832b03902923268474758423e46874031902e043031bc34c638b710a14690c616c21020d118a2d441841a03105a0820830c598810630859080063045887f062c008af0fc085707d042b43e0215804558117a2f81001722f05d0313e044f0113a0768ed0d9fb3365ecad8fb0e684cf99d32662cc0978e6da12da4166ec9283c5a67d0b011e1d86dc5b295ae81cd192219e0fd689ea2bc470750d714b55029a2240b40f495d2363a452ff5fcc0d80304604c0405883c0774ee1db3b2784ef9de03824b716d2fe5f4be17b2f45e4bc1772ec5d4b91712e05bca417e2e85cc0980b2c294520a914c2a8540a7026204608b1122404689111e2380309),
    (108, 0x140629eb007402296af07aba7fc5107ab67f45007c267ec4fd58127e44ed560e7dc4dd540f54cfa8980f544f98960e7c44ad4e0e7bc49d4c0f83ea59ed12026a488e0b51c46051175102d4311016ced933361404d9bb22664270932e130299509416c69910901cc78460a63422053121082987080141f03b166141e07b1260c1d07b0a5fc1c072fa0d8297b06814bb8320a5d41804f7dcbaf736e5082bd6722bc8d713d0af55c82f135a4f02b8f5e04ec1b8d5de4e81c17a3a0a0b51c0546e0a82a350501413a320aaad52a310482554aa345e08848214581553a2b03c1d50a9b4520704a9f53289c0d090328902a9d4460583a9752a8840a0943e0482a1d0201407a1a0a864060542c0d0a034240d080341c0bff02ff80bfd02ff00bfb02fe808090406408195b2aa40039592a63f839571f814a894b1f41ca79491f01ca68f60a51ca28f40e3c818f0063b819432824fc9e8ec163a818e80639818e40638c6e8b20e3846d8b00e37c57051b235c6a8d31582c688cf19a32c648aa1a31c628c31822a057f0e19741a026615c12e73364c823815cc6689884700b9498036fcb9097837dadf57192e08fb1be2e225a11bd2e12580db8b7259c7908c856e0b34f191808da16591606d01ab8267eda9ab0359445412c9228096411304b1c8902)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot18 : Rows := ([(71, 0x5e1bbf746ec04bc177ae85d70976aecdce0772ae45b4b8412e4dc7b6770425c4b876b41dbbb756cad604b736e2d8dabb6e16d25a3b360ed15a1b356802592b2964ec884a934da8c555aa50483548a6b45eaa5518221aa3d34a2d0402546a67456a9c0f0b4ca8a550a9b0382d31a2753ea640d0b4c28940c074be88d4e81612a5d4a8140e7acf49e73c824e29bd3641ce19bb3601ce09b939e734e59ae1a6fcdb9c938e6b050132e63cc20732a634c10732662cd099f33a600699131266ccc97e1404b99712de5a0492320256caa092423fcac95210048f8fd2ac1c8e8fb2a2528491b1f253ca408024647b94c0e51ca20521e3b4a194127e4f0686f0d217c05090da19c2e808121ac328730e216c030d0c2000284d08e0f3ff090961141d7fc121242185109e0e3fd0d07dfd020000038702dd80b7502000006b005a9351054ee8ed019f914e2700582e1a84d3aa394027dc5289a0120b06913a829cd1b9ff3ea49c828a31320a8680f6334fd38a353fa7cc9290314225c140ce1e8670be139bf165f4bbb71a9bd199fb3e227c4a0f21e20986623a5f43e84ca794309601b5f67696d0f9151e623c090d81bc8e96d0da0f2964fc23802d759ca5943a44c7888d0203586e234ae86c450d81ae0386d2b4aa864888ef1120306d111b235c6a8d31a233c668cb1922fc5e8bb16a2cc588af15238c708df1ba36c638c5186301a),
    (41, 0x1c040f00e140b7fcf78920f7f4f6891c1c2705e09a172884e07c081524d6e0a91eb60548b60ec0d6a128f81d1fa3b46e8209a3345e8107a2b44e80d10133ae6a059d33482ce79c73403ce59c33383ccd9b8166d039b33582cb796b2ce4e099632be4d0795b2ae4cca8132063a058ff1c82c7d8f71c63c098ec0e32c4e0b18e26058c317615c4a1317e2dc298902623c560b1501c538a30803c2f85b09e0fb9e1703e06bfe0f02e04bfd80c25f8bed7a81df7beb7a41df1be17a2f7dee0b7b2f582)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot19 : Rows := ([(88, 0x14d28b410a841299d1581f54ea085014a694527a4d4782d0ba154268404a0c0404e29ab3781ce19a93741ce09a739e734e59b81a6fcd29c938e6d859972fa63839952f663039932f2684cf99d31434c8977336664c40b2e65c4b79672d42800128e544a794c12514a59480e4ac9993125e4b0591d236460390d21642038fb1f23d838eb1d239838d91a0146b8ce0a354718e11be33058d31ba36c650917e2f45d8b6122cc588af15424348590141c338570101c3285500e1cc380b08e0dbff0708a0d3fe070860cbfd85109c2be774409f2ba0040003d002f380bc202f000bc877c0800000ee40bb702eadd4827500556a9b04aad4c82540054f01528a4948834d00533014b893412510296127824ac9381220400090f1fe048380a03027e4fb9f638010e31c3046a809a802660c08231c04ca98c0464cc5822a404a614f05b7355d3ba3b4062741700b3f02e0adb7aaa9d51ca011360b0049f616c56dad53a829cd1b9ff24e4144c82b3e83d85a1bb675469fa7146a7f49290312e0a4f90f41646f0be13b6353e6fc597d2eedc6a6f4667ec4a8261e43c4f80b04a78c3f0c73b402859e10f831cec008177eefbccb9931be22c4379eeb5c09df0f431ceb0ca19086fcdf598f105e6bab6fe7743c9d4188308ca9752a9e532a634c297d20a2944e8951181d0360640b802feea854fa9d536a6540a7f4fa9e9b),
    (64, 0x6f703c2b7b02dafa9a24ef59ee176b6a5891c1f7a4f60c021dce9040006e7dd9baf7504dcdba77403000363eccd97b2826c6d93b201ebcd694901ebbd6748c1ebad6548b60ec00ba6f4d69907a4f4969107a3f4768dcf0134668bcee0f45689d119d8267fcfd9f41e7ccf60b3ae62059d33082ce79c73003ce59c32f83cdd978165bcb59672204cb195f2183cad9572a6420992f25649079232382c818d8163fc6a0b1f63dc798d02632c3e0b18e1e058c31761dc2a1317e2dc39850262bc360b0be16c2773f0505c1d837065cd0981f035fa0781702603bf212fedfc057e2fb5e5077defade4077c6f85efbdd78c2de1bbf752e884bc177ae9dd00972ae45beb6812e4dc7b7b6cc25bbb756cad304b736e2d8db7b4a16d55a9b500ed25a3b2c0ed15a1b416542599b300ac9590b2964c24b27640a9b518825556a95440d4d68bc11aa9546a186)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot20 : Rows := ([(135, 0x1a828dc82d5c134fd1a903ab426aca320a8b01d394563f03d2f43e3c83d2d43a3c03a1a074ad0c8ee0ec7d5c0563aad82ab406ac81ab006c0d80040000000000573ae40a81505054040d00033fc0cfe033f4080013c40cf0033bc0cee02026cce20536270829cf39a72ce09ae16724e39bf35820098532c14c19940a684cf99d326600599b332644bf08025ccb896f2da5a0595e0631c6c0518a35828e31c237c6a8c2163746d8d31802008bf17a2ec5c8b4162cc588af15a2a0582f14c14168a40a0ac5105052280289f04c14100303c0c09030200c07030180c43031080c4103100080010be02c37070ba02436070e61c43585b00c2c02030000c1e7ff0981c1d7fd0941c2884f0920e3fd0aff00bfa02000007a205e78179a05e3bc377c0ddc0176c05d88100eb80bac02ea5d50274e05d0b9f49860022a854e0800053e054e81534a60129652a09492915260c0000098d33824c499412574a693c1a554a49381a1b434710180008340a02027fcfe9c2067ecfd1c1067dcfb1c03f01000000694d48234869c1194320630199231e62c18000540a88229c534a603de3bbb68eced3d592aad52a894da8c4ad95527648c8082555ea493de1bb7686cdd3b58eaa551a874d68bcac9532724847f82355aa413ad75aab4d68acefa5e2d66acb41054f39e53a258be67c8f05dfaac55496d2821f43a714cb98d9eb3d25714),
    (25, 0x1bbf67d53956100547035180d450350a4d82a83268153bdc20a9d6e0054e649edf074e2496de07b769b82a680699c8f054b64502a59224152b034aa4402d6f4935f83d6d48f5f03d83b035eeb5a44169081a3e068eeb0054735782)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot21 : Rows := ([(140, 0x15aeb482ad55a01550a9f5381d4da980aa053fa7d4f42532a634c297d200b45289d12a22127e019f6067d019f2067c0100000009da0676019d6067501013780cdd0339e734e59b812724e39b60e638198c06684cf99d31424cd9993101cb99712de5a8495129e530394b290149993125e4b0491d23646038fb1f23d838d00633818e31c237c66091ba36c650717e2f45d8b6122cc588af154244e82e0a26c16051320a82897050144a8260a1f8187c061e81878061a405050ce02028730e2194030908dff82844ff8142884f085fe8481d0360640b802fec33ef02fb40bf77d6080007b2f5d6e12708f580b9472409c8816fa05c2b836f60dc137a04d8da7826c2d34bd836ced7da58368ed15a22be212159bb2d642c44b505662cbc132364ec941b1d6360986b0b04c1584b0706bb970025ecbb16f035e40571815ceb8412c658409652c45800d582a32aa0c0004f89e8a5834da04025f028f40a3b028990a02448848122e444840180007b4f3823e27acf2833a674011d73a273818039204df813626bc11ae0200cf19c0466c09772ea08b896f04598b2022c6584113925608a09372520c9e8125c049912c04444868222a43c85832023fc71831e43bc10f61e03b418dd1a631c5b8850a35c6a82192334658318630410b316208558af15a0c4a811260444011021fc107e0f80abfd60afa0ebf55faf80ec455aab362ac485),
    (34, 0x2af57b04000000003766ebdd40f74ee805b729d82db74e816daa7324c1ed9a712481ed8a6e0b666cbd940f64ec805af29202d7748c16c1d81aea9104d5747416aaa380b54ea0a3720826a8d3f46a4084d4f464169bd35a641d797c2e64dc84ab9630155bb160805870200000adb5beb703)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot22 : Rows := ([(136, 0x304e08040000000000000000000bf17def65e7097dafadf4bd77982df3be40af55e905796f25e20760ac302afe06bf01015d5759360759ab582acb5a8100aae06ab01ac406b0810001fb3f17d60df02df2540c03dd5ba4a01bda02f5d6e1277b011ea8173004039502e49c739306e35c802706e11bfb7b08e05bf37a06d99b235f69611aeb5c586438234e698b048604692d215f90a08d15a22be212d182b3602cc80b2e65ecc01b2a02c999232364a11900163c058db1c04c400b0e02c2985b0c06c218330560e1002f55e6bb16f045debc412e65c8b841ac958eb1160045449e47f03009bc0a6c02978080008f00a3a028b5142224201109a113cc73c77053e07b8f59e508758ea1d139c10e40137c04dc01006d409b2026bcd80235a04ce19d04668097a025e009752ec08b816f045a4096702590b2822c458411542943881802804f89b929084e89e022624bc96032284488790b083d4798f01da106e011b0046a0d51ac0c6801198328648cb0831808c402304610216c045a011602c4590315c2b0558ad08000094022480887022100882021fc40020fa1f015ccb6d632b8d5cb3f63c3dcbb6b62eb855bb3d6383de1bc177eef5ddbb5766ec5d7bad756ea5d3ba5746e85cfb9d735f9ab4455772edd85335eabc3ee7d8df1b1360658bb5712c555e9ed12a233d87489c12d220400788d2b03602ba1a),
    (46, 0x58d0200000000347e17b760f47616b740edc81b7006db81d0f84ad783d0d846d703d0583ed603b56073fe0eb540f3f60db520f3d60bb4e0f3c60ab4c0ed281ceb9d336e65099ab3482cc59872e83cb7690165ab460ad101b4206d001ca76741652b380b2759b056680e4bb320b255980591acb82c896581595036500d93039031fe3bc6f6482e3ac736441e36c6b8cec804c658c7156220989f1302c3f87b0d03)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot23 : Rows := ([(69, 0x171b37e2c0603366290570f35e28079931082b7f98f1003cb986415bbd1985c1dbad178581db2c260ad7e84c240ed7683c220ed6e1005a070782b559f30703b539ef0683b518301679c160b3be0a056932c02b4795c100b3b940159cc9e08064d036672402b3191c100c8a072181000301dfebf38170205bf17aaf2df6097def4de4bea12f7de8bc77c6f85ee0d786ec5d4bbf7442de0baf74eef5d00b62ac4820002be81af804056fadc0ab481ad006b001abe06ad55904cd521025f2055c8156eaf0100502053f814ea9cc114402008301208046d89a059cf34660c618970edc8b699c717615179cb33e5fc5f8930e5c7b679c316e1417a2340676b736e2d8a7748026345689096332a64cc8568ad0e56caa1f2063fc798ef1d639c718df1b635c698ceca593c7d8f42711)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot24 : Rows := ([(64, 0x4de9bb36a6e4b50b35e5a4d99b01269cb39ab35268859a006678199732a648398f31a61cc509302614c1072f25f4bd9741256c9d92320024ac9392423f849512664747d0929e4c48d8f81251c959171e8249f92921e3b4a19401a38c5f8b20e3845e8b00e3646b8d51722b058d119e324668b715434618b515231c620b14e290289d13624c450910e21441070fe1f43b8750f4280010de1b028690ce18c30090be17028590ae14830002134250508e1142083e120f41d0506e0d4180705e0b41081901c2c0580900a00c000affdff3fc7f6fe82805f0055dab704a000a7e029d80a734e80920a3f0400a18120a04818113225c168ccb181eddda40aba3f2de170082b45e57c0d6ead1855d1d96b0b00515b5752697d0994300dafb3b4b687c8a8f311e04e87ca78482b86f27b5351e96d0793f005aeb394b2874898f111a04686ca58442b06e27c077fe81c9b7fed659ba8fa0b2760f0d41a46e93cf9922fedaab334a685c868ea0133fe4bc1c1947e92cf791efe5a9b314a2854858e80173f64ac1a1907ef9df1a433ce45bf769ecbd45a4b41e41c720c017f3d646c161789ef7deb9df21dfab4d65aa153e93725c2ae78c898282e05b239bb3365eceb9d336e6acd399731661cba331f63dc798e31a594b2764ac8d90c818ff1de3ac738df1b635c66134a62bc4786d9a2b81b58cb18e2ac4f89b1161fc3d8682510),
    (73, 0x346e59040382ef3d0b9442703de40b7ee7dc920f7d81de3a7816f0d3a0b7669b05baf4d02dcfa6016e3d29b977204dc3b8016dcdb7b5f6984da2076801d98076581d8e0761ec5d880c000d7faf816bcd77ae75c04d6fad816b4d67ac41eb0d5e0b55eaad4da882673cd19801e72ccf97c180cd99701664038c312e1dc2a1317e24c398502613038a70ce10078870602be77e2f55e5097cafbde9bc81005f1be17bef6de8bc61af65e20579c0ddcbc3762ea5d10b76ef05d7ba77402dcf0376ae95ce0775ae682b6d67c15b5b3c0ada5cab856f825b3b93706de84b6406d801b5b712de03b517001555a935129b5188241aaa548a874d68bc110d542a0532a290382d4fa7f4c689c0d0b52e9e52ea210282d3ba754d29852ba4e1a92523a434828fd1e0d4768e516a254368486a0340014fc9f73dc1cf59e93ce74049e33c277839db3b274ceb0939e5c829cd2e014e29c33825b04)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot25 : Rows := ([(65, 0x45d8ae0a3646b8d31722b058d119e32c648b715434638c51822d4540b10e21440070fe1f43c8770e82bbc02e900b9a714dc01b696b409ab0168204033f02c558a31306c0580025fcbf412ea02016b2d904b540ad402b41668259eb301230432090b8140c82812050282102023d278c11f23d078819de3ba08ec9db3b40cdd1a230c5f02184306608ac0e40a5ccb9022da5b0115d2b408ae159044d408024249011200247c091b230088d117043a473021d039410bb1742e418a714c08520a304238468211222c4503dbfb6b576a9a7346e7fcfa8a31320aea09272083405a21b7b6ceadd514e28d4fe9f314225c14d3f24a408670b2436aea4d0fa1329e50c25806d7d9da5b43e23c09d2f22a3c86c0ae4f6a6a3d0da0f2964fc23802d759ca5943a23408d2d2263c06b0ac4f696a1a5543222406d2b2223b854159ff3e64bc9183afedaab334a685804d2721a3a8621f9fb3de4ac8f836fe5a9b314a285005d252163a0611f49a840600bfa46424730fbe77c67acf391b22e0bbf769ecbd45a4b41c3005fd2120e3905d27aff5f6bdd79aef5d6b9d7149291d22a434828fd1e6e6c64c48bfd83b035beb6d6bad359eb2d62100ec3786d0d61a4338650c61840580900e01401800e25941a119d0e61c42f85d0b61642b8550a41d9c84d096124238450861041f7feff9febfc7f6fea1442783d0760e41b8350660c17),
    (98, 0x3806f605bfb7a6d6d4b3da2406e09a1728ef309c0b7902df99f72483df4077769e05bb74e82d380774e9b05ba34d02d32077369805b97726e2d28136701d9a0406c903b20080d8c0762ec4d840f45689d019d8266acc40b34e61059c734660079c333e5f0799b2f02cba0735e5c04033181cad95726642098eb1b02c738d4163ec7b8e31a04c66040627c3e0b1361e058bb0ae25c3a1316e14c498702623c360b0d01c518430c83018830602c0b812ff5f9097daf55e5077d6f4de4077c6f85e8bc77b82debbc40af301bbf746ec5d40977ae85d7ba612ecdceba40eeadcd05722da5c2b7c12e3db3b836f425c3b5b6f01dbfb500adcdb8b636aed285b45686cd59509652c9d91b2012a4d44a6d462095520d522a1d35a2f046a886a8d50699d1581e16a0532a2903aa685a7f4c689c0da98169ed2fa2302c254aa794ba8840a0b3d67a4f29d01278cf09dc0e76cec9d53a424e49720a71cb8052dc0ce29c337e5b049bd3766dcda96a166ccd89ad2d024d59a934a68cb30b3340ccc020265cca9900e63cc698930c24c29832fc1cbe97b2ee5d0493b2aa48c800927254c908fe124d48f8fc0e4cca591d1f424989492363e0492d2323d8394525645c7a0925250ca093d21e3b068dd17e2c838db17a2c03)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot26 : Rows := ([(35, 0x4c097f3081cbc9772ea5f0493f27a4a4878ed284348f9192224245d9261a3f47b8ef1ce2bc820d1aa34c5c8ad1b02c668cb16e2ac648d01a30c608b5152318589f14c1451031162544989c12224488980e20c408860e1d43b87b0f21f8586b0dc14308650c61a0485b0bc142a8530b01c2484c0a0fc2184108c241c83c0a0cc188360e0840c80f04e0b8581f02e034150900e014018010142bfd7f8fedfd3ff0bbbf756cfd95a232a603b6f682a9d4e9cb33a55ca68dfc2b838630f61b4ae8dd0b9f72ce51c93622b6d58e17c1b82f04dfbbf37987723b9f736c7d8da62c6d4ba954f29751094728a4ac8b8f502b84f08e07c0b7defade41ccce82d0393b26e0fbff6b2cdd47e03bfc350661ba03265feb5766aa3700dfc178340ad219eb3ce46c8b82efdda7b2f51692d079071cb7cef80bc1802e93cf19df22643c157ead3596a854fa4dc97defbd42c05c0aa473b642bf3696cad41a7b26a4b6f6de81682a0dde3bbb766e9dabb47676ccd93b075269ed37a5f49e8fd19a2b43e84cff9f32de58cad94f2864bc918fb0be12c1d81f02e01bfb7c6e65bbb736dad7daab4968acfd9db33652c7d8cb155c6b7d64ab956aabd55aa5542a6d49a895029b532a5b4a68c514a1f42e73ce49a13365ccad9552a252c9d9332464748a90d2023ec798eb1c63745f8b311e1cc2882503a048790ea1c43786c0ca1882bef),
    (77, 0xdc7b8b4a6e509b777082dbe0769ed8dafb7026d2dadb681ec3d85b141ebdd7e0b5c6bad73af026b5d6e0b596b1d680f566b005ab80ea2d4fa9b5584d43a975483d39a674ae9196fa80366ecdb9973a84cd99933983cdf9af31e710999b3502cd0072f65dcc40f2e660058f2c963bc6f9002e38b238e81e34b218cf1b04c578ab11632098a710e30078b314620c5c1311e27058940e1bc3587c1e19c3a0b09e10c198542602c120af7decbcf7e025eebe97aef35f60b7b6f982bd17a815e3bc57941ddabad7841dddbb3756ef84bb806ec01ba575015cfb9d736e884b89702e503b8b71ae1dbfb9016e101b796f815b2b636c2d6da8b681abd581055fc0d7bafa0ab6573055ac0d67ad20ab301ac406aed5eac00e9a530a5749e9bd3b0d4ce97d2aa4d4e42d22a434828fd1ea481a8b512a1b4268cd1d0d45688d0ca1146c2cfda020a7f819f13de7e039ed3e814f39e53a27a849df3ba78839d33ae754ed093826fcb69c4126e4db96b36a6f059af35a5a4d90934e694b39a33542cc999132c1cc598930e6384)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlanPivot27 : Rows := ([(35, 0x4c097f3041cbc9772ea5e8493f27a4a4878ed280348f9192224245d9241a3f47b8ef1ce2bc810d1aa34c5c8ad1ac2c668cb16e2ac648ce1a30c608b5152310589f1481450031162544989a12224488960e20c408840e1d43b87b0f21f0586b0d814308650c6198485b0b8142a8530ac1c2484a0a0fc21841088241c83a0a0cc188340e0840c80f04e0b0581f02e034140900e014018010102bfd7f8fedfd3fe0bbbf756cfd95a232a603b6f682a9d4e9cb33a55ca68dfc2b838630f41b4ae8dd0b9f72ce51c93622b6d58e17c1b82f04dfbbf37987623b9f736c7d8da62c6d4ba954f29751094728a4ac8b8f502b84f08e07c0b7defade41c8ce82d0393b26e0fbff6b2cdd47e03bfc348661ba03265feb5766aa3700dfc178338ad219eb3ce46c8b82efdda7b2f51692d079071cb7cef80bc17c2e93cf19df22643c157ead3596a854fa4dc97defbd42c05b0aa473b642bf3696cad41a7b26a4b6f6de81642a0dde1bb775ee8da9b4366ecbd91b0351e9dd35a5b4968ed17a2743683cfd9ef2d657cab94b27e4ac8f8f70b611c1b81b02600bf97c2e5dbab716d6d75a9b47686cf59cb3164ec758bb135c2b7563ab7566ab554aa353ea6548a874fe9ad31a594a28bd13a1d42a734e399f3325c4ac95329e5249c93124246c8990b1fe3e4788e91c236c5e8b111a1c427823036040780e81c03706b0c81842b6f),
    (77, 0xdc7b8b4a6e409b777002dbc0769ed8dafb6c26d2dadb641ec3d85b101ebdd7c0b5c6bad73aec26b5d6c0b596b1d660f566af05ab40ea2d4fa9b5504d43a975403d39a674ae9196fa7c366ecdb9973a04cd99933903cdf9af31e700999b3482cce072f65dcc20f2e65f058f2c963bc6f8fc2e38b238e41e34b218cf1a84c578ab11631098a710e2f078b314620c5a1311e26058900e1bc358781e19c380b09e10c198502602c100af7decbcf7dc25eebe97aef35f50b7b6f902bd17a415e3bc57901ddabad7801dddbb3756ef04bb606eb81ba574c15cfb9d736e804b89702e483b8b71ae1dbfb8e16e081b796f415b2b636c2d6da8b661abd580055f80d7baf80ab6572055a80d67ad00ab281ac206aed5eabe0e9a530a5749e9bd3a0d4ce97d2aa4d4e02d22a434828fd1ea461a8b512a1b4268cd1c0d45688d0ca114682cfda000a7f019f13de7d839ed3e414f39e53a27a049df3ba78039d33ae754ec093826fcb69c2126e4db96b36a6e859af35a5a4d80934e694b39a33502cc99913281cc598930e6304)] : List (ℕ × ℕ)).flatMap (fun t => unpackPlan 7 11 t.1 t.2)

def negativePlan : ℕ → Rows
  | 0 => negativePlanPivot0
  | 1 => negativePlanPivot1
  | 2 => negativePlanPivot2
  | 3 => negativePlanPivot3
  | 4 => negativePlanPivot4
  | 5 => negativePlanPivot5
  | 6 => negativePlanPivot6
  | 7 => negativePlanPivot7
  | 8 => negativePlanPivot8
  | 9 => negativePlanPivot9
  | 10 => negativePlanPivot10
  | 11 => negativePlanPivot11
  | 12 => negativePlanPivot12
  | 13 => negativePlanPivot13
  | 14 => negativePlanPivot14
  | 15 => negativePlanPivot15
  | 16 => negativePlanPivot16
  | 17 => negativePlanPivot17
  | 18 => negativePlanPivot18
  | 19 => negativePlanPivot19
  | 20 => negativePlanPivot20
  | 21 => negativePlanPivot21
  | 22 => negativePlanPivot22
  | 23 => negativePlanPivot23
  | 24 => negativePlanPivot24
  | 25 => negativePlanPivot25
  | 26 => negativePlanPivot26
  | 27 => negativePlanPivot27
  | _ => []

set_option maxRecDepth 12000 in
def negativeSeedPart0 : Array ℕ := #[
  0, 1, 3, 2, 3, 2, 6, 11,
  16, 25, 34, 36, 38, 40, 42, 43,
  44, 45, 46, 47, 49, 50, 52, 53,
  55, 57, 58, 61, 62, 65, 66, 67,
  68, 69, 70, 71, 72, 73, 75, 76,
  78, 79, 82, 83, 87, 92, 96, 101,
  113, 115, 117, 119, 4, 5, 120, 122,
  5, 4
]

def negativeSeed : Array ℕ := negativeSeedPart0

def negativeRead := negativeIndex.read 4 6
def negativeBasis : Rows := negativeIndex.rows 4 6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeShape : basisShape negativeBasis 28 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeNodup : negativeBasis.all (fun r => decide r.Nodup) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeCovered : baseHintsCheck negativeBase negativeRead negativeSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
def groupColumns0 : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight0 : Rows := [
  ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq0 : negRows negativeBasis 0 = groupRight0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq0 : columnsMatch 4 groupRight0 0 groupColumns0 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt0 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 0) 0 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 0) 4 4 0 0
    groupRight0 groupColumns0 groupRightEq0 (by decide +kernel) groupColumnsEq0 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns1 : List ℕ := [
  0x1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight1 : Rows := [
  []]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq1 : negRows negativeBasis 1 = groupRight1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq1 : columnsMatch 4 groupRight1 0 groupColumns1 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt1 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 1) 1 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 1) 4 4 1 1
    groupRight1 groupColumns1 groupRightEq1 (by decide +kernel) groupColumnsEq1 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns2 : List ℕ := [
  0, 0x1, 0x3e, 0xfffffffffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0, 0x1ffc6, 0xffe0000, 0x3f0000000, 0x1ffc000000c8, 0,
  0x1, 0x7ffe00070000002, 0x7f800000000000010, 0x3800000000000f00, 0x7f80000000000000000, 0xf8000003e00c900e0000, 0xff00000000000000000000, 0x10000000000000000000100,
  0x2000079c000000000007000, 0, 0, 0, 0, 0x3c070000003c003120700000, 0x3c00008000000200000000000, 0xcc018000000c0004241800000,
  0x40010000004400000000000, 0x77486920000348800006920008, 0x180000000000000000000000000, 0x18000000000, 0x2000300008a4800000000009220, 0x580000001000000060000000020, 0x2149000000000012400, 0x200020000000000000000000000,
  0x83c3c00fd200000000380000014, 0, 0, 0, 0, 0, 0, 0x81100a00000050008000a000000,
  0x40100240000011001400240040, 0x62004000000200000004000000, 0x808a094800004a2086809480080, 0x80000000000000128000000000, 0x400000000000000000000000000, 0x500000000000000050000000000, 0x100000000000, 0x200010006860000000000018000,
  0x412000000000004800, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight2 : Rows := [
  [11], [6,12], [6,35], [9,28], [13,35], [31,32], [6,9,43], [6,9,45], [6,14,18], [6,14,31], [6,14,33], [6,14,51],
  [6,19,31], [6,19,33], [6,19,51], [6,31,50], [6,33,50], [7,16,28], [7,16,43], [7,16,45], [7,24,28], [7,24,43], [7,24,45], [7,26,28],
  [7,26,45], [7,28,42], [7,28,44], [7,42,45], [8,12,16], [8,12,24], [8,12,26], [8,16,35], [8,24,35], [8,26,35], [9,16,43], [9,16,45],
  [9,24,43], [9,24,45], [9,26,45], [9,30,46], [9,30,48], [9,32,46], [9,32,48], [9,42,45], [9,46,49], [12,16,25], [12,16,27], [12,16,28],
  [12,16,43], [12,16,45], [12,24,27], [12,24,28], [12,24,43], [12,24,45], [12,26,28], [12,26,45], [12,28,42], [12,28,44], [12,42,45], [13,14,31],
  [13,14,33], [13,14,51], [13,19,31], [13,19,33], [13,19,51], [13,31,50], [13,33,50], [15,19,31], [15,19,33], [15,19,35], [15,19,51], [15,31,50],
  [15,32,35], [15,33,50], [15,35,50], [16,25,35], [16,27,35], [16,28,35], [16,35,43], [16,35,45], [17,24,28], [17,24,43], [17,24,45], [17,26,28],
  [17,26,45], [17,28,42], [17,28,44], [17,42,45], [18,31,50], [19,31,34], [24,27,35], [24,28,35], [24,35,43], [24,35,45], [25,26,28], [25,26,45],
  [25,28,42], [25,28,44], [26,28,35], [26,35,45], [28,35,42], [28,35,44], [28,43,44], [29,32,46], [29,32,48], [31,34,50], [32,47,48], [35,42,45]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq2 : negRows negativeBasis 2 = groupRight2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq2 : columnsMatch 4 groupRight2 0 groupColumns2 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt2 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 2) 2 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 2) 4 4 2 108
    groupRight2 groupColumns2 groupRightEq2 (by decide +kernel) groupColumnsEq2 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns3 : List ℕ := [
  0, 0, 0x7ff, 0x7ffffffffffffffffffffffffffffffffff800, 0, 0, 0, 0,
  0, 0x3ff803, 0x1ffc00000, 0, 0, 0x7ffe0000181c, 0x1800000000000, 0xffe000000000000,
  0x1ff000000600000060, 0, 0x1ffffe000008000000000a1, 0x1ffe0000e00000007800000000, 0xffe000000000f00000000001e000, 0x3ff006000000700000e000001c00304, 0, 0xc0000000000000700000000000e0000,
  0x10000780000038001000000000002000, 0xfe0000000000000000000038000000000, 0x300001e0000000000000800000000, 0x1000000000000000000000040000000000, 0xe0040000e00000000000009000000000, 0x3e0000000000001c000007000000e000408, 0x40320000003220000000000000000000100, 0x180000000000000600000180000030000010,
  0xe01c4000000c440000000000000000000600, 0x3282000080000001a410006939800d2400000, 0x400c000300000000000000000000000000000, 0x92000000000124000, 0x3800001c001880006008200000000000000000, 0x18000004002800002000124000000000248000, 0x4100008010400000000000000000, 0x6b1b2010c80000000000000001000000000042,
  0xa200000000000000000000000080, 0, 0, 0x440000010020080000000000200000000000, 0x501000015000000000000012000000000, 0x81060050900000000000000000000000, 0x441a0000000a000000000000264000000000, 0x45a00000000000010800000a00480340000800,
  0x14002500000000082000024000004800000, 0x2000002000000001000000400100480001000, 0x44928000a00000010504000948400129000000, 0, 0, 0, 0, 0x2000000800d00000c000048000000000090000,
  0x10000000000400000020980000000000300000, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight3 : Rows := [
  [4,13], [4,34], [8,16], [8,24], [8,26], [11,13], [11,34], [13,35], [16,25], [16,27], [24,27], [4,8,42],
  [4,8,44], [4,15,19], [4,15,30], [4,15,32], [4,15,50], [4,18,30], [4,18,32], [4,18,50], [4,30,51], [4,32,51], [5,16,28], [5,16,43],
  [5,16,45], [5,24,28], [5,24,43], [5,24,45], [5,26,28], [5,26,45], [5,28,42], [5,28,44], [5,42,45], [8,11,42], [8,11,44], [8,14,21],
  [8,14,23], [8,14,39], [8,14,41], [8,20,23], [8,20,39], [8,20,41], [8,22,41], [8,28,42], [8,28,44], [8,38,41], [8,42,45], [9,13,28],
  [9,28,34], [10,16,28], [10,16,43], [10,16,45], [10,24,28], [10,24,43], [10,24,45], [10,26,28], [10,26,45], [10,28,42], [10,28,44], [10,42,45],
  [11,15,19], [11,15,30], [11,15,32], [11,15,50], [11,18,30], [11,18,32], [11,18,50], [11,30,51], [11,32,51], [13,14,31], [13,14,33], [13,14,51],
  [13,16,28], [13,16,43], [13,16,45], [13,19,31], [13,19,33], [13,19,51], [13,24,28], [13,24,43], [13,24,45], [13,26,28], [13,26,45], [13,28,42],
  [13,28,44], [13,31,32], [13,31,50], [13,33,50], [13,42,45], [14,21,25], [14,21,27], [14,21,38], [14,21,40], [14,23,25], [14,23,27], [14,23,40],
  [14,25,39], [14,25,41], [14,27,39], [14,27,41], [14,39,40], [15,16,38], [15,16,40], [15,19,31], [15,19,33], [15,19,35], [15,19,51], [15,31,32],
  [15,31,50], [15,32,35], [15,33,50], [15,35,50], [16,21,38], [16,21,40], [16,23,40], [16,28,34], [16,29,43], [16,29,45], [16,34,43], [16,34,45],
  [16,39,40], [16,43,44], [18,31,32], [18,31,50], [19,31,34], [20,23,25], [20,23,27], [20,23,40], [20,25,39], [20,25,41], [20,27,39], [20,27,41],
  [22,27,41], [24,28,34], [24,29,43], [24,29,45], [24,34,43], [24,34,45], [25,38,41], [26,28,34], [26,34,45], [27,28,42], [27,38,41], [27,42,45],
  [28,34,42], [28,34,44], [29,42,45], [31,32,34], [31,32,51], [31,34,50], [34,42,45]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq3 : negRows negativeBasis 3 = groupRight3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq3 : columnsMatch 4 groupRight3 0 groupColumns3 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt3 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 3) 3 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 3) 4 4 3 151
    groupRight3 groupColumns3 groupRightEq3 (by decide +kernel) groupColumnsEq3 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns4 : List ℕ := [
  0, 0, 0xff, 0xffffffffffffffffffffffffff00, 0, 0, 0, 0,
  0, 0x3f00, 0x7ffc001, 0x1fff800c00e, 0x60000000000, 0, 0, 0x3ff80018000010,
  0xfc0000000000000, 0x1000000000000000, 0x7e1c0020000000700, 0x7ff80000000000000000, 0x1800000000001e0000000, 0xff80000000180000030060, 0x10000006240000000000902, 0,
  0, 0xfe0000000000000020000000, 0x600780000000e00000000, 0x1000000000000000240000000, 0xe0803800000001000000000, 0x60000000000006000000c0080, 0x1832000c898480000000001224, 0x800000100000,
  0x1e1c400311609000000000024c8, 0xe6801000002b000060000000011, 0x1006003000000000006000000000, 0x6200000000000003000000600000, 0, 0xc000001800000, 0xee00000000000000000000000000, 0x28010000001e00040000003800,
  0x54000000000000000, 0, 0, 0x90000280200000000480000000, 0x504054000000008000000000, 0x84d42400000009900000000, 0x91a00028000000000000000000, 0x1140000000000010000002000000,
  0x2009000000000292008054000, 0x8000000000010000000000, 0x1104002000000010d040121a8000, 0xa000000000000025000004a00000, 0x400000000000000000000000000, 0x400000000000000a000001400000, 0x8800000000000020000004000000, 0,
  0, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight4 : Rows := [
  [5,28], [6,17], [6,25], [6,27], [10,28], [16,25], [16,27], [24,27], [4,13,17], [4,13,25], [4,13,27], [4,17,34],
  [4,25,34], [4,27,34], [5,6,43], [5,6,45], [5,16,43], [5,16,45], [5,24,43], [5,24,45], [5,26,45], [5,30,46], [5,30,48], [5,32,46],
  [5,32,48], [5,42,45], [5,46,49], [6,10,43], [6,10,45], [6,15,20], [6,15,22], [6,15,38], [6,15,40], [6,21,22], [6,21,38], [6,21,40],
  [6,23,40], [6,29,43], [6,29,45], [6,39,40], [6,43,44], [7,13,28], [7,28,34], [10,16,43], [10,16,45], [10,24,43], [10,24,45], [10,26,45],
  [10,30,46], [10,30,48], [10,32,46], [10,32,48], [10,42,45], [10,46,49], [11,13,17], [11,13,25], [11,13,27], [11,17,34], [11,25,34], [11,27,34],
  [12,28,34], [13,17,28], [13,17,35], [13,25,28], [13,25,35], [13,27,28], [13,27,35], [14,21,25], [14,21,27], [14,21,38], [14,21,40], [14,23,25],
  [14,23,27], [14,23,40], [14,25,39], [14,25,41], [14,27,39], [14,27,41], [14,39,40], [15,16,38], [15,16,40], [16,21,38], [16,21,40], [16,23,40],
  [16,29,43], [16,29,45], [16,39,40], [16,43,44], [17,28,34], [20,23,25], [20,23,27], [20,23,40], [20,25,39], [20,25,41], [20,27,39], [20,27,41],
  [22,27,41], [24,29,43], [24,29,45], [25,28,34], [25,38,41], [27,28,34], [27,28,42], [27,38,41], [27,42,45], [28,30,33], [28,33,47], [28,33,49],
  [29,42,45], [30,33,46], [30,33,48], [33,46,49]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq4 : negRows negativeBasis 4 = groupRight4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq4 : columnsMatch 4 groupRight4 0 groupColumns4 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt4 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 4) 4 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 4) 4 4 4 112
    groupRight4 groupColumns4 groupRightEq4 (by decide +kernel) groupColumnsEq4 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns5 : List ℕ := [
  0, 0x1, 0x3e, 0xfffffffffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0x1, 0x1ffc0, 0xffe0006, 0x7ff0060008, 0x1f8000000000, 0,
  0, 0x1fe00000000010, 0x7ffe0038000000002, 0x7f80000000000000000, 0xe00000780000, 0x7f8000000000000000000, 0xf8000003e00480300001c0, 0x10000780007000003800000,
  0x20000000000000000080000, 0, 0, 0, 0, 0x3c0800000020000000000000, 0x3c00038003c000900c0000e00, 0x401000000440000000000000,
  0xc0c00c000c000120100003000, 0x30000000000000000000000000, 0x1c4b4234803488000000000d248, 0x200030000880009200004900020, 0x600000000, 0x1100012400009200000, 0x430000002000000001800000020, 0x8cfc0f8062000001c0000000014,
  0x200010000000000000000000000, 0, 0, 0, 0, 0, 0, 0x101004010001100000050020480,
  0x840100500050000002000014000, 0x80a0884a004a2000021a0052900, 0x180200200020000000000008000, 0x400000000000000000000000000, 0x10000000000000004a00000000, 0x4000000000, 0x420000000000000001400000000, 0x400004800002400000,
  0x20002000580001800000c000000, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight5 : Rows := [
  [5], [7,13], [7,34], [8,29], [12,34], [30,33], [6,17,29], [6,17,42], [6,17,44], [6,25,29], [6,25,42], [6,25,44],
  [6,27,29], [6,27,44], [6,29,43], [6,29,45], [6,43,44], [7,8,42], [7,8,44], [7,15,19], [7,15,30], [7,15,32], [7,15,50], [7,18,30],
  [7,18,32], [7,18,50], [7,30,51], [7,32,51], [8,17,42], [8,17,44], [8,25,42], [8,25,44], [8,27,44], [8,31,47], [8,31,49], [8,33,47],
  [8,33,49], [8,43,44], [8,47,48], [9,13,17], [9,13,25], [9,13,27], [9,17,34], [9,25,34], [9,27,34], [12,15,30], [12,15,32], [12,15,50],
  [12,18,30], [12,18,32], [12,18,50], [12,30,51], [12,32,51], [13,17,24], [13,17,26], [13,17,29], [13,17,42], [13,17,44], [13,25,26], [13,25,29],
  [13,25,42], [13,25,44], [13,27,29], [13,27,44], [13,29,43], [13,29,45], [13,43,44], [14,18,30], [14,18,32], [14,18,34], [14,18,50], [14,30,51],
  [14,32,51], [14,33,34], [14,34,51], [16,25,29], [16,25,42], [16,25,44], [16,27,29], [16,27,44], [16,29,43], [16,29,45], [16,43,44], [17,24,34],
  [17,26,34], [17,29,34], [17,34,42], [17,34,44], [18,30,35], [19,30,51], [24,27,29], [24,27,44], [24,29,43], [24,29,45], [25,26,34], [25,29,34],
  [25,34,42], [25,34,44], [27,29,34], [27,34,44], [28,33,47], [28,33,49], [29,34,43], [29,34,45], [29,42,45], [30,35,51], [33,46,49], [34,43,44]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq5 : negRows negativeBasis 5 = groupRight5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq5 : columnsMatch 4 groupRight5 0 groupColumns5 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt5 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 5) 5 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 5) 4 4 5 108
    groupRight5 groupColumns5 groupRightEq5 (by decide +kernel) groupColumnsEq5 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns6 : List ℕ := [
  0, 0, 0x3f, 0x1fffffffffffffffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0x7fffc1, 0x7f800002, 0, 0xfffff8000000d, 0x10000000000000, 0x3fe00000800001c0, 0x3fc000000000000010,
  0xfffc000e0000000000004, 0, 0, 0xff00001c000000703800020, 0, 0x1f00000000000003800000000, 0x3ffe001007c00320000000003e40, 0x1c000700000000000000000000020,
  0x600000000000e000001c01c000000, 0x84000902000000000000000000000, 0, 0x1204000000000000000000000, 0x8c000000000000000000000000000, 0x1e0000004000000e0000000200, 0xff00000000078000c4000000003c080, 0x7000e0000008800000300000004400,
  0x300000000001800030800000000c0100, 0x41900322000000001500d20880000000, 0x192000400000691000010000000348800, 0xe00070000018000000000000000000000, 0x124003004124800000, 0x20000000001000000000000, 0x600020000048000248004008249000000, 0xc0000000000000000000000,
  0x1bbe211c44000000002a1000000000001a, 0x80001807000000000000000000000, 0x8000400000000000000000000000, 0, 0, 0, 0, 0x4802900000022000008400000011000,
  0x10c0000008000a00000000041000500000, 0x10690012000009440000008000004a2000, 0x100402090000400000008282000200000, 0, 0, 0, 0, 0x400000000000000300006000060000000,
  0x8000400000b0000090000010412000000, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight6 : Rows := [
  [4,7], [5,35], [7,11], [7,35], [10,35], [14,18], [4,9,17], [4,9,25], [4,9,27], [4,17,24], [4,17,26], [4,17,29],
  [4,17,42], [4,17,44], [4,25,26], [4,25,29], [4,25,42], [4,25,44], [4,27,29], [4,27,44], [4,29,43], [4,29,45], [4,43,44], [5,14,31],
  [5,14,33], [5,14,51], [5,19,31], [5,19,33], [5,19,51], [5,31,50], [5,33,50], [7,9,28], [7,14,31], [7,14,33], [7,14,51], [7,16,28],
  [7,16,43], [7,16,45], [7,19,31], [7,19,33], [7,19,51], [7,24,28], [7,24,43], [7,24,45], [7,26,28], [7,26,45], [7,28,42], [7,28,44],
  [7,31,32], [7,31,50], [7,33,50], [7,42,45], [8,29,35], [9,11,17], [9,11,25], [9,11,27], [9,17,28], [9,17,35], [9,25,28], [9,25,35],
  [9,27,28], [9,27,35], [10,14,31], [10,14,33], [10,14,51], [10,19,31], [10,19,33], [10,19,51], [10,31,50], [10,33,50], [11,17,24], [11,17,26],
  [11,17,29], [11,17,42], [11,17,44], [11,25,26], [11,25,29], [11,25,42], [11,25,44], [11,27,29], [11,27,44], [11,29,43], [11,29,45], [11,43,44],
  [14,17,36], [14,20,36], [14,22,36], [14,30,33], [14,30,51], [14,32,51], [14,33,34], [14,34,51], [16,18,20], [16,18,22], [16,18,37], [16,20,36],
  [16,22,36], [17,24,28], [17,24,35], [17,24,43], [17,24,45], [17,26,28], [17,26,35], [17,26,45], [17,28,42], [17,28,44], [17,29,35], [17,35,42],
  [17,35,44], [17,42,45], [18,20,23], [18,23,37], [18,30,35], [19,30,33], [19,30,51], [20,23,36], [25,26,28], [25,26,35], [25,26,45], [25,28,42],
  [25,28,44], [25,29,35], [25,35,42], [25,35,44], [27,29,35], [27,35,44], [28,43,44], [29,35,43], [29,35,45], [30,33,35], [30,33,50], [30,35,51],
  [35,43,44]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq6 : negRows negativeBasis 6 = groupRight6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq6 : columnsMatch 4 groupRight6 0 groupColumns6 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt6 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 6) 6 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 6) 4 4 6 133
    groupRight6 groupColumns6 groupRightEq6 (by decide +kernel) groupColumnsEq6 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns7 : List ℕ := [
  0, 0, 0xf, 0x1ffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0x7f0, 0x7f800, 0x3ffff80000, 0x1fffc0000000f0, 0x1ffe0000000000000, 0x60000000000780000, 0x7f80000000000000000,
  0x3800000003c000000000, 0x3ff8000000000003800701, 0, 0, 0, 0xfc0400600000c0000000006, 0, 0x104000000000000000000000,
  0x600000780000f04000007811, 0xf8000000001e000003c08000a, 0x80000000000000000000, 0x30000000000e000001c0100004, 0xc0100100000000000000000008, 0x350818000003220000644000000, 0x403000000000000000000000000, 0x6000000c440001888000000,
  0xb3c800000000000000000000000, 0, 0, 0x1000600008000000008000800120, 0x600880003100000008800, 0xa11000005010001010240, 0x1000201002100008200000021000, 0,
  0x2805200014400000052000, 0, 0x1041c0000000000000000000, 0xdc00a8000035000042a00200000, 0x5000000000080000010000000, 0x20005000004a000081400400000, 0xcaa080000010900002120000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x100000342680001a020002068480,
  0x400000400000800000004000, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight7 : Rows := [
  [12,19], [16,20], [16,22], [20,23], [4,7,19], [4,7,30], [4,7,32], [4,7,50], [4,12,30], [4,12,32], [4,12,50], [5,19,31],
  [5,19,33], [5,19,35], [5,19,51], [5,31,50], [5,32,35], [5,33,50], [5,35,50], [6,9,20], [6,9,22], [6,9,38], [6,9,40], [6,12,30],
  [6,12,32], [6,12,50], [6,20,24], [6,20,26], [6,20,39], [6,20,41], [6,22,24], [6,22,26], [6,22,41], [6,24,38], [6,24,40], [6,26,38],
  [6,26,40], [6,38,41], [7,11,19], [7,11,30], [7,11,32], [7,11,50], [7,16,38], [7,16,40], [7,19,31], [7,19,33], [7,19,35], [7,19,51],
  [7,31,32], [7,31,50], [7,32,35], [7,33,50], [7,35,50], [8,20,24], [8,20,26], [8,20,39], [8,20,41], [8,22,24], [8,22,26], [8,22,41],
  [8,24,38], [8,24,40], [8,26,38], [8,26,40], [8,38,41], [9,16,38], [9,16,40], [10,19,31], [10,19,33], [10,19,35], [10,19,51], [10,31,50],
  [10,32,35], [10,33,50], [10,35,50], [11,12,30], [11,12,32], [11,12,50], [12,16,37], [12,21,37], [12,23,37], [12,31,32], [12,31,50], [12,32,35],
  [12,33,50], [12,35,50], [16,18,37], [16,24,38], [16,24,40], [16,26,38], [16,26,40], [16,38,41], [18,23,37], [19,30,33], [19,30,51], [20,24,27],
  [20,25,39], [20,25,41], [20,27,39], [20,27,41], [22,24,27], [22,27,41], [23,24,38], [23,38,41], [24,27,38], [24,27,40], [25,38,41], [27,38,41],
  [30,33,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq7 : negRows negativeBasis 7 = groupRight7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq7 : columnsMatch 4 groupRight7 0 groupColumns7 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt7 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 7) 7 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 7) 4 4 7 109
    groupRight7 groupColumns7 groupRightEq7 (by decide +kernel) groupColumnsEq7 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns8 : List ℕ := [
  0, 0, 0x1ff, 0x3ffffffffffffffffffffffffffffffe00, 0, 0, 0, 0,
  0, 0x3fffe00, 0x3fc000000, 0xffffc00000e07, 0, 0x7ff0000000003018, 0xf800000000000c001, 0xff00000000000000000,
  0x3ff0018030001c00000000, 0x7c00000000000e000000000, 0x1fff801f00680000000001f4000, 0x7e000800000000c0030000000060, 0, 0, 0, 0x8000000000000000000000000000,
  0x20001c000000000000000000000, 0xf00000000000003000c0000000080, 0x24000000000000000000020, 0x100000000000000400100000000000, 0x6080000480000000000000000000c0, 0xfa00000f0021070000000001c21010a, 0x10030c00000000000000000000000000, 0x60000007000421800000000060420014,
  0x3801c3000000000000000000000000100, 0xca08000191000069a18006001a4000000, 0x1003000020000840000000802400840200, 0, 0, 0, 0, 0x2c6c800000003e00090000000003e08000,
  0xe2200000040003800000000000, 0x200090000000000000000000000, 0x8000060000000000000000000000, 0x110600000000000002004000000000000, 0x55400000000000140050000000000, 0x4000000000000000000000000000, 0x1105a28000000000026841a0000000000, 0x368000014800108a004819204a81081400,
  0x5000000400000200000000008000000, 0x800000090002104001022409102102800, 0x324a000104800009404008000250000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight8 : Rows := [
  [6,9], [6,24], [6,26], [8,24], [8,26], [14,21], [14,23], [20,23], [24,27], [4,6,29], [4,6,42], [4,6,44],
  [4,8,42], [4,8,44], [4,9,13], [4,9,34], [4,13,24], [4,13,26], [4,13,29], [4,13,42], [4,13,44], [4,24,34], [4,26,34], [4,29,34],
  [4,34,42], [4,34,44], [5,24,28], [5,24,43], [5,24,45], [5,26,28], [5,26,45], [5,28,42], [5,28,44], [5,42,45], [6,11,29], [6,11,42],
  [6,11,44], [6,12,29], [6,12,42], [6,12,44], [6,14,39], [6,14,41], [6,20,39], [6,20,41], [6,22,41], [6,28,42], [6,28,44], [6,29,35],
  [6,35,42], [6,35,44], [6,38,41], [6,42,45], [8,11,42], [8,11,44], [8,14,39], [8,14,41], [8,20,39], [8,20,41], [8,22,41], [8,28,42],
  [8,28,44], [8,38,41], [8,42,45], [9,11,13], [9,11,34], [9,13,28], [9,13,35], [9,28,34], [10,24,28], [10,24,43], [10,24,45], [10,26,28],
  [10,26,45], [10,28,42], [10,28,44], [10,42,45], [11,13,24], [11,13,26], [11,13,29], [11,13,42], [11,13,44], [11,24,34], [11,26,34], [11,29,34],
  [11,34,42], [11,34,44], [12,19,21], [12,19,23], [12,19,36], [12,21,37], [12,23,37], [13,14,36], [13,24,28], [13,24,35], [13,24,43], [13,24,45],
  [13,26,28], [13,26,35], [13,26,45], [13,28,42], [13,28,44], [13,29,35], [13,35,42], [13,35,44], [13,42,45], [14,19,36], [14,25,39], [14,25,41],
  [14,27,39], [14,27,41], [14,39,40], [18,23,37], [20,25,39], [20,25,41], [20,27,39], [20,27,41], [22,27,41], [23,24,38], [23,38,41], [24,28,34],
  [24,29,43], [24,29,45], [24,34,43], [24,34,45], [25,38,41], [26,28,34], [26,34,45], [27,28,42], [27,38,41], [27,42,45], [28,34,42], [28,34,44],
  [29,42,45], [34,42,45]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq8 : negRows negativeBasis 8 = groupRight8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq8 : columnsMatch 4 groupRight8 0 groupColumns8 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt8 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 8) 8 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 8) 4 4 8 134
    groupRight8 groupColumns8 groupRightEq8 (by decide +kernel) groupColumnsEq8 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns9 : List ℕ := [
  0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0, 0x60, 0x3ff80, 0x7c0380, 0xff800020, 0, 0, 0xff001c0000,
  0x10000800000, 0x7e0000000001, 0x1800707001c00, 0x6000000000000, 0x1800787881e021, 0x20000000000000, 0x20e0000000000, 0,
  0, 0xfffffffc0000000000002, 0x120000000000, 0x24300000000000, 0x40000000000, 0, 0, 0,
  0, 0, 0, 0x19810000600040, 0x408989062480, 0x1ffff000000fc0000000000004, 0x8801212284908, 0x3fffe000000003f000408080020018,
  0x2020008000, 0xffc00000000000000026280000000002, 0x1e000f000000000000000000000, 0xf004002200110003c1040000000000000, 0x1c000e0000000000000000000000, 0x7c02080000000000000, 0x7ff0fc1e200f10000000000000000000000, 0x3000802000100078004100000000000000,
  0xf800f00e0007000000400000000000000000, 0, 0, 0, 0, 0x18d100000000000188840000000000000000, 0x210011324459222200008200000000000000, 0xe72200000000000e11080000000000000000,
  0x22000000000000000011014444511254, 0x400100008000022100000000000000000, 0x4a4044048882444480010400000000000000, 0x800200010000044200000000000000000, 0x948088091104888900020800000000000000]

set_option maxRecDepth 16000 in
def groupRight9 : Rows := [
  [12,15], [20,36], [32,51], [33,34], [34,51], [4,7,15], [4,30,51], [5,6,31], [5,6,33], [5,6,51], [5,13,31], [5,13,33],
  [5,13,51], [5,15,31], [5,15,33], [5,15,35], [5,15,51], [5,31,34], [6,10,31], [6,10,33], [6,10,51], [6,30,33], [6,30,51], [7,11,15],
  [7,13,31], [7,13,33], [7,13,51], [7,15,31], [7,15,33], [7,15,35], [7,15,51], [7,31,34], [10,13,31], [10,13,33], [10,13,51], [10,15,31],
  [10,15,33], [10,15,35], [10,15,51], [10,31,34], [11,30,51], [12,17,21], [12,17,23], [12,17,36], [12,21,22], [12,22,36], [12,31,34], [13,30,33],
  [13,30,51], [14,17,36], [14,22,36], [15,30,33], [15,30,51], [16,22,36], [20,32,38], [20,32,40], [20,32,42], [20,32,49], [20,32,53], [20,32,55],
  [20,34,38], [20,34,40], [20,34,42], [20,34,49], [20,34,53], [20,34,55], [20,38,48], [20,38,50], [20,38,52], [20,38,54], [20,40,43], [20,40,48],
  [20,40,50], [20,40,52], [20,40,54], [20,42,48], [20,42,50], [20,42,52], [20,42,54], [20,48,53], [20,48,55], [20,49,50], [20,50,53], [20,50,55],
  [32,37,38], [32,37,49], [32,37,53], [32,37,55], [32,38,41], [32,39,49], [32,39,53], [32,39,55], [32,41,42], [32,41,49], [32,41,53], [32,41,55],
  [32,43,49], [32,43,53], [32,43,55], [32,49,52], [32,49,54], [34,37,38], [34,37,49], [34,37,53], [34,37,55], [34,38,41], [34,39,49], [34,39,53],
  [34,39,55], [34,41,42], [34,41,49], [34,41,53], [34,41,55], [34,43,49], [34,43,53], [34,43,55], [34,49,52], [34,49,54], [36,38,41], [36,41,42],
  [36,41,49], [36,41,51], [36,41,53], [36,41,55], [36,43,49], [36,43,51], [36,43,53], [36,43,55], [38,41,48], [38,41,50], [38,41,52], [38,41,54],
  [41,42,48], [41,42,50], [41,48,53], [41,48,55], [41,49,50], [41,50,53], [41,50,55], [43,48,53], [43,48,55], [43,49,50], [43,50,53], [43,50,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq9 : negRows negativeBasis 9 = groupRight9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq9 : columnsMatch 4 groupRight9 0 groupColumns9 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt9 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 9) 9 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 9) 4 4 9 144
    groupRight9 groupColumns9 groupRightEq9 (by decide +kernel) groupColumnsEq9 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns10 : List ℕ := [
  0, 0, 0x1f, 0x7ffffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0, 0, 0, 0x7fe0, 0x3f8000, 0x1fc08000, 0x7e00000e0, 0,
  0, 0xf800000000, 0, 0x1f01e00f8003, 0x800000000, 0x1e00600300004, 0x3000000001, 0x7ffffffe000000000008,
  0x5000000000, 0, 0, 0x18000000000c001c00726, 0x200000000000000000000, 0xe80000000630006401900, 0x40020010000, 0x19c0018806200,
  0xd80000000000040020000, 0, 0, 0, 0, 0x7fffff000000000000000000000, 0x3f80000000000007e000000000000, 0x1fffffff800000000000000000000000000,
  0x1f80000000000000, 0x3fe0000000000000000000000000000000000, 0x40000007c080001f00000000000a800000008, 0x7c000000040000001600000000a9028a142850, 0x78010001e000001e082000000000000, 0x800000001520514285080, 0x3f803e00f8002003e001003e0104000001000410, 0x180020008000000200000020000000000000000,
  0x7c07fc00f0000403c000003c00208000000000000, 0, 0, 0, 0, 0xc680001000008040000004000410000000000000, 0x10808446110880184422018442000000000000000, 0x73900000000000000000000000000000000000000,
  0x10899221100648844064884000000000000000, 0xa000010280000028000820000000000000, 0x25221100442200011088001108000000000000000, 0x14000020500000050001040000000000000, 0x4a442200884400022110002210000000000000000]

set_option maxRecDepth 16000 in
def groupRight10 : Rows := [
  [14,17], [14,22], [16,22], [18,37], [38,41], [6,9,22], [6,9,38], [6,9,40], [6,22,24], [6,22,26], [6,22,41], [6,24,38],
  [6,24,40], [6,26,38], [6,26,40], [7,8,14], [7,14,25], [7,14,27], [7,14,38], [7,14,40], [7,16,38], [7,16,40], [8,22,24], [8,22,26],
  [8,22,41], [8,24,38], [8,24,40], [8,26,38], [8,26,40], [9,14,25], [9,14,27], [9,14,38], [9,14,40], [9,16,38], [9,16,40], [12,15,37],
  [12,17,19], [12,17,37], [12,19,22], [12,22,37], [14,24,38], [14,24,40], [14,25,26], [14,26,38], [14,26,40], [16,24,38], [16,24,40], [16,26,38],
  [16,26,40], [18,33,39], [18,33,41], [18,33,43], [18,33,48], [18,33,52], [18,33,54], [18,35,39], [18,35,41], [18,35,43], [18,35,48], [18,35,52],
  [18,35,54], [18,39,49], [18,39,51], [18,39,53], [18,39,55], [18,41,42], [18,41,49], [18,41,51], [18,41,53], [18,41,55], [18,43,49], [18,43,51],
  [18,43,53], [18,43,55], [18,48,51], [18,49,52], [18,49,54], [18,51,52], [18,51,54], [22,24,27], [22,27,41], [23,24,38], [24,27,38], [24,27,40],
  [32,37,38], [32,37,49], [32,37,51], [32,37,53], [32,37,55], [32,39,49], [32,39,51], [32,39,53], [32,39,55], [32,41,42], [32,41,49], [32,41,51],
  [32,41,53], [32,41,55], [32,43,49], [32,43,51], [32,43,53], [32,43,55], [32,48,51], [32,49,52], [32,49,54], [32,51,52], [32,51,54], [33,34,37],
  [33,34,39], [33,34,41], [33,34,43], [33,34,48], [33,34,52], [33,34,54], [34,37,38], [34,37,49], [34,37,51], [34,37,53], [34,37,55], [34,39,49],
  [34,39,51], [34,39,53], [34,39,55], [34,41,42], [34,41,49], [34,41,51], [34,41,53], [34,41,55], [34,43,49], [34,43,51], [34,43,53], [34,43,55],
  [34,48,51], [34,49,52], [34,49,54], [34,51,52], [34,51,54], [36,41,42], [36,41,49], [36,41,51], [36,41,53], [36,41,55], [36,43,49], [36,43,51],
  [36,43,53], [36,43,55], [37,38,43], [38,43,49], [38,43,51], [38,43,53], [38,43,55], [41,42,48], [41,42,50], [41,48,53], [41,48,55], [41,49,50],
  [41,50,53], [41,50,55], [43,48,53], [43,48,55], [43,49,50], [43,50,53], [43,50,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq10 : negRows negativeBasis 10 = groupRight10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq10 : columnsMatch 4 groupRight10 0 groupColumns10 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt10 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 10) 10 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 10) 4 4 10 163
    groupRight10 groupColumns10 groupRightEq10 (by decide +kernel) groupColumnsEq10 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns11 : List ℕ := [
  0, 0, 0xf, 0xfffffffffffff0, 0, 0, 0, 0,
  0, 0, 0, 0x30, 0x7fc0, 0x80c0, 0x7f0010, 0,
  0, 0x3800000, 0x1c000000, 0x60070741, 0x380800002, 0x400080800, 0x3803000005, 0x88c000000,
  0x1000000, 0xc014707086, 0x10000000000, 0, 0, 0xff1100000008, 0x4020111100, 0xc460008020,
  0x222200, 0, 0, 0, 0, 0, 0, 0,
  0, 0x10000000, 0x88a800000, 0x13300000000, 0, 0x3f0084404ccc38, 0x2200000000, 0xc1060000000000,
  0, 0x380000000000, 0xcf000000000000, 0x2c00000000000, 0x30080000000000, 0, 0, 0,
  0, 0x40520000000000, 0x14000000000000, 0x80a40000000000, 0x28000000000000]

set_option maxRecDepth 16000 in
def groupRight11 : Rows := [
  [14,17], [15,20], [17,20], [24,40], [6,9,40], [6,26,40], [7,8,14], [7,8,20], [7,14,25], [7,14,27], [7,14,40], [7,16,40],
  [7,20,25], [7,20,27], [7,20,40], [8,26,40], [9,14,25], [9,14,27], [9,14,40], [9,16,40], [9,20,25], [9,20,27], [9,20,40], [12,15,37],
  [12,17,19], [12,17,37], [13,18,20], [13,18,37], [13,20,36], [14,25,26], [14,26,40], [15,18,37], [15,24,38], [15,38,41], [16,26,40], [17,18,37],
  [17,24,38], [17,38,41], [20,25,26], [20,26,40], [21,24,38], [24,42,52], [24,42,54], [24,44,47], [24,44,52], [24,44,54], [24,46,52], [24,46,54],
  [40,42,45], [40,45,46], [40,45,53], [40,45,55], [40,47,53], [40,47,55], [42,45,52], [42,45,54]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq11 : negRows negativeBasis 11 = groupRight11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq11 : columnsMatch 4 groupRight11 0 groupColumns11 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt11 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 11) 11 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 11) 4 4 11 56
    groupRight11 groupColumns11 groupRightEq11 (by decide +kernel) groupColumnsEq11 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns12 : List ℕ := [
  0, 0, 0xff, 0x1fffffffffffffffffffffffffffffffff00, 0, 0, 0, 0,
  0, 0x3ffff00, 0xfc000000, 0x7ff00000703, 0x7f80000000004, 0x78000000001808, 0xfff80000000006011, 0x3f00000000000000000,
  0x1ffc000198000700000000, 0x1e000100000003804000000, 0x1fe003c00068000000007a000, 0xfe000000007800780000000000, 0x700000000000000000000000000, 0x1f80001e1c030000000000c380034, 0xe0006000000000000000000000000, 0,
  0, 0xf60300000000038003800000000000, 0x8000000000800080000000000, 0x7f100810000000000000000000000040, 0x200020000000009000900000000000, 0, 0, 0x380e000e80e0204c0000000003040802a,
  0x400000000000000000000000000000000, 0x1c8000300032000344026000c0d0000000, 0x4000402448000000010900890100, 0, 0, 0, 0, 0x1980000000005e00040100000003c04000,
  0x1c001c40000200400070008000000, 0, 0, 0x200080400000000080004000000000000, 0x520952000000012001200000000000, 0x3e000000000000000000000000000000000, 0x402008c06840000000a4006400000000040, 0x1c0c00009000908891000028025241120a80,
  0x3000000000000000000000000000000, 0x100001200121112200005004a482241400, 0xe11c000000080000800000000020000080, 0x2004000000000000000000000000000000, 0x1f0060000000000000000000000000000000, 0, 0, 0,
  0, 0, 0x94029000000000000000000000000000000, 0, 0x128052000000000000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight12 : Rows := [
  [6,9], [6,26], [7,16], [8,26], [9,16], [16,26], [22,41], [42,45], [4,6,29], [4,6,42], [4,6,44], [4,8,42],
  [4,8,44], [4,9,13], [4,9,34], [4,13,26], [4,13,29], [4,13,42], [4,13,44], [4,16,29], [4,16,42], [4,16,44], [4,26,34], [4,29,34],
  [4,34,42], [4,34,44], [5,12,16], [5,16,35], [5,26,28], [5,26,45], [5,28,42], [5,28,44], [6,11,29], [6,11,42], [6,11,44], [6,12,29],
  [6,12,42], [6,12,44], [6,28,42], [6,28,44], [6,29,35], [6,35,42], [6,35,44], [7,14,21], [7,14,23], [7,14,39], [7,14,41], [7,20,23],
  [7,20,39], [7,20,41], [7,38,41], [8,11,42], [8,11,44], [8,28,42], [8,28,44], [9,11,13], [9,11,34], [9,13,28], [9,13,35], [9,14,21],
  [9,14,23], [9,14,39], [9,14,41], [9,20,23], [9,20,39], [9,20,41], [9,28,34], [9,38,41], [10,12,16], [10,16,35], [10,26,28], [10,26,45],
  [10,28,42], [10,28,44], [11,13,26], [11,13,29], [11,13,42], [11,13,44], [11,16,29], [11,16,42], [11,16,44], [11,26,34], [11,29,34], [11,34,42],
  [11,34,44], [12,16,29], [12,16,34], [12,16,42], [12,16,44], [13,26,28], [13,26,35], [13,26,45], [13,28,42], [13,28,44], [13,29,35], [13,35,42],
  [13,35,44], [14,17,39], [14,17,41], [14,21,26], [14,22,39], [14,23,26], [14,26,39], [14,26,41], [15,20,39], [15,20,41], [15,38,41], [16,22,39],
  [16,28,42], [16,28,44], [16,29,35], [16,35,42], [16,35,44], [17,20,39], [17,20,41], [17,38,41], [20,22,39], [20,23,26], [20,26,39], [20,26,41],
  [22,43,53], [22,43,55], [22,45,46], [22,45,53], [22,45,55], [22,47,53], [22,47,55], [26,28,34], [26,34,45], [26,38,41], [27,28,42], [28,34,42],
  [28,34,44], [40,45,46], [40,45,53], [40,45,55], [40,47,53], [40,47,55], [41,42,47], [42,47,53], [42,47,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq12 : negRows negativeBasis 12 = groupRight12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq12 : columnsMatch 4 groupRight12 0 groupColumns12 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt12 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 12) 12 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 12) 4 4 12 141
    groupRight12 groupColumns12 groupRightEq12 (by decide +kernel) groupColumnsEq12 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns13 : List ℕ := [
  0, 0, 0x7f, 0x1fffffffffffffffffffffffffffffffffffffff80, 0, 0, 0, 0,
  0, 0xfff80, 0xf00000, 0x3f000181, 0x1ffc0000006, 0x20000000200, 0x3fffc0000000c19, 0x3c00000000000000,
  0x3fc0000e0003000000, 0xfc00c0000000c300000, 0x3000c000340000003400, 0xc0000003c003c0000000, 0xff00000000000000000000, 0x30001c3140000000050c00a, 0xfc00c0000000000000000020, 0,
  0, 0xc070000001c001c00000000, 0xf000000000000400040000000, 0x3101800000020002000000000, 0x4800480000000, 0x7d00690e0c2800000000a30034, 0x80000000000000000000000000, 0,
  0, 0x1fffff802000000000c0104000000040, 0x10010012554000000015055080, 0xfffffe0000000000000000000000000000000, 0x1f00000000000000000000000000, 0, 0, 0x4b000400800000c0800,
  0x30030030003000200030c00000, 0x300001e000e000000000000000000000000000, 0x1c0000600030100000000000000000000000000, 0x6400038000c000440a000000100008000000000, 0x180000c020302240040240000009000900000000, 0x48004000000000000000000000, 0x258948000013200b200000000, 0x80a00000000280014000000000,
  0, 0x7fff01f08400000200200292a800002002a0aa340, 0x800000000200010000000000, 0x182000610000c00000000000000000000000000000, 0, 0x3824207110000000000000000000000000000, 0x19e210000000000000000000000000000000000000, 0x400c048418220000000000000000000000000000,
  0x60420800001000400000000000000000000000000, 0x8000520108a444800000000000000000000000000, 0x28880080000000000000000000000000000000000, 0x10000a402114889000000000000000000000000000, 0x51100100000000000000000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight13 : Rows := [
  [6,9], [7,16], [7,24], [9,16], [9,24], [17,24], [28,44], [4,6,29], [4,6,44], [4,8,44], [4,9,13], [4,9,34],
  [4,13,29], [4,13,44], [4,16,29], [4,16,44], [4,24,29], [4,24,44], [4,29,34], [4,34,44], [5,12,16], [5,12,24], [5,16,35], [5,24,35],
  [6,11,29], [6,11,44], [6,12,29], [6,12,44], [6,29,35], [6,35,44], [7,14,21], [7,14,23], [7,14,39], [7,14,41], [7,20,23], [7,20,39],
  [7,20,41], [7,22,41], [7,28,42], [7,38,41], [7,42,45], [8,11,44], [9,11,13], [9,11,34], [9,13,28], [9,13,35], [9,14,21], [9,14,23],
  [9,14,39], [9,14,41], [9,20,23], [9,20,39], [9,20,41], [9,22,41], [9,28,34], [9,28,42], [9,38,41], [9,42,45], [10,12,16], [10,12,24],
  [10,16,35], [10,24,35], [11,13,29], [11,13,44], [11,16,29], [11,16,44], [11,24,29], [11,24,44], [11,29,34], [11,34,44], [12,16,29], [12,16,34],
  [12,16,44], [12,24,29], [12,24,34], [12,24,44], [13,29,35], [13,35,44], [14,17,39], [14,17,41], [15,20,24], [15,20,39], [15,20,41], [15,22,24],
  [15,22,41], [15,24,38], [15,24,40], [15,38,41], [16,29,35], [16,35,44], [17,20,39], [17,20,41], [17,22,41], [17,28,42], [17,38,41], [17,42,45],
  [21,22,24], [21,22,41], [21,24,38], [21,24,40], [24,29,35], [24,35,44], [24,39,40], [25,28,42], [28,31,37], [28,31,39], [28,31,51], [28,31,52],
  [28,31,54], [28,36,39], [28,36,52], [28,36,54], [28,37,48], [28,37,50], [28,38,52], [28,38,54], [28,39,48], [28,39,50], [28,46,52], [28,46,54],
  [28,48,51], [28,48,52], [28,48,54], [28,50,52], [28,50,54], [30,36,39], [30,36,44], [30,36,52], [30,36,54], [30,37,48], [30,37,50], [30,38,44],
  [30,38,52], [30,38,54], [30,39,48], [30,39,50], [30,44,46], [30,44,48], [30,44,50], [30,44,53], [30,44,55], [30,46,52], [30,46,54], [30,48,51],
  [30,48,52], [30,48,54], [30,50,52], [30,50,54], [36,44,49], [36,44,51], [37,38,44], [37,44,53], [37,44,55], [38,44,49], [38,44,51], [39,44,53],
  [39,44,55], [44,46,49], [44,49,50], [44,49,53], [44,49,55], [44,51,53], [44,51,55], [46,49,52], [46,49,54]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq13 : negRows negativeBasis 13 = groupRight13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq13 : columnsMatch 4 groupRight13 0 groupColumns13 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt13 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 13) 13 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 13) 4 4 13 165
    groupRight13 groupColumns13 groupRightEq13 (by decide +kernel) groupColumnsEq13 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns14 : List ℕ := [
  0, 0, 0x3f, 0x7ffffffffffffffffffffffffffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0x1fffffc1, 0x60000000, 0x7ffff800007c0, 0xf8000000000000, 0x7ff00000180000003, 0xf80000000600000000, 0x3000000000000000000,
  0xffffc00000000f800000002, 0xff000000007001f0080000000, 0x1f000007c00080000000000f800, 0, 0, 0x3e00f007801811180000000f0000, 0x1c010000804000000210800100840, 0,
  0, 0, 0, 0, 0, 0x1ec007007000602260000000e00000, 0x220108088000000421001011080, 0x3ffffe2040000000000c400800000000004,
  0x40841211110000001042002222100, 0, 0, 0xfffc0003e00000000000000000000000000018, 0x10000000000000000, 0x3070000000060000000, 0, 0x7880000000000000f100000,
  0x1000000001c3bf0000000007807600100000000, 0xe003c000c200000000000000000000000000000, 0x7f000400070000000000000000000000000000000, 0x383003800190400000000000000000000000000000, 0x7c00004040600000000000000000000000000000000, 0, 0, 0x100000000010008080000800080000010000000,
  0xa548242222028802a884204444200, 0xf8d8d638880000000000000000000000000000000000, 0x10101010000000011a10c8c4440d000d4108418888404, 0x707272800000000000000000001020000000020000028, 0x1800000000000000000000000000000000, 0x2040000000040000010, 0x3808020000e084000000000000000000000000000020, 0x80000cc402000800000000000000000000000000000,
  0x7c0300c00030108000000000000000000000000000000, 0x41100000000000000000000000000000000000, 0x252424010014a21000000000000000000000000000000, 0x82200000000000000000000000000000000000, 0x4a4848020029442000000000000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight14 : Rows := [
  [4,8], [8,11], [26,45], [30,46], [30,48], [46,49], [4,6,17], [4,6,25], [4,6,27], [4,6,43], [4,6,45], [4,13,17],
  [4,13,25], [4,13,27], [4,13,43], [4,13,45], [4,16,25], [4,16,27], [4,16,43], [4,16,45], [4,17,34], [4,24,27], [4,24,43], [4,24,45],
  [4,25,34], [4,27,34], [4,34,43], [4,34,45], [4,42,45], [5,32,46], [5,32,48], [6,8,12], [6,8,35], [6,9,43], [6,9,45], [6,11,17],
  [6,11,25], [6,11,27], [6,11,43], [6,11,45], [6,12,17], [6,12,25], [6,12,27], [6,12,43], [6,12,45], [6,17,35], [6,25,35], [6,26,43],
  [6,27,35], [6,35,43], [6,35,45], [7,16,43], [7,16,45], [7,24,43], [7,24,45], [7,42,45], [8,12,16], [8,12,24], [8,12,26], [8,13,35],
  [8,16,35], [8,24,35], [8,26,35], [8,26,43], [8,31,32], [8,32,46], [8,32,48], [9,16,43], [9,16,45], [9,24,43], [9,24,45], [9,42,45],
  [10,32,46], [10,32,48], [11,13,17], [11,13,25], [11,13,27], [11,13,43], [11,13,45], [11,16,25], [11,16,27], [11,16,43], [11,16,45], [11,17,34],
  [11,24,27], [11,24,43], [11,24,45], [11,25,34], [11,27,34], [11,34,43], [11,34,45], [11,42,45], [12,16,25], [12,16,27], [12,16,43], [12,16,45],
  [12,24,27], [12,24,43], [12,24,45], [12,42,45], [13,17,35], [13,25,35], [13,27,35], [13,35,43], [13,35,45], [16,25,35], [16,26,43], [16,27,35],
  [16,35,43], [16,35,45], [17,24,43], [17,24,45], [17,42,45], [24,26,43], [24,27,35], [24,35,43], [24,35,45], [26,30,36], [26,30,38], [26,30,50],
  [26,30,53], [26,30,55], [26,36,49], [26,36,51], [26,37,38], [26,37,53], [26,37,55], [26,38,49], [26,38,51], [26,39,53], [26,39,55], [26,47,53],
  [26,47,55], [26,49,50], [26,49,53], [26,49,55], [26,51,53], [26,51,55], [30,36,39], [30,36,44], [30,36,52], [30,36,54], [30,37,50], [30,38,44],
  [30,38,52], [30,38,54], [30,39,50], [30,44,50], [30,44,53], [30,44,55], [30,50,52], [30,50,54], [35,42,45], [36,44,49], [36,44,51], [36,46,51],
  [37,38,44], [37,38,46], [37,44,53], [37,44,55], [37,45,46], [37,46,53], [37,46,55], [38,44,49], [38,44,51], [38,46,51], [39,44,53], [39,44,55],
  [39,45,46], [39,46,53], [39,46,55], [44,49,50], [44,49,53], [44,49,55], [44,51,53], [44,51,55], [45,46,51], [46,51,53], [46,51,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq14 : negRows negativeBasis 14 = groupRight14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq14 : columnsMatch 4 groupRight14 0 groupColumns14 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt14 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 14) 14 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 14) 4 4 14 179
    groupRight14 groupColumns14 groupRightEq14 (by decide +kernel) groupColumnsEq14 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns15 : List ℕ := [
  0, 0, 0x1f, 0x3fffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0, 0x60, 0x3ff81, 0x1c0380, 0x3ffe00000, 0x7c00000060, 0, 0x7f80001c0002,
  0xc00000000, 0x7f800000000000, 0x38001e01c00, 0x380008000240480, 0x18c000e006000, 0, 0, 0x186100030008000,
  0x8250042492900, 0, 0, 0, 0, 0, 0, 0x1fffffc00000000000000,
  0x3e00000000000000000000, 0xffffe0000000000000000000c, 0x1000000000, 0, 0, 0x2b2807194800003, 0, 0x586002c0030000,
  0, 0x70004000000c00000000000000, 0x3f8007820000f000000000000000, 0x1c180088000031000000000000000, 0x3e00007004001c0000000000000000, 0, 0, 0,
  0, 0x7c6c6b0000000000000000000000000, 0x8080803910003e42000000000000000, 0x38393940000000000000000000000010, 0xc200000002400000024, 0, 0x1c04010000070410400004800000058, 0x4000000000100001455a022912d200,
  0x3e01806c884980820a20000100000000, 0x1001001000000000000000000, 0x129212042200a4084000000000000000, 0x2002002000000000000000000, 0x25242408440148108000000000000000]

set_option maxRecDepth 16000 in
def groupRight15 : Rows := [
  [5,32], [10,32], [28,47], [28,49], [46,49], [4,8,47], [4,8,49], [5,6,14], [5,6,19], [5,6,50], [5,13,14], [5,13,19],
  [5,13,50], [5,15,19], [5,15,50], [5,18,50], [5,19,34], [5,34,50], [6,10,14], [6,10,19], [6,10,50], [7,13,14], [7,13,19], [7,13,32],
  [7,13,50], [7,15,19], [7,15,32], [7,15,50], [7,18,32], [7,18,50], [7,19,34], [7,32,34], [7,32,51], [7,34,50], [8,11,47], [8,11,49],
  [8,29,32], [8,32,47], [8,32,49], [10,13,14], [10,13,19], [10,13,50], [10,15,19], [10,15,50], [10,18,50], [10,19,34], [10,34,50], [12,15,32],
  [12,15,50], [12,18,32], [12,18,50], [12,19,34], [12,32,34], [12,32,51], [12,34,50], [14,18,32], [14,18,50], [14,32,51], [26,36,49], [26,36,51],
  [26,37,38], [26,37,45], [26,37,53], [26,37,55], [26,38,49], [26,38,51], [26,39,45], [26,39,53], [26,39,55], [26,45,47], [26,45,49], [26,45,51],
  [26,45,52], [26,45,54], [26,47,53], [26,47,55], [26,49,50], [26,49,53], [26,49,55], [26,51,53], [26,51,55], [27,28,37], [27,28,39], [27,28,51],
  [27,28,52], [27,28,54], [28,36,51], [28,37,38], [28,37,45], [28,37,53], [28,37,55], [28,38,51], [28,39,45], [28,39,53], [28,39,55], [28,45,51],
  [28,45,52], [28,45,54], [28,51,53], [28,51,55], [36,44,49], [36,44,51], [36,46,51], [37,38,44], [37,38,46], [37,44,53], [37,44,55], [37,45,46],
  [37,46,53], [37,46,55], [38,44,49], [38,44,51], [38,46,51], [39,44,53], [39,44,55], [39,45,46], [39,46,53], [39,46,55], [44,49,50], [44,49,53],
  [44,49,55], [44,51,53], [44,51,55], [45,46,51], [46,51,53], [46,51,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq15 : negRows negativeBasis 15 = groupRight15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq15 : columnsMatch 4 groupRight15 0 groupColumns15 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt15 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 15) 15 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 15) 4 4 15 126
    groupRight15 groupColumns15 groupRightEq15 (by decide +kernel) groupColumnsEq15 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns16 : List ℕ := [
  0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0, 0x7e1, 0x7f800, 0xff83800, 0x1f0000000, 0x600000060, 0x1f800000000, 0x3e0000380000,
  0x3c00600000002, 0x4000000400000, 0xf80e007001c000, 0x18420011884880, 0x304300180060000, 0, 0, 0x1fffffc00000000000004,
  0x1201400a2129008, 0xfffffe00000000000000000000, 0x7f0000000000fc00000000000000, 0, 0, 0, 0, 0,
  0, 0x1803800000300, 0, 0x3e800c80ec00003, 0, 0, 0, 0xffffff00000000000010400001000098,
  0x40000004000000, 0x78000003e000f0000000000000000, 0x100000000000000000000000000, 0xf0038000003c000700000000000000000, 0x408200000200810400000000000000, 0x7c000007c000f800000000000000000, 0x7ff00000400000000000800000000000000, 0x3038000007800070000000000000000000,
  0xf80000800800040001001000000000000000, 0, 0, 0x2014000000400, 0x801200000120, 0x18d1c9091018884592122000008000000000, 0x210000000020000000000003012400000640, 0xe722000000e1108800000284280148252014,
  0, 0x412122002211024244000000000000000, 0x4a4040000048000080000000000000000000, 0x824244004422048488000000000000000, 0x948080000090000100000000000000000000]

set_option maxRecDepth 16000 in
def groupRight16 : Rows := [
  [4,30], [11,30], [18,50], [19,34], [34,50], [4,8,47], [4,8,49], [4,14,34], [4,28,47], [4,28,49], [4,46,49], [5,6,14],
  [5,6,19], [5,6,50], [5,13,14], [5,13,19], [5,13,50], [5,15,19], [5,15,50], [6,10,14], [6,10,19], [6,10,50], [6,12,30], [6,14,30],
  [6,14,34], [6,19,30], [6,30,35], [6,30,50], [7,13,14], [7,13,19], [7,13,50], [7,15,19], [7,15,50], [8,11,47], [8,11,49], [9,28,30],
  [9,28,47], [9,28,49], [9,30,46], [9,30,48], [9,46,49], [10,13,14], [10,13,19], [10,13,50], [10,15,19], [10,15,50], [11,14,34], [11,28,47],
  [11,28,49], [11,46,49], [12,15,50], [13,14,30], [13,14,34], [13,19,30], [13,30,35], [13,30,50], [15,19,30], [15,30,50], [18,21,39], [18,21,41],
  [18,21,43], [18,21,48], [18,21,52], [18,21,54], [18,36,39], [18,36,48], [18,36,52], [18,36,54], [18,38,48], [18,38,52], [18,38,54], [18,39,40],
  [18,40,43], [18,40,48], [18,40,52], [18,40,54], [18,42,48], [18,42,52], [18,42,54], [18,48,53], [18,48,55], [20,36,39], [20,36,48], [20,36,50],
  [20,36,52], [20,36,54], [20,38,48], [20,38,50], [20,38,52], [20,38,54], [20,40,43], [20,40,48], [20,40,50], [20,40,52], [20,40,54], [20,42,48],
  [20,42,50], [20,42,52], [20,42,54], [20,48,53], [20,48,55], [20,49,50], [20,50,53], [20,50,55], [21,34,37], [21,34,39], [21,34,41], [21,34,43],
  [21,34,48], [21,34,52], [21,34,54], [34,36,39], [34,36,48], [34,36,52], [34,36,54], [34,38,48], [34,38,52], [34,38,54], [34,39,40], [34,40,43],
  [34,40,48], [34,40,52], [34,40,54], [34,42,48], [34,42,52], [34,42,54], [34,48,53], [34,48,55], [38,41,48], [38,41,50], [38,41,52], [38,41,54],
  [41,42,48], [41,42,50], [41,48,53], [41,48,55], [41,49,50], [41,50,53], [41,50,55], [43,48,53], [43,48,55], [43,49,50], [43,50,53], [43,50,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq16 : negRows negativeBasis 16 = groupRight16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq16 : columnsMatch 4 groupRight16 0 groupColumns16 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt16 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 16) 16 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 16) 4 4 16 144
    groupRight16 groupColumns16 groupRightEq16 (by decide +kernel) groupColumnsEq16 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns17 : List ℕ := [
  0, 0, 0xff, 0x7ffffffffffffffffffffffffffffffffffffffffffffff00, 0, 0, 0, 0,
  0, 0x300, 0x3ffffc03, 0x1fffc0000005, 0xe00000000008, 0x7f000040001c00, 0x380000000000000, 0x7fffc07000000000014,
  0x18000000000000000000, 0x60000000000000000000, 0xffff8000038800000000001a, 0, 0x60001c00e0000000e000, 0xff00000003e0110000001f0400, 0xf80000080000380000000, 0x7fffff00001008000000000400000160,
  0x400200000002000, 0x1fffffff80000000000000000000000000000000, 0x3f00000000000000000000000000, 0, 0, 0x1e0000000000000000000803c0022000001e00800, 0x701e000002100003800010000, 0x2100c00044000006001000,
  0x600000000000001806000004420000c000220000, 0x348800000001a440000, 0x3a0000000000000691a42000000780348c0000000, 0x6010180000000c0400000300, 0, 0x7fffc0000003f800000000000200008004000000040a0, 0x200000000000040000000000, 0,
  0, 0x7c08003c000000000000000000000000000, 0x3c0000000000000000000000000000000000000000, 0x78004400007801001c0000000000000000000000000000, 0x3800000004000204100000000000000000000000000, 0xf800203e00000000000000000000000000000, 0x3ff83c400000000000000200000000000000000000000000, 0x180040200f000041c000002008405000000001128000000,
  0x7c001c00080008000004004a0880000110000110000880000, 0x400000000000009485080200000010a210000000, 0x30000000000000040100004a20000020025100000, 0, 0, 0xc68800000311088064848800000000000000000000000000, 0x1080648880400000800000000000000000000000000000000, 0x7391000001c22110000000000000040001000800000008040,
  0x400010000000080000000280, 0x2200000044220009091000000000000000000000000000, 0x2520091100900001020000000000000000000000000000000, 0x4400000088440012122000000000000000000000000000, 0x4a40122201200002040000000000000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight17 : Rows := [
  [5,6], [5,13], [6,10], [7,13], [10,13], [18,32], [18,50], [32,51], [4,18,30], [4,30,51], [5,8,16], [5,8,24],
  [5,8,26], [5,15,19], [5,15,32], [5,15,50], [5,16,25], [5,16,27], [5,16,28], [5,16,43], [5,16,45], [5,24,27], [5,24,28], [5,24,43],
  [5,24,45], [5,26,28], [5,26,45], [5,28,42], [5,28,44], [5,42,45], [6,8,29], [6,17,29], [6,17,42], [6,17,44], [6,18,30], [6,25,29],
  [6,25,42], [6,25,44], [6,27,29], [6,27,44], [6,29,43], [6,29,45], [6,30,33], [6,30,51], [6,43,44], [7,15,19], [7,15,32], [7,15,50],
  [8,10,16], [8,10,24], [8,10,26], [8,13,29], [8,16,29], [8,24,29], [8,26,29], [9,13,17], [9,13,25], [9,13,27], [10,15,19], [10,15,32],
  [10,15,50], [10,16,25], [10,16,27], [10,16,28], [10,16,43], [10,16,45], [10,24,27], [10,24,28], [10,24,43], [10,24,45], [10,26,28], [10,26,45],
  [10,28,42], [10,28,44], [10,42,45], [11,18,30], [11,30,51], [12,15,32], [12,15,50], [13,17,24], [13,17,26], [13,17,29], [13,17,42], [13,17,44],
  [13,18,30], [13,25,26], [13,25,29], [13,25,42], [13,25,44], [13,27,29], [13,27,44], [13,29,43], [13,29,45], [13,30,33], [13,30,51], [13,43,44],
  [16,25,29], [16,25,42], [16,25,44], [16,27,29], [16,27,44], [16,29,43], [16,29,45], [16,43,44], [18,21,39], [18,21,41], [18,21,43], [18,21,48],
  [18,21,52], [18,21,54], [18,36,39], [18,36,48], [18,36,52], [18,36,54], [18,38,48], [18,38,52], [18,38,54], [18,39,40], [18,40,43], [18,40,48],
  [18,40,52], [18,40,54], [18,42,48], [18,42,52], [18,42,54], [18,48,53], [18,48,55], [20,32,36], [20,32,38], [20,32,40], [20,32,42], [20,32,49],
  [20,32,53], [20,32,55], [20,36,39], [20,36,48], [20,36,50], [20,36,52], [20,36,54], [20,38,48], [20,38,50], [20,38,52], [20,38,54], [20,40,43],
  [20,40,48], [20,40,50], [20,40,52], [20,40,54], [20,42,48], [20,42,50], [20,42,52], [20,42,54], [20,48,53], [20,48,55], [20,49,50], [20,50,53],
  [20,50,55], [24,27,29], [24,27,44], [24,29,43], [24,29,45], [29,42,45], [32,37,38], [32,37,49], [32,37,53], [32,37,55], [32,38,41], [32,39,49],
  [32,39,53], [32,39,55], [32,41,42], [32,41,49], [32,41,53], [32,41,55], [32,43,49], [32,43,53], [32,43,55], [32,49,52], [32,49,54], [38,41,48],
  [38,41,50], [38,41,52], [38,41,54], [41,42,48], [41,42,50], [41,48,53], [41,48,55], [41,49,50], [41,50,53], [41,50,55], [43,48,53], [43,48,55],
  [43,49,50], [43,50,53], [43,50,55]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq17 : negRows negativeBasis 17 = groupRight17 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq17 : columnsMatch 4 groupRight17 0 groupColumns17 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt17 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 17) 17 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 17) 4 4 17 195
    groupRight17 groupColumns17 groupRightEq17 (by decide +kernel) groupColumnsEq17 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns18 : List ℕ := [
  0, 0, 0x3ff, 0xfffffffffffffffffffffffffc00, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xfc00, 0x30000, 0, 0xc1c00, 0x50400, 0x106000, 0x7fff0001,
  0x7f80000000, 0xff8000000000, 0xfff00000000a801, 0x8000, 0x1a5000, 0, 0, 0x1ff000000000000000,
  0x1fe00000000000000000, 0xfe0e00000000000000000, 0xff000007000000000000000, 0x701003000000000000000000, 0x3f8001e0278000000000000000, 0x3c000000000001f000780000000, 0x20000000000000, 0x7e0007800000000,
  0x3c0000000000000000000000000, 0, 0, 0xc4180602400984100088000001e, 0x200000, 0x4000000000000000f8007e00000, 0x3000000000000000000000000000, 0x3000000000000000f00078000000,
  0x400000000000800008000400000, 0x80681a01c000000000000000000, 0xc008320640190000000000000000, 0xc0390e4000000000000000000000, 0x800400800000000000000000000, 0x5000100201480000110008800062, 0x80000000000082001100000080, 0xa000601c02900000220011000384,
  0x104000000000000, 0x440022000008, 0x112048088022208002200000120, 0x880044000010, 0x224090110044410004400000240]

set_option maxRecDepth 16000 in
def groupRight18 : Rows := [
  [18,21], [38,48], [38,50], [38,52], [38,54], [48,53], [48,55], [49,50], [50,53], [50,55], [12,15,16], [12,15,21],
  [12,15,23], [12,17,21], [12,17,23], [12,21,22], [13,16,18], [13,18,23], [15,16,18], [15,18,23], [17,18,23], [18,39,40], [18,40,43], [18,40,48],
  [18,40,50], [18,40,52], [18,40,54], [18,42,48], [18,42,50], [18,42,52], [18,42,54], [19,32,38], [19,32,49], [19,32,53], [19,32,55], [19,34,38],
  [19,34,49], [19,34,53], [19,34,55], [20,40,43], [20,40,48], [20,40,50], [20,40,52], [20,40,54], [20,42,48], [20,42,50], [20,42,52], [20,42,54],
  [21,32,38], [21,32,49], [21,32,51], [21,32,53], [21,32,55], [21,33,34], [21,34,38], [21,34,49], [21,34,51], [21,34,53], [21,34,55], [21,38,43],
  [26,29,38], [26,29,53], [26,29,55], [26,31,38], [26,31,45], [26,31,53], [26,31,55], [26,45,48], [26,45,50], [27,28,31], [27,28,48], [27,28,50],
  [27,30,48], [27,30,50], [27,38,44], [27,44,53], [27,44,55], [28,31,38], [28,31,45], [28,31,53], [28,31,55], [28,45,48], [28,45,50], [28,47,50],
  [29,30,50], [29,38,44], [29,38,46], [29,44,53], [29,44,55], [29,45,46], [29,46,53], [29,46,55], [30,45,48], [30,45,50], [30,47,50], [31,38,44],
  [31,38,46], [31,44,53], [31,44,55], [31,45,46], [31,46,53], [31,46,55], [32,35,38], [32,35,49], [32,35,53], [32,35,55], [38,40,43], [38,44,47],
  [41,42,48], [41,42,50], [45,46,48], [45,46,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq18 : negRows negativeBasis 18 = groupRight18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq18 : columnsMatch 4 groupRight18 0 groupColumns18 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt18 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 18) 18 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 18) 4 4 18 112
    groupRight18 groupColumns18 groupRightEq18 (by decide +kernel) groupColumnsEq18 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns19 : List ℕ := [
  0, 0, 0x3ff, 0xfffffffffffffffffffffffffffffffffffc00, 0, 0, 0, 0,
  0, 0, 0, 0xfc00, 0xff0000, 0x1f030000, 0x7e0000400, 0,
  0, 0, 0, 0x7f8e11d0800, 0x180002001000, 0x1e00100200000, 0x6003805002800, 0x3fff8000000000000,
  0xfc0000000000000000, 0x1ff000006180606c23001, 0x3fe000001f8000000000000, 0x100000060c000000000, 0, 0x40000000000810008004000, 0x30000022a4a20440000, 0x7f80002000001060010008000,
  0xff8040000000004101440880000, 0xff078000000000000000000000000, 0x7f00000180000000000000000000000, 0xf8300380000000000000000000000000, 0x1f00007008e00000000000000000000000, 0xfe000000000001e001c0000000000000000, 0x300000000000002004000608000000000000, 0x3f0000000000003e000e00000000000000000,
  0xe000000000000008001810000000000000, 0xc10001811809100001c000a0000000000001e, 0x2000000000000000, 0, 0, 0x3ef000000000004000003f401c5a19830c401, 0x34000000000000000000000000000000000000, 0x340000000000000001f0000000000000000000,
  0, 0x300c00c00000000000000000000000000, 0xc8000469069007200000000000000000000000, 0xc8001c07000000000000000000000000000000, 0x90090000000000000000000000000000, 0x50000020020122000020000000000000000060, 0x412000000000004200244020000000000082, 0xa00000c02c0244000040000000000000000380,
  0x820000000000008400008040000000000004, 0x80000000000000000000, 0x1044902402400490800490080000000000128, 0x100000000000000000000, 0x2089204804800921000920100000000000250]

set_option maxRecDepth 16000 in
def groupRight19 : Rows := [
  [20,40], [36,49], [36,51], [36,53], [36,55], [48,53], [48,55], [49,50], [50,53], [50,55], [6,9,40], [6,14,17],
  [6,15,20], [6,17,20], [6,24,40], [6,26,40], [7,8,14], [7,8,20], [7,14,25], [7,14,27], [7,14,40], [7,16,40], [7,20,25], [7,20,27],
  [8,14,17], [8,15,20], [8,17,20], [8,24,40], [8,26,40], [9,14,25], [9,14,27], [9,14,40], [9,16,40], [9,20,25], [9,20,27], [14,17,25],
  [14,17,27], [14,17,40], [14,22,25], [14,22,40], [14,24,40], [14,25,26], [14,26,40], [15,20,25], [15,20,27], [16,22,25], [16,22,40], [16,24,40],
  [16,26,40], [17,20,25], [17,20,27], [18,21,33], [18,21,35], [18,21,49], [18,21,51], [18,21,53], [18,21,55], [18,33,36], [18,33,40], [18,35,36],
  [18,35,40], [18,37,40], [18,40,49], [18,40,51], [18,40,53], [18,40,55], [19,32,49], [19,32,53], [19,32,55], [19,34,49], [19,34,53], [19,34,55],
  [20,22,25], [20,25,26], [20,33,36], [20,35,36], [20,36,42], [20,42,48], [20,42,50], [20,42,52], [20,42,54], [21,32,49], [21,32,51], [21,32,53],
  [21,32,55], [21,33,34], [21,34,49], [21,34,51], [21,34,53], [21,34,55], [24,27,40], [26,29,53], [26,29,55], [26,31,45], [26,31,53], [26,31,55],
  [26,36,45], [26,45,48], [26,45,50], [27,28,31], [27,28,36], [27,28,48], [27,28,50], [27,30,36], [27,30,48], [27,30,50], [27,44,53], [27,44,55],
  [28,31,45], [28,31,53], [28,31,55], [28,36,45], [28,36,47], [28,45,48], [28,45,50], [28,47,50], [29,30,36], [29,30,50], [29,44,53], [29,44,55],
  [29,45,46], [29,46,53], [29,46,55], [30,36,45], [30,36,47], [30,45,48], [30,45,50], [30,47,50], [31,44,53], [31,44,55], [31,45,46], [31,46,53],
  [31,46,55], [32,35,49], [32,35,53], [32,35,55], [32,40,49], [32,40,51], [32,40,53], [32,40,55], [33,34,36], [33,34,40], [34,40,49], [34,40,51],
  [34,40,53], [34,40,55], [36,41,42], [36,45,46], [41,42,48], [41,42,50], [45,46,48], [45,46,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq19 : negRows negativeBasis 19 = groupRight19 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq19 : columnsMatch 4 groupRight19 0 groupColumns19 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt19 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 19) 19 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 19) 4 4 19 152
    groupRight19 groupColumns19 groupRightEq19 (by decide +kernel) groupColumnsEq19 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns20 : List ℕ := [
  0, 0, 0xf, 0xfffffffffffffffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0, 0, 0xff0, 0x7ff000, 0x7f80f000, 0x3f80000000, 0,
  0, 0, 0, 0x1c180831010, 0xfe00070000e0, 0x20000000000, 0x3f00c038800710, 0x1fc0000000000000,
  0xffffffe000000000000000, 0x100000000030c06090c2120, 0x1fffffe0000001fc0000040000801, 0x7e0000020000000004100852104a42, 0x8200000000000, 0xf800000000000000000000000000000, 0x30000000010000000011455280250002, 0x10000000010000000000010000000000,
  0x2000000002698ad005a0000, 0, 0, 0, 0, 0x7c00000007c000003e000000000000000, 0x3ff800000000800000000040000000000000, 0x1f8000007c0000000000000000,
  0x1ffc007c0000000000000000080000000000000, 0x2000000000003e000001f800000000000000000, 0xc00000000000000000000000000000000000000, 0x3c078500000000001e0842038e23024608481, 0x3200000000000000000000000000000000000000, 0, 0, 0xfe0c0180a0000c2104060108410000000000000c,
  0x20000000000000000000000000000, 0x40000000039e0000000000000000000000000000, 0, 0xc600000000000000000000000000000, 0x4000000020840000000000000000000000000000, 0x9434468800003400001a20000000000000000000, 0x40080100004042082002108200000000000000, 0x29c8b9100001c80000e440000000000000000000,
  0x8000000000000084100004000400000000000000, 0x1002005280000000080000000000000000004, 0x90120200009108204808210800000000000000, 0x200400a500000000100000000000000000008, 0x120240400012210409010421000000000000000]

set_option maxRecDepth 16000 in
def groupRight20 : Rows := [
  [21,38], [22,25], [42,52], [42,54], [6,14,17], [6,15,20], [6,15,22], [6,15,38], [6,17,20], [6,17,22], [6,17,38], [6,21,22],
  [7,8,14], [7,8,20], [7,8,22], [7,8,38], [7,14,25], [7,14,27], [7,20,25], [7,20,27], [7,22,27], [7,25,38], [7,27,38], [8,14,17],
  [8,15,20], [8,15,22], [8,15,38], [8,17,20], [8,17,22], [8,17,38], [8,21,22], [9,14,25], [9,14,27], [9,20,25], [9,20,27], [9,22,27],
  [9,25,38], [9,27,38], [14,17,25], [14,17,27], [14,25,26], [15,16,38], [15,20,25], [15,20,27], [15,22,27], [15,23,38], [15,25,38], [15,27,38],
  [17,20,25], [17,20,27], [17,22,27], [17,23,38], [17,25,38], [17,27,38], [18,21,33], [18,21,35], [18,21,42], [18,21,49], [18,21,51], [18,21,53],
  [18,21,55], [19,32,38], [19,32,42], [19,32,49], [19,32,53], [19,32,55], [19,34,38], [19,34,42], [19,34,49], [19,34,53], [19,34,55], [19,36,38],
  [19,36,42], [19,36,49], [19,36,51], [19,36,53], [19,36,55], [19,38,48], [19,38,50], [19,38,52], [19,38,54], [19,42,48], [19,42,50], [19,48,53],
  [19,48,55], [19,49,50], [19,50,53], [19,50,55], [20,25,26], [21,22,27], [21,32,42], [21,32,49], [21,32,51], [21,32,53], [21,32,55], [21,33,34],
  [21,34,42], [21,34,49], [21,34,51], [21,34,53], [21,34,55], [21,36,42], [21,36,49], [21,36,51], [21,36,53], [21,36,55], [21,42,48], [21,42,50],
  [21,48,53], [21,48,55], [21,49,50], [21,50,53], [21,50,55], [22,43,44], [22,44,47], [22,44,52], [22,44,54], [22,46,52], [22,46,54], [24,44,47],
  [24,44,52], [24,44,54], [24,46,52], [24,46,54], [25,26,38], [25,42,47], [32,35,38], [32,35,42], [32,35,49], [32,35,53], [32,35,55], [33,38,48],
  [33,38,50], [33,38,52], [33,38,54], [33,42,48], [33,42,50], [33,48,53], [33,48,55], [33,49,50], [33,50,53], [33,50,55], [35,38,48], [35,38,50],
  [35,38,52], [35,38,54], [35,42,48], [35,42,50], [35,48,53], [35,48,55], [35,49,50], [35,50,53], [35,50,55], [36,39,42], [37,42,48], [37,42,50],
  [39,42,48], [39,42,50], [42,44,47], [42,48,51]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq20 : negRows negativeBasis 20 = groupRight20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq20 : columnsMatch 4 groupRight20 0 groupColumns20 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt20 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 20) 20 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 20) 4 4 20 160
    groupRight20 groupColumns20 groupRightEq20 (by decide +kernel) groupColumnsEq20 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns21 : List ℕ := [
  0, 0, 0x7, 0x3ffffffffffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0,
  0, 0x1ff8, 0xffe000, 0xfff002018, 0x1ff00000c000, 0x1e00000000020, 0x3e000007032000, 0xfc6003001000000,
  0x7f000200018000000, 0xf800c00000600c0000, 0xf00300000c0000000c0, 0, 0, 0x1f038c15a075000154300, 0x601000200000000200000, 0x3ff800000000000000000000,
  0x3fffc00000000000000000000000, 0x7c000400000000000000000000000, 0x3fffff8000001f800000000000000000000, 0x7c0000000000000000000000000000000000, 0, 0xf800000000000000601c106a418a0006a8401, 0xc0000000000000000000000000000000000, 0x800000000000000030000000c00180000000,
  0, 0x10000000000000000042000801000200800000, 0x18000000000000002944b50284904aa000d48, 0, 0, 0x3e0000000780003800000000000000000000000, 0xfc00000000804000020800000000000000000000, 0x3041000000f80001c000400960000120000001800,
  0x7c00e100000000800004118c000500000c00500000, 0x18000000000f00001e0000000000000000000000000, 0x2000000000100010000080000000000000000000000, 0xe000000001f00000000000000000000000000000000, 0, 0x3f83070200000007c0007e0000000000000000000006, 0x100000000000000000000000000000000000, 0,
  0, 0x1070000000000000016a24a811a40b548012b1, 0x10000000000000000000000000000000000000000000, 0x1000000e000000000000000000000000000000000000, 0, 0xc1800006000000600000000000000000000000000, 0x249121200082110a0824902000000000000000000000, 0x2070e000038000003800000000000000000000000000,
  0x9020200000422140040204000000000000000000000, 0x4000000000000000000000000000000000000, 0x244840252844201289008000000000000000000002, 0x8000000000000000000000000000000000000, 0x4890804a5088402512010000000000000000000004]

set_option maxRecDepth 16000 in
def groupRight21 : Rows := [
  [24,44], [40,53], [40,55], [4,6,29], [4,6,44], [4,8,44], [4,13,29], [4,13,44], [4,16,29], [4,16,44], [4,24,29], [4,29,34],
  [4,34,44], [5,6,9], [5,7,16], [5,7,24], [5,9,16], [5,9,24], [5,12,16], [5,12,24], [5,16,35], [5,17,24], [5,24,35], [5,28,44],
  [6,9,10], [6,9,29], [6,9,44], [6,11,29], [6,11,44], [6,12,29], [6,12,44], [6,26,29], [6,26,44], [6,28,44], [6,29,35], [6,35,44],
  [7,10,16], [7,10,24], [7,13,16], [7,13,24], [7,16,29], [7,16,34], [7,16,44], [7,24,29], [7,24,34], [8,11,44], [8,26,29], [8,26,44],
  [8,28,44], [9,10,16], [9,10,24], [9,16,29], [9,16,44], [9,24,29], [10,12,16], [10,12,24], [10,16,35], [10,17,24], [10,24,35], [10,28,44],
  [11,13,29], [11,13,44], [11,16,29], [11,16,44], [11,24,29], [11,29,34], [11,34,44], [12,16,29], [12,16,34], [12,16,44], [12,24,29], [12,24,34],
  [13,17,24], [13,28,44], [13,29,35], [13,35,44], [16,26,29], [16,26,44], [16,28,44], [16,29,35], [16,35,44], [17,24,29], [17,24,34], [18,21,33],
  [18,21,35], [18,21,49], [18,21,51], [18,21,53], [18,21,55], [18,33,40], [18,35,40], [18,37,40], [18,40,49], [18,40,51], [19,20,40], [19,32,49],
  [19,32,53], [19,32,55], [19,34,49], [19,34,53], [19,34,55], [19,36,49], [19,36,51], [19,36,53], [19,36,55], [19,48,53], [19,48,55], [19,49,50],
  [19,50,53], [19,50,55], [20,33,40], [20,35,40], [20,37,40], [20,40,49], [20,40,51], [21,32,49], [21,32,51], [21,32,53], [21,32,55], [21,33,34],
  [21,34,49], [21,34,51], [21,34,53], [21,34,55], [21,36,49], [21,36,51], [21,36,53], [21,36,55], [21,37,38], [21,38,49], [21,38,51], [21,38,53],
  [21,38,55], [21,48,53], [21,48,55], [21,49,50], [21,50,53], [21,50,55], [22,25,53], [22,25,55], [22,41,44], [22,44,53], [22,44,55], [24,26,29],
  [24,29,35], [24,40,46], [24,46,52], [24,46,54], [28,34,44], [32,35,49], [32,35,53], [32,35,55], [32,40,49], [32,40,51], [33,34,40], [33,48,53],
  [33,48,55], [33,49,50], [33,50,53], [33,50,55], [34,40,49], [34,40,51], [35,48,53], [35,48,55], [35,49,50], [35,50,53], [35,50,55], [36,40,49],
  [36,40,51], [37,38,40], [38,40,49], [38,40,51], [40,45,46], [40,49,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq21 : negRows negativeBasis 21 = groupRight21 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq21 : columnsMatch 4 groupRight21 0 groupColumns21 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt21 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 21) 21 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 21) 4 4 21 174
    groupRight21 groupColumns21 groupRightEq21 (by decide +kernel) groupColumnsEq21 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns22 : List ℕ := [
  0, 0, 0xf, 0x3ffffffffffffffffffffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0x3f0, 0x7ffffc00, 0x1f80000410, 0x3fffe000007800, 0x40002000000000, 0x7f80000180078400, 0x7ff878003c080000000,
  0xf8000000000200000000, 0x7f00078000000400780000, 0xf80080000003c0000000020, 0, 0, 0x100310088880c44000888840, 0x7e38000700040000807000000, 0,
  0, 0, 0, 0x38000000000000000000000000, 0xfc0000000000000000000000000, 0x1000608c20911103088009111080, 0x1e038040001000000000010000001, 0x7ffffe2000851003220204110032222002,
  0x1000000002008000000000000, 0x3ffff8000000000000000000000000000000000, 0x3c000000000010023825f80058114017000003f2, 0xfffc000000000000000000000000000000000000000, 0x700000000f8000fe0000000000000000000000000000, 0, 0, 0x2004c05a40000026800000000100,
  0x400000000001000180006880000001068800000, 0x8001c000700007000000000000000000000000000000, 0x310060801808018020000000000000000000000000000, 0x180006000060000000000000000000000000000000, 0xca0605018110181040000000000000000000000000000, 0x100000000000000001c3c0000000000000000000000000, 0, 0x400000000000c47026084446478222844444201,
  0x1000000000000000000000000000000000000000000000, 0, 0, 0x3ff000380000000000408800000000000000000000000c, 0x200080000000000000000000000000000, 0x2503a200e8801e88000000000000000000000000000000, 0x100000000000000000000000000000, 0xa0c440311006110000000000000000000000000000000,
  0x2040802020020400200000000000000000000000000000, 0x5088142242822400400000000000000000000000004, 0x8110000000000000000000000000, 0xa110284485044800800000000000000000000000008, 0x10220000000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight22 : Rows := [
  [25,42], [26,29], [46,52], [46,54], [4,6,29], [4,13,29], [4,16,29], [4,24,29], [4,29,34], [4,29,42], [5,6,9], [5,7,16],
  [5,7,24], [5,7,26], [5,7,42], [5,9,16], [5,9,24], [5,9,26], [5,9,42], [5,12,16], [5,12,24], [5,12,26], [5,12,42], [5,16,35],
  [5,17,24], [5,17,26], [5,17,42], [5,24,35], [5,25,26], [5,26,35], [5,35,42], [6,9,10], [6,9,29], [6,11,29], [6,12,29], [6,17,42],
  [6,29,35], [7,8,42], [7,10,16], [7,10,24], [7,10,26], [7,10,42], [7,13,16], [7,13,24], [7,13,26], [7,13,42], [7,16,29], [7,16,34],
  [7,24,29], [7,24,34], [7,26,34], [7,27,42], [7,29,42], [7,34,42], [8,17,42], [9,10,16], [9,10,24], [9,10,26], [9,10,42], [9,16,29],
  [9,24,29], [9,27,42], [9,29,42], [10,12,16], [10,12,24], [10,12,26], [10,12,42], [10,16,35], [10,17,24], [10,17,26], [10,17,42], [10,24,35],
  [10,25,26], [10,26,35], [10,35,42], [11,13,29], [11,16,29], [11,24,29], [11,29,34], [11,29,42], [12,16,29], [12,16,34], [12,24,29], [12,24,34],
  [12,26,34], [12,29,42], [12,34,42], [13,17,24], [13,17,26], [13,17,42], [13,25,26], [13,29,35], [16,29,35], [17,24,29], [17,24,34], [17,26,34],
  [17,27,42], [17,29,42], [17,34,42], [22,25,46], [22,25,53], [22,25,55], [23,40,42], [23,40,46], [23,40,53], [23,40,55], [23,42,52], [23,42,54],
  [24,29,35], [25,26,34], [25,40,46], [25,40,53], [25,40,55], [26,31,37], [26,31,39], [26,31,47], [26,31,49], [26,31,51], [26,31,52], [26,31,54],
  [26,36,39], [26,36,52], [26,36,54], [26,37,48], [26,37,50], [26,38,52], [26,38,54], [26,39,48], [26,39,50], [26,47,48], [26,48,51], [26,48,52],
  [26,48,54], [26,50,52], [26,50,54], [28,31,37], [28,31,39], [28,31,51], [28,31,52], [28,31,54], [28,36,39], [28,36,52], [28,36,54], [28,37,48],
  [28,37,50], [28,38,52], [28,38,54], [28,39,48], [28,39,50], [28,48,51], [28,48,52], [28,48,54], [28,50,52], [28,50,54], [29,35,42], [29,37,46],
  [29,39,46], [29,46,51], [30,36,39], [30,36,52], [30,36,54], [30,37,48], [30,37,50], [30,38,52], [30,38,54], [30,39,48], [30,39,50], [30,48,51],
  [30,48,52], [30,48,54], [30,50,52], [30,50,54], [31,37,46], [31,39,46], [31,46,51], [36,39,46], [37,46,48], [37,46,50], [39,46,48], [39,46,50],
  [40,43,46], [46,48,51]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq22 : negRows negativeBasis 22 = groupRight22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq22 : columnsMatch 4 groupRight22 0 groupColumns22 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt22 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 22) 22 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 22) 4 4 22 182
    groupRight22 groupColumns22 groupRightEq22 (by decide +kernel) groupColumnsEq22 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns23 : List ℕ := [
  0, 0, 0x1f, 0x1fffffffffffffffe0, 0, 0, 0, 0,
  0, 0x1e0, 0x200, 0, 0, 0x7ce0, 0x8000, 0x10000,
  0x21c00, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x1c0000, 0xe00000, 0x1200000, 0x3e0c0000, 0x3fc0000000,
  0, 0x3ffc000028103, 0xc0000000, 0x3ffc000000000004, 0x700002421, 0x16200, 0x28940, 0,
  0, 0xc03c03c000000000, 0x10040040000000000, 0x70380380000000000, 0x404404000000000, 0x6c00000, 0x80000000009100000, 0x80000000038000000,
  0, 0x1fc888888001300018, 0x900000000, 0, 0, 0x3800015286, 0x124000000000000000, 0x103c43c40000000000,
  0x48000000000000000, 0x1111110000000000, 0x1252440008, 0x2222220000000000, 0x24a4880010]

set_option maxRecDepth 16000 in
def groupRight23 : Rows := [
  [28,31], [28,48], [30,48], [44,53], [44,55], [4,8,31], [4,8,33], [4,8,48], [4,28,33], [5,32,48], [8,11,31], [8,11,33],
  [8,11,48], [8,31,32], [8,32,48], [9,28,33], [10,32,48], [11,28,33], [22,25,53], [22,25,55], [22,41,44], [23,24,44], [23,40,53], [23,40,55],
  [24,41,44], [25,40,53], [25,40,55], [25,41,42], [25,42,53], [25,42,55], [26,29,53], [26,29,55], [26,31,45], [26,31,53], [26,31,55], [26,45,48],
  [26,48,53], [26,48,55], [28,36,39], [28,36,44], [28,36,52], [28,36,54], [28,37,50], [28,38,44], [28,38,52], [28,38,54], [28,39,50], [28,44,50],
  [28,50,52], [28,50,54], [30,36,39], [30,36,44], [30,36,52], [30,36,54], [30,37,50], [30,38,44], [30,38,52], [30,38,54], [30,39,50], [30,44,50],
  [30,50,52], [30,50,54], [36,44,49], [36,44,51], [37,38,44], [38,44,49], [38,44,51], [41,42,44], [44,49,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq23 : negRows negativeBasis 23 = groupRight23 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq23 : columnsMatch 4 groupRight23 0 groupColumns23 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt23 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 23) 23 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 23) 4 4 23 69
    groupRight23 groupColumns23 groupRightEq23 (by decide +kernel) groupColumnsEq23 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns24 : List ℕ := [
  0, 0, 0xfff, 0x1fffffffffffffffffffffffffffffff000, 0, 0, 0, 0,
  0, 0xf000, 0x10000, 0, 0, 0xe3000, 0x710000, 0x100000,
  0x1860000, 0, 0, 0, 0, 0, 0, 0xffe000000,
  0x7ffff000000000, 0x7f80007000000000, 0xffff800000003e000000, 0, 0, 0, 0, 0x7ff00000000000000000000,
  0x7f80000000000000000000000, 0xa04001, 0xf8001f00000000000000000002, 0, 0x1f0007e0000000000000000a1005, 0x1ffe0000000001f80801f9000080000, 0x6000000000000000100000001e4e000, 0x1f8000000000007e00007e02000000000,
  0x60007e000000000000280000000000000, 0x1800000108082118000018000000000038, 0x2000000000208000208000000040, 0x6000000210104220000000000000000180, 0x8084000000000410000410042000208, 0xa878780000000000001c000003c0000000, 0x202008000000048820028820004000000, 0x181800000000000006000000c00000000,
  0xac141100000000b1040451040088000000, 0x15000001ff9f80000000000000000000000, 0x8000000000000000000000, 0x6200000000000000001518006, 0x15000000000000000000000000000000000, 0, 0, 0x186060004204104c0000360004000000e40,
  0, 0xa0a20002000002082802080510000490, 0x840820800000000000000000000, 0x141440004000004105004100a20000920, 0x1081041000000000000000000000]

set_option maxRecDepth 16000 in
def groupRight24 : Rows := [
  [28,31], [29,46], [31,46], [36,39], [36,52], [36,54], [37,50], [38,52], [38,54], [39,50], [50,52], [50,54],
  [4,8,31], [4,8,33], [4,28,33], [4,33,46], [5,9,46], [8,11,31], [8,11,33], [8,31,32], [9,10,46], [9,28,33], [9,33,46], [11,28,33],
  [11,33,46], [18,21,39], [18,21,41], [18,21,43], [18,21,52], [18,21,54], [18,39,40], [18,40,43], [18,40,52], [18,40,54], [18,42,52], [18,42,54],
  [19,20,32], [19,20,34], [19,20,50], [19,32,37], [19,32,39], [19,32,41], [19,32,43], [19,32,52], [19,32,54], [19,34,37], [19,34,39], [19,34,41],
  [19,34,43], [19,34,52], [19,34,54], [19,36,41], [19,36,43], [19,41,50], [19,43,50], [20,32,35], [20,33,50], [20,35,50], [20,40,43], [20,40,52],
  [20,40,54], [20,42,52], [20,42,54], [21,32,37], [21,32,39], [21,32,41], [21,32,43], [21,32,52], [21,32,54], [21,34,37], [21,34,39], [21,34,41],
  [21,34,43], [21,34,52], [21,34,54], [21,36,41], [21,36,43], [21,38,43], [21,41,50], [21,43,50], [26,29,36], [26,29,38], [26,29,50], [26,29,53],
  [26,29,55], [26,31,36], [26,31,38], [26,31,45], [26,31,50], [26,31,53], [26,31,55], [27,36,44], [27,38,44], [27,44,46], [27,44,50], [27,44,53],
  [27,44,55], [27,46,52], [27,46,54], [29,36,44], [29,38,44], [29,44,50], [29,44,53], [29,44,55], [31,36,44], [31,38,44], [31,44,50], [31,44,53],
  [31,44,55], [32,35,37], [32,35,39], [32,35,41], [32,35,43], [32,35,52], [32,35,54], [32,39,40], [32,40,43], [32,40,52], [32,40,54], [32,42,52],
  [32,42,54], [33,41,50], [33,43,50], [34,39,40], [34,40,43], [34,40,52], [34,40,54], [34,42,52], [34,42,54], [35,41,50], [35,43,50], [36,40,43],
  [36,44,47], [38,40,43], [38,44,47], [40,43,50], [44,47,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq24 : negRows negativeBasis 24 = groupRight24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq24 : columnsMatch 4 groupRight24 0 groupColumns24 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt24 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 24) 24 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 24) 4 4 24 137
    groupRight24 groupColumns24 groupRightEq24 (by decide +kernel) groupColumnsEq24 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns25 : List ℕ := [
  0, 0, 0xfff, 0x7fffffffffffffffffffffffffffffffffffff000, 0, 0, 0, 0,
  0, 0x1ff000, 0x3e00000, 0x7fc600000, 0x1f800003000, 0, 0, 0xe000c000000,
  0x7f01800000000, 0x830003000c000, 0x1f0066001800000, 0x271c221c4a70000, 0x400088002000000, 0, 0, 0x1fff800000000000000,
  0x60004820cc20b480003, 0x3f8000000000000000000, 0x7fffc0001f800000000000000, 0, 0, 0, 0, 0x1ff8000000000000000000000000,
  0xfe000000000000000000000000000, 0x3f06000000000000000000000000000, 0x7fc000078000000000000000000000000, 0x800008000000000000596500e50195000, 0x1ff001f02f80000000000208010000000000, 0x1fe0000000000001fc00000228a110a002a005, 0, 0x1fe0000000000000fe0000000041000100040002,
  0x104000400100004, 0x600000300c11008b000006000000000000000078, 0x20400000000000000000000, 0x1800000c030220114000000000000000000000380, 0x20200000000000040800020800000000000008, 0xa3e3e000000000000000783e0000000000000000, 0x20000000000000001081002001000000000000000, 0x21c1c000000000000000381c00000000000000000,
  0xa04040000000000610200c042000000000000000, 0x140000350d40f0000000000000000000000000000, 0x40000040902401200000000000000000000000000, 0x400001ca728000000000000000000000000000000, 0x14000000000000000000000000000000000000000, 0x6048480080200d000204090484000000000000c90, 0, 0,
  0, 0x909000000000000408120908000000000000120, 0x90240840420000000000000000000000400, 0x1212000000000000810241210000000000000240, 0x120481080840000000000000000000000800]

set_option maxRecDepth 16000 in
def groupRight25 : Rows := [
  [19,32], [19,34], [32,35], [36,39], [36,48], [36,52], [36,54], [38,48], [38,52], [38,54], [48,53], [48,55],
  [4,7,30], [4,7,32], [4,12,30], [4,12,32], [4,14,30], [4,14,32], [4,14,34], [4,19,30], [4,30,35], [5,6,14], [5,6,19], [5,13,14],
  [5,13,19], [5,15,19], [6,10,14], [6,10,19], [6,12,30], [6,12,32], [6,14,30], [6,14,32], [6,14,34], [6,19,30], [6,30,35], [7,11,30],
  [7,11,32], [7,13,14], [7,13,19], [7,15,19], [7,31,32], [10,13,14], [10,13,19], [10,15,19], [11,12,30], [11,12,32], [11,14,30], [11,14,32],
  [11,14,34], [11,19,30], [11,30,35], [12,31,32], [13,14,30], [13,14,32], [13,14,34], [13,19,30], [13,30,35], [14,31,32], [15,19,30], [18,21,39],
  [18,21,41], [18,21,43], [18,21,48], [18,21,52], [18,21,54], [18,39,40], [18,40,43], [18,40,48], [18,40,52], [18,40,54], [18,42,48], [18,42,52],
  [18,42,54], [19,36,41], [19,36,43], [20,40,43], [20,40,48], [20,40,52], [20,40,54], [20,42,48], [20,42,52], [20,42,54], [21,32,37], [21,32,39],
  [21,32,41], [21,32,43], [21,32,48], [21,32,52], [21,32,54], [21,34,37], [21,34,39], [21,34,41], [21,34,43], [21,34,48], [21,34,52], [21,34,54],
  [21,36,41], [21,36,43], [21,38,43], [26,29,36], [26,29,38], [26,29,53], [26,29,55], [26,31,36], [26,31,38], [26,31,45], [26,31,53], [26,31,55],
  [26,45,48], [27,28,31], [27,28,48], [27,30,48], [27,36,44], [27,38,44], [27,44,53], [27,44,55], [28,31,36], [28,31,38], [28,31,45], [28,31,53],
  [28,31,55], [28,45,48], [29,36,44], [29,36,46], [29,38,44], [29,38,46], [29,44,53], [29,44,55], [29,45,46], [29,46,53], [29,46,55], [30,45,48],
  [31,36,44], [31,36,46], [31,38,44], [31,38,46], [31,44,53], [31,44,55], [31,45,46], [31,46,53], [31,46,55], [32,39,40], [32,40,43], [32,40,48],
  [32,40,52], [32,40,54], [32,42,48], [32,42,52], [32,42,54], [34,39,40], [34,40,43], [34,40,48], [34,40,52], [34,40,54], [34,42,48], [34,42,52],
  [34,42,54], [36,40,43], [36,44,47], [38,40,43], [38,44,47], [41,42,48], [45,46,48]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq25 : negRows negativeBasis 25 = groupRight25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq25 : columnsMatch 4 groupRight25 0 groupColumns25 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt25 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 25) 25 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 25) 4 4 25 163
    groupRight25 groupColumns25 groupRightEq25 (by decide +kernel) groupColumnsEq25 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns26 : List ℕ := [
  0, 0x1, 0x1fe, 0xfffffffffffffffffffffffffe00, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x7e00,
  0x1ffff8000, 0x3e00078000, 0x1fffc000000e00, 0x1e0000000000000, 0x600000000000000, 0, 0x38e0000000000000, 0x3ffc000000000000000,
  0x7c000000000000000000, 0x380000000000000000000, 0x3fc000fc000000000000000, 0x404004000000000000000, 0x1fc0381f00000000000000000, 0x3e00000000000003c200788000, 0x7c0000000000000000c00001000, 0x8400000000000003c0007810000,
  0xf01e000000000000003200002000, 0xc00018000002, 0x20c188810800004400088000c, 0x1000000000000, 0x824306110210000088001104232, 0x820000000001e00000000004040, 0x318800000000000651006a200400, 0x2000000000000000,
  0xc610000000000139a20194400840, 0xd5ac7c000100000000000080, 0xa40000000000000, 0x12a5000000000000000000000, 0x2423480000000000080, 0x52c000000200000a0014a0023114, 0x408020840000000000000000, 0xa500000000000014002940040028,
  0x1830241080000000000000100, 0, 0, 0x1, 0]

set_option maxRecDepth 16000 in
def groupRight26 : Rows := [
  [54], [36,39], [37,48], [37,50], [39,48], [39,50], [40,43], [44,47], [48,51], [18,21,39], [18,21,41], [18,21,43],
  [18,33,48], [18,35,48], [18,39,40], [19,20,32], [19,20,34], [19,20,48], [19,20,50], [19,32,37], [19,32,39], [19,32,41], [19,32,43], [19,34,37],
  [19,34,39], [19,34,41], [19,34,43], [19,36,41], [19,36,43], [19,41,48], [19,41,50], [19,43,48], [19,43,50], [20,32,35], [20,33,48], [20,33,50],
  [20,35,48], [20,35,50], [21,32,37], [21,32,39], [21,32,41], [21,32,43], [21,34,37], [21,34,39], [21,34,41], [21,34,43], [21,36,41], [21,36,43],
  [21,38,43], [21,41,48], [21,41,50], [21,43,48], [21,43,50], [22,25,43], [22,25,45], [22,25,47], [22,43,44], [23,40,45], [23,40,47], [25,40,45],
  [25,40,47], [25,42,47], [26,29,30], [26,29,37], [26,29,39], [26,29,47], [26,29,49], [26,29,51], [26,31,37], [26,31,39], [26,31,47], [26,31,49],
  [26,31,51], [26,47,48], [27,30,44], [27,37,44], [27,39,44], [27,44,49], [27,44,51], [28,31,37], [28,31,39], [28,31,51], [29,30,44], [29,37,44],
  [29,37,46], [29,39,44], [29,39,46], [29,44,49], [29,44,51], [29,46,51], [31,37,44], [31,37,46], [31,39,44], [31,39,46], [31,44,49], [31,44,51],
  [31,46,51], [32,35,37], [32,35,39], [32,35,41], [32,35,43], [32,39,40], [33,34,48], [33,41,48], [33,41,50], [33,43,48], [33,43,50], [34,39,40],
  [35,41,48], [35,41,50], [35,43,48], [35,43,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq26 : negRows negativeBasis 26 = groupRight26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq26 : columnsMatch 4 groupRight26 0 groupColumns26 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt26 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 26) 26 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 26) 4 4 26 112
    groupRight26 groupColumns26 groupRightEq26 (by decide +kernel) groupColumnsEq26 (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns27 : List ℕ := [
  0, 0x1, 0x1fe, 0xfffffffffffffffffffffffffe00, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x7e00,
  0x1ffff8000, 0x3e00078000, 0x1fffc000000e00, 0x1e0000000000000, 0x600000000000000, 0, 0x38e0000000000000, 0x3ffc000000000000000,
  0x7c000000000000000000, 0x380000000000000000000, 0x3fc000fc000000000000000, 0x404004000000000000000, 0x1fc0381f00000000000000000, 0x3e00000000000003c200788000, 0x7c0000000000000000c00001000, 0x8400000000000003c0007810000,
  0xf01e000000000000003200002000, 0xc00018000002, 0x20c188810800004400088000c, 0x1000000000000, 0x824306110210000088001104232, 0x820000000001e00000000004040, 0x318800000000000651006a200400, 0x2000000000000000,
  0xc610000000000139a20194400840, 0xd5ac7c000100000000000080, 0xa40000000000000, 0x12a5000000000000000000000, 0x2423480000000000080, 0x52c000000200000a0014a0023114, 0x408020840000000000000000, 0xa500000000000014002940040028,
  0x1830241080000000000000100, 0x1, 0, 0, 0]

set_option maxRecDepth 16000 in
def groupRight27 : Rows := [
  [52], [36,39], [37,48], [37,50], [39,48], [39,50], [40,43], [44,47], [48,51], [18,21,39], [18,21,41], [18,21,43],
  [18,33,48], [18,35,48], [18,39,40], [19,20,32], [19,20,34], [19,20,48], [19,20,50], [19,32,37], [19,32,39], [19,32,41], [19,32,43], [19,34,37],
  [19,34,39], [19,34,41], [19,34,43], [19,36,41], [19,36,43], [19,41,48], [19,41,50], [19,43,48], [19,43,50], [20,32,35], [20,33,48], [20,33,50],
  [20,35,48], [20,35,50], [21,32,37], [21,32,39], [21,32,41], [21,32,43], [21,34,37], [21,34,39], [21,34,41], [21,34,43], [21,36,41], [21,36,43],
  [21,38,43], [21,41,48], [21,41,50], [21,43,48], [21,43,50], [22,25,43], [22,25,45], [22,25,47], [22,43,44], [23,40,45], [23,40,47], [25,40,45],
  [25,40,47], [25,42,47], [26,29,30], [26,29,37], [26,29,39], [26,29,47], [26,29,49], [26,29,51], [26,31,37], [26,31,39], [26,31,47], [26,31,49],
  [26,31,51], [26,47,48], [27,30,44], [27,37,44], [27,39,44], [27,44,49], [27,44,51], [28,31,37], [28,31,39], [28,31,51], [29,30,44], [29,37,44],
  [29,37,46], [29,39,44], [29,39,46], [29,44,49], [29,44,51], [29,46,51], [31,37,44], [31,37,46], [31,39,44], [31,39,46], [31,44,49], [31,44,51],
  [31,46,51], [32,35,37], [32,35,39], [32,35,41], [32,35,43], [32,39,40], [33,34,48], [33,41,48], [33,41,50], [33,43,48], [33,43,50], [34,39,40],
  [35,41,48], [35,41,50], [35,43,48], [35,43,50]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupRightEq27 : negRows negativeBasis 27 = groupRight27 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupColumnsEq27 : columnsMatch 4 groupRight27 0 groupColumns27 = true :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt27 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 27) 27 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 27) 4 4 27 112
    groupRight27 groupColumns27 groupRightEq27 (by decide +kernel) groupColumnsEq27 (by decide +kernel)

set_option maxRecDepth 30000 in
theorem negativeChecks (i : ℕ) (h : i < 28) : (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) i = true := by
  have ranges : List.range 28 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide +kernel
  have all : (List.range 28).all (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) = true := by
    simp only [ranges, List.all_cons, List.all_nil, groupAt0, groupAt1, groupAt2, groupAt3, groupAt4, groupAt5, groupAt6, groupAt7, groupAt8, groupAt9, groupAt10, groupAt11, groupAt12, groupAt13, groupAt14, groupAt15, groupAt16, groupAt17, groupAt18, groupAt19, groupAt20, groupAt21, groupAt22, groupAt23, groupAt24, groupAt25, groupAt26, groupAt27, Bool.true_and]
  exact List.all_eq_true.mp all i (List.mem_range.mpr h)

theorem negative : ¬ derive (formula (ring 7 20) 0 1) 4 ∅ := by
  rw [← formulaZip_eq]
  apply project_lower _ (negativeBase.map ofCodes) negativeRename 4 (projectionHint_sound negativeProject)
  exact no_derivation_groups negativeBase 4 28 4 4 6 negativeIndex
    negativeShape negativeNodup negativeSeed negativeCovered negativePlan negativeChecks

end
end PEqualNP.Outside.L_lib_28425_aux

theorem PEqualNP.Outside.L_lib_28425 :
    let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
      ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
        (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
          (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
            (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
          (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
          R (C1.erase (x, true) ∪ C2.erase (x, false))) →
        R C
    let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
      ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
      (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
      (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
    let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
      (List.range (k * m)).map (fun v =>
        ((v / m) * m + (v % m + 1) % m) ::
          ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
           (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
    ¬ Der (Cls (Ring 7 20) 0 1) 4 ∅ := by
  exact PEqualNP.Outside.L_lib_28425_aux.negative
