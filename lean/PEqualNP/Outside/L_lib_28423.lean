import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_28423_aux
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
  | literal (rows : Rows)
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
  | .literal rows => rows
  | .pair _ left right => left.rows slots digit ++ right.rows slots digit

def GroupPages.read (slots digit : ℕ) : GroupPages → ℕ → Option (List ℕ)
  | .page n word, i =>
    if i < n then some (digitsRow (2^digit) slots (word / 2^(digit*slots*i) % 2^(digit*slots)))
    else none
  | .literal rows, i => rows[i]?
  | .pair k left right, i =>
    if i < k then left.read slots digit i else right.read slots digit (i-k)

def GroupPages.readAt (p : GroupPages) (slots digit i : ℕ) : Option (List ℕ) :=
  forceWord i (p.read slots digit)

lemma GroupPages.read_mem (p : GroupPages) {slots digit i : ℕ} {a : List ℕ}
    (h : p.read slots digit i = some a) : a ∈ p.rows slots digit := by
  induction p generalizing i with
  | page n word =>
    by_cases hi : i < n
    · simp only [GroupPages.read, if_pos hi, Option.some.injEq] at h
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h⟩
    · simp [GroupPages.read, hi] at h
  | literal rows => exact List.mem_of_getElem? h
  | pair k left right ihL ihR =>
    rw [GroupPages.read] at h
    change a ∈ left.rows slots digit ++ right.rows slots digit
    split at h
    · exact List.mem_append_left _ (ihL h)
    · exact List.mem_append_right _ (ihR h)

def unpackGroups (countBits idBits : ℕ) : ℕ → ℕ → Rows
  | 0, _ => []
  | k+1, word =>
    forceWord word fun value =>
      forceWord (value % 2^countBits) fun count =>
        ((List.range count).map (fun i =>
          value / 2^(countBits + idBits*i) % 2^idBits)) ::
        unpackGroups countBits idBits k (value / 2^(countBits + idBits*count))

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

lemma groupClosure_asWords {read : ℕ → Option (List ℕ)} {left tape : Rows}
    {w bound full : ℕ} {words : List ℕ}
    (run : groupClosure read w bound full left tape words = true) :
    closureUsingWords read w bound full left tape words = true := by
  unfold closureUsingWords
  apply pairChecker_mono _ run
  intro a js yes
  simp only [groupCandidate_eq] at yes
  exact columnCoverage yes

lemma groupClosure_sound {read : ℕ → Option (List ℕ)} {db tape : Rows}
    {w bound x stride : ℕ} (words : List ℕ)
    (same : pivotContext db bound x = (stride, packWords stride words))
    (fit : words.all (fun a => decide (a < 2^stride)) = true)
    (run : groupClosure read w bound (2^stride-1) (posRows db x) tape words = true) :
    bitClosureAt read db w bound tape x = true := by
  unfold bitClosureAt
  rw [same]
  exact closureFromWords words fit (groupClosure_asWords run)

theorem no_derivation_groups (F : Rows) (w n bound slots digit : ℕ) (data : GroupPages)
    (key : ℕ → ℕ)
    (hShape : basisShape (data.rows slots digit) n bound = true)
    (hNodup : (data.rows slots digit).all (fun r => decide r.Nodup) = true)
    (hints : Array ℕ)
    (hBase : baseHintsCheck F (fun i => data.readAt slots digit (key i)) hints = true)
    (P : ℕ → Rows) (hClosed : ∀ x < n,
      bitClosureAt (fun i => data.readAt slots digit (key i)) (data.rows slots digit) w bound (P x) x = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  have sound (i : ℕ) (a : List ℕ) (h : data.readAt slots digit (key i) = some a) :
      a ∈ data.rows slots digit := by
    apply data.read_mem
    simpa only [GroupPages.readAt, forceWord_eq] using h
  refine no_derivation_of F w n bound (data.rows slots digit) hShape ?_
    (baseHints_sound sound hBase) ?_
  · exact fun r hr => of_decide_eq_true (List.all_eq_true.mp hNodup r hr)
  · intro x hx A B ha hb aN bN _ len ap bn cl wd
    exact bitClosure_sound sound (hClosed x hx) ha hb aN bN len ap bn cl wd


set_option maxRecDepth 12000 in
def negativeBasePart0 : Rows := [
  [0], [7], [0, 3, 13], [0, 11, 26], [1, 2, 12], [1, 10, 27], [2, 5, 17], [2, 15, 16],
  [3, 4, 16], [3, 14, 17], [4, 7, 19], [5, 6, 18], [6, 9, 21], [7, 8, 20], [8, 11, 25], [8, 23, 24],
  [9, 10, 24], [9, 22, 25], [12, 15, 29], [12, 27, 44], [12, 28, 47], [13, 14, 28], [13, 26, 45], [13, 29, 46],
  [14, 31, 32], [15, 30, 33], [16, 19, 33], [17, 18, 32], [18, 21, 35], [19, 20, 34], [20, 23, 39], [20, 37, 38],
  [21, 22, 38], [21, 36, 39], [22, 41, 42], [23, 40, 43], [24, 27, 43], [25, 26, 42], [28, 31, 49], [29, 30, 48],
  [30, 51, 52], [31, 50, 53], [32, 35, 53], [33, 34, 52], [34, 37, 57], [34, 55, 56], [35, 36, 56], [35, 54, 57],
  [36, 59, 60], [37, 58, 61], [38, 41, 61], [39, 40, 60], [40, 63, 64], [41, 62, 65], [42, 45, 65], [43, 44, 64],
  [44, 47, 69], [44, 67, 68], [45, 46, 68], [45, 66, 69], [46, 48, 71], [47, 49, 70], [48, 51, 73], [49, 50, 72],
  [50, 75, 76], [51, 74, 77], [52, 55, 77], [53, 54, 76], [54, 79, 80], [55, 78, 81], [56, 59, 81], [57, 58, 80],
  [58, 83, 84], [59, 82, 85], [60, 63, 85], [61, 62, 84], [62, 87, 88], [63, 86, 89], [64, 67, 89], [65, 66, 88]
]

set_option maxRecDepth 12000 in
def negativeBasePart1 : Rows := [
  [66, 91, 92], [67, 90, 93], [68, 71, 93], [69, 70, 92], [70, 72, 95], [71, 73, 94], [72, 75, 97], [73, 74, 96],
  [74, 97, 98], [75, 96, 99], [76, 79, 99], [77, 78, 98], [78, 99, 100], [79, 98, 101], [80, 83, 101], [81, 82, 100],
  [84, 87, 101], [85, 86, 100], [86, 101, 102], [87, 100, 103], [88, 91, 103], [89, 90, 102], [90, 103, 104], [91, 102, 105],
  [92, 95, 105], [93, 94, 104], [94, 96, 105], [95, 97, 104]
]

def negativeBase : Rows := negativeBasePart0 ++ negativeBasePart1

set_option maxRecDepth 12000 in
def negativeImagePart0 : List ℕ := [
  0, 1, 4, 108, 8, 108, 11, 108,
  108, 108, 108, 108, 13, 108, 16, 108,
  3, 108, 108, 108, 21, 7, 27, 108,
  29, 108, 108, 108, 108, 108, 32, 15,
  37, 108, 19, 108, 108, 108, 39, 24,
  43, 108, 46, 108, 108, 108, 108, 31,
  51, 34, 55, 108, 58, 20, 108, 108,
  63, 40, 67, 45, 71, 108, 108, 108,
  108, 48, 75, 52, 79, 57, 83, 60,
  108, 108, 87, 64, 91, 68, 95, 108
]

set_option maxRecDepth 12000 in
def negativeImagePart1 : List ℕ := [
  108, 108, 108, 72, 97, 76, 101, 80,
  105, 84, 108, 108, 108, 88, 108, 92,
  108, 108, 108, 108, 108, 108, 108, 98,
  108, 102, 108, 106, 108, 108, 108, 108,
  108, 108, 108, 108, 108, 108, 108, 108,
  108, 108, 108, 108, 108, 108, 108, 108,
  2, 108, 6, 108, 10, 108, 108, 108,
  108, 108, 12, 108, 14, 108, 5, 108,
  108, 108, 18, 9, 26, 108, 28, 108,
  108, 108, 108, 108, 30, 17, 36, 108
]

set_option maxRecDepth 12000 in
def negativeImagePart2 : List ℕ := [
  22, 108, 108, 108, 38, 25, 42, 108,
  44, 108, 108, 108, 108, 33, 50, 35,
  54, 108, 56, 23, 108, 108, 62, 41,
  66, 47, 70, 108, 108, 108, 108, 49,
  74, 53, 78, 59, 82, 61, 108, 108,
  86, 65, 90, 69, 94, 108, 108, 108,
  108, 73, 96, 77, 100, 81, 104, 85,
  108, 108, 108, 89, 108, 93, 108, 108,
  108, 108, 108, 108, 108, 99, 108, 103,
  108, 107, 108, 108, 108, 108, 108, 108
]

set_option maxRecDepth 12000 in
def negativeImagePart3 : List ℕ := [
  108, 108, 108, 108, 108, 108, 108, 108,
  108, 108, 108, 108, 108, 108
]

def negativeImage : List ℕ := negativeImagePart0 ++ negativeImagePart1 ++ negativeImagePart2 ++ negativeImagePart3

def negativeRename (v : ℕ) : ℕ := (0xc30d34cf3cb2cb2cb2cb2c71c30c30d34cf3cb2cb2cb2cb2c71c30924beeb6caeaa69a69a689e69646188e28607de75d75d75c6da65838e5d65955134924924914503ce18618d34c2ca28a28a2892481c60000051441030c30c30c2081040 / 2^(6*v)) % 2^6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem negativeProject : projectionHintCheck (negativeBase.map ofCodes) negativeRename
    (formulaZip (ring 7 18) 0 9) negativeImage = true := by decide +kernel

def basisPage0 : GroupPages := .literal [
  [0], [7], [2,12], [5,18], [9,21], [10,27], [2,5,15], [2,5,17], [2,5,28], [2,5,31], [2,5,33], [2,5,46],
  [2,5,48], [2,5,70], [2,10,45], [2,14,28]]
def basisPage1 : GroupPages := .literal [
  [2,14,46], [2,15,16], [2,16,28], [2,16,46], [2,26,45], [2,29,46], [3,4,14], [3,4,16], [3,14,17], [3,14,18], [3,14,31], [3,14,33],
  [3,16,18], [3,16,33], [3,18,30], [3,18,32]]
def basisPage2 : GroupPages := .literal [
  [3,30,33], [4,12,14], [4,12,16], [4,12,29], [4,12,47], [4,14,28], [4,14,46], [4,15,16], [4,16,28], [4,16,46], [4,29,46], [5,9,34],
  [5,14,17], [5,14,31], [5,14,33], [5,16,33]]
def basisPage3 : GroupPages := .literal [
  [5,20,34], [5,30,33], [8,11,23], [8,11,25], [8,23,24], [8,23,27], [8,23,40], [8,23,42], [8,25,27], [8,25,42], [8,27,41], [8,27,43],
  [8,41,42], [9,10,22], [9,10,24], [9,10,37]]
def basisPage4 : GroupPages := .literal [
  [9,10,39], [9,10,40], [9,10,42], [9,10,59], [9,10,61], [9,19,34], [9,22,25], [9,23,37], [9,23,39], [9,25,37], [9,25,39], [9,37,38],
  [10,13,45], [10,23,24], [10,23,40], [10,23,42]]
def basisPage5 : GroupPages := .literal [
  [10,25,42], [10,41,42], [11,21,23], [11,21,25], [11,21,36], [11,21,38], [11,22,25], [11,23,37], [11,23,39], [11,25,37], [11,25,39], [11,37,38],
  [12,14,17], [12,14,18], [12,14,31], [12,14,33]]
def basisPage6 : GroupPages := .literal [
  [12,15,29], [12,15,47], [12,16,18], [12,16,33], [12,17,29], [12,17,47], [12,18,29], [12,18,30], [12,18,32], [12,18,47], [12,18,49], [12,18,71],
  [12,27,44], [12,28,47], [12,29,31], [12,29,33]]
def basisPage7 : GroupPages := .literal [
  [12,29,48], [12,30,33], [12,31,47], [12,31,49], [12,31,71], [12,33,47], [12,33,49], [12,33,71], [12,47,48], [12,47,70], [12,48,71], [13,14,28],
  [13,14,46], [13,26,45], [13,29,46], [14,17,28]]
def basisPage8 : GroupPages := .literal [
  [14,17,46], [14,18,28], [14,18,46], [14,28,31], [14,28,33], [14,28,47], [14,31,32], [14,31,46], [14,33,46], [15,16,18], [15,16,33], [15,18,30],
  [15,18,32], [15,29,46], [15,30,33], [16,18,28]]
def basisPage9 : GroupPages := .literal [
  [16,18,46], [16,19,33], [16,28,33], [16,33,46], [17,18,32], [17,29,46], [18,21,35], [18,28,30], [18,28,32], [18,28,49], [18,29,46], [18,30,46],
  [18,30,48], [18,30,70], [18,31,32], [18,32,46]]
def basisPage10 : GroupPages := .literal [
  [18,32,48], [18,32,70], [18,46,49], [18,46,71], [18,49,70], [19,20,34], [20,23,37], [20,23,39], [20,37,38], [21,22,36], [21,22,38], [21,23,24],
  [21,23,27], [21,23,40], [21,23,42], [21,24,36]]
def basisPage11 : GroupPages := .literal [
  [21,24,38], [21,25,27], [21,25,42], [21,27,36], [21,27,38], [21,27,41], [21,27,43], [21,27,58], [21,27,60], [21,36,39], [21,36,40], [21,36,42],
  [21,36,59], [21,36,61], [21,38,40], [21,38,42]]
def basisPage12 : GroupPages := .literal [
  [21,38,61], [21,40,58], [21,40,60], [21,41,42], [21,42,58], [21,42,60], [21,58,61], [22,25,27], [22,25,42], [22,27,41], [22,27,43], [22,37,38],
  [22,41,42], [23,24,37], [23,24,39], [23,27,37]]
def basisPage13 : GroupPages := .literal [
  [23,27,39], [23,36,39], [23,37,40], [23,37,42], [23,39,40], [23,39,42], [23,40,43], [24,27,43], [24,37,38], [25,26,42], [25,27,37], [25,27,39],
  [25,37,42], [25,39,42], [27,37,38], [27,37,41]]
def basisPage14 : GroupPages := .literal [
  [27,37,43], [27,37,58], [27,37,60], [27,39,41], [27,39,43], [27,39,60], [27,40,43], [27,41,59], [27,41,61], [27,43,59], [27,43,61], [27,59,60],
  [28,30,33], [28,31,49], [28,33,49], [29,30,48]]
def basisPage15 : GroupPages := .literal [
  [29,31,46], [29,33,46], [29,46,48], [30,33,46], [30,33,48], [30,33,70], [30,51,52], [31,46,49], [31,46,71], [31,49,70], [31,50,53], [32,35,53],
  [33,34,52], [33,46,49], [33,46,71], [33,49,70]]
def basisPage16 : GroupPages := .literal [
  [34,37,55], [34,37,57], [34,55,56], [35,36,54], [35,36,56], [35,54,57], [36,55,56], [36,59,60], [37,38,40], [37,38,42], [37,38,61], [37,40,58],
  [37,40,60], [37,41,42], [37,42,58], [37,42,60]]
def basisPage17 : GroupPages := .literal [
  [37,54,57], [37,58,61], [38,41,61], [39,40,60], [39,41,42], [39,42,60], [40,59,60], [40,63,64], [41,42,59], [41,42,61], [41,62,65], [42,45,65],
  [42,59,60], [43,44,64], [44,47,67], [44,47,69]]
def basisPage18 : GroupPages := .literal [
  [44,67,68], [45,46,66], [45,46,68], [45,66,69], [46,48,71], [46,67,68], [47,49,70], [47,66,69], [48,51,73], [49,50,72], [50,75,76], [51,74,77],
  [52,55,77], [53,54,76], [54,79,80], [55,78,81]]
def basisPage19 : GroupPages := .literal [
  [56,59,81], [57,58,80], [58,83,84], [59,82,85], [60,63,85], [61,62,84], [62,87,88], [63,86,89], [64,67,89], [65,66,88], [66,91,92], [67,90,93],
  [68,71,93], [69,70,92], [70,72,95], [71,73,94]]
def basisPage20 : GroupPages := .literal [
  [72,75,97], [72,75,99], [72,97,98], [73,74,96], [73,74,98], [73,96,99], [74,97,98], [75,96,99], [76,79,99], [76,79,101], [76,99,100], [77,78,98],
  [77,78,100], [77,98,101], [78,99,100], [79,98,101]]
def basisPage21 : GroupPages := .literal [
  [80,83,101], [81,82,100], [84,87,101], [84,87,103], [84,101,102], [85,86,100], [85,86,102], [85,100,103], [86,101,102], [87,100,103], [88,91,103], [88,91,105],
  [88,103,104], [89,90,102], [89,90,104], [89,102,105]]
def basisPage22 : GroupPages := .literal [
  [90,103,104], [91,102,105], [92,95,97], [92,95,105], [92,96,105], [93,94,96], [93,94,104], [93,97,104], [94,96,105], [95,97,104], [2,5,9,51], [2,5,9,53],
  [2,5,9,72], [2,5,9,94], [2,5,10,67], [2,5,10,69]]
def basisPage23 : GroupPages := .literal [
  [2,5,10,91], [2,5,10,93], [2,5,20,51], [2,5,20,53], [2,5,20,72], [2,5,20,94], [2,5,26,67], [2,5,26,69], [2,5,26,91], [2,5,26,93], [2,5,35,51], [2,5,35,53],
  [2,5,35,72], [2,5,35,94], [2,5,44,67], [2,5,44,69]]
def basisPage24 : GroupPages := .literal [
  [2,5,44,91], [2,5,44,93], [2,5,50,72], [2,5,50,94], [2,5,51,52], [2,5,52,72], [2,5,52,94], [2,5,66,69], [2,5,66,91], [2,5,66,93], [2,5,68,93], [2,5,73,94],
  [2,5,90,93], [2,8,23,45], [2,8,23,62], [2,8,23,64]]
def basisPage25 : GroupPages := .literal [
  [2,8,25,45], [2,8,25,64], [2,8,41,45], [2,8,41,62], [2,8,41,64], [2,8,43,45], [2,8,43,64], [2,8,45,63], [2,8,45,65], [2,8,63,64], [2,9,10,62], [2,9,10,64],
  [2,9,10,83], [2,9,10,85], [2,10,14,67], [2,10,14,69]]
def basisPage26 : GroupPages := .literal [
  [2,10,16,67], [2,10,16,69], [2,10,23,62], [2,10,23,64], [2,10,25,64], [2,10,29,67], [2,10,29,69], [2,10,41,62], [2,10,41,64], [2,10,43,64], [2,10,47,67], [2,10,47,69],
  [2,10,63,64], [2,10,67,68], [2,14,26,67], [2,14,26,69]]
def basisPage27 : GroupPages := .literal [
  [2,14,30,48], [2,14,30,70], [2,14,32,48], [2,14,32,70], [2,14,44,67], [2,14,44,69], [2,14,49,70], [2,14,66,69], [2,16,19,31], [2,16,19,48], [2,16,19,70], [2,16,26,67],
  [2,16,26,69], [2,16,30,48], [2,16,30,70], [2,16,31,32]]
def basisPage28 : GroupPages := .literal [
  [2,16,32,48], [2,16,32,70], [2,16,44,67], [2,16,44,69], [2,16,49,70], [2,16,66,69], [2,21,23,45], [2,21,23,62], [2,21,23,64], [2,21,25,45], [2,21,25,64], [2,21,36,45],
  [2,21,36,62], [2,21,36,64], [2,21,36,83], [2,21,36,85]]
def basisPage29 : GroupPages := .literal [
  [2,21,38,45], [2,21,38,62], [2,21,38,64], [2,21,38,85], [2,21,41,45], [2,21,41,62], [2,21,41,64], [2,21,43,45], [2,21,43,64], [2,21,45,58], [2,21,45,60], [2,21,45,63],
  [2,21,45,65], [2,21,45,82], [2,21,45,84], [2,21,58,62]]
def basisPage30 : GroupPages := .literal [
  [2,21,58,64], [2,21,58,83], [2,21,58,85], [2,21,60,62], [2,21,60,64], [2,21,60,85], [2,21,62,82], [2,21,62,84], [2,21,63,64], [2,21,64,82], [2,21,64,84], [2,21,82,85],
  [2,22,25,45], [2,22,25,64], [2,22,41,45], [2,22,41,62]]
def basisPage31 : GroupPages := .literal [
  [2,22,41,64], [2,22,43,45], [2,22,43,64], [2,22,45,63], [2,22,45,65], [2,22,63,64], [2,23,37,45], [2,23,37,62], [2,23,37,64], [2,23,39,45], [2,23,39,62], [2,23,39,64],
  [2,24,43,45], [2,24,43,64], [2,24,45,65], [2,25,26,64]]
def basisPage32 : GroupPages := .literal [
  [2,25,37,45], [2,25,37,64], [2,25,39,45], [2,25,39,64], [2,26,29,67], [2,26,29,69], [2,26,43,64], [2,26,47,67], [2,26,47,69], [2,26,67,68], [2,29,30,70], [2,29,44,67],
  [2,29,44,69], [2,29,49,70], [2,29,66,69], [2,37,38,45]]
def basisPage33 : GroupPages := .literal [
  [2,37,38,62], [2,37,38,64], [2,37,38,85], [2,37,41,45], [2,37,41,62], [2,37,41,64], [2,37,43,45], [2,37,43,64], [2,37,45,58], [2,37,45,60], [2,37,45,63], [2,37,45,65],
  [2,37,45,82], [2,37,45,84], [2,37,58,62], [2,37,58,64]]
def basisPage34 : GroupPages := .literal [
  [2,37,58,83], [2,37,58,85], [2,37,60,62], [2,37,60,64], [2,37,60,85], [2,37,62,82], [2,37,62,84], [2,37,63,64], [2,37,64,82], [2,37,64,84], [2,37,82,85], [2,39,41,45],
  [2,39,41,62], [2,39,41,64], [2,39,43,45], [2,39,43,64]]
def basisPage35 : GroupPages := .literal [
  [2,39,45,60], [2,39,45,63], [2,39,45,65], [2,39,45,84], [2,39,60,62], [2,39,60,64], [2,39,60,85], [2,39,62,84], [2,39,63,64], [2,39,64,84], [2,40,43,45], [2,40,43,64],
  [2,40,45,63], [2,40,45,65], [2,41,45,59], [2,41,45,61]]
def basisPage36 : GroupPages := .literal [
  [2,41,59,62], [2,41,59,64], [2,41,61,62], [2,41,61,64], [2,43,45,59], [2,43,45,61], [2,43,59,64], [2,43,61,64], [2,45,59,60], [2,45,59,63], [2,45,59,65], [2,45,59,82],
  [2,45,59,84], [2,45,61,63], [2,45,61,65], [2,45,61,84]]
def basisPage37 : GroupPages := .literal [
  [2,45,62,65], [2,45,63,83], [2,45,63,85], [2,45,65,83], [2,45,65,85], [2,45,83,84], [2,59,60,62], [2,59,60,64], [2,59,60,85], [2,59,62,82], [2,59,62,84], [2,59,63,64],
  [2,59,64,82], [2,59,64,84], [2,61,63,64], [2,61,64,84]]
def basisPage38 : GroupPages := .literal [
  [2,62,83,84], [2,63,64,83], [2,63,64,85], [2,64,83,84], [3,9,14,34], [3,9,14,51], [3,9,14,53], [3,9,16,34], [3,9,16,53], [3,9,30,34], [3,9,30,51], [3,9,30,53],
  [3,9,32,34], [3,9,32,53], [3,9,34,50], [3,9,34,52]]
def basisPage39 : GroupPages := .literal [
  [3,9,50,53], [3,13,14,48], [3,13,14,70], [3,14,20,34], [3,14,20,51], [3,14,20,53], [3,14,29,48], [3,14,35,51], [3,14,35,53], [3,14,47,48], [3,14,47,70], [3,14,48,71],
  [3,14,51,52], [3,16,20,34], [3,16,20,53], [3,16,35,53]]
def basisPage40 : GroupPages := .literal [
  [3,18,21,50], [3,18,21,52], [3,18,34,50], [3,18,34,52], [3,18,50,53], [3,20,30,34], [3,20,30,51], [3,20,30,53], [3,20,32,34], [3,20,32,53], [3,20,34,50], [3,20,34,52],
  [3,20,50,53], [3,30,35,51], [3,30,35,53], [3,33,34,50]]
def basisPage41 : GroupPages := .literal [
  [3,33,50,53], [3,35,50,53], [4,10,14,45], [4,10,14,67], [4,10,14,69], [4,10,16,45], [4,10,16,67], [4,10,16,69], [4,10,29,45], [4,10,29,67], [4,10,29,69], [4,10,45,47],
  [4,10,45,66], [4,10,45,68], [4,10,47,67], [4,10,47,69]]
def basisPage42 : GroupPages := .literal [
  [4,10,67,68], [4,12,27,66], [4,12,27,68], [4,12,45,66], [4,12,45,68], [4,12,67,68], [4,14,26,45], [4,14,26,67], [4,14,26,69], [4,14,30,48], [4,14,30,70], [4,14,32,48],
  [4,14,32,70], [4,14,44,67], [4,14,44,69], [4,14,49,70]]
def basisPage43 : GroupPages := .literal [
  [4,14,66,69], [4,16,19,31], [4,16,19,48], [4,16,19,70], [4,16,26,45], [4,16,26,67], [4,16,26,69], [4,16,30,48], [4,16,30,70], [4,16,31,32], [4,16,32,48], [4,16,32,70],
  [4,16,44,67], [4,16,44,69], [4,16,49,70], [4,16,66,69]]
def basisPage44 : GroupPages := .literal [
  [4,26,29,45], [4,26,29,67], [4,26,29,69], [4,26,45,47], [4,26,45,66], [4,26,45,68], [4,26,47,67], [4,26,47,69], [4,26,67,68], [4,29,30,70], [4,29,44,67], [4,29,44,69],
  [4,29,49,70], [4,29,66,69], [5,9,10,54], [5,9,10,56]]
def basisPage45 : GroupPages := .literal [
  [5,9,10,78], [5,9,10,80], [5,9,14,51], [5,9,14,53], [5,9,16,53], [5,9,23,54], [5,9,23,56], [5,9,25,54], [5,9,25,56], [5,9,30,51], [5,9,30,53], [5,9,32,53],
  [5,9,36,54], [5,9,36,56], [5,9,38,54], [5,9,38,56]]
def basisPage46 : GroupPages := .literal [
  [5,9,50,53], [5,9,54,57], [5,11,23,34], [5,11,23,54], [5,11,23,56], [5,11,25,34], [5,11,25,54], [5,11,25,56], [5,11,34,36], [5,11,34,38], [5,11,34,55], [5,11,34,57],
  [5,11,36,54], [5,11,36,56], [5,11,38,54], [5,11,38,56]]
def basisPage47 : GroupPages := .literal [
  [5,11,54,57], [5,13,14,48], [5,13,14,70], [5,14,20,51], [5,14,20,53], [5,14,29,48], [5,14,35,51], [5,14,35,53], [5,14,47,48], [5,14,47,70], [5,14,48,71], [5,14,51,52],
  [5,16,20,53], [5,16,35,53], [5,20,23,54], [5,20,23,56]]
def basisPage48 : GroupPages := .literal [
  [5,20,30,51], [5,20,30,53], [5,20,32,53], [5,20,36,54], [5,20,36,56], [5,20,38,54], [5,20,38,56], [5,20,50,53], [5,20,54,57], [5,22,34,36], [5,22,34,38], [5,22,34,55],
  [5,22,34,57], [5,22,36,54], [5,22,36,56], [5,22,38,54]]
def basisPage49 : GroupPages := .literal [
  [5,22,38,56], [5,22,54,57], [5,23,24,34], [5,23,24,54], [5,23,24,56], [5,23,27,34], [5,23,27,54], [5,23,27,56], [5,23,34,40], [5,23,34,42], [5,23,40,54], [5,23,40,56],
  [5,23,42,54], [5,23,42,56], [5,24,34,36], [5,24,34,38]]
def basisPage50 : GroupPages := .literal [
  [5,24,34,55], [5,24,34,57], [5,24,36,54], [5,24,36,56], [5,24,38,54], [5,24,38,56], [5,24,54,57], [5,25,27,34], [5,25,27,54], [5,25,27,56], [5,25,34,42], [5,25,42,54],
  [5,25,42,56], [5,27,34,36], [5,27,34,38], [5,27,34,41]]
def basisPage51 : GroupPages := .literal [
  [5,27,34,43], [5,27,34,55], [5,27,34,57], [5,27,34,58], [5,27,34,60], [5,27,34,79], [5,27,34,81], [5,27,36,54], [5,27,36,56], [5,27,38,54], [5,27,38,56], [5,27,41,54],
  [5,27,41,56], [5,27,41,78], [5,27,41,80], [5,27,43,54]]
def basisPage52 : GroupPages := .literal [
  [5,27,43,56], [5,27,43,78], [5,27,43,80], [5,27,54,57], [5,27,54,58], [5,27,54,60], [5,27,54,79], [5,27,54,81], [5,27,56,58], [5,27,56,60], [5,27,56,81], [5,27,58,78],
  [5,27,58,80], [5,27,60,78], [5,27,60,80], [5,27,78,81]]
def basisPage53 : GroupPages := .literal [
  [5,30,35,51], [5,30,35,53], [5,33,34,50], [5,33,50,53], [5,34,36,39], [5,34,36,40], [5,34,36,42], [5,34,36,59], [5,34,36,61], [5,34,38,40], [5,34,38,42], [5,34,38,61],
  [5,34,39,55], [5,34,39,57], [5,34,40,55], [5,34,40,57]]
def basisPage54 : GroupPages := .literal [
  [5,34,40,58], [5,34,40,60], [5,34,40,79], [5,34,40,81], [5,34,41,42], [5,34,42,55], [5,34,42,57], [5,34,42,58], [5,34,42,60], [5,34,42,79], [5,34,42,81], [5,34,55,59],
  [5,34,55,61], [5,34,55,78], [5,34,55,80], [5,34,57,59]]
def basisPage55 : GroupPages := .literal [
  [5,34,57,61], [5,34,57,80], [5,34,58,61], [5,34,59,79], [5,34,59,81], [5,34,61,79], [5,34,61,81], [5,34,79,80], [5,35,50,53], [5,36,39,54], [5,36,39,56], [5,36,40,54],
  [5,36,40,56], [5,36,42,54], [5,36,42,56], [5,36,54,59]]
def basisPage56 : GroupPages := .literal [
  [5,36,54,61], [5,36,56,59], [5,36,56,61], [5,38,40,54], [5,38,40,56], [5,38,42,54], [5,38,42,56], [5,38,54,61], [5,38,56,61], [5,39,54,57], [5,40,54,57], [5,40,54,58],
  [5,40,54,60], [5,40,54,79], [5,40,54,81], [5,40,56,58]]
def basisPage57 : GroupPages := .literal [
  [5,40,56,60], [5,40,56,81], [5,40,58,78], [5,40,58,80], [5,40,60,78], [5,40,60,80], [5,40,78,81], [5,41,42,54], [5,41,42,56], [5,41,42,78], [5,41,42,80], [5,42,54,57],
  [5,42,54,58], [5,42,54,60], [5,42,54,79], [5,42,54,81]]
def basisPage58 : GroupPages := .literal [
  [5,42,56,58], [5,42,56,60], [5,42,56,81], [5,42,58,78], [5,42,58,80], [5,42,60,78], [5,42,60,80], [5,42,78,81], [5,54,57,59], [5,54,57,61], [5,54,57,80], [5,54,58,61],
  [5,54,59,79], [5,54,59,81], [5,54,61,79], [5,54,61,81]]
def basisPage59 : GroupPages := .literal [
  [5,56,58,61], [5,56,61,81], [5,58,61,78], [5,58,61,80], [5,59,78,81], [5,61,78,81], [8,12,27,63], [8,12,27,65], [8,13,23,45], [8,13,23,62], [8,13,23,64], [8,13,25,45],
  [8,13,25,64], [8,13,41,45], [8,13,41,62], [8,13,41,64]]
def basisPage60 : GroupPages := .literal [
  [8,13,43,45], [8,13,43,64], [8,13,45,63], [8,13,45,65], [8,13,63,64], [8,20,23,59], [8,20,23,61], [8,23,36,59], [8,23,36,61], [8,23,38,61], [8,23,44,62], [8,23,44,64],
  [8,23,58,61], [8,23,62,65], [8,25,44,64], [8,27,45,63]]
def basisPage61 : GroupPages := .literal [
  [8,27,45,65], [8,27,63,64], [8,41,44,62], [8,41,44,64], [8,42,45,63], [8,42,63,64], [8,44,63,64], [9,10,13,62], [9,10,13,64], [9,10,13,83], [9,10,13,85], [9,10,19,54],
  [9,10,19,56], [9,10,19,78], [9,10,19,80], [9,10,35,54]]
def basisPage62 : GroupPages := .literal [
  [9,10,35,56], [9,10,35,78], [9,10,35,80], [9,10,44,62], [9,10,44,64], [9,10,44,83], [9,10,44,85], [9,10,55,56], [9,10,55,78], [9,10,55,80], [9,10,57,80], [9,10,62,65],
  [9,10,63,83], [9,10,63,85], [9,10,65,83], [9,10,65,85]]
def basisPage63 : GroupPages := .literal [
  [9,10,79,80], [9,10,83,84], [9,12,14,34], [9,12,14,51], [9,12,14,53], [9,12,16,34], [9,12,16,53], [9,12,29,34], [9,12,29,51], [9,12,29,53], [9,12,29,72], [9,12,30,34],
  [9,12,30,51], [9,12,30,53], [9,12,32,34], [9,12,32,53]]
def basisPage64 : GroupPages := .literal [
  [9,12,34,47], [9,12,34,49], [9,12,34,50], [9,12,34,52], [9,12,34,71], [9,12,34,73], [9,12,34,95], [9,12,47,51], [9,12,47,53], [9,12,47,72], [9,12,47,94], [9,12,49,51],
  [9,12,49,53], [9,12,49,72], [9,12,50,53], [9,12,51,71]]
def basisPage65 : GroupPages := .literal [
  [9,12,51,73], [9,12,51,95], [9,12,53,71], [9,12,53,73], [9,12,53,95], [9,12,71,72], [9,12,71,94], [9,12,72,95], [9,14,28,34], [9,14,28,51], [9,14,28,53], [9,14,34,46],
  [9,14,46,51], [9,14,46,53], [9,15,16,34], [9,15,16,53]]
def basisPage66 : GroupPages := .literal [
  [9,15,30,34], [9,15,30,51], [9,15,30,53], [9,15,32,34], [9,15,32,53], [9,15,34,50], [9,15,34,52], [9,15,50,53], [9,16,19,53], [9,16,28,34], [9,16,28,53], [9,16,34,46],
  [9,16,46,53], [9,17,32,34], [9,17,32,53], [9,17,34,52]]
def basisPage67 : GroupPages := .literal [
  [9,19,23,54], [9,19,23,56], [9,19,25,54], [9,19,25,56], [9,19,32,53], [9,19,36,54], [9,19,36,56], [9,19,38,54], [9,19,38,56], [9,19,54,57], [9,23,35,54], [9,23,35,56],
  [9,23,41,59], [9,23,41,61], [9,23,43,59], [9,23,43,61]]
def basisPage68 : GroupPages := .literal [
  [9,23,55,56], [9,23,59,60], [9,25,26,40], [9,25,26,59], [9,25,26,61], [9,25,35,54], [9,25,35,56], [9,25,40,43], [9,25,41,59], [9,25,41,61], [9,25,43,59], [9,25,43,61],
  [9,25,55,56], [9,25,59,60], [9,28,30,34], [9,28,30,51]]
def basisPage69 : GroupPages := .literal [
  [9,28,30,53], [9,28,32,34], [9,28,32,53], [9,28,34,49], [9,28,34,50], [9,28,34,52], [9,28,34,73], [9,28,49,51], [9,28,49,53], [9,28,49,72], [9,28,50,53], [9,28,51,73],
  [9,28,53,73], [9,29,34,46], [9,29,46,51], [9,29,46,53]]
def basisPage70 : GroupPages := .literal [
  [9,29,46,72], [9,30,34,46], [9,30,34,48], [9,30,34,70], [9,30,46,51], [9,30,46,53], [9,30,48,51], [9,30,48,53], [9,30,51,70], [9,30,53,70], [9,31,32,34], [9,31,32,53],
  [9,31,34,50], [9,31,34,52], [9,32,34,46], [9,32,34,48]]
def basisPage71 : GroupPages := .literal [
  [9,32,34,70], [9,32,46,53], [9,32,48,53], [9,32,53,70], [9,34,46,49], [9,34,46,50], [9,34,46,52], [9,34,46,71], [9,34,46,73], [9,34,46,95], [9,34,48,50], [9,34,48,52],
  [9,34,48,73], [9,34,49,70], [9,34,50,70], [9,34,50,72]]
def basisPage72 : GroupPages := .literal [
  [9,34,50,94], [9,34,51,52], [9,34,52,70], [9,34,52,72], [9,34,52,94], [9,34,70,73], [9,34,70,95], [9,34,73,94], [9,35,38,54], [9,35,38,56], [9,38,41,59], [9,38,55,56],
  [9,38,59,60], [9,46,49,51], [9,46,49,53], [9,46,49,72]]
def basisPage73 : GroupPages := .literal [
  [9,46,50,53], [9,46,51,71], [9,46,51,73], [9,46,51,95], [9,46,53,71], [9,46,53,73], [9,46,53,95], [9,46,71,72], [9,46,71,94], [9,46,72,95], [9,48,50,53], [9,48,53,73],
  [9,49,51,70], [9,49,53,70], [9,49,70,72], [9,50,53,70]]
def basisPage74 : GroupPages := .literal [
  [9,50,53,72], [9,50,53,94], [9,51,70,73], [9,51,70,95], [9,51,73,94], [9,53,70,73], [9,53,70,95], [9,53,73,94], [10,13,14,67], [10,13,14,69], [10,13,23,62], [10,13,23,64],
  [10,13,25,64], [10,13,29,67], [10,13,29,69], [10,13,41,62]]
def basisPage75 : GroupPages := .literal [
  [10,13,41,64], [10,13,43,64], [10,13,47,67], [10,13,47,69], [10,13,63,64], [10,13,67,68], [10,14,17,45], [10,14,17,67], [10,14,17,69], [10,14,18,45], [10,14,18,67], [10,14,18,69],
  [10,14,31,45], [10,14,31,67], [10,14,31,69], [10,14,33,45]]
def basisPage76 : GroupPages := .literal [
  [10,14,33,67], [10,14,33,69], [10,15,29,45], [10,15,29,67], [10,15,29,69], [10,15,45,47], [10,15,45,66], [10,15,45,68], [10,15,47,67], [10,15,47,69], [10,15,67,68], [10,16,18,45],
  [10,16,18,67], [10,16,18,69], [10,16,33,45], [10,16,33,67]]
def basisPage77 : GroupPages := .literal [
  [10,16,33,69], [10,17,29,45], [10,17,29,67], [10,17,29,69], [10,17,45,47], [10,17,45,66], [10,17,45,68], [10,17,47,67], [10,17,47,69], [10,17,67,68], [10,18,29,45], [10,18,29,67],
  [10,18,29,69], [10,18,30,45], [10,18,30,67], [10,18,30,69]]
def basisPage78 : GroupPages := .literal [
  [10,18,30,91], [10,18,30,93], [10,18,32,45], [10,18,32,67], [10,18,32,69], [10,18,32,91], [10,18,32,93], [10,18,45,47], [10,18,45,49], [10,18,45,66], [10,18,45,68], [10,18,45,71],
  [10,18,45,90], [10,18,45,92], [10,18,47,67], [10,18,47,69]]
def basisPage79 : GroupPages := .literal [
  [10,18,49,67], [10,18,49,69], [10,18,49,91], [10,18,49,93], [10,18,67,68], [10,18,67,71], [10,18,67,90], [10,18,67,92], [10,18,69,71], [10,18,69,92], [10,18,71,91], [10,18,71,93],
  [10,18,91,92], [10,20,23,59], [10,20,23,61], [10,23,36,59]]
def basisPage80 : GroupPages := .literal [
  [10,23,36,61], [10,23,38,61], [10,23,44,62], [10,23,44,64], [10,23,58,61], [10,23,62,65], [10,25,44,64], [10,28,45,47], [10,28,45,66], [10,28,45,68], [10,28,47,67], [10,28,47,69],
  [10,28,67,68], [10,29,31,45], [10,29,31,67], [10,29,31,69]]
def basisPage81 : GroupPages := .literal [
  [10,29,33,45], [10,29,33,67], [10,29,33,69], [10,29,45,48], [10,29,48,67], [10,29,48,69], [10,30,33,45], [10,30,33,67], [10,30,33,69], [10,30,33,91], [10,30,33,93], [10,31,45,47],
  [10,31,45,49], [10,31,45,66], [10,31,45,68], [10,31,45,71]]
def basisPage82 : GroupPages := .literal [
  [10,31,45,90], [10,31,45,92], [10,31,47,67], [10,31,47,69], [10,31,49,67], [10,31,49,69], [10,31,49,91], [10,31,49,93], [10,31,67,68], [10,31,67,71], [10,31,67,90], [10,31,67,92],
  [10,31,69,71], [10,31,69,92], [10,31,71,91], [10,31,71,93]]
def basisPage83 : GroupPages := .literal [
  [10,31,91,92], [10,33,45,47], [10,33,45,49], [10,33,45,66], [10,33,45,68], [10,33,45,71], [10,33,45,90], [10,33,45,92], [10,33,47,67], [10,33,47,69], [10,33,49,67], [10,33,49,69],
  [10,33,49,91], [10,33,49,93], [10,33,67,68], [10,33,67,71]]
def basisPage84 : GroupPages := .literal [
  [10,33,67,90], [10,33,67,92], [10,33,69,71], [10,33,69,92], [10,33,71,91], [10,33,71,93], [10,33,91,92], [10,41,44,62], [10,41,44,64], [10,42,45,63], [10,42,63,64], [10,44,63,64],
  [10,45,47,48], [10,45,47,70], [10,45,48,66], [10,45,48,68]]
def basisPage85 : GroupPages := .literal [
  [10,45,48,71], [10,45,48,90], [10,45,48,92], [10,45,66,70], [10,45,66,91], [10,45,66,93], [10,45,68,70], [10,45,68,93], [10,45,70,90], [10,45,70,92], [10,45,90,93], [10,47,48,67],
  [10,47,48,69], [10,47,67,70], [10,47,69,70], [10,48,67,68]]
def basisPage86 : GroupPages := .literal [
  [10,48,67,71], [10,48,67,90], [10,48,67,92], [10,48,69,71], [10,48,69,92], [10,48,71,91], [10,48,71,93], [10,48,91,92], [10,67,68,70], [10,67,68,93], [10,67,70,90], [10,67,70,92],
  [10,70,91,92], [11,18,21,55], [11,18,21,57], [11,19,23,34]]
def basisPage87 : GroupPages := .literal [
  [11,19,23,54], [11,19,23,56], [11,19,25,34], [11,19,25,54], [11,19,25,56], [11,19,34,36], [11,19,34,38], [11,19,34,55], [11,19,34,57], [11,19,36,54], [11,19,36,56], [11,19,38,54],
  [11,19,38,56], [11,19,54,57], [11,21,34,55], [11,21,34,57]]
def basisPage88 : GroupPages := .literal [
  [11,21,54,57], [11,23,35,54], [11,23,35,56], [11,23,41,59], [11,23,41,61], [11,23,43,59], [11,23,43,61], [11,23,55,56], [11,23,59,60], [11,25,26,40], [11,25,26,59], [11,25,26,61],
  [11,25,35,54], [11,25,35,56], [11,25,40,43], [11,25,41,59]]
def basisPage89 : GroupPages := .literal [
  [11,25,41,61], [11,25,43,59], [11,25,43,61], [11,25,55,56], [11,25,59,60], [11,35,38,54], [11,35,38,56], [11,38,41,59], [11,38,55,56], [11,38,59,60], [12,14,20,34], [12,14,20,51],
  [12,14,20,53], [12,14,35,51], [12,14,35,53], [12,14,51,52]]
def basisPage90 : GroupPages := .literal [
  [12,15,27,66], [12,15,27,68], [12,15,45,66], [12,15,45,68], [12,15,67,68], [12,16,20,34], [12,16,20,53], [12,16,35,53], [12,17,27,66], [12,17,27,68], [12,17,45,66], [12,17,45,68],
  [12,17,67,68], [12,18,21,50], [12,18,21,52], [12,18,21,73]]
def basisPage91 : GroupPages := .literal [
  [12,18,21,95], [12,18,27,66], [12,18,27,68], [12,18,27,90], [12,18,27,92], [12,18,34,50], [12,18,34,52], [12,18,34,73], [12,18,34,95], [12,18,45,66], [12,18,45,68], [12,18,45,90],
  [12,18,45,92], [12,18,50,53], [12,18,51,73], [12,18,51,95]]
def basisPage92 : GroupPages := .literal [
  [12,18,53,73], [12,18,53,95], [12,18,67,68], [12,18,67,90], [12,18,67,92], [12,18,69,92], [12,18,72,95], [12,18,91,92], [12,20,29,34], [12,20,29,51], [12,20,29,53], [12,20,29,72],
  [12,20,30,34], [12,20,30,51], [12,20,30,53], [12,20,32,34]]
def basisPage93 : GroupPages := .literal [
  [12,20,32,53], [12,20,34,47], [12,20,34,49], [12,20,34,50], [12,20,34,52], [12,20,34,71], [12,20,34,73], [12,20,34,95], [12,20,47,51], [12,20,47,53], [12,20,47,72], [12,20,47,94],
  [12,20,49,51], [12,20,49,53], [12,20,49,72], [12,20,50,53]]
def basisPage94 : GroupPages := .literal [
  [12,20,51,71], [12,20,51,73], [12,20,51,95], [12,20,53,71], [12,20,53,73], [12,20,53,95], [12,20,71,72], [12,20,71,94], [12,20,72,95], [12,21,27,63], [12,21,27,65], [12,21,27,82],
  [12,21,27,84], [12,22,27,63], [12,22,27,65], [12,24,27,65]]
def basisPage95 : GroupPages := .literal [
  [12,25,42,44], [12,25,42,65], [12,25,44,64], [12,27,28,66], [12,27,28,68], [12,27,31,66], [12,27,31,68], [12,27,31,90], [12,27,31,92], [12,27,33,66], [12,27,33,68], [12,27,33,90],
  [12,27,33,92], [12,27,37,63], [12,27,37,65], [12,27,37,82]]
def basisPage96 : GroupPages := .literal [
  [12,27,37,84], [12,27,39,63], [12,27,39,65], [12,27,39,84], [12,27,40,63], [12,27,40,65], [12,27,42,65], [12,27,46,66], [12,27,46,68], [12,27,48,66], [12,27,48,68], [12,27,48,90],
  [12,27,48,92], [12,27,59,63], [12,27,59,65], [12,27,59,82]]
def basisPage97 : GroupPages := .literal [
  [12,27,59,84], [12,27,61,63], [12,27,61,65], [12,27,61,84], [12,27,62,65], [12,27,63,83], [12,27,63,85], [12,27,65,83], [12,27,65,85], [12,27,66,69], [12,27,66,70], [12,27,66,91],
  [12,27,66,93], [12,27,68,70], [12,27,68,93], [12,27,70,90]]
def basisPage98 : GroupPages := .literal [
  [12,27,70,92], [12,27,83,84], [12,27,90,93], [12,28,45,66], [12,28,45,68], [12,28,67,68], [12,29,35,51], [12,29,35,53], [12,29,35,72], [12,29,50,72], [12,29,51,52], [12,29,52,72],
  [12,30,35,51], [12,30,35,53], [12,31,45,66], [12,31,45,68]]
def basisPage99 : GroupPages := .literal [
  [12,31,45,90], [12,31,45,92], [12,31,51,73], [12,31,51,95], [12,31,53,73], [12,31,53,95], [12,31,67,68], [12,31,67,90], [12,31,67,92], [12,31,69,92], [12,31,72,95], [12,31,91,92],
  [12,33,34,50], [12,33,34,73], [12,33,34,95], [12,33,45,66]]
def basisPage100 : GroupPages := .literal [
  [12,33,45,68], [12,33,45,90], [12,33,45,92], [12,33,50,53], [12,33,51,73], [12,33,51,95], [12,33,53,73], [12,33,53,95], [12,33,67,68], [12,33,67,90], [12,33,67,92], [12,33,69,92],
  [12,33,72,95], [12,33,91,92], [12,35,47,51], [12,35,47,53]]
def basisPage101 : GroupPages := .literal [
  [12,35,47,72], [12,35,47,94], [12,35,49,51], [12,35,49,53], [12,35,49,72], [12,35,50,53], [12,35,51,71], [12,35,51,73], [12,35,51,95], [12,35,53,71], [12,35,53,73], [12,35,53,95],
  [12,35,71,72], [12,35,71,94], [12,35,72,95], [12,44,47,91]]
def basisPage102 : GroupPages := .literal [
  [12,44,47,93], [12,45,48,66], [12,45,48,68], [12,45,48,90], [12,45,48,92], [12,45,66,70], [12,45,66,91], [12,45,66,93], [12,45,68,70], [12,45,68,93], [12,45,70,90], [12,45,70,92],
  [12,45,90,93], [12,47,50,72], [12,47,50,94], [12,47,51,52]]
def basisPage103 : GroupPages := .literal [
  [12,47,52,72], [12,47,52,94], [12,47,66,91], [12,47,66,93], [12,47,68,93], [12,47,73,94], [12,47,90,93], [12,48,51,95], [12,48,67,68], [12,48,67,90], [12,48,67,92], [12,48,69,92],
  [12,48,72,95], [12,48,91,92], [12,49,51,52], [12,49,52,72]]
def basisPage104 : GroupPages := .literal [
  [12,50,71,72], [12,50,71,94], [12,50,72,95], [12,51,52,71], [12,51,52,73], [12,51,52,95], [12,52,71,72], [12,52,71,94], [12,52,72,95], [12,67,68,70], [12,67,68,93], [12,67,70,90],
  [12,67,70,92], [12,70,91,92], [13,14,26,67], [13,14,26,69]]
def basisPage105 : GroupPages := .literal [
  [13,14,30,48], [13,14,30,70], [13,14,32,48], [13,14,32,70], [13,14,44,67], [13,14,44,69], [13,14,49,70], [13,14,66,69], [13,21,23,45], [13,21,23,62], [13,21,23,64], [13,21,25,45],
  [13,21,25,64], [13,21,36,45], [13,21,36,62], [13,21,36,64]]
def basisPage106 : GroupPages := .literal [
  [13,21,36,83], [13,21,36,85], [13,21,38,45], [13,21,38,62], [13,21,38,64], [13,21,38,85], [13,21,41,45], [13,21,41,62], [13,21,41,64], [13,21,43,45], [13,21,43,64], [13,21,45,58],
  [13,21,45,60], [13,21,45,63], [13,21,45,65], [13,21,45,82]]
def basisPage107 : GroupPages := .literal [
  [13,21,45,84], [13,21,58,62], [13,21,58,64], [13,21,58,83], [13,21,58,85], [13,21,60,62], [13,21,60,64], [13,21,60,85], [13,21,62,82], [13,21,62,84], [13,21,63,64], [13,21,64,82],
  [13,21,64,84], [13,21,82,85], [13,22,25,45], [13,22,25,64]]
def basisPage108 : GroupPages := .literal [
  [13,22,41,45], [13,22,41,62], [13,22,41,64], [13,22,43,45], [13,22,43,64], [13,22,45,63], [13,22,45,65], [13,22,63,64], [13,23,37,45], [13,23,37,62], [13,23,37,64], [13,23,39,45],
  [13,23,39,62], [13,23,39,64], [13,24,43,45], [13,24,43,64]]
def basisPage109 : GroupPages := .literal [
  [13,24,45,65], [13,25,26,64], [13,25,37,45], [13,25,37,64], [13,25,39,45], [13,25,39,64], [13,26,29,67], [13,26,29,69], [13,26,43,64], [13,26,47,67], [13,26,47,69], [13,26,67,68],
  [13,29,30,70], [13,29,44,67], [13,29,44,69], [13,29,49,70]]
def basisPage110 : GroupPages := .literal [
  [13,29,66,69], [13,37,38,45], [13,37,38,62], [13,37,38,64], [13,37,38,85], [13,37,41,45], [13,37,41,62], [13,37,41,64], [13,37,43,45], [13,37,43,64], [13,37,45,58], [13,37,45,60],
  [13,37,45,63], [13,37,45,65], [13,37,45,82], [13,37,45,84]]
def basisPage111 : GroupPages := .literal [
  [13,37,58,62], [13,37,58,64], [13,37,58,83], [13,37,58,85], [13,37,60,62], [13,37,60,64], [13,37,60,85], [13,37,62,82], [13,37,62,84], [13,37,63,64], [13,37,64,82], [13,37,64,84],
  [13,37,82,85], [13,39,41,45], [13,39,41,62], [13,39,41,64]]
def basisPage112 : GroupPages := .literal [
  [13,39,43,45], [13,39,43,64], [13,39,45,60], [13,39,45,63], [13,39,45,65], [13,39,45,84], [13,39,60,62], [13,39,60,64], [13,39,60,85], [13,39,62,84], [13,39,63,64], [13,39,64,84],
  [13,40,43,45], [13,40,43,64], [13,40,45,63], [13,40,45,65]]
def basisPage113 : GroupPages := .literal [
  [13,41,45,59], [13,41,45,61], [13,41,59,62], [13,41,59,64], [13,41,61,62], [13,41,61,64], [13,43,45,59], [13,43,45,61], [13,43,59,64], [13,43,61,64], [13,45,59,60], [13,45,59,63],
  [13,45,59,65], [13,45,59,82], [13,45,59,84], [13,45,61,63]]
def basisPage114 : GroupPages := .literal [
  [13,45,61,65], [13,45,61,84], [13,45,62,65], [13,45,63,83], [13,45,63,85], [13,45,65,83], [13,45,65,85], [13,45,83,84], [13,59,60,62], [13,59,60,64], [13,59,60,85], [13,59,62,82],
  [13,59,62,84], [13,59,63,64], [13,59,64,82], [13,59,64,84]]
def basisPage115 : GroupPages := .literal [
  [13,61,63,64], [13,61,64,84], [13,62,83,84], [13,63,64,83], [13,63,64,85], [13,64,83,84], [14,16,19,31], [14,17,26,45], [14,17,26,67], [14,17,26,69], [14,17,30,48], [14,17,30,70],
  [14,17,32,48], [14,17,32,70], [14,17,44,67], [14,17,44,69]]
def basisPage116 : GroupPages := .literal [
  [14,17,49,70], [14,17,66,69], [14,18,26,45], [14,18,26,67], [14,18,26,69], [14,18,44,67], [14,18,44,69], [14,18,66,69], [14,20,28,34], [14,20,28,51], [14,20,28,53], [14,20,34,46],
  [14,20,46,51], [14,20,46,53], [14,26,31,45], [14,26,31,67]]
def basisPage117 : GroupPages := .literal [
  [14,26,31,69], [14,26,33,45], [14,26,33,67], [14,26,33,69], [14,27,28,44], [14,27,28,66], [14,27,28,68], [14,27,44,46], [14,27,44,67], [14,27,44,69], [14,27,46,66], [14,27,46,68],
  [14,27,66,69], [14,28,35,51], [14,28,35,53], [14,28,45,66]]
def basisPage118 : GroupPages := .literal [
  [14,28,45,68], [14,28,48,71], [14,28,51,52], [14,28,67,68], [14,29,32,48], [14,30,47,48], [14,30,47,70], [14,30,48,71], [14,31,34,50], [14,31,34,52], [14,31,44,67], [14,31,44,69],
  [14,31,66,69], [14,32,35,51], [14,32,47,48], [14,32,47,70]]
def basisPage119 : GroupPages := .literal [
  [14,32,48,71], [14,32,51,52], [14,33,44,67], [14,33,44,69], [14,33,66,69], [14,34,51,52], [14,35,46,51], [14,35,46,53], [14,46,51,52], [15,16,20,34], [15,16,20,53], [15,16,35,53],
  [15,18,21,50], [15,18,21,52], [15,18,34,50], [15,18,34,52]]
def basisPage120 : GroupPages := .literal [
  [15,18,50,53], [15,20,30,34], [15,20,30,51], [15,20,30,53], [15,20,32,34], [15,20,32,53], [15,20,34,50], [15,20,34,52], [15,20,50,53], [15,26,29,45], [15,26,29,67], [15,26,29,69],
  [15,26,45,47], [15,26,45,66], [15,26,45,68], [15,26,47,67]]
def basisPage121 : GroupPages := .literal [
  [15,26,47,69], [15,26,67,68], [15,29,30,70], [15,29,44,67], [15,29,44,69], [15,29,49,70], [15,29,66,69], [15,30,35,51], [15,30,35,53], [15,33,34,50], [15,33,50,53], [15,35,50,53],
  [16,18,26,45], [16,18,26,67], [16,18,26,69], [16,18,44,67]]
def basisPage122 : GroupPages := .literal [
  [16,18,44,69], [16,18,66,69], [16,19,20,53], [16,19,35,53], [16,20,28,34], [16,20,28,53], [16,20,34,46], [16,20,46,53], [16,21,33,35], [16,21,33,52], [16,21,35,53], [16,26,33,45],
  [16,26,33,67], [16,26,33,69], [16,28,35,53], [16,33,44,67]]
def basisPage123 : GroupPages := .literal [
  [16,33,44,69], [16,33,66,69], [16,35,46,53], [17,18,21,52], [17,18,34,52], [17,20,32,34], [17,20,32,53], [17,20,34,52], [17,26,29,45], [17,26,29,67], [17,26,29,69], [17,26,45,47],
  [17,26,45,66], [17,26,45,68], [17,26,47,67], [17,26,47,69]]
def basisPage124 : GroupPages := .literal [
  [17,26,67,68], [17,29,30,70], [17,29,44,67], [17,29,44,69], [17,29,49,70], [17,29,66,69], [18,21,22,55], [18,21,22,57], [18,21,24,55], [18,21,24,57], [18,21,27,55], [18,21,27,57],
  [18,21,27,79], [18,21,27,81], [18,21,28,50], [18,21,28,52]]
def basisPage125 : GroupPages := .literal [
  [18,21,28,73], [18,21,31,50], [18,21,31,52], [18,21,33,52], [18,21,37,55], [18,21,37,57], [18,21,39,55], [18,21,39,57], [18,21,40,55], [18,21,40,57], [18,21,40,79], [18,21,40,81],
  [18,21,42,55], [18,21,42,57], [18,21,42,79], [18,21,42,81]]
def basisPage126 : GroupPages := .literal [
  [18,21,46,50], [18,21,46,52], [18,21,46,73], [18,21,46,95], [18,21,48,50], [18,21,48,52], [18,21,48,73], [18,21,50,70], [18,21,50,72], [18,21,50,94], [18,21,51,52], [18,21,52,70],
  [18,21,52,72], [18,21,52,94], [18,21,55,56], [18,21,55,59]]
def basisPage127 : GroupPages := .literal [
  [18,21,55,61], [18,21,55,78], [18,21,55,80], [18,21,57,59], [18,21,57,61], [18,21,57,80], [18,21,59,79], [18,21,59,81], [18,21,61,79], [18,21,61,81], [18,21,70,73], [18,21,70,95],
  [18,21,73,94], [18,21,79,80], [18,23,35,37], [18,23,35,39]]
def basisPage128 : GroupPages := .literal [
  [18,23,35,54], [18,23,35,56], [18,23,37,55], [18,23,37,57], [18,23,39,55], [18,23,39,57], [18,23,55,56], [18,26,29,45], [18,26,29,67], [18,26,29,69], [18,26,30,45], [18,26,30,67],
  [18,26,30,69], [18,26,30,91], [18,26,30,93], [18,26,32,45]]
def basisPage129 : GroupPages := .literal [
  [18,26,32,67], [18,26,32,69], [18,26,32,91], [18,26,32,93], [18,26,45,47], [18,26,45,49], [18,26,45,66], [18,26,45,68], [18,26,45,71], [18,26,45,90], [18,26,45,92], [18,26,47,67],
  [18,26,47,69], [18,26,49,67], [18,26,49,69], [18,26,49,91]]
def basisPage130 : GroupPages := .literal [
  [18,26,49,93], [18,26,67,68], [18,26,67,71], [18,26,67,90], [18,26,67,92], [18,26,69,71], [18,26,69,92], [18,26,71,91], [18,26,71,93], [18,26,91,92], [18,28,34,50], [18,28,34,52],
  [18,28,34,73], [18,28,50,53], [18,28,51,73], [18,28,53,73]]
def basisPage131 : GroupPages := .literal [
  [18,29,44,67], [18,29,44,69], [18,29,66,69], [18,30,44,67], [18,30,44,69], [18,30,44,91], [18,30,44,93], [18,30,50,72], [18,30,50,94], [18,30,52,72], [18,30,52,94], [18,30,66,69],
  [18,30,66,91], [18,30,66,93], [18,30,68,93], [18,30,73,94]]
def basisPage132 : GroupPages := .literal [
  [18,30,90,93], [18,31,34,50], [18,31,34,52], [18,32,35,51], [18,32,35,72], [18,32,35,94], [18,32,44,67], [18,32,44,69], [18,32,44,91], [18,32,44,93], [18,32,50,72], [18,32,50,94],
  [18,32,51,52], [18,32,52,72], [18,32,52,94], [18,32,66,69]]
def basisPage133 : GroupPages := .literal [
  [18,32,66,91], [18,32,66,93], [18,32,68,93], [18,32,73,94], [18,32,90,93], [18,34,46,50], [18,34,46,52], [18,34,46,73], [18,34,46,95], [18,34,48,50], [18,34,48,52], [18,34,48,73],
  [18,34,50,70], [18,34,50,72], [18,34,50,94], [18,34,51,52]]
def basisPage134 : GroupPages := .literal [
  [18,34,52,70], [18,34,52,72], [18,34,52,94], [18,34,70,73], [18,34,70,95], [18,34,73,94], [18,35,37,38], [18,35,38,54], [18,35,38,56], [18,37,38,55], [18,37,38,57], [18,38,55,56],
  [18,44,49,67], [18,44,49,69], [18,44,49,91], [18,44,49,93]]
def basisPage135 : GroupPages := .literal [
  [18,44,67,71], [18,44,67,90], [18,44,67,92], [18,44,69,71], [18,44,69,92], [18,44,71,91], [18,44,71,93], [18,44,91,92], [18,45,46,90], [18,45,46,92], [18,46,50,53], [18,46,51,73],
  [18,46,51,95], [18,46,53,73], [18,46,53,95], [18,46,67,90]]
def basisPage136 : GroupPages := .literal [
  [18,46,67,92], [18,46,69,92], [18,46,72,95], [18,46,91,92], [18,48,50,53], [18,48,53,73], [18,49,50,94], [18,49,66,69], [18,49,66,91], [18,49,66,93], [18,49,68,93], [18,49,73,94],
  [18,49,90,93], [18,50,53,70], [18,50,53,72], [18,50,53,94]]
def basisPage137 : GroupPages := .literal [
  [18,51,70,73], [18,51,70,95], [18,51,73,94], [18,53,70,73], [18,53,70,95], [18,53,73,94], [18,66,69,71], [18,66,69,92], [18,66,71,91], [18,66,71,93], [18,71,90,93], [19,20,23,54],
  [19,20,23,56], [19,20,32,53], [19,20,36,54], [19,20,36,56]]
def basisPage138 : GroupPages := .literal [
  [19,20,38,54], [19,20,38,56], [19,20,54,57], [19,22,34,36], [19,22,34,38], [19,22,34,55], [19,22,34,57], [19,22,36,54], [19,22,36,56], [19,22,38,54], [19,22,38,56], [19,22,54,57],
  [19,23,24,34], [19,23,24,54], [19,23,24,56], [19,23,27,34]]
def basisPage139 : GroupPages := .literal [
  [19,23,27,54], [19,23,27,56], [19,23,34,40], [19,23,34,42], [19,23,40,54], [19,23,40,56], [19,23,42,54], [19,23,42,56], [19,24,34,36], [19,24,34,38], [19,24,34,55], [19,24,34,57],
  [19,24,36,54], [19,24,36,56], [19,24,38,54], [19,24,38,56]]
def basisPage140 : GroupPages := .literal [
  [19,24,54,57], [19,25,27,34], [19,25,27,54], [19,25,27,56], [19,25,34,42], [19,25,42,54], [19,25,42,56], [19,27,34,36], [19,27,34,38], [19,27,34,41], [19,27,34,43], [19,27,34,55],
  [19,27,34,57], [19,27,34,58], [19,27,34,60], [19,27,34,79]]
def basisPage141 : GroupPages := .literal [
  [19,27,34,81], [19,27,36,54], [19,27,36,56], [19,27,38,54], [19,27,38,56], [19,27,41,54], [19,27,41,56], [19,27,41,78], [19,27,41,80], [19,27,43,54], [19,27,43,56], [19,27,43,78],
  [19,27,43,80], [19,27,54,57], [19,27,54,58], [19,27,54,60]]
def basisPage142 : GroupPages := .literal [
  [19,27,54,79], [19,27,54,81], [19,27,56,58], [19,27,56,60], [19,27,56,81], [19,27,58,78], [19,27,58,80], [19,27,60,78], [19,27,60,80], [19,27,78,81], [19,34,36,39], [19,34,36,40],
  [19,34,36,42], [19,34,36,59], [19,34,36,61], [19,34,38,40]]
def basisPage143 : GroupPages := .literal [
  [19,34,38,42], [19,34,38,61], [19,34,39,55], [19,34,39,57], [19,34,40,55], [19,34,40,57], [19,34,40,58], [19,34,40,60], [19,34,40,79], [19,34,40,81], [19,34,41,42], [19,34,42,55],
  [19,34,42,57], [19,34,42,58], [19,34,42,60], [19,34,42,79]]
def basisPage144 : GroupPages := .literal [
  [19,34,42,81], [19,34,55,59], [19,34,55,61], [19,34,55,78], [19,34,55,80], [19,34,57,59], [19,34,57,61], [19,34,57,80], [19,34,58,61], [19,34,59,79], [19,34,59,81], [19,34,61,79],
  [19,34,61,81], [19,34,79,80], [19,36,39,54], [19,36,39,56]]
def basisPage145 : GroupPages := .literal [
  [19,36,40,54], [19,36,40,56], [19,36,42,54], [19,36,42,56], [19,36,54,59], [19,36,54,61], [19,36,56,59], [19,36,56,61], [19,38,40,54], [19,38,40,56], [19,38,42,54], [19,38,42,56],
  [19,38,54,61], [19,38,56,61], [19,39,54,57], [19,40,54,57]]
def basisPage146 : GroupPages := .literal [
  [19,40,54,58], [19,40,54,60], [19,40,54,79], [19,40,54,81], [19,40,56,58], [19,40,56,60], [19,40,56,81], [19,40,58,78], [19,40,58,80], [19,40,60,78], [19,40,60,80], [19,40,78,81],
  [19,41,42,54], [19,41,42,56], [19,41,42,78], [19,41,42,80]]
def basisPage147 : GroupPages := .literal [
  [19,42,54,57], [19,42,54,58], [19,42,54,60], [19,42,54,79], [19,42,54,81], [19,42,56,58], [19,42,56,60], [19,42,56,81], [19,42,58,78], [19,42,58,80], [19,42,60,78], [19,42,60,80],
  [19,42,78,81], [19,54,57,59], [19,54,57,61], [19,54,57,80]]
def basisPage148 : GroupPages := .literal [
  [19,54,58,61], [19,54,59,79], [19,54,59,81], [19,54,61,79], [19,54,61,81], [19,56,58,61], [19,56,61,81], [19,58,61,78], [19,58,61,80], [19,59,78,81], [19,61,78,81], [20,23,35,54],
  [20,23,35,56], [20,23,41,59], [20,23,41,61], [20,23,43,59]]
def basisPage149 : GroupPages := .literal [
  [20,23,43,61], [20,23,55,56], [20,23,59,60], [20,28,30,34], [20,28,30,51], [20,28,30,53], [20,28,32,34], [20,28,32,53], [20,28,34,49], [20,28,34,50], [20,28,34,52], [20,28,34,73],
  [20,28,49,51], [20,28,49,53], [20,28,49,72], [20,28,50,53]]
def basisPage150 : GroupPages := .literal [
  [20,28,51,73], [20,28,53,73], [20,29,34,46], [20,29,46,51], [20,29,46,53], [20,29,46,72], [20,30,34,46], [20,30,34,48], [20,30,34,70], [20,30,46,51], [20,30,46,53], [20,30,48,51],
  [20,30,48,53], [20,30,51,70], [20,30,53,70], [20,31,32,34]]
def basisPage151 : GroupPages := .literal [
  [20,31,32,53], [20,31,34,50], [20,31,34,52], [20,32,34,46], [20,32,34,48], [20,32,34,70], [20,32,46,53], [20,32,48,53], [20,32,53,70], [20,34,46,49], [20,34,46,50], [20,34,46,52],
  [20,34,46,71], [20,34,46,73], [20,34,46,95], [20,34,48,50]]
def basisPage152 : GroupPages := .literal [
  [20,34,48,52], [20,34,48,73], [20,34,49,70], [20,34,50,70], [20,34,50,72], [20,34,50,94], [20,34,51,52], [20,34,52,70], [20,34,52,72], [20,34,52,94], [20,34,70,73], [20,34,70,95],
  [20,34,73,94], [20,35,38,54], [20,35,38,56], [20,38,41,59]]
def basisPage153 : GroupPages := .literal [
  [20,38,55,56], [20,38,59,60], [20,46,49,51], [20,46,49,53], [20,46,49,72], [20,46,50,53], [20,46,51,71], [20,46,51,73], [20,46,51,95], [20,46,53,71], [20,46,53,73], [20,46,53,95],
  [20,46,71,72], [20,46,71,94], [20,46,72,95], [20,48,50,53]]
def basisPage154 : GroupPages := .literal [
  [20,48,53,73], [20,49,51,70], [20,49,53,70], [20,49,70,72], [20,50,53,70], [20,50,53,72], [20,50,53,94], [20,51,70,73], [20,51,70,95], [20,51,73,94], [20,53,70,73], [20,53,70,95],
  [20,53,73,94], [21,22,34,55], [21,22,34,57], [21,22,54,57]]
def basisPage155 : GroupPages := .literal [
  [21,23,44,62], [21,23,44,64], [21,23,62,65], [21,24,34,55], [21,24,34,57], [21,24,54,57], [21,25,44,64], [21,27,34,55], [21,27,34,57], [21,27,34,79], [21,27,34,81], [21,27,45,63],
  [21,27,45,65], [21,27,45,82], [21,27,45,84], [21,27,54,57]]
def basisPage156 : GroupPages := .literal [
  [21,27,54,79], [21,27,54,81], [21,27,56,81], [21,27,62,82], [21,27,62,84], [21,27,63,64], [21,27,64,82], [21,27,64,84], [21,27,78,81], [21,27,82,85], [21,34,39,55], [21,34,39,57],
  [21,34,40,55], [21,34,40,57], [21,34,40,79], [21,34,40,81]]
def basisPage157 : GroupPages := .literal [
  [21,34,42,55], [21,34,42,57], [21,34,42,79], [21,34,42,81], [21,34,55,59], [21,34,55,61], [21,34,55,78], [21,34,55,80], [21,34,57,59], [21,34,57,61], [21,34,57,80], [21,34,59,79],
  [21,34,59,81], [21,34,61,79], [21,34,61,81], [21,34,79,80]]
def basisPage158 : GroupPages := .literal [
  [21,35,36,78], [21,35,36,80], [21,36,44,62], [21,36,44,64], [21,36,44,83], [21,36,44,85], [21,36,55,78], [21,36,55,80], [21,36,57,80], [21,36,62,65], [21,36,63,83], [21,36,63,85],
  [21,36,65,83], [21,36,65,85], [21,36,79,80], [21,36,83,84]]
def basisPage159 : GroupPages := .literal [
  [21,38,44,62], [21,38,44,64], [21,38,44,85], [21,38,62,65], [21,38,63,85], [21,38,65,85], [21,39,54,57], [21,40,54,57], [21,40,54,79], [21,40,54,81], [21,40,56,81], [21,40,62,82],
  [21,40,62,84], [21,40,64,82], [21,40,64,84], [21,40,78,81]]
def basisPage160 : GroupPages := .literal [
  [21,40,82,85], [21,41,44,62], [21,41,44,64], [21,42,45,63], [21,42,45,82], [21,42,45,84], [21,42,54,57], [21,42,54,79], [21,42,54,81], [21,42,56,81], [21,42,62,82], [21,42,62,84],
  [21,42,63,64], [21,42,64,82], [21,42,64,84], [21,42,78,81]]
def basisPage161 : GroupPages := .literal [
  [21,42,82,85], [21,44,58,62], [21,44,58,64], [21,44,58,83], [21,44,58,85], [21,44,60,62], [21,44,60,64], [21,44,60,85], [21,44,62,82], [21,44,62,84], [21,44,63,64], [21,44,64,82],
  [21,44,64,84], [21,44,82,85], [21,54,57,59], [21,54,57,61]]
def basisPage162 : GroupPages := .literal [
  [21,54,57,80], [21,54,59,79], [21,54,59,81], [21,54,61,79], [21,54,61,81], [21,56,61,81], [21,58,62,65], [21,58,63,83], [21,58,63,85], [21,58,65,83], [21,58,65,85], [21,59,78,81],
  [21,60,62,65], [21,60,65,85], [21,61,62,82], [21,61,78,81]]
def basisPage163 : GroupPages := .literal [
  [21,61,82,85], [21,62,65,82], [21,62,65,84], [21,63,82,85], [21,65,82,85], [22,25,44,64], [22,27,45,63], [22,27,45,65], [22,27,63,64], [22,35,38,54], [22,35,38,56], [22,38,41,59],
  [22,38,55,56], [22,38,59,60], [22,41,44,62], [22,41,44,64]]
def basisPage164 : GroupPages := .literal [
  [22,42,45,63], [22,42,63,64], [22,44,63,64], [23,24,35,54], [23,24,35,56], [23,24,41,59], [23,24,41,61], [23,24,43,59], [23,24,43,61], [23,24,55,56], [23,24,59,60], [23,25,26,40],
  [23,27,35,54], [23,27,35,56], [23,27,55,56], [23,34,39,55]]
def basisPage165 : GroupPages := .literal [
  [23,34,39,57], [23,35,40,54], [23,35,40,56], [23,35,42,54], [23,35,42,56], [23,36,41,59], [23,36,41,61], [23,36,43,59], [23,36,43,61], [23,37,44,62], [23,37,44,64], [23,37,62,65],
  [23,38,43,61], [23,39,44,62], [23,39,44,64], [23,39,54,57]]
def basisPage166 : GroupPages := .literal [
  [23,39,58,61], [23,39,62,65], [23,40,45,63], [23,40,45,65], [23,40,55,56], [23,41,58,61], [23,42,55,56], [23,43,44,62], [23,43,58,61], [23,43,62,65], [23,45,62,65], [24,27,45,65],
  [24,35,38,54], [24,35,38,56], [24,38,41,59], [24,38,55,56]]
def basisPage167 : GroupPages := .literal [
  [24,38,59,60], [25,26,44,64], [25,27,35,54], [25,27,35,56], [25,27,55,56], [25,35,42,54], [25,35,42,56], [25,37,44,64], [25,39,44,64], [25,42,55,56], [26,28,45,47], [26,28,45,66],
  [26,28,45,68], [26,28,47,67], [26,28,47,69], [26,28,67,68]]
def basisPage168 : GroupPages := .literal [
  [26,29,31,45], [26,29,31,67], [26,29,31,69], [26,29,33,45], [26,29,33,67], [26,29,33,69], [26,29,45,48], [26,29,48,67], [26,29,48,69], [26,30,33,45], [26,30,33,67], [26,30,33,69],
  [26,30,33,91], [26,30,33,93], [26,31,45,47], [26,31,45,49]]
def basisPage169 : GroupPages := .literal [
  [26,31,45,66], [26,31,45,68], [26,31,45,71], [26,31,45,90], [26,31,45,92], [26,31,47,67], [26,31,47,69], [26,31,49,67], [26,31,49,69], [26,31,49,91], [26,31,49,93], [26,31,67,68],
  [26,31,67,71], [26,31,67,90], [26,31,67,92], [26,31,69,71]]
def basisPage170 : GroupPages := .literal [
  [26,31,69,92], [26,31,71,91], [26,31,71,93], [26,31,91,92], [26,33,45,47], [26,33,45,49], [26,33,45,66], [26,33,45,68], [26,33,45,71], [26,33,45,90], [26,33,45,92], [26,33,47,67],
  [26,33,47,69], [26,33,49,67], [26,33,49,69], [26,33,49,91]]
def basisPage171 : GroupPages := .literal [
  [26,33,49,93], [26,33,67,68], [26,33,67,71], [26,33,67,90], [26,33,67,92], [26,33,69,71], [26,33,69,92], [26,33,71,91], [26,33,71,93], [26,33,91,92], [26,45,47,48], [26,45,47,70],
  [26,45,48,66], [26,45,48,68], [26,45,48,71], [26,45,48,90]]
def basisPage172 : GroupPages := .literal [
  [26,45,48,92], [26,45,66,70], [26,45,66,91], [26,45,66,93], [26,45,68,70], [26,45,68,93], [26,45,70,90], [26,45,70,92], [26,45,90,93], [26,47,48,67], [26,47,48,69], [26,47,67,70],
  [26,47,69,70], [26,48,67,68], [26,48,67,71], [26,48,67,90]]
def basisPage173 : GroupPages := .literal [
  [26,48,67,92], [26,48,69,71], [26,48,69,92], [26,48,71,91], [26,48,71,93], [26,48,91,92], [26,67,68,70], [26,67,68,93], [26,67,70,90], [26,67,70,92], [26,70,91,92], [27,29,44,46],
  [27,29,44,67], [27,29,44,69], [27,29,46,66], [27,29,46,68]]
def basisPage174 : GroupPages := .literal [
  [27,29,66,69], [27,34,37,79], [27,34,37,81], [27,35,38,54], [27,35,38,56], [27,35,41,54], [27,35,41,56], [27,35,41,78], [27,35,41,80], [27,35,43,54], [27,35,43,56], [27,35,43,78],
  [27,35,43,80], [27,35,54,58], [27,35,54,60], [27,35,54,79]]
def basisPage175 : GroupPages := .literal [
  [27,35,54,81], [27,35,56,58], [27,35,56,60], [27,35,56,81], [27,35,58,78], [27,35,58,80], [27,35,60,78], [27,35,60,80], [27,35,78,81], [27,37,45,63], [27,37,45,65], [27,37,45,82],
  [27,37,45,84], [27,37,54,79], [27,37,54,81], [27,37,56,81]]
def basisPage176 : GroupPages := .literal [
  [27,37,62,82], [27,37,62,84], [27,37,63,64], [27,37,64,82], [27,37,64,84], [27,37,78,81], [27,37,82,85], [27,38,55,56], [27,39,45,63], [27,39,45,65], [27,39,45,84], [27,39,62,84],
  [27,39,63,64], [27,39,64,84], [27,40,45,63], [27,40,45,65]]
def basisPage177 : GroupPages := .literal [
  [27,41,55,56], [27,41,55,78], [27,41,55,80], [27,41,57,80], [27,41,63,83], [27,41,63,85], [27,41,65,83], [27,41,65,85], [27,41,79,80], [27,41,83,84], [27,43,44,62], [27,43,44,83],
  [27,43,44,85], [27,43,55,56], [27,43,55,78], [27,43,55,80]]
def basisPage178 : GroupPages := .literal [
  [27,43,57,80], [27,43,62,65], [27,43,63,83], [27,43,63,85], [27,43,65,83], [27,43,65,85], [27,43,79,80], [27,43,83,84], [27,45,59,63], [27,45,59,65], [27,45,59,82], [27,45,59,84],
  [27,45,61,63], [27,45,61,65], [27,45,61,84], [27,45,62,65]]
def basisPage179 : GroupPages := .literal [
  [27,45,63,83], [27,45,63,85], [27,45,65,83], [27,45,65,85], [27,45,83,84], [27,55,56,58], [27,55,56,60], [27,55,56,81], [27,55,58,78], [27,55,58,80], [27,55,60,78], [27,55,60,80],
  [27,57,60,80], [27,58,79,80], [27,59,62,82], [27,59,62,84]]
def basisPage180 : GroupPages := .literal [
  [27,59,63,64], [27,59,64,82], [27,59,64,84], [27,60,63,83], [27,60,79,80], [27,60,83,84], [27,61,63,64], [27,61,64,84], [27,62,83,84], [27,63,64,83], [27,63,64,85], [27,64,83,84],
  [28,30,35,51], [28,30,35,53], [28,31,51,73], [28,31,53,73]]
def basisPage181 : GroupPages := .literal [
  [28,33,34,50], [28,33,34,73], [28,33,50,53], [28,33,51,73], [28,33,53,73], [28,35,49,51], [28,35,49,53], [28,35,49,72], [28,35,50,53], [28,35,51,73], [28,35,53,73], [28,49,51,52],
  [28,49,52,72], [28,51,52,73], [29,30,47,70], [29,30,50,72]]
def basisPage182 : GroupPages := .literal [
  [29,30,52,72], [29,31,44,67], [29,31,44,69], [29,31,66,69], [29,33,44,67], [29,33,44,69], [29,33,66,69], [29,35,46,51], [29,35,46,53], [29,35,46,72], [29,44,48,67], [29,44,48,69],
  [29,46,50,72], [29,46,51,52], [29,46,52,72], [29,48,50,53]]
def basisPage183 : GroupPages := .literal [
  [29,48,53,73], [29,48,66,69], [29,50,53,72], [30,32,35,51], [30,33,44,67], [30,33,44,69], [30,33,44,91], [30,33,44,93], [30,33,50,72], [30,33,50,94], [30,33,52,72], [30,33,52,94],
  [30,33,66,69], [30,33,66,91], [30,33,66,93], [30,33,68,93]]
def basisPage184 : GroupPages := .literal [
  [30,33,73,94], [30,33,90,93], [30,35,46,51], [30,35,46,53], [30,35,48,51], [30,35,48,53], [30,35,51,70], [30,35,53,70], [30,49,52,72], [30,51,54,74], [30,51,54,76], [30,52,55,75],
  [30,52,75,76], [30,54,75,76], [31,33,34,50], [31,44,49,67]]
def basisPage185 : GroupPages := .literal [
  [31,44,49,69], [31,44,49,91], [31,44,49,93], [31,44,67,71], [31,44,67,90], [31,44,67,92], [31,44,69,71], [31,44,69,92], [31,44,71,91], [31,44,71,93], [31,44,91,92], [31,45,46,90],
  [31,45,46,92], [31,46,51,73], [31,46,51,95], [31,46,53,73]]
def basisPage186 : GroupPages := .literal [
  [31,46,53,95], [31,46,67,90], [31,46,67,92], [31,46,69,92], [31,46,72,95], [31,46,91,92], [31,48,53,73], [31,49,50,94], [31,49,66,69], [31,49,66,91], [31,49,66,93], [31,49,68,93],
  [31,49,73,94], [31,49,90,93], [31,50,55,75], [31,50,55,77]]
def basisPage187 : GroupPages := .literal [
  [31,51,70,73], [31,51,70,95], [31,51,73,94], [31,53,54,74], [31,53,70,73], [31,53,70,95], [31,53,73,94], [31,53,74,77], [31,55,74,77], [31,66,69,71], [31,66,69,92], [31,66,71,91],
  [31,66,71,93], [31,71,90,93], [32,35,36,77], [32,35,55,77]]
def basisPage188 : GroupPages := .literal [
  [32,35,57,77], [32,37,53,55], [32,37,53,57], [32,37,53,76], [32,37,55,77], [32,37,57,77], [32,53,55,56], [32,53,56,76], [32,55,56,77], [33,34,37,76], [33,34,46,50], [33,34,46,73],
  [33,34,46,95], [33,34,48,50], [33,34,48,73], [33,34,50,70]]
def basisPage189 : GroupPages := .literal [
  [33,34,50,72], [33,34,50,94], [33,34,54,76], [33,34,56,76], [33,34,70,73], [33,34,70,95], [33,34,73,94], [33,36,52,54], [33,36,52,56], [33,36,52,77], [33,36,54,76], [33,36,56,76],
  [33,44,49,67], [33,44,49,69], [33,44,49,91], [33,44,49,93]]
def basisPage190 : GroupPages := .literal [
  [33,44,67,71], [33,44,67,90], [33,44,67,92], [33,44,69,71], [33,44,69,92], [33,44,71,91], [33,44,71,93], [33,44,91,92], [33,45,46,90], [33,45,46,92], [33,46,50,53], [33,46,51,73],
  [33,46,51,95], [33,46,53,73], [33,46,53,95], [33,46,67,90]]
def basisPage191 : GroupPages := .literal [
  [33,46,67,92], [33,46,69,92], [33,46,72,95], [33,46,91,92], [33,48,50,53], [33,48,53,73], [33,49,50,94], [33,49,66,69], [33,49,66,91], [33,49,66,93], [33,49,68,93], [33,49,73,94],
  [33,49,90,93], [33,50,53,70], [33,50,53,72], [33,50,53,94]]
def basisPage192 : GroupPages := .literal [
  [33,51,70,73], [33,51,70,95], [33,51,73,94], [33,52,54,57], [33,52,57,77], [33,53,70,73], [33,53,70,95], [33,53,73,94], [33,54,57,76], [33,66,69,71], [33,66,69,92], [33,66,71,91],
  [33,66,71,93], [33,71,90,93], [34,37,40,79], [34,37,40,81]]
def basisPage193 : GroupPages := .literal [
  [34,37,42,79], [34,37,42,81], [34,37,53,76], [34,37,59,79], [34,37,59,81], [34,37,61,79], [34,37,61,81], [34,37,79,80], [34,53,56,76], [34,55,58,78], [34,55,58,80], [34,55,59,60],
  [34,55,60,78], [34,55,60,80], [34,56,59,79], [34,56,79,80]]
def basisPage194 : GroupPages := .literal [
  [34,57,59,60], [34,57,60,80], [34,58,79,80], [34,59,60,79], [34,59,60,81], [34,60,79,80], [35,36,52,77], [35,36,58,78], [35,36,58,80], [35,36,60,78], [35,36,60,80], [35,36,78,81],
  [35,38,40,54], [35,38,40,56], [35,38,42,54], [35,38,42,56]]
def basisPage195 : GroupPages := .literal [
  [35,38,54,61], [35,38,56,61], [35,40,54,58], [35,40,54,60], [35,40,54,79], [35,40,54,81], [35,40,56,58], [35,40,56,60], [35,40,56,81], [35,40,58,78], [35,40,58,80], [35,40,60,78],
  [35,40,60,80], [35,40,78,81], [35,41,42,54], [35,41,42,56]]
def basisPage196 : GroupPages := .literal [
  [35,41,42,78], [35,41,42,80], [35,42,54,58], [35,42,54,60], [35,42,54,79], [35,42,54,81], [35,42,56,58], [35,42,56,60], [35,42,56,81], [35,42,58,78], [35,42,58,80], [35,42,60,78],
  [35,42,60,80], [35,42,78,81], [35,46,49,51], [35,46,49,53]]
def basisPage197 : GroupPages := .literal [
  [35,46,49,72], [35,46,50,53], [35,46,51,71], [35,46,51,73], [35,46,51,95], [35,46,53,71], [35,46,53,73], [35,46,53,95], [35,46,71,72], [35,46,71,94], [35,46,72,95], [35,48,50,53],
  [35,48,53,73], [35,49,51,70], [35,49,53,70], [35,49,70,72]]
def basisPage198 : GroupPages := .literal [
  [35,50,53,70], [35,50,53,72], [35,50,53,94], [35,51,70,73], [35,51,70,95], [35,51,73,94], [35,52,57,77], [35,53,70,73], [35,53,70,95], [35,53,73,94], [35,54,58,61], [35,54,59,79],
  [35,54,59,81], [35,54,61,79], [35,54,61,81], [35,56,58,61]]
def basisPage199 : GroupPages := .literal [
  [35,56,61,81], [35,57,58,78], [35,57,78,81], [35,58,61,78], [35,58,61,80], [35,59,78,81], [35,61,78,81], [36,38,41,59], [36,53,56,76], [36,55,58,78], [36,55,58,80], [36,55,60,78],
  [36,55,60,80], [36,56,59,79], [36,56,79,80], [36,57,60,80]]
def basisPage200 : GroupPages := .literal [
  [36,58,79,80], [36,59,62,82], [36,59,62,84], [36,60,63,83], [36,60,79,80], [36,60,83,84], [36,62,83,84], [37,38,44,62], [37,38,44,64], [37,38,44,85], [37,38,62,65], [37,38,63,85],
  [37,38,65,85], [37,40,54,79], [37,40,54,81], [37,40,56,81]]
def basisPage201 : GroupPages := .literal [
  [37,40,62,82], [37,40,62,84], [37,40,64,82], [37,40,64,84], [37,40,78,81], [37,40,82,85], [37,41,44,62], [37,41,44,64], [37,42,45,63], [37,42,45,82], [37,42,45,84], [37,42,54,79],
  [37,42,54,81], [37,42,56,81], [37,42,62,82], [37,42,62,84]]
def basisPage202 : GroupPages := .literal [
  [37,42,63,64], [37,42,64,82], [37,42,64,84], [37,42,78,81], [37,42,82,85], [37,44,58,62], [37,44,58,64], [37,44,58,83], [37,44,58,85], [37,44,60,62], [37,44,60,64], [37,44,60,85],
  [37,44,62,82], [37,44,62,84], [37,44,63,64], [37,44,64,82]]
def basisPage203 : GroupPages := .literal [
  [37,44,64,84], [37,44,82,85], [37,52,57,77], [37,54,59,79], [37,54,59,81], [37,54,61,79], [37,54,61,81], [37,56,61,81], [37,57,58,78], [37,57,78,81], [37,58,62,65], [37,58,63,83],
  [37,58,63,85], [37,58,65,83], [37,58,65,85], [37,59,78,81]]
def basisPage204 : GroupPages := .literal [
  [37,60,62,65], [37,60,65,85], [37,61,62,82], [37,61,78,81], [37,61,82,85], [37,62,65,82], [37,62,65,84], [37,63,82,85], [37,65,82,85], [38,40,55,56], [38,41,63,85], [38,41,65,85],
  [38,42,55,56], [38,55,56,61], [38,61,63,64], [38,61,64,84]]
def basisPage205 : GroupPages := .literal [
  [38,63,64,85], [39,40,62,84], [39,40,64,84], [39,41,44,62], [39,41,44,64], [39,42,45,63], [39,42,45,84], [39,42,62,84], [39,42,63,64], [39,42,64,84], [39,44,60,62], [39,44,60,64],
  [39,44,60,85], [39,44,62,84], [39,44,63,64], [39,44,64,84]]
def basisPage206 : GroupPages := .literal [
  [39,60,62,65], [39,60,65,85], [39,62,65,84], [40,42,45,63], [40,55,56,58], [40,55,56,60], [40,55,56,81], [40,55,58,78], [40,55,58,80], [40,55,60,78], [40,55,60,80], [40,57,60,80],
  [40,58,79,80], [40,59,62,82], [40,59,62,84], [40,59,64,82]]
def basisPage207 : GroupPages := .literal [
  [40,59,64,84], [40,60,63,83], [40,60,79,80], [40,60,83,84], [40,61,64,84], [40,62,83,84], [40,63,66,86], [40,63,66,88], [40,64,67,87], [40,64,83,84], [40,64,87,88], [40,66,87,88],
  [41,42,55,56], [41,42,55,78], [41,42,55,80], [41,42,57,80]]
def basisPage208 : GroupPages := .literal [
  [41,42,63,83], [41,42,63,85], [41,42,65,83], [41,42,65,85], [41,42,79,80], [41,42,83,84], [41,43,44,62], [41,44,59,62], [41,44,59,64], [41,44,61,62], [41,44,61,64], [41,60,65,85],
  [41,62,67,87], [41,62,67,89], [41,65,66,86], [41,65,86,89]]
def basisPage209 : GroupPages := .literal [
  [41,67,86,89], [42,45,46,89], [42,45,59,63], [42,45,59,82], [42,45,59,84], [42,45,61,63], [42,45,61,84], [42,45,63,83], [42,45,63,85], [42,45,67,89], [42,45,69,89], [42,45,83,84],
  [42,47,65,67], [42,47,65,69], [42,47,65,88], [42,47,67,89]]
def basisPage210 : GroupPages := .literal [
  [42,47,69,89], [42,55,56,58], [42,55,56,60], [42,55,56,81], [42,55,58,78], [42,55,58,80], [42,55,60,78], [42,55,60,80], [42,57,60,80], [42,58,79,80], [42,59,62,82], [42,59,62,84],
  [42,59,63,64], [42,59,64,82], [42,59,64,84], [42,60,63,83]]
def basisPage211 : GroupPages := .literal [
  [42,60,79,80], [42,60,83,84], [42,61,63,64], [42,61,64,84], [42,62,83,84], [42,63,64,83], [42,63,64,85], [42,64,83,84], [42,65,67,68], [42,65,68,88], [42,67,68,89], [43,44,47,88],
  [43,44,66,88], [43,44,68,88], [43,46,64,66], [43,46,64,68]]
def basisPage212 : GroupPages := .literal [
  [43,46,64,89], [43,46,66,88], [43,46,68,88], [43,64,66,69], [43,64,69,89], [43,66,69,88], [44,47,49,91], [44,47,49,93], [44,47,65,88], [44,47,71,91], [44,47,71,93], [44,47,91,92],
  [44,48,67,71], [44,48,67,90], [44,48,67,92], [44,48,69,71]]
def basisPage213 : GroupPages := .literal [
  [44,48,69,92], [44,48,71,91], [44,48,71,93], [44,48,91,92], [44,59,60,62], [44,59,60,64], [44,59,60,85], [44,59,62,82], [44,59,62,84], [44,59,63,64], [44,59,64,82], [44,59,64,84],
  [44,61,63,64], [44,61,64,84], [44,62,83,84], [44,63,64,83]]
def basisPage214 : GroupPages := .literal [
  [44,63,64,85], [44,64,83,84], [44,65,68,88], [44,67,70,90], [44,67,70,92], [44,68,71,91], [44,68,91,92], [44,70,91,92], [45,46,48,90], [45,46,48,92], [45,46,64,89], [45,46,70,90],
  [45,46,70,92], [45,46,90,93], [45,49,66,70], [45,49,66,91]]
def basisPage215 : GroupPages := .literal [
  [45,49,66,93], [45,49,68,70], [45,49,68,93], [45,49,70,90], [45,49,70,92], [45,49,90,93], [45,64,69,89], [45,66,71,91], [45,66,71,93], [45,69,70,90], [45,69,90,93], [45,71,90,93],
  [46,48,51,95], [46,48,67,90], [46,48,67,92], [46,48,69,92]]
def basisPage216 : GroupPages := .literal [
  [46,48,72,95], [46,48,91,92], [46,49,51,52], [46,49,52,72], [46,50,71,72], [46,50,71,94], [46,50,72,95], [46,51,52,71], [46,51,52,73], [46,51,52,95], [46,52,71,72], [46,52,71,94],
  [46,52,72,95], [46,65,68,88], [46,67,70,90], [46,67,70,92]]
def basisPage217 : GroupPages := .literal [
  [46,68,71,91], [46,68,91,92], [46,70,91,92], [47,49,50,94], [47,49,66,91], [47,49,66,93], [47,49,68,93], [47,49,73,94], [47,49,90,93], [47,51,70,73], [47,51,70,95], [47,51,73,94],
  [47,64,69,89], [47,66,71,91], [47,66,71,93], [47,69,70,90]]
def basisPage218 : GroupPages := .literal [
  [47,69,90,93], [47,71,90,93], [48,51,70,95], [48,51,75,97], [48,51,75,99], [48,51,77,78], [48,51,77,97], [48,51,77,99], [48,51,77,101], [48,51,79,97], [48,51,79,99], [48,51,79,101],
  [48,51,97,98], [48,51,97,100], [48,51,99,100], [48,66,69,71]]
def basisPage219 : GroupPages := .literal [
  [48,66,69,92], [48,66,71,91], [48,66,71,93], [48,71,90,93], [48,73,75,76], [48,73,76,79], [48,73,76,96], [48,73,76,98], [48,73,76,100], [48,73,78,96], [48,73,78,98], [48,73,78,100],
  [48,73,96,101], [48,73,98,101], [48,75,76,97], [48,75,76,99]]
def basisPage220 : GroupPages := .literal [
  [48,76,79,97], [48,76,97,98], [48,76,97,100], [48,78,97,98], [48,78,97,100], [48,97,98,101], [49,50,71,94], [49,50,74,96], [49,50,74,98], [49,50,76,79], [49,50,76,96], [49,50,76,98],
  [49,50,76,100], [49,50,78,96], [49,50,78,98], [49,50,78,100]]
def basisPage221 : GroupPages := .literal [
  [49,50,96,99], [49,50,96,101], [49,50,98,101], [49,51,52,70], [49,52,70,72], [49,67,68,70], [49,67,68,93], [49,67,70,90], [49,67,70,92], [49,70,91,92], [49,72,74,77], [49,72,77,78],
  [49,72,77,97], [49,72,77,99], [49,72,77,101], [49,72,79,97]]
def basisPage222 : GroupPages := .literal [
  [49,72,79,99], [49,72,79,101], [49,72,97,100], [49,72,99,100], [49,74,77,96], [49,74,77,98], [49,77,78,96], [49,77,96,99], [49,77,96,101], [49,79,96,99], [49,79,96,101], [49,96,99,100],
  [50,52,55,75], [50,72,75,78], [50,72,75,101], [50,73,76,79]]
def basisPage223 : GroupPages := .literal [
  [50,73,76,96], [50,73,76,98], [50,73,76,100], [50,73,78,96], [50,73,78,98], [50,73,78,100], [50,73,96,101], [50,73,98,101], [50,75,78,96], [50,75,78,98], [50,75,78,100], [50,75,96,101],
  [50,75,98,101], [50,76,79,97], [50,76,97,98], [50,76,97,100]]
def basisPage224 : GroupPages := .literal [
  [50,78,97,98], [50,78,97,100], [50,97,98,101], [51,52,70,73], [51,52,70,95], [51,52,73,94], [51,53,54,74], [51,72,77,78], [51,72,77,97], [51,72,77,99], [51,72,77,101], [51,72,79,97],
  [51,72,79,99], [51,72,79,101], [51,72,97,100], [51,72,99,100]]
def basisPage225 : GroupPages := .literal [
  [51,73,74,79], [51,73,74,100], [51,74,79,97], [51,74,79,99], [51,74,79,101], [51,74,97,100], [51,74,99,100], [51,77,78,96], [51,77,96,99], [51,77,96,101], [51,79,96,99], [51,79,96,101],
  [51,96,99,100], [52,55,79,99], [52,55,79,101], [52,55,81,82]]
def basisPage226 : GroupPages := .literal [
  [52,55,81,99], [52,55,81,101], [52,55,83,99], [52,55,83,101], [52,55,99,100], [52,77,79,80], [52,77,80,83], [52,77,80,98], [52,77,80,100], [52,77,82,98], [52,77,82,100], [52,79,80,99],
  [52,79,80,101], [52,80,83,99], [52,80,99,100], [52,82,99,100]]
def basisPage227 : GroupPages := .literal [
  [53,54,78,98], [53,54,78,100], [53,54,80,83], [53,54,80,98], [53,54,80,100], [53,54,82,98], [53,54,82,100], [53,54,98,101], [53,76,78,81], [53,76,81,82], [53,76,81,99], [53,76,81,101],
  [53,76,83,99], [53,76,83,101], [53,78,81,98], [53,78,81,100]]
def basisPage228 : GroupPages := .literal [
  [53,81,82,98], [53,81,98,101], [53,83,98,101], [54,56,59,79], [54,57,59,60], [54,57,60,80], [54,59,60,79], [54,59,60,81], [54,76,79,82], [54,77,80,83], [54,77,80,98], [54,77,80,100],
  [54,77,82,98], [54,77,82,100], [54,79,82,98], [54,79,82,100]]
def basisPage229 : GroupPages := .literal [
  [54,80,83,99], [54,80,99,100], [54,82,99,100], [55,56,58,61], [55,56,61,81], [55,57,58,78], [55,58,61,78], [55,58,61,80], [55,76,81,82], [55,76,81,99], [55,76,81,101], [55,76,83,99],
  [55,76,83,101], [55,77,78,83], [55,78,83,99], [55,78,83,101]]
def basisPage230 : GroupPages := .literal [
  [55,81,82,98], [55,81,98,101], [55,83,98,101], [56,59,83,101], [56,59,85,86], [56,59,85,101], [56,59,85,103], [56,59,87,101], [56,59,87,103], [56,59,101,102], [56,81,83,84], [56,81,84,87],
  [56,81,84,100], [56,81,84,102], [56,81,86,100], [56,81,86,102]]
def basisPage231 : GroupPages := .literal [
  [56,81,100,103], [56,83,84,101], [57,58,82,100], [57,58,84,87], [57,58,84,100], [57,58,84,102], [57,58,86,100], [57,58,86,102], [57,58,100,103], [57,80,82,85], [57,80,85,86], [57,80,85,101],
  [57,80,85,103], [57,80,87,101], [57,80,87,103], [57,80,101,102]]
def basisPage232 : GroupPages := .literal [
  [57,82,85,100], [58,60,63,83], [58,61,79,80], [58,80,83,86], [58,80,83,103], [58,81,84,87], [58,81,84,100], [58,81,84,102], [58,81,86,100], [58,81,86,102], [58,81,100,103], [58,83,86,100],
  [58,83,86,102], [58,83,100,103], [59,60,62,65], [59,60,65,85]]
def basisPage233 : GroupPages := .literal [
  [59,60,78,81], [59,61,62,82], [59,62,65,82], [59,62,65,84], [59,80,85,86], [59,80,85,101], [59,80,85,103], [59,80,87,101], [59,80,87,103], [59,80,101,102], [59,81,82,87], [59,81,82,102],
  [59,82,87,101], [59,82,87,103], [59,82,101,102], [60,63,87,101]]
def basisPage234 : GroupPages := .literal [
  [60,63,87,103], [60,63,89,90], [60,63,89,101], [60,63,89,103], [60,63,89,105], [60,63,91,101], [60,63,91,103], [60,63,91,105], [60,63,101,102], [60,63,101,104], [60,63,103,104], [60,85,87,88],
  [60,85,88,91], [60,85,88,100], [60,85,88,102], [60,85,88,104]]
def basisPage235 : GroupPages := .literal [
  [60,85,90,100], [60,85,90,102], [60,85,90,104], [60,85,100,105], [60,85,102,105], [60,87,88,101], [60,87,88,103], [60,88,91,101], [60,88,101,102], [60,88,101,104], [60,90,101,102], [60,90,101,104],
  [60,101,102,105], [61,62,86,100], [61,62,86,102], [61,62,88,91]]
def basisPage236 : GroupPages := .literal [
  [61,62,88,100], [61,62,88,102], [61,62,88,104], [61,62,90,100], [61,62,90,102], [61,62,90,104], [61,62,100,103], [61,62,100,105], [61,62,102,105], [61,84,86,89], [61,84,89,90], [61,84,89,101],
  [61,84,89,103], [61,84,89,105], [61,84,91,101], [61,84,91,103]]
def basisPage237 : GroupPages := .literal [
  [61,84,91,105], [61,84,101,104], [61,84,103,104], [61,86,89,100], [61,86,89,102], [61,89,90,100], [61,89,100,103], [61,89,100,105], [61,91,100,103], [61,91,100,105], [61,100,103,104], [62,64,67,87],
  [62,65,83,84], [62,84,87,90], [62,84,87,105], [62,85,88,91]]
def basisPage238 : GroupPages := .literal [
  [62,85,88,100], [62,85,88,102], [62,85,88,104], [62,85,90,100], [62,85,90,102], [62,85,90,104], [62,85,100,105], [62,85,102,105], [62,87,90,100], [62,87,90,102], [62,87,90,104], [62,87,100,105],
  [62,87,102,105], [62,88,91,101], [62,88,101,102], [62,88,101,104]]
def basisPage239 : GroupPages := .literal [
  [62,90,101,102], [62,90,101,104], [62,101,102,105], [63,65,66,86], [63,84,89,90], [63,84,89,101], [63,84,89,103], [63,84,89,105], [63,84,91,101], [63,84,91,103], [63,84,91,105], [63,84,101,104],
  [63,84,103,104], [63,85,86,91], [63,85,86,104], [63,86,91,101]]
def basisPage240 : GroupPages := .literal [
  [63,86,91,103], [63,86,91,105], [63,86,101,104], [63,86,103,104], [63,89,90,100], [63,89,100,103], [63,89,100,105], [63,91,100,103], [63,91,100,105], [63,100,103,104], [64,67,91,103], [64,67,91,105],
  [64,67,93,94], [64,67,93,97], [64,67,93,103], [64,67,93,105]]
def basisPage241 : GroupPages := .literal [
  [64,67,95,97], [64,67,95,103], [64,67,95,105], [64,67,96,103], [64,67,96,105], [64,67,103,104], [64,89,91,92], [64,89,92,95], [64,89,92,96], [64,89,92,102], [64,89,92,104], [64,89,94,96],
  [64,89,94,102], [64,89,94,104], [64,89,97,102], [64,89,97,104]]
def basisPage242 : GroupPages := .literal [
  [64,91,92,103], [64,91,92,105], [64,92,95,103], [64,92,96,103], [64,92,103,104], [64,94,96,103], [64,94,103,104], [64,97,103,104], [65,66,90,102], [65,66,90,104], [65,66,92,95], [65,66,92,96],
  [65,66,92,102], [65,66,92,104], [65,66,94,96], [65,66,94,102]]
def basisPage243 : GroupPages := .literal [
  [65,66,94,104], [65,66,97,102], [65,66,97,104], [65,66,102,105], [65,88,90,93], [65,88,93,94], [65,88,93,97], [65,88,93,103], [65,88,93,105], [65,88,95,97], [65,88,95,103], [65,88,95,105],
  [65,88,96,103], [65,88,96,105], [65,90,93,102], [65,90,93,104]]
def basisPage244 : GroupPages := .literal [
  [65,93,94,102], [65,93,97,102], [65,93,102,105], [65,95,97,102], [65,95,102,105], [65,96,102,105], [66,68,71,91], [66,88,91,94], [66,88,91,97], [66,89,92,95], [66,89,92,96], [66,89,92,102],
  [66,89,92,104], [66,89,94,96], [66,89,94,102], [66,89,94,104]]
def basisPage245 : GroupPages := .literal [
  [66,89,97,102], [66,89,97,104], [66,91,94,96], [66,91,94,102], [66,91,94,104], [66,91,97,102], [66,91,97,104], [66,92,95,103], [66,92,96,103], [66,92,103,104], [66,94,96,103], [66,94,103,104],
  [66,97,103,104], [67,69,70,90], [67,88,93,94], [67,88,93,97]]
def basisPage246 : GroupPages := .literal [
  [67,88,93,103], [67,88,93,105], [67,88,95,97], [67,88,95,103], [67,88,95,105], [67,88,96,103], [67,88,96,105], [67,89,90,95], [67,89,90,96], [67,90,95,97], [67,90,95,103], [67,90,95,105],
  [67,90,96,103], [67,90,96,105], [67,93,94,102], [67,93,97,102]]
def basisPage247 : GroupPages := .literal [
  [67,93,102,105], [67,95,97,102], [67,95,102,105], [67,96,102,105], [68,71,73,74], [68,71,73,97], [68,71,73,99], [68,71,73,105], [68,71,75,97], [68,71,75,99], [68,71,75,105], [68,71,95,97],
  [68,71,95,105], [68,71,96,105], [68,71,97,98], [68,71,98,105]]
def basisPage248 : GroupPages := .literal [
  [68,72,75,93], [68,72,75,105], [68,72,93,95], [68,72,93,96], [68,72,93,98], [68,72,93,104], [68,72,95,97], [68,72,95,105], [68,72,96,105], [68,72,98,105], [68,74,93,96], [68,74,93,98],
  [68,74,93,104], [68,74,96,105], [68,74,98,105], [68,93,96,99]]
def basisPage249 : GroupPages := .literal [
  [68,93,99,104], [68,96,99,105], [69,70,72,75], [69,70,72,96], [69,70,72,98], [69,70,72,104], [69,70,74,96], [69,70,74,98], [69,70,74,104], [69,70,94,96], [69,70,94,104], [69,70,96,99],
  [69,70,97,104], [69,70,99,104], [69,73,74,92], [69,73,74,104]]
def basisPage250 : GroupPages := .literal [
  [69,73,92,94], [69,73,92,97], [69,73,92,99], [69,73,92,105], [69,73,94,96], [69,73,94,104], [69,73,97,104], [69,73,99,104], [69,75,92,97], [69,75,92,99], [69,75,92,105], [69,75,97,104],
  [69,75,99,104], [69,92,97,98], [69,92,98,105], [69,97,98,104]]
def basisPage251 : GroupPages := .literal [
  [70,72,75,93], [70,72,75,105], [70,72,93,96], [70,72,93,98], [70,72,93,104], [70,72,96,105], [70,72,98,105], [70,74,92,95], [70,74,93,96], [70,74,93,98], [70,74,93,104], [70,74,95,96],
  [70,74,95,98], [70,74,95,104], [70,74,96,105], [70,74,98,105]]
def basisPage252 : GroupPages := .literal [
  [70,92,95,99], [70,93,96,99], [70,93,99,104], [70,95,96,99], [70,95,99,104], [70,96,99,105], [71,73,74,92], [71,73,74,104], [71,73,92,97], [71,73,92,99], [71,73,92,105], [71,73,97,104],
  [71,73,99,104], [71,75,92,97], [71,75,92,99], [71,75,92,105]]
def basisPage253 : GroupPages := .literal [
  [71,75,93,94], [71,75,94,97], [71,75,94,99], [71,75,94,105], [71,75,97,104], [71,75,99,104], [71,92,97,98], [71,92,98,105], [71,93,94,98], [71,94,97,98], [71,94,98,105], [71,97,98,104],
  [72,75,77,78], [72,75,77,101], [72,75,79,101], [72,75,92,105]]
def basisPage254 : GroupPages := .literal [
  [72,75,93,94], [72,75,94,105], [72,76,79,97], [72,76,97,100], [72,78,97,100], [72,92,98,105], [72,93,94,98], [72,94,98,105], [73,74,76,79], [73,74,76,100], [73,74,78,100], [73,74,92,95],
  [73,74,93,104], [73,74,95,104], [73,77,78,96], [73,77,96,101]]
def basisPage255 : GroupPages := .literal [
  [73,79,96,101], [73,92,95,99], [73,93,99,104], [73,95,99,104], [74,76,79,97], [74,76,97,100], [74,78,97,100], [74,92,98,105], [74,93,94,98], [74,94,98,105], [75,77,78,96], [75,77,96,101],
  [75,79,96,101], [75,92,95,99], [75,93,99,104], [75,95,99,104]]
def basisPage256 : GroupPages := .literal [
  [76,79,81,82], [76,79,85,86], [76,79,85,103], [76,79,87,103], [76,80,83,99], [76,84,87,99], [76,84,99,102], [76,86,99,102], [77,78,80,83], [77,78,84,87], [77,78,84,102], [77,78,86,102],
  [77,81,82,98], [77,85,86,98], [77,85,98,103], [77,87,98,103]]
def basisPage257 : GroupPages := .literal [
  [78,80,83,99], [78,84,87,99], [78,84,99,102], [78,86,99,102], [79,81,82,98], [79,85,86,98], [79,85,98,103], [79,87,98,103], [80,83,85,86], [80,83,85,103], [80,83,87,103], [81,82,84,87],
  [81,82,84,102], [81,82,86,102], [84,87,89,90], [84,87,89,105]]
def basisPage258 : GroupPages := .literal [
  [84,87,91,105], [84,88,91,101], [84,88,101,104], [84,90,101,104], [85,86,88,91], [85,86,88,104], [85,86,90,104], [85,89,90,100], [85,89,100,105], [85,91,100,105], [86,88,91,101], [86,88,101,104],
  [86,90,101,104], [87,89,90,100], [87,89,100,105], [87,91,100,105]]
def basisPage259 : GroupPages := .literal [
  [88,91,93,94], [88,91,93,97], [88,91,95,97], [88,92,95,103], [88,92,96,103], [88,94,96,103], [89,90,92,95], [89,90,92,96], [89,90,94,96], [89,93,94,102], [89,93,97,102], [89,95,97,102],
  [90,92,95,103], [90,92,96,103], [90,94,96,103], [91,93,94,102]]
def basisPage260 : GroupPages := .literal [
  [91,93,97,102], [91,95,97,102]]
def negativeIndex : GroupPages := (.pair 2080 (.pair 1040 (.pair 512 (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage0 basisPage1) (.pair 16 basisPage2 basisPage3)) (.pair 32 (.pair 16 basisPage4 basisPage5) (.pair 16 basisPage6 basisPage7))) (.pair 64 (.pair 32 (.pair 16 basisPage8 basisPage9) (.pair 16 basisPage10 basisPage11)) (.pair 32 (.pair 16 basisPage12 basisPage13) (.pair 16 basisPage14 basisPage15)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage16 basisPage17) (.pair 16 basisPage18 basisPage19)) (.pair 32 (.pair 16 basisPage20 basisPage21) (.pair 16 basisPage22 basisPage23))) (.pair 64 (.pair 32 (.pair 16 basisPage24 basisPage25) (.pair 16 basisPage26 basisPage27)) (.pair 32 (.pair 16 basisPage28 basisPage29) (.pair 16 basisPage30 basisPage31))))) (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage32 basisPage33) (.pair 16 basisPage34 basisPage35)) (.pair 32 (.pair 16 basisPage36 basisPage37) (.pair 16 basisPage38 basisPage39))) (.pair 64 (.pair 32 (.pair 16 basisPage40 basisPage41) (.pair 16 basisPage42 basisPage43)) (.pair 32 (.pair 16 basisPage44 basisPage45) (.pair 16 basisPage46 basisPage47)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage48 basisPage49) (.pair 16 basisPage50 basisPage51)) (.pair 32 (.pair 16 basisPage52 basisPage53) (.pair 16 basisPage54 basisPage55))) (.pair 64 (.pair 32 (.pair 16 basisPage56 basisPage57) (.pair 16 basisPage58 basisPage59)) (.pair 32 (.pair 16 basisPage60 basisPage61) (.pair 16 basisPage62 (.pair 16 basisPage63 basisPage64))))))) (.pair 512 (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage65 basisPage66) (.pair 16 basisPage67 basisPage68)) (.pair 32 (.pair 16 basisPage69 basisPage70) (.pair 16 basisPage71 basisPage72))) (.pair 64 (.pair 32 (.pair 16 basisPage73 basisPage74) (.pair 16 basisPage75 basisPage76)) (.pair 32 (.pair 16 basisPage77 basisPage78) (.pair 16 basisPage79 basisPage80)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage81 basisPage82) (.pair 16 basisPage83 basisPage84)) (.pair 32 (.pair 16 basisPage85 basisPage86) (.pair 16 basisPage87 basisPage88))) (.pair 64 (.pair 32 (.pair 16 basisPage89 basisPage90) (.pair 16 basisPage91 basisPage92)) (.pair 32 (.pair 16 basisPage93 basisPage94) (.pair 16 basisPage95 basisPage96))))) (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage97 basisPage98) (.pair 16 basisPage99 basisPage100)) (.pair 32 (.pair 16 basisPage101 basisPage102) (.pair 16 basisPage103 basisPage104))) (.pair 64 (.pair 32 (.pair 16 basisPage105 basisPage106) (.pair 16 basisPage107 basisPage108)) (.pair 32 (.pair 16 basisPage109 basisPage110) (.pair 16 basisPage111 basisPage112)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage113 basisPage114) (.pair 16 basisPage115 basisPage116)) (.pair 32 (.pair 16 basisPage117 basisPage118) (.pair 16 basisPage119 basisPage120))) (.pair 64 (.pair 32 (.pair 16 basisPage121 basisPage122) (.pair 16 basisPage123 basisPage124)) (.pair 32 (.pair 16 basisPage125 basisPage126) (.pair 16 basisPage127 (.pair 16 basisPage128 basisPage129)))))))) (.pair 1040 (.pair 512 (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage130 basisPage131) (.pair 16 basisPage132 basisPage133)) (.pair 32 (.pair 16 basisPage134 basisPage135) (.pair 16 basisPage136 basisPage137))) (.pair 64 (.pair 32 (.pair 16 basisPage138 basisPage139) (.pair 16 basisPage140 basisPage141)) (.pair 32 (.pair 16 basisPage142 basisPage143) (.pair 16 basisPage144 basisPage145)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage146 basisPage147) (.pair 16 basisPage148 basisPage149)) (.pair 32 (.pair 16 basisPage150 basisPage151) (.pair 16 basisPage152 basisPage153))) (.pair 64 (.pair 32 (.pair 16 basisPage154 basisPage155) (.pair 16 basisPage156 basisPage157)) (.pair 32 (.pair 16 basisPage158 basisPage159) (.pair 16 basisPage160 basisPage161))))) (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage162 basisPage163) (.pair 16 basisPage164 basisPage165)) (.pair 32 (.pair 16 basisPage166 basisPage167) (.pair 16 basisPage168 basisPage169))) (.pair 64 (.pair 32 (.pair 16 basisPage170 basisPage171) (.pair 16 basisPage172 basisPage173)) (.pair 32 (.pair 16 basisPage174 basisPage175) (.pair 16 basisPage176 basisPage177)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage178 basisPage179) (.pair 16 basisPage180 basisPage181)) (.pair 32 (.pair 16 basisPage182 basisPage183) (.pair 16 basisPage184 basisPage185))) (.pair 64 (.pair 32 (.pair 16 basisPage186 basisPage187) (.pair 16 basisPage188 basisPage189)) (.pair 32 (.pair 16 basisPage190 basisPage191) (.pair 16 basisPage192 (.pair 16 basisPage193 basisPage194))))))) (.pair 528 (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage195 basisPage196) (.pair 16 basisPage197 basisPage198)) (.pair 32 (.pair 16 basisPage199 basisPage200) (.pair 16 basisPage201 basisPage202))) (.pair 64 (.pair 32 (.pair 16 basisPage203 basisPage204) (.pair 16 basisPage205 basisPage206)) (.pair 32 (.pair 16 basisPage207 basisPage208) (.pair 16 basisPage209 basisPage210)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage211 basisPage212) (.pair 16 basisPage213 basisPage214)) (.pair 32 (.pair 16 basisPage215 basisPage216) (.pair 16 basisPage217 basisPage218))) (.pair 64 (.pair 32 (.pair 16 basisPage219 basisPage220) (.pair 16 basisPage221 basisPage222)) (.pair 32 (.pair 16 basisPage223 basisPage224) (.pair 16 basisPage225 (.pair 16 basisPage226 basisPage227)))))) (.pair 256 (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage228 basisPage229) (.pair 16 basisPage230 basisPage231)) (.pair 32 (.pair 16 basisPage232 basisPage233) (.pair 16 basisPage234 basisPage235))) (.pair 64 (.pair 32 (.pair 16 basisPage236 basisPage237) (.pair 16 basisPage238 basisPage239)) (.pair 32 (.pair 16 basisPage240 basisPage241) (.pair 16 basisPage242 basisPage243)))) (.pair 128 (.pair 64 (.pair 32 (.pair 16 basisPage244 basisPage245) (.pair 16 basisPage246 basisPage247)) (.pair 32 (.pair 16 basisPage248 basisPage249) (.pair 16 basisPage250 basisPage251))) (.pair 64 (.pair 32 (.pair 16 basisPage252 basisPage253) (.pair 16 basisPage254 basisPage255)) (.pair 32 (.pair 16 basisPage256 basisPage257) (.pair 16 basisPage258 (.pair 16 basisPage259 basisPage260)))))))))

set_option maxRecDepth 22000 in
def negativePlanPivot0 : Rows := ([(1, 0x0)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot1 : Rows := ([(90, 0x7703b71d90d2408639e0aac140107663489cec5540f504e831d9ceca0ef3481ce85520f404e041d4cea074439c8aa014ea474f3a19ce054e0a0000000000000000000000004d02668a5c0c99e4cc14b01930497c4bb25c0a50149804bd25d12dc5260a000000000000000000000000000000000000000000000000002fb0100000000000000001bc0d445fa2f7041a80bd80800000000000060e3021808bf05e80a300179810000000000000b805b62da16a0b4c145b22d20207903c012a02a07882681951280f4051eacf387513a71d08e6e2b4153059ec8f4e7a621610ac10e029049824024f5c7a53d210a8852083014024811e1277b3bd1de483e41e0138228112107780921ddceec0f23a69d30e9641d20e106c10e08003e0098110082113b11d84ebc75d3a51d24e9041a20c906010607f04281ec04a0840408894589c44dd267132c97e4bc25c92d852a2920b17c8bc806202f01700b40580030817d0be05ea2f101880bc05c02d016000c2806202f01700b4058003061a98d4806202f00180b81805e0030168180c405e02e01680b00060c03100180b00c06202f001819954c8663c31698b0bbe5d42e99740b9e5ce2e69730b7a5b62da96b8b5a5a72d31694b3e07a03c81e0b3c59d0381670b3659a207100c8043ff1ff0ff47f83fb1fb0fd47e83f31f901c40d006703181880be05e02e817004402137),
    (177, 0x7a8274080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f627a115f8183fc1482be033d81e8057a067af3cf8af00c5760a10215d02800810c2b904f018ae01ea09d0315b83d0138067ad3cf0ad80cf5879d15a81824456604091159010244e6c2b1033ba1db0e8e741158028498d2c0ff07c8290e802af073b99dace8c73f157029dc8ed474539f0ab414ede6930431cf45580a106)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot2 : Rows := ([(56, 0x3867b03d0018708f5e79f030e08284083800a00204306fc13c061be04e83d40c37a09c07a0186f0f5a79e030dd9eb0f3a067ab3ce010244374040910dc810244e6c1b8030db9dd0ed87413a3828498d2c0ff07c9d0036c0a4070da9dcced673f3a30286d0ee476a39f1d1414ede6930431cf43660a1063b81db8ec86920431cf03640a0083b31a44e761b104e83d418ece7650779a40e741b004e03d02035e7533a81ce4e880a1ae3a91d3ce70743053a89d38e6e742042e10096e804b72025b2012d88086b49e8041ab2778106a89dc044ea0127480939c0434c4dc020d2936c089b4021a126813340c3404cf2660193389960419f26092f89704bb050cf130097a4b725d0292fc9784b625c8225888ba0f207802541340f100a841ec8f4e42c3d3021c856090049804c24f5c7a52151e9010642904782480241277b3bd107cef241e0448228022107780921ddceec0f23a69d3083a41c3a5906c10e08004101f0110010113b11d84ebc75d3a51d248344193a4106010607f04082140f608400788974480007903c01c80ca06903a800824b903f703801b80c8066037800820b4e5a61fb16940bc3f5031018c0041259f03d01e40f059e2ce81c0b3859b1fa0fccb343f202f01700ba05f0010909fc4fc26813e80684ce01c00e8409f04f627a13c89e04ee27613a89d04e427113309944e601a00c099003201b13),
    (16, 0x8390640420d0520108310620420b4180103d441409d03104a0840841081c02103a06c0902e028160140a0088150120420440401201c0438a7b13d08183fc3880a403)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot3 : Rows := ([] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot4 : Rows := ([(48, 0x282a9854b69b20453429954c0111282031818a06a5e52d26c410a04a5d52ca6c0114b811228083002140aa5852b0344a000bd05083a95d4aa0d127f82f0192a094e05382989fc0a9524a7a53414e0a627e8312d0d74046ae013568092c4d54046a9012581aa00895e6a7023530092b0daa6d335f9a7014da86d235f1a6c109566cd3651a68109546cc3649a6410d966c834c0197a804bd2021ac0f4010770043b6021a90ec01075c043501d6020d38754083a8021a410188043da1ca0510108003d81c9040d187ec3f01c8040d107e83ee1c7040fc87d838c068fa0660d9018611908a046021a05109465039819433005b03a81d20e40700014291920c919782d41d00e3073837c00a1211c53c8464230a7653aa31918a32c195a31019032a05903741b20dc0280903ad4e80ea07483a01ce0e6539a9c91868c21948ca11820c719382c41b60da0028a04714cc11908c29514a68b745b0c746388b318c82b81aa0d302788292c22ca64529294516a8b418d8c6916431805683501ac0d20270803ad49c0ea07483a01cea4d52622c516031718b22bc62a0ac068033c00a24a4a524a92148ea46522a9114868ae4568c506268ac0670c481560cd026891650b265922c89640b1e58e2c69630b1658a2c495d0ae62e71730158ae42e502981680b22c5882c39618b0a5842c19608b025712b80b905c656f17101480b005711),
    (9, 0xa96a1a022a5283008a92a03022a4280808a8ea01024e280a6f0053760250653c29dd46a9b605)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot5 : Rows := ([(88, 0x91644c22001800000000000122488c43b03244111487406000043821b10cc8620843921b90d48644300500000000000016f8b745b02d6041708b785b82d716a82800000000000000000000000000000000000000000000000080c4021ed0e50644143f61f80e4063c103f41f70e386381000000000000000000000000019811908a00f023010d0618384714f211908c29d94ea8c6462a31065832b19503201ba03906c83701642411c5330464230a54529a2dd16c8b318e8c706320d501b834c15c20a4b08b29914a4a5145aa2d116431b18d0c601a803606b034815a20a4a524a92148ea46522a9114868ae456a2b062831318903380680cd055891b84da86d23659b20d7c6a234e9a6cd303bb1dc06112c89244421f90f409604a024812008e04600206123091444d225112088644121f10f009604a024812008e04600208012c094049024011c08c00407223910809604a024812008e04600204801009004a03025811c0920604b024011c0080804b00201180c41e20210007e43ec1ec0e8072c3921c60c806343160eae4571a9d01cca73539293949aa4c4dfa6e136e8dd46a234d1a48d1466232d1908c7461a3091828b145822bcf967ca1a18ce867233819b8cc866232e1968ca465032718b8c5862a0de06d83681a00cf06382d01660b105600e006a0ea07483a01d60e73e),
    (195, 0x29e14eea354db0f38154c2a5b4d90f34114d0a65530044418c3cc0652f29693623cb0452ea9653603ca0452e044879210a06002a9614ac0d11e402f41420ea5752a834478e0bc064a8253814e0a61e302a54929e94d053829878a0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d53699afcd383bc053669b28d343ba043661b24d323b904)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot6 : Rows := ([(8, 0x76c07c9daced47503a792f897a74e04192f010c02d00d021c3ce8e0a43a31d141420a004e8270e8874325d92e8e8408125c800c032082123a09d00e7e73e39e9cf0e7673a39c9ce09704b739b81fc96c02c00c02004858e2c614f8a7858602514d838b345982cb1650b245842c114d0a64580298015060ad0050295014820ac055e2ae1568ab05562aa1548aa054e2941498a9804a29200b0098444c626213089804be25e12e89704b625a12c89604ae25612a89504a6252128894049e24e126893049624a124892048e2461228910486242120890047e23e11e88f047623a11c88e046e23611a88d046623211888c045e22e11688b045622a11488a044e2261128890446222110888043e21e10e887043621a10c886042e21610a8850426212108884041e20e106883041620a104882040e206102881040620210088003fe1fe0fe87f03f61fa0fc87e03ee1f60fa87d03e61f20f887c03de1ee0f687b03d61ea0f487a03ce1e60f287903c61e20f087803be1de0ee87703b61da0ec87603ae1d60ea87503a61d20e8874039e1ce0e687303961ca0e4872038e1c60db86d836a1b40d986c83621b00d786b835a1ac0d586a83521a80d3869834a1a40d1868833e19e0ce867033619a0cc866032e1960ca86503261920c8864031e18e0c6803401801500a004001e00ece),
    (89, 0x1e449940478e263811e3498c0400007783b1011ddcebc047763ae811d34e940474c3a4811d2ce900400000000000000000000000000000000000000000000000000000000004600122f809178048ba02000041d20d0110708320441b20c010f40047a23cf021640a800858a29d021620a70080000ee076717d09ed57c7612a80490216bcacc5659dbcecc55e2ae8be44f4abb042953424c1aaca5649db8eca55c2ad8be04f2aba04295302d55008429a83f81154a0ee29903fc1fa0aaac55594e4a70aa404214c41d52408328f83e01151e0ed28e03e41ee0aa9654a948ca44a8e041946c1c1e8a8907614581ea0f3065b8adad6d4a885439d90a2a51417a89d950c51307783c8396cc0ff5b2ad901eaa855421448a22a8328803c4316c60f95b12d85504a81287943950050d07805a9f94fa50b28529e810a5070756eab70eb275856d9d5cea80e81804093ac1460881504c93a01480a20540e206c9de4ee40a02049ce0e0a1050203c1304e204f83027101409726e82741360c83205220c506009d404a0209b84db4039368134187bf3df13609ae7bb03f93501cf8a7c43e19f08f827ba3dc934c9a47b8268825430f56092267024c10f3808f265824010f2078f2649320f184c5063cb1e54f287933c91e2cf144c42618234f124c20c3ba03fcee677207a83d0ea67522609300ea208425f80b803608810),
    (228, 0x56b95a4095ac5680200000000000000000000000000000000566957c08000000000000000000000159055a0256395640958c55802562955c095885560256195540958455402560954c095805520255f95440957a54f0255e15380800000000000000000000000000000000000000000000000156253e02000000000055514dc095525360255394d00954c53302000000000000000054d94a008000000015285210254994800952251e0254814740800016dc02b6d015b600ada4056d002b670153f9430ec606a7c3b014240d4f675f28401802d2d690b3403000000000000005701d700966602b32015a52cc409692b300259780ad1d65c04b2d015a32cb009684b3f59581ad0567cb2a0359480ad016500400000000adf3ad812b78eb40400b0f0158700ac35616b0a0358480ac3161004b04580abf00d60cb035802bec115f402b0257c8100000000000000001d5804eaa02a7853ba9c546a9b62830f381c00014d602a370151c28d80938e9c44df01a72538c9c34de8226f00538a9bb0200000000000000000000000000000000000000000000000000000000004b280a590052c60296201000000000041093d00800000000010344ed0240c93b00902e4ea0240b13a408000000000000000000000000f804d9023de935808f784d502)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot7 : Rows := ([(41, 0x41c1c50c381883438800d03106070c2fe0620b0e105f80c1421c100681828038000c0310503d413a1be0068283d01381bd00602082040a1bc0bb82082440e2040dd85d8143561a60d085bc1035a1aa0d286802dc0abea5e500281e60f1049830278126090014804c0120f0074b825bc8d646a07801c80dc2b90df802413c16a7e53ea9e8a1650a28383b0130097049023c0da02800900203d6a4b5003680201d80920604c024811e06d01400480100e87a42b2154fc27e004f802c13609a0480520b505682a3e79f38130069004025c11e140f304a026c00e09505076025012e0650038283cc0fc09f04d824c120029009802c241d809804b824811e028009002020c8663c3241900c7e5fa2fc81d4014071037818c30c6c62f31717d8bea06803181880e4022037000830b7a5b62da96b8b5a5c22dd16e4b645b103401a4006067033018840b585ab2d516a4b50071034019c0ca007032058d4c6a40f103a81bc0140310178403c005e072037000c0120c03104a81940c80070018303cc13e09b01500a4141d809804b80900500a2a51520a8c5442a103881a00ce02401180882c52028f07881d40de02000e8383c003e01d00e01c80dc017071420a0c504281140026803e06903300780381602004a807c03c06503203008005401f00f009004601707079827c13600b00a804c181d809804b81b401001206),
    (90, 0x1f080412802094013e083d413a060f404e011efcf74047c03df1ee40cf7a7bc3dd9ee0101222b10dc019b8004dbe026de0136e80828404140026dc07a82740c1e809c0236d1b5c08db66d936b0199bcc5404655316969cc9e627053161938c4c065df2e81738b4c5d92e5031734bb05c9032ea174cb9e5cc2d29744b900e53928914609a00853e29c1444a2e4cf0529a14cca6251028b133818a4650f022941488a1c0651e28e946ca1a084ef26e13909be4cd0527a13b89b64e326f1330189d44e927393689c44dd2658393609a6044d926b93480c9ac4d526a1344109664ae0225a92c895a06490238919485845f052321178088ec475237118485645d0622d11488a042a042278091548a845122710a41481c3ff1fe8fd88103f9061fe101c7f0064032010ff87f63f52000fdc1c3080200c0103c8034080f000c021bc0d445fa17b041a805e8081e4070006018c1c60430117e05cc1460017202006808030045c02db16d0b502d60a2d90b5010b3457e042cc15f010b2c57a042ca15e010284576040a015d010b241ea09d15c0203d01382b7031638b0856c062c81630b0456a082c51620b0c5802b40514f8a6852e062a014f0a6452c0829d14e0a6c53029505000003c8081e00452228e13f818a34041e4070021460a2450e27e04143008a2c51428814289f41400004e026d13589a0104d40226f13709b04d226705),
    (58, 0xb6d01628ae0cf64b68045c12d9c0930c85f24081ad996f87b1035b2add4f6006b645ba1ebc0d098020a00105081e408140078025b9a10c096c602b62015b080a5c908446d035c725c508246c0407a0270096bc0f504e81e4101e809c03c0183c81400700353f9894a18060000a7c31214240d4f662328401ad6169a7ae035a600ab80c320460856f81181d5bc04add0156e00ab6c04be8025f301005562a155167ad04558aaad508a8a3d602aa9d54caa4541aa24f560ca96541012a6d52aa8103548aa4151ca80044caa5d92d47a74b202a5a52c60497b4bd25cd2cc7a64b103257d2ae9553d2822550052b49594ab254cf480a832427a0ecf4208831423a0d0f400883042320ccf3e0881c404a04501879e05410a06d0108104059e741902e81640a201d01e80a3ce039f1404f88027c301)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot8 : Rows := ([(76, 0x53e29c14449800853429994c4a204bf0527793709764e40427a13b89b64ba2718293a89d24e726d12e49c40c47122f90740c8ec46e22e906c108a441a0222a91448300643401212009098846043ff2040fe47e8084031ff10007ee3f20517b85ec086042f40b9818b6c5a616b031668ac0085982af021658ab8085942ad021560284085560a00204f008b24554042a9011638b08550062c81630b0454e082c51620b0c5802a60500000014f8a68528062a014f0a645260829d14e0a6c5302920513c008a244ea0428b14409cc0c4da2660213789b04c80620e0db861c0c41a1b600681883036a17f0310586d02fc061b305080340c3640a00060182780120420a0d880340c36000c02104081435e17704104881c4081ae0bb0280340401802009010d5869833e16f040d686a834a19e0b70280281e2088030368020108060f104402100ea06f02f80b803600a0942b1f8413e00b04d0208190567cf04c01a40100810604681840c0006043bf9df411a08c03081800060e64832018fcbf45f903a80280de05f092db16b8b845ba2dc96c8b62068034800c0cc05d0c07881d40de00a01702827c0540260304c009004a0602a0460090046082a51520a8c5442a103400900460210907881d40de01b041418a0413401f03481980320e02a00f80900460160504f802c02a0100404c000801000f0400a823000c00204),
    (31, 0x16d0777025b31dd0096ca773025b21dc808ebc02aac5429d4c0d562aab5421d481154eaa65522a0cea20a007d301004bb2590e9a0697b4b9a588e96089573a50125692ac748030044e80a0c8e8e84f034189d1908e068303a2a1180d0388093a220441104281b4041d0d0200a81740b205100e74240783001e1404f0e78402043820c0bc02d00d02993cc4e59e032e81764b9459c042ea173cba25c82cd0294e4a244c103)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot9 : Rows := ([(19, 0xf5c7a504190a8f4809221480a0024127852121e108460878104710800cef677a20f9de411441e01380442010e74b049906c10106748049106010baa0772020197480ec401032e881d4800065d01ff973c7fc085cc0388fec0cb9006f1fb81969cb4c05e1fb16940c63f50110008240bc59a0318fc81051226d14409b01050a0201348189fc4fc01a13409f403a26700b8400684e601d132020ed47683b31d90ec47603af1d70eb47583ab1d50ea47503a71d30e947483a31d10e8474039f1cf0e7473839b1cd0e647303971cb0e547283931c90e4472038f1c70e3471838b1c50e247103871c30e147083831c10e0470037f1bf0df46f837b1bd0de46ee3761ba8dd06e63721b88dc06de36e1b68db06d636a1b48da06ce3661b28d906c63621b08d806be35e1ae8d706b635a1ac8d606ae3561aa8d5069e34e1a68d3069634a1a48d2068e3461a28d106863421a08d0067e33e19e8cf067633a19c8ce066e33619a8cd06663321988cc065e32e1968cb065632a1948ca064e3261928c906463221908c8063e31e18e8c7063631a18c8c6062e31618a8c506263121888c4061e30e1868c3061630a1848c2060c3051820c0c6042ff17f0bf45f802d1780bbc5dc2ed1760bac5d42e91740b9c5cc2e51720b8c5c42e116f8b785ba2dc16d8b605ae2d616a8b505a22d01678b3801a00c00480c005e02bd7),
    (206, 0x533299149ca494a8961c8800ea5f52801293c0400014a8a52526a91129858221d83a94d4a2a4c521a52cb0243a0700004ef8080000028bd44aa244ef02288d3ba04a2b51127700d4429db0251027680943e9d90250f2760093ae029d6014ea80a7500400000000000000000000000000000141ea09504274c1140e9d2025032744093a0029ff4fd27e539e089f84e70127dd39a049cc014fb272c093940200007a90100000000004e427093829ba044e026e40937e9b8024db80a6d5368049b3014d7a6b80935a027b721781001ec404f60027af013d6809eb004f560200787213011e1884a0400000000000000000000000000000000000000000000005d720301175880a045d420181174c8040400000000000000005802bf8115f80400000000000000000000000000000000000000000000000000000000000000000000009a0024cf0126700800000000a2c4de0428a1370100000af838898207f91f4152f80fe23b81a5e41fa474034bc11cc5761c14ba91c0192ee47215d07012e846f064bb11c52e646e044b802188d62b90dfa5bc8d40e2b80df25a01ea4630515b86f52ce0f423102a5981e6461034b103c48ba06958077114c0d2ae4524ab1144112a60ec227019ea8f50047b62171ed485a087b23d3821c8587a604990ac05201309),
    (118, 0x3335998cc9583a9bd4789902cc122c240001862c2f616ab914daa3a4c7165891212c3061730b15c6a6c51ca634b2a48809004c6121c09316486024c5121409312484024c4120c0930e482024c312040930a480024c211fc0930647e024c091f00930047b024bf91e8092fc479024be91e0092f6476024bd11d4080000000000000000000000000000000000012e446d024b891b00800000000000000000000000000000000000000012b6456024ad1154092b2454020000000000)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot10 : Rows := ([(36, 0x7543a91d40e6c7143891a18c986222f0170858b80047103861c20ce864a3101778b7c2070e3851c18ce464830f1770b78207043811bf0df06f43381918c385da2dd0a1c00dfc6fa37b1bc8cdc64430d1760b70285b6022da0116c808c7463631718a0b905ac0c31c18d0c586262e316a830bf45a8042d301169008a104e004283137810a084dc0426d011360089ac044d4022690113f89a0084ce0226601132808990042da0216c010b58085a805918c8b6453225910c8743521a4dc86e33711b84424211108083c19686602584281b005b08404241bc32a5f528293d4c2a5e52ea0150086cd3661b2c3f61fa0fca98019c7ff02401601a80d506803445d4b6a5a52ca00d0046ca3649b203f01f70fb04442147fe02383340ae0d2069833c5121a90c485a429212907483241520890348124052008ff47e23ed1f28f847aa3d11e68f2468233d1988cb45da2e914c8a52bc15dd2108fe47ea3e91ee8f6478a3c11de8ee476a3b11d68ea46723351948c9464231d1888c145ca2e11668b2457a2b11488a32bb15d4ae456f022a18ddc6ec3751ba0dcc6e23701b78db86da36c1b58da86d23661b28d8c6c435f1af0d746b833619a8cc86623211900c306162eb1750dc86d03671b20d846c035b1ad0d646b03571ab0d546a83341998cc065e32e1968ca864e31f18f0c646303151890c286122e91740b945c402b43),
    (102, 0x1184048c00245f0122f0091740505e45c02417116c0905a45a0222c809160048ae0282c22b0120ac8aa0482a22a01114c048a4024510122800913c0489c02107525162088211c08b03ac1d00ca66532293949258722003a9a14b8a5806b2920b0c43f07504295c1aca472c290f81d20ca65089295948c58421e84641d010a55522960c8781180738329514a4a4d5222004b0443b07529a945498a4340016048740e93f49f24f526091f48f23751808ab2be90e42d23a91b48ca35117e8aa2be10e02123891a48c234d17c8a92bd90dc2122e916489a44521e8d245ea2a0af44360a48aa45122491048723451788a72bc90d428868028b745aa2c515c5712188322d91688b045695c08600c7b42178110b80485a027b22160110ac04f5c42a02214809e8c85004780213811dfc84c0477e21281109004846024220121080908004ef641f0220f009074048380241b0120d00906404830025c620b8110580482a025c120a01170082604412012df904408b7c410022078096f481c0440d0120600902c04814024090120400901c04b70406022db901408808025b62018116d48040440101200008ffc047fc023fd011fe008fec047f4023f9011fc008fdc04b4e3f6021fa808fd0047e6023f2012821404a0004f027001409a0440827f813c09c005026810c187983c91e400dc06c03501a00c82078e03701b00d406803206),
    (70, 0x44a929c091284a6024499294091244a402448928c091204a20244792840911c4a002446927c0893c0249d0124e00a2149360488424d012208932044980124b80a1f892c0487d24a811250050f84930243d9248089220287a24801123c0491c0248d01083a9c147a599246047022c0eb08435b335998cc9583a9bd4785982458484498eea6e51d965c9141180738430c585ec2d57229b54748682cb122425860c2e6162b8d4d8a3943396549101286524381219090c04863242812188908048612418121809040485f2408121789000485d23f8121708fc0447d0142d91f0090b447b0242c91e8090b04790242b91e0088ee0285623b0121548ea04474012398091c8048e202470012378091b80508446d0242091b0088d60246a012348091a0048ce0246601232809190048c60246201)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot11 : Rows := ([(28, 0xe147063391920c145dc2de071bf0df06703231820bb45ba37a081be8dec66e3221818bb05b8379081ae8d986be3321908bac186b83651af0cc46402ea061ad0d6465c31f174828d586aa32d18f0ba06a80c23811387a03581990512808f446421b0ee06601847823110d076c32e0a22f10b876035219611d8308b842c1d70ca88e81445a2150eb06a03280a22c10a075434e19305115884c3a81920410188043941a40c88288084001c90c80233f187ec3e496a4b11f43981cb8d900a20c301e046023210d08a083229910c8743521a50cc6e33711b8442221010782a009610a06f016c2120d80840a2c85634b1d5752ba51b48d94650d0067e33005b00ec1d20e007203a81cc0d7135882b995ca8d646aa32467833b197801416a03a07383a01be0e31053ca9d94ea0d9463231518832c1958ca80a00b201c83701ba1ea74539a9c91868c24608ca4650327073001416203806d036c3d3e69f14f81a90d466a20e907443a004b06002d00aa0bf05802f8413d29e34f11a7cd3c69d0e687303960b302a02ec15e0bd05e02e8172225892ca164cb245912c8163cb1a58c2ba15ccae42e71730b94b1c05301981640b428442226913089644a224912088c44521990c85b02d7223810808200402481284c7d63e41f18f607ae3e71f00f7c7b83db1678b3833619a02100f8082004021811007e04016),
    (42, 0x337995ca1a2a58f58159b0ca050615287aa0ace366ab2614065491ea03335192ea022a40f4c15a0ccd364b2804a8e3d2065382644b3248c04666332560ea6f4c821acb3048b0863ba9b931e59724502b0bd85aae4536a6390d05962448430b9858ae353626350ce595244042c316049c51e8822cbd61eb0957d26f07a00cb0e5842be53763cf0553c29dd36c5061e702a7d940c9f74dfa6d4b000c9cb4e8a7353709b42bf8327293a09cc4dba6ccafc0c91e498247d1ba8c045115f48721091b48ca35117e8a12be10e01d234918469a2f914057b21b83a44d2228d245ea27caf44364878424492208d145e2278af24354870423cd1f88f546622ecaf00c8f247da3d11968ba2bb8323c11de8c845c95d8151d88eb463a2e0aea8ea063eb9f54fba7d93e59f24adc0e7ee3eb1f50fb87d83e51f20ada1070a37c9ae89683c4053911c3ce086ed3570f0c18e1c7033761ab47840a7013749aa89623c1386831c00dd06a91e01c3014dfe6e735412c077e0a6fe3731a9c95e3be0537e9b94d4c3bd0436a9b4cd384ac1de029b50da469b1dd821808bfc5ea1db821804bfa5e91db020e2473638a1a18c986102f0170840e1870833a1928c185de2df07)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot12 : Rows := ([(55, 0xb0957d28dd3783d0052c41104094cca4e2c3910010b0c43f022c290f808b0843d022c190f0094a8a4d2c110ec114a6a4c2c090e81140c9bf2c001a74537057f034e826dcafc0693046e95f48720891b46a15f08700891a46995ec86e0891346915e886c0891246895e486a088fc46615e00d1f68cb2bb81a3c119057603476231caea068b745895c4862088b645815c0860088b345795bc0cfba7cb2b7019f70f9456d033821bb4d8c6ae1e1829c04dd26d83621aa89623c1073801ba0d866a91e0029818c045fe2f717a876e0c39b1a18bc05c20838619d0bbc5be0838519c8bb85bc0837e19c0bb45ba0837d19b8bb05b8083661990bac0c6ca331175018d6865c2e9031ab0cb45d00631d18b8b905ac0831c18b0b8c5aa0831918a8b880c46421b0fa07703300a22f10b88183e41d80d486581c45c2160f8875c32a0ac883719b8442220f02583780b61090958eaba95d28da46ca32868033f19803a81d20e605b00ec1c80e006508a9781a86cd36587ec3f204806801601aa14a5a0691b28d901f80fb011c19e0570698527c4d486a20e907400080b402a82fc253c669f34e87343960040598150176120ad4d89a68d301c80e30010158052057050138a064ab0d1810007e005027840f907b03e71f00f7c7b83db1678b3833604001f80f40820440218014084240361e58ee877018f0c680d406403709),
    (5, 0x2cc923009998b072cc122c10b2e48a02617ab90b2c489046172b8cb2a48804)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot13 : Rows := ([(49, 0x12d80496a024b301259009c64e3070d3809ba4d9e6c43550f04962146e036f12b80cdba4ad0236a9b4cd7e69c1de12b018d2e695254819a50950045922c801680b205602980cc1cb285912c781680b205602980cc20b1c05a02c81580a603306225912409404902300100880e44d2251120094049023001008610447025012408c004020830a945400429f0114f008a9053a042a314e010a6c0459a2cb14d018b28532042980114b808a580452a022b01570a500c55a293021490086b404356021aa01123891847622f10b87f43e41d80cb06a42841c20c0d301882c34a0420310087b43941910d203068404340021b70da867c0c36819e020b88085c0042de0216e0153ca9d94ea8c6462a310be232c1958ca823811908c17c00a00c801c83741b80b2143939c98e4a7243919c88e4272038f9c78e3a71c38d9c3ce1c7053821c0cdde6ee3769bb0da06c63629ac0d5e6ae3568f0c78471a38b9c58e227103861c08e006fd3759ba8dd06e53709b50da46ce3659b20d866c035f1ab0d566a93531a88d3a69b34c0f0077a3bb1dc0131084aa25412989484a2250127893849a24c125892849223d11e08cc46423110e887043621a0ff07d03e61de0ee87703b61980cb892048a24411f88f847423011708ac43221810b084c41e20210007f03f21f60f887b83d81da0ec875c3a81d00e5872438c1950c9064031a00e42),
    (143, 0x1990aa4046632a881154004cc454f02330953808a9a0254c01326951808a8a0254401325950c08a840264a2a0811924a800453f0132414f808a7a0253c0129d8094e804a72025380132114dc08c825360229a809900a680463f2998114c804a620263b2980114bc04a5c026392968114b004c7052b0231b94a808a520263629401149c04a4c025250129200948c04a44026312908118c0a400451f01317947808c5c51d0228e00946c04a34025190128c00945c04a2c02b715b594540d6d45140228980ad996ca512035b2144408a2002b635b1143c0d6c250e02286809d8cc4a50c0328580942804ec0624284819d7cc465080328380a9e14eea354db17c879c5060706b01381a80d205680d818b8e4fc0227d8093e804b8a4f90227c0097109ee045c327b0113d404b844f4022798093c8049e2024f0012778093b804b784ed022dd93b0089d6025ba2750116e49d2044e801273809398049ca024e401271809388049c2024e00126f809378049ba0283241893700d0604db0226d0096b09b2044d80126b8096ac9ac045aa26a81135004f8a7c3269819f089a4044d10126800933c0499c024cd0126600932c04b484ca0226480932004b464c7022d113180898a027963ca13100cf264c302261009dd0ee64c1033b913000897e0276c3b592f80ced44bd0225e009d1ce8c4bb033a292e8089720274139f92e00ce7c4b702),
    (26, 0x34695b008d1856b0234595a808d145690234495a008cfa567022b300959404cf6564022b18099e8ac4046792b081158004cf055f022af00957404ab80255b01336156808cd655902335156008cd255702334155808cce55502333155008cca55302)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot14 : Rows := ([(29, 0x46e1ff0111947fa467032320ff08cc064611fd91880c8583f6022158fd40883a3f40220e0fcc088363f2025fbaf757b8aae556aa94a7653a29903fc0ec0fd0c5d42e4171ea9854baa3ca4a52428e03e40e60f70c5be2dd56e8b7a5bc2a2d514a8928c145ca2c0f407a81c41e61e887436a1b103c81d40a93c49e04e805201a81441884f423a11902281040793909c64e205001a013e1883941ba0ed068833406202d0144df26f137413809d033826c3cf627b03d79eb4f587ab268133c99c0f4031824c30f427a03cf9e78f3a79c266933099609c031024030ecc76e17c09e4eca07802f81780ba05c010859dd0ee67723a99d48ea24c126012fc05c01b07a017c1101c76c3b59da8ea074f3a7021897c4bd25e00b403405e043871d1ce8c7453a21d0ce840a025d92e897200300c82700ba0820f3a09d00e7e73e39d9ce4e7073739e12e096e4b60160060e7405c040089a48d2e69634a9a50d2268f34712a49502f11389a400f81c07933819bccda6503279938bb45d92ec174481240820390000ea07203481940c202403c0b0afc57c2bd15e0ae056c2b515a0a5c52c29515b80880521c2ab1580abc55c2ad1550aa054e2a614a0a4c524016154808404c201c50e2070c3841be0de06ec3421a00de8008026181b200606dc36c1b50da06c435e1ae0cf867836000200807061c2fe17e0bb85d82de16e006803000400b0b),
    (76, 0x2facc8804bfe5fa2fa8c8608bcb31e812f28c7804ba65cf98d00d73a632025c198b570a06b823162e100d59aab154da084f8079136d8b2041212aca5562a590387bf3c81b6858e20809564aaad52a81b3df1e3cdb22c610384aaf554ea9140b9ef4f1c2c50755e2a995208163de1e345880eaba5522a390287bb3c60b0c1d34099a2f201a65cbc2049a54cfa654bbe089942ef01264cbba049922ee0125f4bac0497b2ea0125e8ba6049792e90125d8ba0049732e78125a8b9c96c034b497352d6069662e6259c0d10a87d2e001a1ecb7c0488e44221e8b7a088572db812158b6c048552da811f88b5e047e12d7011f80b5a047b22d3811e9cb4c047a62d281001de0b3e0477017d09ec24876703d0300001ddcb3c047762ce811d6c04eb875a023ac9d60eae0674d2ce011d30b360474b2cd0119e0c906362e116b0b482a5073311900c5e5ba2d5968c5480e66131f98b8b725aa2d10a8c1cc1060a2fd17d8b645a92d08a8820c3260730497e4bea5b12d416805421255f29f14a09e84d926512d45401ad092ae14e4a464ef26c132496629f0d584956ca70522277135c9904b214f06a824a9e53428f13a89ac4c714e839538a6651d274935498c29c072a614c4a364e726a13145360e49b24a904c0c92441002250126892040e0424790340891c40c02246902c088f04050223b100c088ea4020223a1004088e23ff02),
    (10, 0xd8834201360d71067f036c119f8098b8c5632d01b14ccae04c6162db144caa08c5032a01313cca604c4e329012fd57da64603)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot15 : Rows := ([(17, 0x3815c08e036c4b6216ba98642f9fa8eea6853421205ba6d876c12db56b684c3bc1dc4ec468333f19bcc5459f17d89f03083cc06602b005800bcf5fe83c411008403a81bc0be02e00d80281fe20bf55e6afd01fc0f104402100ee075037817c05c01b005072fcd7e4bf15f82fbd7dcbed5f62fad7d2be85e52fa80140fe07883f411024b705b8adad6d4a88543aa18a2a514289adbc14076417a89d80180f2038092d416a8b535a903f80ee06d00403b810814894449a24512086042e1facfce88d04d020810206903301740320a100182904d10a85a42c9f94fc8884051826810408103581a40cc05d00c828000622883441220510087f43f21f50f887b43ca1e10ac8553f09f810f409f005828c1340a20410b20bd05c82b4151f3cf9c82d05182600d606900402641021c7993cd03fc1fc0fd04683b80ee076030818000c1877f3bf1df4ef8780052028c14408d04c82300d606a03081800062063c3269930c9664a3249920c8e6463229910c8464132018fcbf85fb2fd17e4c8607500501dc0de07602f8d16d8b6a5ae2d6971cb8c5c52e2170cb845c12e016fcb7c5bc2dd96e8b725b42d996c8b625bd03401a400606b03301a80ba3c3521a983fc1fc0fd07883b80ee07603a81bc01402e0d1478a401fe0fe07e83c41dc07703b01d40de01b0c1418a0850228014202901460a204d026403e06b03501a40cc01910),
    (61, 0x8039e01fc0b802c00c031b7c0fc0469603e1a4c0f62f21390301f0d2407b17889c414cb665a32a9964ca664f313967820cb065732b1948c9c6262ce839740bca5e42ef978cbba5d92e5167024bc45e12f01770bb05c92cd839750ba65cf2ea9748ba25c82cd041514a7a045462a214f00ca8654229d94e4a244c1062a09500a7e53e29d14e0a224c00829b94d8a6a53429994c8a6251025f8493ec9e64e60327e13e89e44e50427c93e09e24ef26e12ec9c80e4f727b13d49e84f0277136c9744e30927693b09d64ea27493a09ce4da25c93882894c4a5239927c93a0a4a325112700c93647224d0180125892a471248125091c45f20e84124c92449124691788380c48223f11c08fa0847b23d11bc0c8ec47523711dc8e845d20d8391708a445a22c1068148b645720c8191548a845122990601484842702002131094846064142098ffc81c41220610207f23f409208904081e40b2038fe07e60e4032010ff88084012000fdc7e41037817b85ec0c5ec17a021810c1c5e81730417985c8085b62e016985ac105a416a0216600a8046062bb1598af80c5742b202157809855802501080581804c2ab012808402c0a29113c0109dc0451228c13a8189d00451628a14409cc104da270133018994044de26e13609901041a0150010034103821ba0e20034103801b90060186d80201b3007800801a0c0100d9003c00400c05),
    (70, 0x18aec56628b15589eb683bb83b1518a6c526272d9ceec0cc0d5fe01301d804bfb035fd00b0317f204c0b5fc013029812bf75b31dd01400017ecbd15ff81af417fc04be65ef812f9d7cabde035f22f8d7bab653b982af897c2be05ee2d90ee40c8433b6812db8c5604b725b618a40c24c079025ad2d616ac75e045acad54eba06ab8558012ae556eaaf0355b2ad555caac5429d4c19568ab35592ac555aaab5421d4821554aa95542a9d54caa55522a0cea2129ab4d525e13489a2054d4269d342069a04bba67c0c0133699a4bb26553329934b21d34213309974cb26492c674c064c3a60d2ea982044c025fd2e80697b4bd25cd2f89794b11d2c1d2c29574afa574e940a9604ae1d240d2b49594ab2560e900a89a44621500d12a892445a14c111148520244ca2250a20689844421400d12e896443a0c8e8e84f064311fb509c068613f621340d10c85e3f4a23d0960a85d3f4223909408876437a1240d0ee8754372120110e8873436a0c4e8c8470643921c50e086c4181d1508c0e828410204c0d05282740fa0481104c82540f207101274440883a091046822410a0750368083a1a0402503481940c205d02c81540a201ce8480f0a3e202540c80679b01003ca82340c0067853c401001e1cf0c784033b81d845f427b09201e81824c76f0428be44f4079063b702145f027903c029d0010073d03f817005801807),
    (9, 0x37b00401c0c02dd46c1ad70cfe08c68633b1818bc08c64631b1740d8b8c5b02)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot16 : Rows := ([(18, 0x13809ac4d02660413709bc4d226713202871037c01300906e80220020068406f40260120dc804400400c07009804837001100100241836c1b1008003c00400d060d8004001e00200602b1a58d0c6763131858c0c5c62db15d8acc515ad2d60f5479b32d9968caa378148b1798aac4f5c3ae15706b685ab2d34f647ae3d19e60ef67773af1964ca664f316989cb4e59e1a88bf45ee28e13f89e02f664894449a24512088d432218d0b87eb430026812008f044820810206903301880ba01c00c800c14809d19442a2110b68593f2828d0b409a048023c11208204081ac0d20660310174038019001827059106882440a2010fe87e43ea1f10f687a43ca1e10b085742a9f850ac00b0518268144082048026c610827d2052028c14484204d026412008f044820810206b03501a40cc06202e807003200316417a0b905a82c4151f3c14682b03581a4010099040823c12e1e7b3052028c1447b404e827013609504c825c11608003f81ac0d406503381900b801e00c000c5cefa7803bf02901460a23bf823413206b03501840c0003044822c40ed076c3b59da8ea074f3a712f897a4bc07c9da4e6c01a04180b410e05e122d7171cb8c5c52e2170cb845c12e016fcb7c5bd2de16ecb745b92dc16dcb6a5b42d996c8b625b6034800c0d606603501740c4067201408a105040a4051828850609a04c81ac0d4069033006403801e10),
    (50, 0x413209503c81c4062024f3c74408412208d04482140ea06d0168083ce9d0c2903481940c205d02c81540a202900e79c3a105801edc04f107833bd019e18f0e7813bc821dd4ef07622cf8bec4f80c7673b08be84f612403d030498ecc08517c89e80f20c7650428be04f2078053bb1d74b3a2f613b8283bc5ea27607901c014e8073b04001fc0b802c00c039ce810007f02e00b00300c69634881f00f62f2139031a400f807b17889c414bca5e42ef978cbba5d92e71728b4c59c0a2eb9758ba65d42ea9748ba25cc2e41694b34164fb27993840c9f84fa2791380109f24f827893bc9be4dc26692ec209ee4f627a93d09e04ee26f136c9984ba0a27693b09d64ea27493a09ce4dd26d132c972164a6252927c93a4690524d92688ce0649624a924092848e232917c85841d0924312148fc47d241118c188f847a23d9188108f247823a91dc8e8476230917485641b0a0023611b4088b845a22c114085441a0622b11508aa45322710a48300e428010021780909c84441f03212909884041e0420a104c81c41220610207fa3f91fb0fd02880c405201100c8084012000fec7ee3f51f9058c1c6022fc17a05cc145c02da16a0b4c2d60a2be15c00a40502b3013808802e102b701480a0564027011005c1c052028158809c044017061578aa804c025010805818552026012808402c0a28c14389f84ea0828a1458a144fa27305),
    (43, 0x18f0c180200659008030480400018cc0200c26015c32e11704b4c3cb98b06a028d084d5a6a93489a24b702a68133e96c034cda66932a9994c9a5a92c87a73a684a62d3149834c1261d2d00c9814bfa6012ce0897e4bea5e92f89794bda5992c47a63a5850025c52e4049614afa5752aa7a53a503256d2b295a4ac254cf48748073d100a2691188400344aa24911686541f82a22907c04899444a0f40d13088841e01a25d12c88741da0c8f427470741d1fb50c4068393f621840cfd485f02447a2190bc83804447217506e06876437a0d80d0ee87543720d4110e8873436a0d10627a03a303a1c90e287043620cd06079f3a28400000020a104080e03414a09d03e80d04)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot17 : Rows := ([(87, 0x3b41d6810eb0047663b21d80eac10754023a9011d400800000000e9c74439f031cf008e9874a3a11ce820e907463a01ce020e6c04007343991cc0e5c1072c3911c7018e340472a3941c80e30107263921c78e2c10714020038901001c40e1c0870c385021c20e0c08704380021c08dfc086fc37d021be0dec086f4379021a9808d3c694347031a3008d3869a3491a2820d306963481a2020d0c04006843411a00cfc1067c33d19e0cec106743390219c0cdc0865832b021948ca00864c0200325192010c8c6440431d18e010c6c6340431718b010c506260431101001880c3c0861c30d0217800800bbc5dc042ed176010b9c5cc042e4171810a40040051802289011438a1808502022841400109f8044ea27402001380089b4044d626a021340089984ca04e54729b48da44d2167e33999cace4666b331992bc859bacd966ab1d5882c1d4f2a74537a9994c8a4e524a8f1320951435a018b305932c3922c8984401f3841978c7ee2965cb2e1964bc5435200c220bc23ea84af110d28025e09f5015808bd93d4b00d7b0bd73e983a28514089c44d9e8914489f44f22742485043821b90cc8644312180f787ba3dc1ed90e486c43521a078c1860a2ff17f0c1c60230017e0bd05e61750ba05cc2e43081820c0c604242df16f0b605ae2d616a8b445a02cf1670b805b42d916a0b4c5a416d0b605ac2d42e116e8b705b600419),
    (137, 0x8b745b0122d5168048b14580122b915a048ab010045522a4091508a70244aa2490a67fc0444a2244ff6068934481fe80d09c7ed024269fb008fd60284c3f501223d0967e9034472128fd00688d3f3812214fcc047e5014421f900910487e43e1f8c110fa87b3f1019f84050f47e0023e9009f440505e82e3e8019f3c0505a7ce02003db009ecc04f4e027a5013cd00801e2004f0a027833c1011df404f0077c023bd009de0ee27622cf8bec4f80c000074d3a6011d28e920464c32399140cc8c644023218097a0bca5e2032f2178408bce5e62f197801000bbe025de2ee97700cbb65da2ec976010ba0025ce2e681172cb945c9032e31704b7e5b0042e016f8b5e065ae012de96b408b4c0259c2cd811600adc0456d012be808015f0af60457a2bc8115d0ae6045712b801129c948044a625181129494404000000004a10125000927c0493c49d24e01926c04009340249924b124c0c92a4920224c125c928491040024800923c91c48d032398091c8048e202000046b0123491a0088ce466022329190088c045f22f0191708b6040045a0122c91608ae0645201228113c080085c0242c012150080109c048480242221081107c0483a41c0220d10640882e41420881904c8200441620a904881e080040e0120690308160640a204902080e083ff011fe8ff0087f43f91fc018fd8047e83f302001da8ec475e063ae01),
    (136, 0x17b602c085ed012ffc057fc02bfd015fa80afd0057e4bee5f601afb57d604bea0100005aa2d4c096a402b0557fabf80d5fa0280552f812010053dc7fd02517a8954487f9045119fe009456a223fb81a884fec049e85101fd40d43e7f40250f1fcc093ce7f2024f31fc408fe0027ef01507a8254107df045039f780940c7dd023ee00a7fd3f49f93ed8227e0fb4049f73ec811f60053ec7d7023eb00a7213849c13e6822700f98049bf3e5811f280536a7c9023e400a6bcf8e047c6014d626a4093569a8024d5269c080000000134c029a5014d200a68d3449a1034d00080267c0533c99b4cc01a66932e0499d4ce266532c0800995014ca264d32406978014bb80a5d80400012e00296e4b68125b12d60496a4b48125952c8963034b0a58008012be0295e4aea5700d2ae029554aa0100252928c944034a180a52528404941014a4251d28a9400449f80a4f80527a020000000093c49ba4d00d2660293b49d24d92640893949c24d5262089300100497a4b925a92c04495a499246069220149524a524a92104494249d2489200448f80802478040123a91c0248da468092329180248ba4540922c91402489a4480922291002487a438091d28e447081a380051d08e7471a37c111cc8e54712378111ba02008dc46da3691b2088d846ba3591aa088d44698123491a2048c646281230d184048c0010045fa2f80917a8bc02),
    (27, 0x69833c9908b4404748391c09c8c02e82694b3b1900b3d0569433ad8feb3c72282b910058fc02e4363e81349d9d4c7c59d8234999d2c7b59d0200395da4ace863d2ce415cace55692339d8f2b380663c2f1c0801986cb765b01b2d40597ecb40265980af0c05946c9d64e01b26c05928c8f64701b2340580ec020260330040980ac0002)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot18 : Rows := ([(11, 0x31b98dac6c635b115888c3561a2bc15de86740031a820ac4362130f9866c3261830b9858aee576aba55caae353aa9c94d8a53528a931486a394c6a52cb2a58c2c0922088a43a1ef9629854bca5d402a010ffe6cd3661b2c3f61fa0fca9814bea50527833814e05806a01201aa0d01751828bd45ca25512288d3bc9dd3fa1fc143e0c34eca75416c0b505902c415c0ad05602ac0a6052002031818036a2b51128853b89db3f99fbd43c0c506183081800bf05f27613a80b805b02d41680b205882c015c0ad05602ac154055029814800840a10507a83941aa0c505a829412a08503a815408a034e9a748fba7dc50327453a004206183141880b205702fc6d4009ff4ff27f53f89fb4fd27e53f09cf4e71f64fb09f74e6a73016c0b2058814c0080c206082b417c327d73eb03193ec0c5062030c1840c14e5a7281700b705b02d41640b105702b41580ab0298148008309c94e4271d38c9c54e2270d3849c14e026f937a9bc4dda6e93727cb3e517b0bd65ea2f4a6fd3709b705b001416a0b805b82c41580b4213e49f2018c9b506283101860c2060a6d13660b805b82d816a03e05582c048f8e7c606326bc18a0c406183081829ae4d682e016e0b605a82c816205300202a850adc56d063160018a0c4061830818257f2bf02e016e0b605a814c0a405512),
    (39, 0xec476038803001d78eb87563a91c3828eb47583a8031d10e847403981c30cb063a0e39f1cf0e6c73a39c1cb8e1465631c091c88e4071e38418d828e3871a38a1c60e2c70631a07001c4808dd86ea3721ad8dc06d80c3741b98dbc6d60836a1b48da06ce3641ad0d986ca32a18c850d8c6c43611b00d646be35e18c040d746b80434a1a48d2068033c19d0ca462e103471a30d0c68a34419f8cec67232818b050cd866a3321988cd06663301978cb864e3150b1928c500864c324189818c8464031f189020c400462230f021860c2c6140630617f810c2060a2fe031778b9c5c8062f01770b985c6082eb1750ba45ca2e20516f8b605ac2cf041708b785ae2d51670287ac3ca1e20e9820784043d41e90f407903c01d80eb07483941c80a0f387983c61df0ea874438e0e1de0ee87703b61da0ec875c3a81d00e487182dd1ee8e748391dc8cd566aab551848c233951ca4e5071a12c095c4ac2487223081836a7052528f53229522cc9650b1048c226910408611608e03ac91ca8d236732f2178cb37435a018fdce5369134859f8ce56723335998cc90812cd966ab1d5882c1d4f2a74537a9994c8a4e524a8f13209512cc164cb0e48b22611007ce52c7062430e15e6868400b1bd88ec4661fb0dd86cc31617b0b55e4af15752b995c8a76539a9b54a8a52526a91147498e4a61658b1a58224491188763e025),
    (63, 0x60180af0177e04a6852e03594909502c310fc1d4100d6523a53cb0a43e074832994224a464a7161087a11907404291529a58321e04601ce0c009df0151a28b54549f50451480a8cd4509f40351380a8c9462a2c51327cd3640c7f551027680cfe49d7023f8a7580943aa1750a27c81142602a1c50da86942ca1250127c536c9b10950ca86142aa11500a7c13600e00009464a2a4740c012889434a024f92380a9424a0a4f40d26e93649aa4b52368c645b83a4d126693049924c525891a462a2d82524c925492246516a0a923491247d24292048c22d01c0123c0290c485a4211e29064810324292129054808224011fe8fe47ea3e91e08fc47da311166148f947c23dd1ec8ef47aa3d1164108f34790123911c68e246d23591a88c34588423851c08dd46fa3791b28d5469a309160148d0467a3311968ce466a3291928c8460a2bc2d17e8ae0246022f915a068bb45d22e5158088aa01455a2a40914c8a545201a285138048a2450226c0cd7a6b735a1a9410d66026bc35d9ae8d6c6b23551aa0d4869c34d051ae4d706b53589a9cd46699073581abcd5c6ad3561aacd526a63511a6cd301657c2ba15c40cafa57b2b995c010af05772bb15c8ade0a504280813c09c00502693f80881004f027001409a4fd0218310e08664311ee0210e486e4322180f6c147983c901b80d806a0341e300c82006e03601a80d078a03206),
    (25, 0xedc6af34d19eab4839909801da62cf35a281b095a60cf25a2023a05a5ecf15a1823a4dab0d2b6772cfce5825a077493a45aaed2a676acf8e56259086113a09a52cec59e82b915a50ceb610acf01583e02e4360f01349d9d4c1d59d8234999d2c1c59d02395da4ace860d2ce415caae56692339d832b380660c2f1c08224a6e51da63cb2e48a08c039c218ecc75639313587aaf80662630f15ee06c4b61dabd80d8e8c4a61d2bd4118e2c73624b0e55e80ac66015e980af4981004c0401)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot19 : Rows := ([(29, 0x1780bb05cc2e3041758ba85d02e5171028b745b02d6167820b845b82d716a8b381444802229113888c42e21510087e01c44c22210a07dc1043a21b10d086442c21310007d8203ca1cf020f507a03c81d80eb07283901cd080f3878c3aa1c70e60287783b81db0ed075c3a81c90e3072c25a14d095329c54e28711121890847ea5652302f529c5902c2112487a04408c83a05022210d070037c1b80da069834819e0cd05301640ae04902380fc41944ca064fb26993003f086843c1b80d30a649b2441c00dc06d016409203f086034829608b02580abf15f4af930017f8bfa0e001f837c1c40da06787843c21a10c071035c1be03e06684043c19810c07103281920c8063815808c03d0b063287d3b29d53fa1fc01860b605a82c81620ae05682b015605302902f400826a0e506282d40aa0350327453a07dd3ee02ec0840c306282c815c209fe4fe27dd39a9cc3ec9f6016c0b205882e80a600406102b43d38e9c54e226f93789bb4dfa6e136e7cb3e517b0bd45e905b02cc00a0b505c02c41582a9b54da26ccf927c8062830c1840b805b02d415e03e0558726bd35c9ad3e39f1818a0c306102e016c0b505902c415205300208043c21a10c07103801be0dc06d016409203f05306043c21a10c07103801be05902b841600afe57e2b715b418a0c306102e016c0b502a014c0a41c10f08684301c40e006f80fc09204709),
    (68, 0x488a49516a0691f48824851680890648123b80d1f88fb47623f91f48c445983a3d51e88eb47ba2c8151a48e346d23591868b10646ea3451be8d946aa3091600e8cc465a31d19c8ca464a30515e108bd4570123011788ad0345da2e91708ac0445400a2ad14e048a6452a28c0d13e89c024512279136068063f701200cfaa048023ea01200405000027fe0137b009becdf26f53749b9cda66ca0737c1bd0dcc6c9043779bb4dd86eb3741b94da46c80835b9a8408d786ba35b1aa8d5069c34d1a7c20d726b53539a64d3c0a6b03571ab4d586a93531a6cd3069d0908e04581d65942c402964cb0e04118073963cb060858d2c1011630b020457a2ba15c40cafa5792b995c010af05772ba95c8ade0a5040278138a0000502693f80881011c08b03ac89a4410218311308803e70308c039c89043c0218291188763e00322290e87be0643621990c47b80843921a90c88603db051e600dc06c3c801a80d078c032081c1008ea47000437e1d08e6065831d051cd8df473a3971958c70186f839018d818e286f638c18d020dc06d8358031b30d946ac3681b20ca86320e35f1af0d546c23180519c0d2468033c1948c5c186863371a28cfc67632818b038cc866232d19a0cc065e32718a840c8c628043261910c4c0c64232018f0c481061c02311186810c30616309031820bfc0861030317f018bb45ce2e403),
    (50, 0xd6069b2d28e68262056aeb4cd9e8b47398897c19ab8d325a31cc04bc0a00d2267e29e54cc08d0b681ac5c0da02b1502672a990099820200cc6660296c0d95602cb065732a992ea7752d0332b5952c9652c8204601cea5505e020000311d87ea7652a02310d87ca755298230dd4a404c33528812cd963ab1053a2938155e4aea57329cd49a0aaee574ab954e4a4c0508e04581d6a4a045248084601cea450352200a90c054d00d652c29212a058621f83a82023811607581800330192040000a2d4f68127ac05464a2c4d927a41142e9e50250e286942ca024db26c53c60ea1950aa8053609e20508e04581d6952044a88084601ce94d034a600a52c0522e0293e48a81244d26c92d46322dc1526091249924b118a8b606)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot20 : Rows := ([(17, 0x747b555aa8a7052528f53229523949ca0e345992ca162091844d220895c4ac248747041c1d611c18670b36d9b47073831c0846a23411833801ca1150c660b2a99526f537a1bac44622210cb3001c410f0c6533294de26f0375087c43c21865d04441c210e0c646322d910c8706c02a0dc66e2370816c096211108083d91410a065837821226b1a593ac9964ab24591ac89640b1f58f2c755d8aeb5752ba51b88db46d23651943421a08d0067e33059083a41c80e006502d80760ea21533a9a14b0a57524291d2a094f2c3161487e43e534a9701d40e9068033c1580351452f29754c06cd3661b2c3f61fa0fca9841a20ce05381600900d006a88a9694b21113651b24d901f80fb87d94b610a06682980ae047067834c4545aa1650a9ad8d6a6ac0f2078c3b4a2c05c031431424a113591ac4d561e00ef876544c0c605b8310313ea9f405e02c13e29f03521a8cd4405500207483a21d04f983001540b405f89a78d3c469f34f1a7439a1cc0e5a7a417a0bc05982ec3418c0bd05e26c536069a34c9a603901c70e326c81800ab02900101580ae1228214009fe4fe27e940ca044ab25501100861a30d11414a0204d002813c487c83e31ec0f5c33619a1f58110086005021058f307903c71e30f147963ca1dd0ee477018f0c7063479a3c901a00c806a03713),
    (79, 0x13a69ba024e926e4093a29b8024e826dc092788e90249da3a0092748e70249ca398092708e50249ba3900926c8e30249aa388092688e102499a380092648df02498a378092608dd0248da35123a0691a469a4700d2268d2024892344092008d00247fa33c091fc8ce0247ea334091f88cc0247da32c091e08c847881a3b118e048b74588122d9160048b3457811f7cf9a047de3e6011f74f96047dc3e5011c80e387043769b18d5c3c3391041c7ce367033761b14d5a3c20738c9c60e026e93621aa89623c10838b9c58e006e83619aa47800e61830b9850c2460e30117f8bdc5ea1db851858c2a6113069804bfa5ed2f48ed824b24591022c596280889644a02222110c0874e34f021d30d380874a34d021d20d300874634b021d10d2808742349021d00d200873e347021cf0d180873a345021ce0d1008736343021c30ce87100638519c8e1c0c6fc338021be8cdc086d4336021b48cd4086d0334021b38ccc086cc332021b28cc4086b432e1ad818d5865a0431d18b810c7062c0431918a81093849423210d87d03b819812804093449223110d07cc3b619707123891845e2170f9076035219608122891045c2160f8875c32a0ed5c6acb4d9a6acde66832b9694b495212868e6072d3851be4d8e6ba2a592d07ac3c412f096c4702270fa87a035819969934b19b0cce6502d19680b0c5812905470a0c4e295287aa3d12d),
    (71, 0xd375a5813b6c0401de602d345a43b700daba73112fb4cd99eb4706698ad1409a60b4402697ad0c09ab672f12eb4b96840ad5a3970971a5ab41056ac1cb04b4e93695acfc19aae72b12cba49a54b3e06694acf409a50b3c02693acec09a4cb3a02692ace409a48b3802691acdc09a44b3602690acd409a30d1768ab4499aac98520280ca923d40a66f9c2c472cd958682b374e12237671335d6160cccc583b3340d948b0602651ac14099606fb114b2896080acaf37d08a1942b03056569be044ccc664fac04199586f7112b31593cb000664eabfc09938afe0264dabf40989aaf8026262bdc09896af6026252bd409892af4026242bcc0988eaf2026232bc40988aaf0026222bbc09886aee026212bb40985eae461881b0b95c6c3003608ab8809820ae102599acc965eb2d594ac255f4a374de0f4029662b305962ca1610af951b26ec79e12a665270129a804014a8a4d02529a93008014209c902507a720094386bc0f5283938e0aa1b35d87a541a9c60550c9ae43cea32505a710194306b80f328c54149c306504a708094109c102503a7000940c9bf02)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot21 : Rows := ([(29, 0x34254ca11252b291929c7153889640b0844921e890c47ed0a07408341d4aaa454a69c4ce2058f2c1912087824111f34201ce1c70738108d4460cdb08983941d9a66ff37e88b4456cd4071839bd4dd622310cb2a82180e2073789ba843e21865304442160e10864b1b9cdca215109b25c1be0e6e3370884441ec8808504201bc106d536a080c404a7806a01680940db093699b4840220053b83480b204906d049b44b1658a2c491108864420ffa9c549614a615302974d9a6cb0fd87e54bc0d4068829c0b004806703403d4b611152c8428d946c80fc07d94b40d2053015c08e0cd06787a8f8d846c00f807b947e0c90735f9af83da1ec51a815808c0c70835b1ab03c81da50b03081700e6b235587803b2a12063030416e10a013541a983ac1d450102d41cd486a20e907413e20c005f02d020d3e69d0e6872d3c60bd05e02e81661269c34d87283929b6056814c0080b1094d903193600c005e82f0d346980e407193620ad02900101560ac102a392c03505480028292b00880430208690a0c04e002841414a0850228094009fe4fe27e92ac0880430d1940c09c04d002880f603363e4022010c082005071e90efc77a1940c90f4c0740e3bc1dd86443203ce01b00cc070103cd1e60f287923c81e38f1878a3ba1dc063c31a3cb01b00c806803511),
    (136, 0x2bf8055fa026ef10eabf00cddc21c57d819bb0434af90357c00abdc055ec02af50157a00abcc055e402af10157800abbc055dc02aed0157400ab9c055cc02ae50157200ab8c055c402ae10153a00a9cc054e402a4e5320129354a404a4c528811b1c3eaa4251c021b143e6a36034e480a72004d781ea50e271c10d761e950da71810d741e850d271411388029c3014e100a70405380029bf01358077937c066af0eea6f40cd5a1db4dd81a6e805372029b8014db80a3a4051d0028e70147300a394051c8028e30147100a384051c0028df0146f00a374051b0028d70146b00a354051a8028d30146900a344051a0028cf0146700a33405198028cb0146480a3200518e028c30146100a304051628b50245822d00915e8b2023e6809f3004f96027ca0130c185cc286123071814c045fe2f797b8bd43b70c002f90092d035854b03001e206647ac3d1041e1065c79e0634f011a7008d34046980234b011a5008d240469002347011a3008d1404688023430119f008cf4046780233b0119d008ce404670023370119b008cd4046680233301199008cc40465e0232e01196808ca404650023270118b8c6c0862c31a0218a8c600820ea4a4a91ca4e345942c41134882257124355422c0eb0e599acc965ea6a3901c70e1e7043769b40d8c6ae1e1893849423d119086c3fc1f40ee066165ab29587ac255f4a6b531a8dd3783d020),
    (67, 0x6c6b5880801696d61025a5358009692d5f025a4009cc44bed5d5a3821cc04bcd5c5a3022d140568802b43013978975ab6b42043970971ab4b4104396896dab2b400459f80acf80567a02b3c0159d80ace80567202b380159b80acd80566a02d9c01006a40080002cd005aec0200b3101598009c8449eb2e0338f89356580671e1262cac0ce3a24b595019c6c492b28036b500ac640563002b170158b00ac540562802b130158900ac44056200270e11e2c394c40870b11cb37d61a0870a11c337961808b0b0138288cd61406703118ac200d60e02b0601582809bec452cb0582021be8450caf581821be444ecae581022c040560002aff01)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot22 : Rows := ([(48, 0x74325d011ce49707410339c12dc08dc06d7257019b5895a0469734792a40cd1c4a80233b19d0ce60667201002f88095289681ac0325806a00895e1a7022560690089561a30228292a8344063da0ce810f64338043d80cd810f5c334043d51e88f10332083bf0ca010ef8326043bc0c8810ee831e043cd1dc86380c58429a166818b04532042b614b8afc0c56a296021540a50560062a714981083840a1a60310206940838a1bc0d08186ec340041b70d7867c0c35c19e020bc85c4082f0170020c385dc2de061760b7013759baad3a56bab5959aab154da9fd0427c03c89d8cd1468933c1920c6c6252e116b0b485692b4157ca7c52828613d09b24ca1640a9454012569c1b6c96a2090d6943681b3ed9c6902b31594aac54b29f90387bf3c81578ab8539291942c9de4d82648b1c53e12768e9b689662080d58e347d596ac9555aa554fa81b3df1e3caba55b29c1488a144ee26b932058c29e68e1b649642070d50c3511a8071938c1c34e026e93679b10d543c1123891847622f10b87f43e41d80cb350da7ed3e36c12c440c1a91b3109860c2e61630a9850c266123089840c1e60e3069814c086033011804c005ff2ff17f4bde5ee2f697b0bd65ea2f49888c4061f30f1874c3861b30d1830c1660a30497f0bf65fa2fc97e0bee5f62fa97d0be65b42d996c8b625a92d41684b403b71db0a88542619304181cc0c00544),
    (100, 0x54f94b177206ba254f18e0a5608ba154e98dca5408a9c294812eb5756baa54d149c15752a9929301aa60a4aba80354b94900951a51a025461464095165185be01aa28a2e04a8828aadc40d50e5140254294496cc06a84288812a08a1eb630354094380964ab2302593ac9164406b210157000802b7d5bc046d5101811b4c402046d10ff8129a404d9a1fb025309b303f4066ca0fc01296cd921f703520a8e0d8e1f50436107c008d821ef0235f87b4094209c935e87ac1141c9c735e07a81141a9c635d87a4114189c535d07a0114169c435c879c114149c335c079810d6e1e50235b079008d6a1e30235a078808d661e102359078008d621df02354075808d4e1d502352874c08d481d202351874408d421cf02350073808d3e1cd0234f073008d381ca0234d0720093646990e381a20d0525c727e02226913282827d82226104e4fa03440a098b8a4f944b82a0949f0896034402090b884f70443fa08cb864f60441113d40911888a444a0809e60a88840f93c80d03c4f144381a0749e0048132730120489ca04811272213c0d0204e30240713840901a4e002406137d0760680b26f0120249b883203404136c08f744d33e2819ee49a4047ad2681ec40cf584cf023cf1334f420679d266011e2c988796033c5130c08ea64c13ba019d489800475025f1db00ce9e4bd023ae00801d6ceb4047563aa811d1097674703),
    (84, 0x3765b24ada34695b015b2202f466c8013761b1ead934615ac15ebadd76c72b60d1656a066c6b4e409a6eb4b39a898c11a6cb4a39a098811a6ab49399898411a68b48399098011a66b47398897c11a64b46398097811a5cb42397897411a5ab41397097011a58b40396896c11a56b3f396096811a54b3e395896410e5425802394895c08e50256026c0ab54cfa567046d9b6c95a8566046d8ab4caca06d7f56919ecac8db005568958db5e06d7e56819e8ac408d7d56799e4ac208ace2b001003685b3c04d9d0168f00b661b2cd95036ca00b50805a8ad41020038a890c08e2824202389890408e24240020066cac34e162390466c2c30e142380466bac2ce122370438408d808e0e2350238308d008dfe22d0237f08b009948b0637e08a811944b0437d88a411942b0337d08a011940b0237c889c1193eb0137c08981193cb0037b889410dec2240237a888c08de822202379888408de422002378887c08de021e02373885408dcc21402372084808dc6211023710840097e6ab932695181181ac0c55c151411816ab72a201afc556c64b2a1b0281556a54260481afc156864a2a0822fbd5666492a0022ac8a7e04bfc5fd2fe556053d055fc2abca7806aae29dafdc0d55a53a025d2aa8cc76530045deaef154452f045ddaa84a5c06ba355018e4a5abba05)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot23 : Rows := ([(21, 0x223111688a444a22110c86f437207903a81527893c09d0887436a1b01480990350a204502080f272138c9c484f423a11814009805081a03501880b405137c9bc4dd41da0d106609c04b82740ce1a09d404a02100e4dc26d93690640a4418a0c00cc187c13dd1ee4f704d32691344f8a7c43e19f080c8187ad3d61eac9a04cf2671ec41fe7b03d782480c61879e3ce9e7099a4cc2659e841487a03cf823c0c4187923c59e28f124c42619308f2c7953ca1e4c0c0187533a91d441ea0f4260930097e77407f9dccee4084017006c0be207503a79d3897c4bd25e1db01f276b3b5020c10c02d00d01783ce887433a1028414009d04e12ec9744b93a38290e8c745040800c03205d1239c9ce0e6e73d39e1cece744b825b92d8e8274039f9cf80fe02c00c017048db86d736b12b895a6e036f9b78dba126933491a44d2068f34712a49502f217889c84e269734b1a54d2807b111648b085822c014d0a645302cd1660b2c5940230c15b0ad456829714b0a5457e2be15e8af00500220c1560aac5542a91540a9c54c2941498a485602af1570ab404a01601088882840a2040d3069441c20d106082c004141bc0dd86843401c50e2070c3840120010506cc3641b10d800340181af0d7067c33c1b70db06d436800f0010805dc2ec16f0b7061c2fe17e006002001a0020b),
    (35, 0x103093a0440b24e0110180480a02404012018090080480247d021ff808ff8047fa023fc011fd808fe8047f2023f8011fb808fd8047ea023f420d010fcc832043f220c013759a74d3856b2b35562a9b53fa084f8079136d9a28ad055f29f14a0a184f426c932896a2c8150082435add50901d8cd1267832418d8c4a5c22d6169054a4cdb36d936c5aa4d51568ab3957c7703b3958cac055017d09edb5ed4f6a61d840f428d725622af554ea9153e205cf7a78e3349558a9e53428f14249d44d62638b1453ad713b019a0cc46403179890b745ab2d18a907daf0d776b835bd582abc5532a414f68163de1e34cce6662a99538a6651d28413a49aa4c61620a70246d6e3af9994cc263f317188cb725aa2d10a8c9181ac0c605af997caab55592aa0a8453f29ab0257c6be004201dc417f8bfb5fd2fe57f0bf65efaf7955caad55294eca745325fbaf757b80ff07701d85177abbc5ddae65730a9f54e2a48a5852928faee572cb9304181d04175abac5d5aea9752ba75c92e45530a975479494a4851c5d42e4171e0f907681cc51516a8a5449460a2e5165be2dd56e80f407603d40e21aa88543aa18ec851528a144c5ea2765b8adad6d40ef0380703d550aa845419448a225105b303fd6cab64037862a09502a802879438a1ab6307cad896c206e0b44d226513087643aa09504481827c13d49d6896439a1c010206b10),
    (130, 0xabf2a8998c0da7a02d3c6a28135100401a8602d1a68c81197804cba0265c0132d80996804cb202c6432c0131958c66570332b00995404ca8c5f02329b17808ca4c5d025f3993408c9802ab62a1b0297c864b0555a15057c464a0455995017c26490432380991805802645026013000c88066430155514dcc8406aa929b19040cc7c0263d0131e00ae68c760463a0155014b5774b9731c82aa78a56b9531c022a74a54b9431b8218d404c6802bb1319812ec97606320354a1484c6206a9329018c00cc5a0262c013158098a804c52026280131380989804015c002add56e0117a004bce025e6012f280979004bc6029a82f10126a534e5e1032f000977c04bbc9a3022eea68808bb89a1022eb80975804baa025d4012e9809749304045d0012e780973804b9a025cc012e580972804b92025c80143b971c08b8c0282627ca25d0e85c50541213dd0e45c40441193d90e25c3042e0809700051225bf024492240b7c065bd0140d13b4b780681927616ec0cb70025b7012db0096d404b60025af012d70096b404b4e025a6012d280967cec40459e3af011674eba04756013ae1d5408eb27583aa019670e940459b3a4811668e900461e30e9828bf45f62fa16c8b525a1151051870c3661930d1824bf25f52f996c4b505a015086105c0482c024150120a00904c04824024a3208811290944410032078090380481a49e02),
    (28, 0x359dbb268d036b300bd19aca04ad92b5b761ac868c057aeab60ad4dd76b19a2c19ac4d3902344009a1c04d0c02e04342813815c0668403341809a0805b8c681023400099fdba80467e6e981354ccfa0467c015691591b60d5033d82ab40ac4d4e33d022b3cac2d4d33c823688cee04d7b6bd35d4cd808ac72acb5d0cd608d795631561ae666a056bb00ab00aa466403)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot24 : Rows := ([(37, 0x12148f04562028212088ec4552018211f88ea45420111fc148e64712290ffc108e046e2288ff8108d24652280ff4108d04642278ff0108c64612270fec10005f202002f20115d808ae004566022ac01155008009e804004e4021c1010df0086e804366021b101701b66db10c63629b009764b5d5aca69d32e9604491a10cae5e125112488b64106ccb0017d6bb05cead4d69c89043da0b8c886322df10b615b14d8762c31558a499c4cca6592f849724a12448eed8407f03e014624b815c02dfd6fcb7d5be2de56eeb765baadd16f4a8d5462a2d514a8928d1464a3051728b2de01e60ec03883d46d6dcb6d5b4ada16ce9654b2258d2c409504681f88c045f22f11740540155b603c41e009a165b01f04f246dc16488296beb5e07a83c413a09a0378198390a885342921450a084f425a125090847423204d024811408203c9cc4e5272138c9c484a04f82600d00a104f0da0e508083f41f20f507883b41c20d906a834419a03901a80c405a0289c24e026f93789ba83704d825c0ce09d1b3409a18d0665c32c9958bcc5e32f0175482a4122079010d0007703a01ac48cec67533a19ccce466e330197cce066f328193cc9c5da2ec9760ba2409204101c80066d03a81c80d206d03c8d81900c062b31518a0c4e6262e59728b925c81fd0fe47f03f70118008c5207903781b80cc2c182005002400600d05),
    (71, 0x562ab1154ea9140b82ab0d584ac15532a4102c0caa4547205157608a8554120240d508a8140401aa0d500807034d526692c25e4044d226552be5df4d282a6292fa95b2eb02261d2f695a2ea02260d2f49592e9a610152f09764ab9740112ea9734ab173c112dc96a4aa9738112da9694aa1734112d09664a997301112a89343ea0bcb800a88f44722350f482d2de8321950c685741616dc150c085641596d8110bc85d42e21550545b5063fe1fe8fc47d02d7829facfc27cf2d7021fa4fd07e73f01f38b5a0c0076f01003b3008002101060810339e809cec04d2602691013469934c765c7043441978bd04173411930c745c60832598e4b8a0668c32518e0b880868b32498dcb860868a3449920c6c5c2053429960bc441132298ccb7e0e66b32118c4b780866c3351904c605bb0533499a0c8062f2dd02999cccc66531f98b8b720c5fc2fc16d00cbf65f72d98197e8bec5b2032fc97d4b620656c2a314c09f80854529793ec0ca8852e27d01950ca5a4f9032a114b09f00656b2a094ac9ee0856a2a014a89ec0853f29493d40cad256829f14a09e80a53929193bcabc0853829113b8aba0855929b94849da0855a2ac14d8a404ec0529a947c9d6065572ab14d0a3c4ea052aa9550aa653328e93a418a6251b273953410a2450f26e019444a1c4db0328814349b4064a524a91708260849f248116881c4a005),
    (80, 0x70100bf91c0204e00017f1b7fc09bfc02fe26fe81000037dc05fe0fef6fb01b7d405be802fee6f98137c805be202df0016f780803685af6c0d5dea26815b3cd786062ef11320ad9d6bbb02d776898056052ee912e06c095dca2580dc38e0f027070080386dc1a04e1a70601382c05c32e0a0270c382409c1002e1770381000038118c89a8251b669802bb14488436497e6ba54418236318b499e24cb6197e4ba4441042fc5746881036c7afc1744880046c72fbd74287f046c4b1513304935f62e790f80ed6c5f4ae710f208d6d6b5afa1736878056b3b52d7ceb9a43b82b5297ccb9943b0235257cab9843a822f9172e874035f1ae590e606d645f12e550e408d635f0ae510e208be05c9a1c00d8cec565ad1968118c0c515ac19558c20ac07602afb56a8646055ffaff97fabea5a9190c197acbd45e5ad44c7a0abd15e82f3d794b5031e032ed9768b9f5a798d01570eb835a698b41170cb825a618b0116ccb6341901802dc8056cab6241881ad916c28300356d2ae55468290455c2a8905006ab7550a09c0d56caa041301aad553e8250356caad153c8240456c2acd53a823045592a7104406ad756b2ac5536821055562a59038acc04555aa55036acb04563aaa952881a045642b19552a9340c82aaa152481803)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot25 : Rows := ([(86, 0x25692b69584a99d201512a020089444981222c0510a0287e43e8121950c40486101432218d0c00685a42d8121610ae85603429a13908a0684d4220121080507e83a0241c80a0bc0505682c023fe1fb408fd8027fb3fd1fac0cfca7e6023f19f88fc2067d2013e81f3c08f30020000783013c39e040800efe0277d013b4809a20cf865e32618e8bd05c620b841a1ccba5e720b021a18cb85e620a8219d4ce26512ed902814ce06502ed102410cb665a32c994cc9e62d313967820c8e6460231f18f408c566282e58fe810bca5e42f19774bb25ce2e5167020ba85d72eb1754ba45d12e61720b34125c12e00116d8b705b7032d716c0b5e064a70100253129493a46904233926c0892c49524a12388ca45f20e83921c908044830124312148fa4822318291ec8c447c0323c91e08ee47423b11848ba41b082368091708b045020d0211548ac4532271060148440242621001105082641220610207fa3f91fa04100c80c40520210048003fb1fb8fc8246a22f70bd8180000c045e81730316d0b4c2d60628e13c0100000a1c4ea0428b14289cc0c0050602281011358998084de2691320186182fa1750b68206142f81740b60236fdb7cb8d6da2e3015bc6de26f0b781bbedde6eeb771bb6dd46c1b17d8a0b5c5aba68d32895e33f9950bbc49e247916481adda5c40daecd76cbb55da2e8173eb4f31a98d176eba60b),
    (81, 0xdc5017fb3f91b8806dc3017fabf8db8406dc1017fa3f89b800600ffc7fd8100003fe805b7a02ff07f7b6f00dfd4dbb026dd00bfb9b7204fe96dc0136dc05b6c02fe86da813f79fba04fdc015c5808037a9bd004deb6f4b79c0c0001bcc0200000000de5016f20080365c05b18d8062d2fc974899e441126421b16c594ce926011b14c584ce125c118d20200c68633b17970e08b8562e01315d8acc55627ae0d6d0777076038080301980a04bfb015fa80afb97da04bd601005eaaf500979c02bcc5e5812ee004017580200b805bd812de804016e002b6e5b4a5948c008b60015ad2d5969a75e045aa00ad440535802009ab4d526892dc0896c4d001266d3349994c9a5a92c874d074c62624093100298b4c5260930e968054c0259d3020697e4bea5f12f297b4b32588e9610972014b0a5752aa74a04)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot26 : Rows := ([(76, 0x96f4b881256d2b29584ab254cf4874807432a178090ba02864431a1700c010b68590242c215d0aa06853425a1140d0948440242180a1040507e8380241b80a0b1054047fc3f4811fa004ff67fa3f381801f98fc8047e33f11f800c00fa2027d03e7011ed4040000f50027863c21e04ef20877e013be009dd8e9841c03003b6809da004eba74920c819978c9863a2f4171882e0c65d2f390580ccb85e620a819960c8a6332f116fc8220c65732218c8bc25be208031958bc040f0332a177881a066522ee102c0cca25db205019940bb440903327176080e06629314172c7f4086262e48fe00cbae5d62ea974cba45d12e79730b905a52cd0596e0b6e5b5032d816bcb5a0659d2cd8fcc0c90e4800223f80921890a47e23e91c08c60c0047c23d11bc8c40847923c11dc8ea47423711848ba42b20d8511a88d80445622a114c8a244e21490601c85a02425211908083c0840620290108044012000ff87f63f71fa8fc82c5ec2f3169018a2851028513e89cc14504022800113b89d04ca0626e13609a44ce264050be85d42da0617c0ba05b00c2f41720b501af21788bb85dfaebc157a6bc95eb2f557a8bd15e82f3d79cbcd5e62f2d794b515a81e64c7c63d31e0d4851ebd25c70bae2570cb845c12d312da96b4b4a550f2e78231617348d0466232113c8423fc1a80c005b228d14309a9714b731b),
    (58, 0xe520172880c011ca0040000e4d01806393009c9602e4a017248080003989cb804e5b01730b96809cb202e6072c0100003195804bb24d4a2489480cc64600aec535089125183318d800bb04d3a2409440cbae0162fa68c93c06c5d4d092700d8b4bf25d226791044990662ca67493006c584ce125c0d8a8bec5cf26610f849306629afad73a99743d9248198a499624881b14132848f03627264891a06bc5015e000aef804018100200bdb015ed00ae34040001700b79025bc00adb16d2965230022d9d2c645e035af80ad656a6b4e4b020b88b60cb574af11640d6aa95c22b81a63130a04984014c5a6293069824baa5a0180130297f4ba259c112fc97d4be25e92f29734b32588f4c74b0a)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot27 : Rows := ([(108, 0x46a23200918e8d2024632310091868c10245d80a2fd172048b845e8122dd166048b54590122c515e048ae456012298051548a402451a2a008011420289f0144e00a1a10cc048013ff9ff80cb2c0258d012c10095fcadc04578012be15d808aea57a022ba15c808ae256f022448091180487602004380121b0090cc04862023e21f08f800c7bc3dd1ee018ec46ec3b5031ba808dd076804373011d98ec8760372041b8808dc0046de023a21b50e9c0c6d2023a61d28e846d0083a41d18e806ce08366011cd0e64730364041c88d8c72c06362011ca8e50720361041c98e4871e360041af808d740471035b021c30d6808708359021ac0e08086ae381021ab0df8086aa37c021aa0de8086943361a7818cd40469c34d1a48cd01069834b1a40ccc10664023421a08d006600833e19e8cf065e0833a197010cb46700432c195010ca464e04321011928c7c0863c3230218e8c64086363180218b8c540862831202186008c406140430918701000c1804608022ff01175808bbc5d2042e8176810b9c5ca042e417101000b7c045ba022d80116b008b445a02cf0374138b1c56d30694b4119e4cec642320184ac225a22cf564cb184f7277d21a7fd1f80dddc4ac7e60fb05c69c7ae3c71db8e9c72bc75e1b8e18f0c1860905b2e178abc2435200cfaacb96590404258e2bc0639319811854c29614309d77c9e14f030ad84c1040a),
    (128, 0x71500c031c5204e280171380c021c4c05000016123a400984602d28675b1fd842b3c0561000b1f583c04e427208100390004000001c7e02e3e010065bb30d82c06c150165fb0500982602c9d651b0440d82002c8f64a303c0d81c02c7063b010031d404018e8c7363781b12189a0400c4c625b11c0d894c4962301b105880c3f0361c30f40801878c3b61b81b0e9872c360361880b0bc0585a0200c04015ed80af657b004bd35e4812edc05718020000aff582ab880d5c202af357c01002bdd5ecaf20357aabd15e206aec575aba80d5d0ae757301ab90054ec02a730153680a94100a04a540152900a9340548802a3a01512a778ff2a2f044ee9fe0093b87f751581a76cfec049e84ed1fd40d3b27f4024ec1fcc094129d33efa83c113a47de024e89f74093f49cf3eda7fc1139c7da024e69f64093967d7024e126e8f9a9c8044dc9f30093707cb024da1f240935c7c7024c700a5300528c90c4a501a42c052149490248480a52128e94548402241c0520c029050149ba401278068ff0149da4e926c8fe0449ca4e126a8fd0447e00a4bd25c92d47d0224991f292b0347c00a4a925292547b8224a124e92447b0223d4051e60291d47881246d1e0049194778123b922e048ed48b0123b1226048eb4888123a921e048e446823a40d19e028e8473a38d19c088e6472a38919a088cc0146e236d1b48ca0446c235d1ac8c904),
    (5, 0x1c5e02e2e018084011c5a060101401)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot28 : Rows := ([(103, 0x122a8ee0248a23b4092248ec0248823ac0921c8ea02470a340091d08df46701a37919a8e60346e2365194068d846aa3240d1a68c802468a31c0918a8c40246123040917c8b90245e22e00916c8b30245a22c8091608af02456a2b0091528a402453a28c091400289e0144d80a1a4050cc86702402200808ffe7fe400019fc8fe07ef3ee1f60fac7d43e51f20f8c56d0b002ca808016300400b020257b2bb0115e4aea045732b90115c0ade04004880100222808010e80486e02435012190090c0047d2023e21ef810f6c7bc043af1bb010eac6e43b3031cf8da80874c39d1b4018e706ce3a4031cd0e5c6c80638e1b1810e54718361031c58d80726063871ad810e146b4043831ac810e006b00437f1ab810df46ac0437b1aa810de46a80434719b010d3868a334031a20ccc6980634219f8cc00c67c33b197818ce465c04337196810cac65404328193810c9063e0432218f010c706320431a18c010c5862a04313189010c3c6140430d184810c1404606022fe011770ba4085d82e8021730b94085c62e20216f008b70045ae022d5011688b3809c8ecbf63ab0914449dc4a12428fee3ad1ba32d18d8c140e63cb1f13cec7a0461530ad84ec265df27858501030860cb075836a4f4eba7553a89d04e6272936e9b34d6a41120490147da3d11e48cb45d2294afc5771b70db06d63651af0d706623201858ba983410024),
    (104, 0x74500ba2405d1002e870174300ba140401d3202e980174b80ba5805d2a02e9401000072b395c09c8ca214a08eb1966c6b060069380b491a4a04cfe010067500b39d9d004000000cc365b30580d946c9c60881b25191cc0f0364227b9900060000c766370131cd8e8c6a03626b11409898c4302624b12988406c4161f0130f586a04c3c6198130e5874c320361800b0b80585802c254efa4346eec2260b83308d3b69091b9b04c1582402bda015ecaf5c097a4bc9025e22efc0978602bc1010059d80ace167204b1f0158900802c155fcae20357c2bc0095eeaee0257a2bd55da06aec574812ba15ca04ae3010053a808029c804014d8020000a53015288080293004014860200a39015122778ff206a084e99f7c0d3f29cf3ed81a7053747cd03004c68080252c0528890c024a02421290069344800124ed2648fe03498a3f52720692f49623e80d2468f90249524851ee0692047b24a00d2388f10248d23c0092308ef02)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot29 : Rows := ([(26, 0xd8c6c435f1af0d546c20c34e1a10cf80c69e34d1a08cf41067034a1a48d006780a3471a30d0c66e34519f8cec1c66c3351990cc465a3341980cbc2044822a020011488a044e22310b88541844c22511108501043a21c10d88684322161098387943d61cf030e70087a83d21e80f207603ac1cd070f387983c61d50e60287783ba1dc0ed87683ae1d40e5843b71ce2d616af34dda68d1b67cb3d590cb4b5a42cd0e6a73239398844c626012ab9a9a62d05679b21568ab2758ca7bc7e23ce7f73f39f5cf8e7b73d3915842a204ed24fd20e7f51d50dc5cf2d2867fb3ad8feb3c5902c4d3d03ea19661330d96ccb560b3055988cb708683801be03f0c6513285940c9f64f3269932c98651b271936c11608329193a03f086843c49926c92648b241928c8e646b03d81cc95647838007e10c0e582abf95faae2570ac11606b02580ac015f8afb57d2be4c005ff2ff17f560caff07000fc1be0e21851728bd448a2350fa7793ba9d94ea9fe4ff07f43f828c144a0c305b02d417a044145072835418a0b5052815408a03507a82140ea064e9a7493a29d03ef9f78fba7dc50828241760420618314693fc9fd4fe27ed3fe9f94fc27dd39e9ce4e6a730fb67da3ec9f614009fa05b02e80820c2164e3a71938a9c44e1a6f937a9bc4dda7213829c04dfa6e93729b84db9f34f987cb3e517b0bd65ea2f4a7253840b6059801416a0b820),
    (75, 0x187802c3d61d8130e186e04c3561a30cc0d8549e102615b0a53c006c2560fb05d3be90d1bb8330753ae9041b70230713ac9031b6822d1164cb180359dac7d62406b3a58f2c440d66eb3658eac40115eeaec57401abe15ecaeb573822bcd5e4aea573022bc15deaee574ab94154b0a484a8161887e0ea0652b291929c58421e84641d00e00a2d51a27b40d3d802a334f58127a805464a3151627a41142ea1d4f281a79005438a1b50d28594049e30650ca86142aa014f1028025280522e946024a2250d27c9150449da4bc0927893a49701a44d26e9364968224d126693048924c92580c92a01495a4a40922292649281a48d24491f48824841521890b48324091dc0a90047fa3f11f68ec47f23e81d1f28f847aa3d11d68f70647423711b0068e9473a36d1ae088d2472238d1b48d605470a3811ba8d146fa3651aa0e8d0467a3311968c74672329192106f637e01001becdf46f937a9ba4dce0c6f837b9bd0dcc086ef3771bb4dd86eb3741b941cd6e6bd350819a8004d786bb35d1ad8d546a834f839ae4d706b53539a7814d606af3571ab4d586a93531a7420a004fe022018f2078c04003b5011c10ec40875e3ae1d48e001074c39a021d38e947320637e1d10e847300839f1cf0e6c6fa39d1cb830e540472c394021be0e447200638e1c68e286f638c051bb0dd46e036c1ac028da86d23661b28d586d036407),
    (54, 0x1ce00301d7378139b806038e6d0273600c06dcd60501a80c8140600401a5ecf1641ad0c10000000000001d0002000000e5401698341009a4ecfe0269333f409a46d2267e01b3c8059d402ce901673339409982cc802006638080331998acc00365c80b2ad9620400cb0657b2b9954c9705656b2b1952c960463f32113dc06c7c4f38131ed3cc0400c760163900b1c0058dcc6d0262631040989ac4b62001b12188ec3f03622b111886c3e04)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot30 : Rows := ([(26, 0x47223811788b4104582370211988c846222e1158288a844221203114889c42e21510f88441844a21411308784200a21d10d886842c21310c083c1c3d61e20e9873c103d41e80ec07583c01d20e68387983aa1e70ef87443980c1de0ee076c3ae1d40ec874039610d6069b34619a0cc75a52cc546673439218584c4252680b329978c8b591ac554509f44f58fb45da54d2e6963451a24d2b08482fc17604208c05b3b59e0cee084039817c0ba0208433659b0cd666a83559ae10e06202e40801140b66903519a210b0720304172040086513281934c98652328d93cc9d64e326d822c1064f80fc21a10e08488b24d92ac94648323d91cc8d607b0399220e001f842c2101cc8152ba95522c91447693fc78e3811bf8d5d90411863b83a41ce04305e092cf9684b40595aca5650610307183567e0de07482d0166043073882c35618b0a584ac201a060330118056160e107202dc166040071882c1960ab0057fabf95faae2570ac11604afc57d2be4c005fe2feac041c003f06f83841bc2ca0e5062815406a10507a829412a08503a8193a69d24e8a740fbe7de3ee9f714160bb021030c1880bf194ff28013fe9fb4fd27e53f09f74e7a73939a9cc3ed9f68fb27d84fe02d817404106082f85938e9c54df26f13769c94e4270d3849c14e026fd3749b94dc26dcf9a7cc3e59f28bd85ea2f4a71016c0b300282d416e0b41e),
    (61, 0x50ea8513e49e50450e2869404a124f8a78c19402a1850ca8453e09e2064c782a00929e94d27e8f141127292f0249e24e125c0693749aa46d22692d0549a24cd26293048d24492580e92801495a49c0924c92448ca44411246922490247d2309100648023fd1fa8fc47da3c11d88fa0847ca3e11ec8f547a23bd1d60e8e646e23600d1d28e546da35c111c88e246a23491b48d606470a3811bc8dd469a3451b28d508468233d19a8cc465a32118e8ca46484801cbce5a718389821cace2472c0338f1c70e3671638802801c2ce1470137f821bf8e12047053821c0ce006fd0537e1bccdc8066fb37c9ba4dce6f1371831bdcdcc6f83781b8814dde6ed3761ba0dca6ea370839af4d686a5350821af0d746aa3541ac8d4869f0735c1a9cd726b13519a7818d606ae3569aa4d4c6ab3511a7420b2e05b02a819644b1e58a032c2960c0891404b002010c10894448221810c1087c43c021818e90734043a71d18e640c7443a01c30df87300a39f1cf0e707363851be8e5c1c726023961c9010e4471e3841be020e3871a38b1c50e0c6f60c36a1b48d9c6cc3651ad0d586c8103631b10d806be35e1ac8d541c69834219f018d3c69634119e820d2869033a19c0d006780c3471a30d1068633919b8cfc6761033619a8ccc6643311970cb466032f090012e896c48c2410412c89004b40624c125092448823e05),
    (104, 0x1de003022777813bb806042eed02000077380c0a6050ee60377280bb900604eee30277100bb8405dc002edf0100784bbf009df60200f0877d013c1ddf204ef8017833bdc09e0aef60277a80bc11de8040000cbf63aa8ad2923b405007493a4c09976a270265a31b14449421d682b2cd8d6a214a08eb01544093f1d501a87927a3a803006adb565a1006d57683b5600da6ed1b69a341411a52d040269ab45da0006cff01692b3f809a48cfd02691b485998cfc04681b32d62e06cf967a8133b00400019d002ce70167333919920600ce2010066fb3799a806cd366e81332197cc8c03662b319974c8a04658b2a191206cb0657325d94cc880564b32b195aca564382b2193de04c804f70127a8053d002c7a4f38131e53cc04c4a620813135892c4003624311985ec3f04622b111884c2e61f02b0e80587ac390261c30d985a06c3561a30c985808c284f08130ad84e9e003611305d3be90d1bb82b0513b890a1ba02304d3b69091b982276920e371034ec24146de06c1a4eba4106dc08c194eb240c6da089d44808dac0d696b34310ad2164eb190659eac9963006b495981855644b14055902c4c09672b1f58901ace163cb110359bacd560eb1d58802abd55d8ae80357c2bd15d6ae704579abc55c8aea57302abc15deaed571aba55ca0ca6e06c02c00d48ea450251d832c15406a3451527d53da08a3151928993e69e905),
    (2, 0x3bc806046ef102)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot31 : Rows := ([(93, 0xa1c0150ea86c0942ca170250a284d42406a0e50281284141aa040350100a7f8054009fd024fa80a7c53e4049ed4f601278d3ca9e4034e3a6f8bd8069c94e326f4bd608009b10139a9c9c08e5e71e023971c7408e5271a395019c98e4a72038e1c3ce086ed3631ab878614715388811c4ce200470b382811c1ce047080337f9bf408df66ef0237e1be8ddc066f53759bd80cde66f23789ba810dce6e5023721b8cdc2066cd365811b28d90046c2360011af0d60046bd35d9abc0cd6c6ac35b819ad0d666b2355821aa0d4c046a53521a880cd426a034f9a7410d346980230c185cc2460e3029808bfc5ee2f50edc28a900200503012580092ac047de3ee021f20f987ca063d81ed0f640c7a602003cb011df8ef4087743b8021318954084ba24c0212e092c084ae24812c0189504a624e12508f446421b0fa07703301424311f81090447c042391198108d44602360311688ac0845221d0211508a04380622310c88900c44222010f88601042a21302109084441e061fb0fc8107e03ec041f00f70107a83bc041eb0f487740c3c81da0f28187883c21e00ec8207583a8041d30e907400c39e1ce0e6872c103901c6020d400868c0433a19c0cd8186503240418f0c6813ad9d6acfb755b3e815da4ed17683b3dd9cecd7663b2dd94d5d699b45999eb475971cc4e4261312f893dd92cf416687340da04ccb58bac59a1ed0b08),
    (103, 0x3af00605902375d81bae80605702275c81bae00605502175b818040be05c04000102d0175a00c0a6050eb3038133ac809d6203027758014095d5e04eae0175680c091d580502080f81407804019f00200ed976b813b69db0ed603000076a80800000003b5005da602000000e8f016b080b56c05ab402d556ab0134dda62d1b6828234b9a2804d2d6898134400401a1402d080100679b3e4099e002cef010067080b37c059b6cdc0266cb358099a802cd2010066400b3100598202cbe65e8132c005962caf0265532ac09950ca765301b28993404ca4650b2640d92e02c930164ab2480991802c886448132153de040000b4b5a2acd164eb19310832d09656610035a0aca8c1e06b335992cb5652b0f584abe946e9bc1e8052c9564804b1c58d812c35614603035822bf0c0006b06581abecbfe08a630100000052f008029680547e0200a340151800a8b405454a2902)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot32 : Rows := ([(136, 0x1cc8e4e0472401391809c8404e3e0272c38f011cace3a0471b013951ca0e34067170138b009c44e2804710389011c3004e1270502381809c20e0c70203380009bf4dfc046f8377811bf0dee6ee03376009bd8de86eb033799bc8de06ea04374009b94dcc046e43711b840c00da8026d20100367009b30d96046c9364011b1404d86026c0360811af804d726b00235e9ae0d5e066ad0135b9ad4d58066b43599ac4d56086a9013531a9c08d4a6a3351019a84d4069e34e821a6c04d32698022f80080152404a8e0200502010000257808012a8047cc3e51f1818f687b23d703001ea008f480479e3b602001e5008f0804780023bd1df010eec047723b8021300954084a40225101127808934044b424c0212c892c084920225812b09200c48a022440111f89080847c2400211d0088dc466042310111b08d04600622e0111588b00844c21d0211508944380621a0111208884320622111008784300821601109885008424210107818008080440002001fc010fd07e4083ee1f6020f98087c4043dc1ef020f600879c3bc041eb0f307740c3b6021e50f187680c3c41e10ef8764103ae021d40ea81074c3a21d0030e787383981cb040e480871c38c0400001a701000d100867433819a030cb80865404324193020c800863831a04d3a68fb441a32d0d0569eb4ed638b1b58d299da78d060867b2c394c470e30208f19eece308),
    (127, 0xf5c017ad80c0d5eb404f590181a3d600a066f570200007a880c0ee074f50037a780c0e5e9c04f4d017a600bd2c05e9402f490100007b9bd9809eca02f727b2013d8c05ee2f62027b83d8409ec002f6f7af813db9ebc040000d0c0169000b46805a2202d5e01000000006ac00b55c0401aacd5402006a28080350805a8202d34682b46c0da02d1802680345c09a2c02d1501695b45009a54d130268900b42405a0e02cfb0167a80800033b8059da02cdd010066e3368099aecd60266a80b34c059a202cca645a7d00c000195a02cb1656010032ad95204ca8653b2940d93ec9a02652327993206c980164b00b2440592ac9002644b21c09690b34593ac64c420ab31591ac54c2c08b305912c50c2a08b2e309812cb0c2204b3f59598400d67cb2a30781aca0c1a04b0b585180c0d61060102580abf0c0006b065802becbfe08af92fe810000002974054b20200a400151f00a8d8bda0400a190150ea860080142ea150250a284d42206a0b502812841414a040350180a804053f802a004fd8127c93e0049e54f227880d3889be2f601a7253869bd2f58226ecbd204009b001)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot33 : Rows := ([(68, 0x1f0cf744d3033de9eecf70737043d81eb49a0067a03cf13340cf2878b262019e38f18789033b99d4c9820676b3a812f80cec002759013ab9d6c08eac754023a31d109760673f39c92e00cdbc6d7257019a54d1e4a90333a19d8cc00665f0133499b00800cd666a334019990cc6662033211904c800663131818bc0cc480261e31101001880c3e61d0300306182cc1406608012fe17ecbf4065f82fb97d80cbe8025bc2dd96e80cb685b32d90196ac04b52025a3012d080955cab404005592ac1558a9a085522a89540a9e54c2898314dca6c53529a14c8a62516288133897e14521290147ca3c51c28d9434978105092838113b49d84eb27513a09ce4e226e93689964b90b26b13509a24b6042639314984062cb1610a680c58a2c31600ad054c0a2bd15b0a5c0c55c2a814a018a90045440229d14d8a6052a29205106081434c061c30de06840c36a1af0cf8186042f21710c60206002f0170030bf85dc2de06f217903765b24d816b3b54d7e6be75d2ae695b4ad555caa8d1068774149a34cfa64d31d971cad85672a314c09f8f166c8b599a9640f3d79e3cede74f3979c3cdde6cf3569cb479e68d8d6b135203db3ed2068eab31594aac54b29f90387bf3c81b68abc55c29c948ca164ef26c13249662c714f8820356da06ce047c71af2d1a6bd35d811ad8d6b6b4b5a1a22be95f42e7173687943c35b5ad41220e),
    (102, 0xf270179300c0fa06af250379200c0f6068f230381e40cde440601041820010040fc0401e3e0303b81d3c780de3a0303978e0140e1e3604f1a0178c80c0dde300503678b8140ca06205030016c8359409e8af447a101803d0de820400f4001000000000079f80bcf80401aa4ad42b336cc11aa2ad32b281b5fdaa0ad233d959015a9ead12b181b685a9404d49016cb3661a8e06d46016bd808035c9aea0400d746b9b5c40c01a8802d42016a034fc09a7ad3b0268780b3e80400017ccab82a2b034117caab72a201afc57c8ab6325950c157c6ab52a101afe97beab029eaff0157bcaaf29e01af7555c53b035ccaa88a5ebbd045cc2a84a5c06ba35cbaa80c7252d055cb2a7ca5806bab5c92a68a4ebad055c8aa64a4c06b9054c14940d6eea8d28d2e04116eca8c28c81add5516518035b5aa20a2a06b6554294480d6c4a8228781ab74055b6adf02562ab20080158eac65622aec11580abf55f2af5574a86065552aa5550aa7552aa91512a833d59d4429528a935492a4551ea8e5401d38214f8a7a0243b20a09f689a0443aa09c9f40688143a2098b8a4f905439a0949f00688a437a0809e688c05437207c9e40686d40f13c40d09281327321501109081227281a11d0224e40341b20389c28400441aa0349c006834406137c0d06280926e01a06903281840ba05502880f405201cf387420b)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot34 : Rows := ([(72, 0x103481840aa05101e80a4039e70e848160a3df1ee4e70067bb3dc1cdcf780878f3c5011e30f1278d03003af809d68eae047553aa011b64dac68e03003459a3008cf40267633999800ccd86670233519accca0666433081192804c8463f0231c0098c4c5c04006230130e009868c400460c30481181c04bf85f9022fc17d408be6025c4012de16e408b625b402002d50096a00400b44025a001002b51574ad6065622b0156ca280855a2aa811560a9a5592a9821548aa054c289953814a8253f29d14e0a2e511267930020a6e53529914c4a2c51026712fca661252b2949490a4450e25e831484a3e51c28d943497851d0728500941ca10044f727a93c09dc4e326f136c9984ba0927693ac9d04e727113749b44cb25c93a4289ae4d225b8193509a24b626a821320986044c526113180c9644ad254018b185822b5153820b0c5802b41530b101400546022a10114f0a6452c2930414d8a6052a29214e02881c4081bb0d705d8143541a50d006782dc0a1890c085e42e208db26d0b5edaa4c0c5f32ef1732ad455c2a891328764141598a8a52f27db679af0d4a156c735f97e0ba2440363c19ad2d6d6b5b5a9a22be95ce21e5ad81210a6b1b539a98be25f02f7172ab935c7add16d4b645b0ab710e487043621190668303e11ebcf3e7933b91da8eb074539f1b74d282ca15e0ab44161c20da05f9ac811e28),
    (68, 0x7e280bff9fe4fc2037e080bfddf7e04fbe017f63ee809f7202fb8017f2bed809f6a020000fb4017d980bec80401fbefb1027d800bf5c05fb6fd6020000007e780bf55f9c04fd47e6813f2805f98fc9027e5bf2009f8efc6026d8b02d7768986ceb5dc1801baedd8026cc3655a8e06d815f9ae95106d920500006bab5c009ae6d746b701b54d7ceb9a43bb59da960cd515f2ae610ead49056a400b50405a80d3e0269e34ec09a3ed190268f00b470057f2bdf55814f411754b9254d149c116fcb775469468115bcadb020056c2b2d5b206ad05672b2550e08ac8561812b19576ac7560822b0157caba5432af015568ab2556aaad514a843d61d4821554aa8552aa91512a833d59d4554c12a9e54e2a5d52aa813a7832a51524a8f5472a00e9ca900753e80a9e94f604889437a0809e608851424a04c9cc0883d41b20389c2088244112075036810405a020f3a74309)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot35 : Rows := ([(50, 0x24a904c94e064932088112488204a40324810380891e40d0224710300891a40b0223c9018088f04052438191d8806044752010111d0802044711ff8111b87fc044651fe8111907f8044611fd810be0045e202000000000000002ab011548089e4044e202000000000000001b2010d800be1df0cd8c6c3316933c6883411978bd049920bbe09b00bf25d22208cf864c31d171855f5cfad7d53ea5f50fa37d13e85f3cdb06a830297c8bba5cbab4956caa044ba1d104c5642a194b49f2fa06bfafc574688133d992cc725c5226c9b661b2ad946a3b519b2ed9603a81c80d216bf65fe2fe57f0bf75efaf797babdc5582abd55caad55294f4a7853b29d14c97f6bfa07e81d85d74ebad5d52ea5750b925c8ae4171ea9a54caa6152ea8f2939498a4a52428e2eb17560f70398bae056fcb7d5be2ddd6ecb755ba2a35518a8b5452a24a3451928c145ca2cb805bf83d01e6071174432231112888443a1bd0dc86d436208103e81e40ea0549e64f227893c09d088b44502880d42e854428a14109e849424211d08c813409204502080f27313949c84e3271214d0a40a004f81a05d08083d41e20ed06c83541a20cd01c80d406202d0144e1270137c9bc4dd41fa0f813809b0338b99d8ce6672330197cce267033799b8cda651328193cc9c5db2ed1764bb05d1205102481040720019d4ce807803a81c80d23c18b0c5003001600205),
    (93, 0xbec3228130097d6644035f5190c0979863e025eb2f2cc7a06bca31e012e80c6a04bb65cf98d00d73c633025d92e74c6406b83316812e08c580400ad555caa8d05208ad055a2a7904808acf559aa7504608acd558aa6d042ad7055652ab152c81c04564aaad52a81b045602aa952881a045642afd552a9340c82aaf554ea9140bab1415586ac255e2a995208160655d2a9151c814044cd9794093345e44d601a660bc4049972f0a6a40d32a5df024ca1778093265dd024c91770092fc5d7024be97593180697b2ea0125e8ba6049792e90125d8ba0049732e78125a8b9c049692e6812598b980487e2e08122550fa5c00343e16fc0912487b2df01a1e8b7a048582dc0121950ae5b70342b16d8090aa5b5023f196c008ff87e22d7819f84b5c047e02d681000000001db804eca020073c0139d008000001a4804d200267d32698ecb8e0867a32518e0b880867932498dcb860868a33c1920c6c5c2053321908c625bc04336198cc826302dd8299a4cc464031796e814cce66633098fcc5c5b90630617f0bf05b40430597ecbee5b30430f1828bf45f62d9029824bf25f52d882159ca8c53027e021588a8252b27b821584a8052a27b02157ca7c52827a15a414ab853929193bc10ab653829113b810aa453729093b410ab455129b14809d80a54f29a14789d4557052aa9550a9c53328e93a418a9853128d939c1092c41402),
    (70, 0x3e4405ffeff302007ff3fc9f2006f8f017febfc409ff2ff77c701be3405fda020000fec7c6013fe1f1604f8a017f580bf9dfcaf89037c400be1405fccf84027c180bf85fbef81037f03e0009f58fa7027d7beadf4c0600fa5017d200be7c0400000000000001b12685026c41a11c0a06000000dd6016c199fc09b0467e026be19dc09b400200d9b016c8b6057e6ba544182b5f97e0ba24400235f57deba143f8235e80401aea02d72016b835bc09ad2be95ce21e411adad685f42e6d0f00ad666a9b52d7ceb9a43b8335397c4b954390235357c2b9443882315ccb604c5632d31a40d8a865802629995d8ca06c5132a813140ca804c4f329813138ca404bee32381301d7da64603)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot36 : Rows := ([(75, 0x5b780adb404016d0b670200005ad80ad596aa049a64d2267d32a95f2ef832689342982034cda6612fc069994cb25f133a089934c925e40d3129874c025ed2b45d4064c2a60d2fe97a4ac974c192c89634b101a5752b895803447a23510887a41696f4190fc87c42c1f8c110c486042d21590565b60642f21710b285541516d41909c0284b0142280a0e805070027ed3f59f94fc27cf2d7031fa4fce7e43f01f38b5a0c685013419a1c0800d020267e0133b8099bcce20466e0132d996008cb265632e81994cca40465132799380cc8e64531f0198d4c660462a0100313989808bca5e22eb81978cbc05d52f3821774bb85d2032ed9764bb05d1042e51724b90065c12df96e0b60084a124f926892045a20703127493847d0324b124c8f20649424891dc9300848e24691d00c90848223d91d88aa4030624011f88f447522a1008188be45e22e8191608ae4530320a104480c06412207901082c0840c20590040c8144082039000107f23f81fb818618043060217d010ba8085b405fb6fd67d7beb5efce0270037f9b8adc36e08519fb2dac0e7ffbff9ffafd57e73eb1f52f796df851dfa4da40c7ea3f35f56fa87bc36f9fa2da3087e23f01f7afb770236698d0c6460330057aabb55d8a6ad35098b44a22450c87fb253128c90cfc37de3eedb4436dd26e8b73db9cdcd6e6372db94dc96c9afd974e8866e83721b8edc611),
    (73, 0x1ff2fda027fc3f6009faefae7fb81bfd9c02dc4037fab7fdb8406ff46feb7000dfa602fd0017e7bea809ff802ffb017fd00befc05f8afbe027e13ee809f7202fc17dc0100003e75f38f9a7cc023e5c05f32f9b7cb01803dfdf1c04f7d7c8be340def802f7b017c83e3009f1602f8f7c501003de80401c2ce1c6d701b855b5a04e1b70a36ac0dc26e1a6d501b849b5204e196d4013861b4e04da60170bb69409bf8dfb026fd37e5bf006deb01006f500b7a40401bd002de701006f300b795bc804dd3016c480b61db160400d85016c100b5f0058c4c6062db1456b06550662f3174098aec540262ab1498b206c4f627012ffd7fabf45f52d48c860cbee5f62f300d7a2bcf5e6af296a063c065d02e7808016f602b7901)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot37 : Rows := ([(55, 0x7f3bf6809fccfd8027f2bf5df5c06e017f2013709fc6dff036e03f89bfa06ff3017f900bfc405bea02db86f90136d5bde04fcc7e5813f29f92fc8037db00bed5f8a04fc401007e180bf09f6804fb3017d93f0409f8002fa77d3013e8df44fa1037cebe71f2a06f94017c9be6c09f12f7f027c43df5f2206f907c2813e1005f06f8f027bbbdd9eea06dae70e383c0db5ae0e0270db83409b54e1a70601b6a5c160400000000de86f3379c0dbbcddb6eeb77011ba4dce6e581b745b9add06e5022ebc04000171402fdb7ecbf59f5efad7bf3809c00dc16d60509bfc18df76fa36ddbe208ff07f7bfb9becdf36db0515be010e1970bb829c0eda76d33861c12e0809)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot38 : Rows := ([(66, 0x2026030120180880c041ca0e2d0380b80c0580602a03014017fb385409c2402fea70881384005c1cde27f201b82dbbe04e5f731388c0dcbce2202730b88409c4002e6070f81393dc9c04e4201007208080390005c7ee3e0270080b809c000400df5016fbb7d009becdf302006e780b721ba4dce036e8b741b9adc704006d6b71009b58dc56e181b6a405b4802da3016dd80b6f5b7404dbc6dc810000000000300c057b002bd7010000005e300af097820400b8b015c480b949ca2e2f7173871c1edeb6f1b6b829ce2470b063ff1fe0fde716386dc1adea6f0b6ac29ee1e70a0638adc34e0c6f4b781b54e1d7098438d9c6ae34719b8c9766e37718b8c1c0c14dfb6fc37b9bdabae6fe37e9bf2dec09)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot39 : Rows := ([(111, 0xe1970c013829c12e08036ff80b7f9c040400dfc016fd80b7c805be2df7026fb37c009bdc02de86f3813779bbaddc036e600b72dba404dd16e837280db84dad026e0b6b1b8a06db8016dbb6f409b78db6026d4369db4c06d270169280b3f8059d402ce80165b305809968c1402000064e30440991cc0f0263e00b1e8058dc02c6c0163a31a808000188a02c4c62181312988404c4161f0130d405878c330261d30c8080185402c280160eb06c0983402b3b0159c80ac7c0562402afe571012bc0055eeaee0257aabb4095d8ae9025742b94094489de3fc81a8893b87f703504274cfbe069f94e79f6c0d3ce029e1014eba7553a89d04e626dc193829ba3e681a511218049424850125212809080349a24000927693247f01a4e52628fd03497a4b11f40692347c8124a92428f70349424811ec0690448124051f68f44658323851a0048e846fa3380d1cc8de46681a3711b28ca0346c2355192067f23f81fbcfb87d83e5030fa4047c4023de011d78dd80875a374021d98eac6e40639f1b5010e9873a368031d20e706ce0639a1cb8d900c71c363021ca8e306c2063931c58d800c6dc36c1b58d946bc331061a38cd80869c34519a018d30688333031a10cfc6600633e19d8cbc0c5a202e527173891c38e16707b7adbc6dae0a539442dc9ae2872581c03e01d00d8063931c4e14d725043981cb0e217103985cb4e5907),
    (25, 0x80380c0180600a02e2d80239400c000001c4ce49027fd80bfd5c2a04fef017f4b84409fc6e0e6f101bf7405c8ec2402711b989cb806e2272d8100395c040001c80e410271cb8edc7406e3671a0138d5c6ee3303)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot40 : Rows := ([(83, 0x63e80b1ec058f202c73637b1a80d896c4762181b12588cc420362030fd87c06c3b61bb0cc0d872c3661901b0a40584e02c23010061000b07805836c1c0260c80b055826c106072b841400000166cb3a0259aace008000163ab1e0200005882c44095ecaf257701abd15e2aed03575aba95d206ae75732b940d43ea1e50327dd37e0a00009e6014f000a7753b69d24e726e4153b29d84e8a7353700a9d54ea27413989b74eb03251d28a9404840224f927a93048fa3741527493649923f811270935498a3f41125c92d49623e811252925490a3dc1124e92449023d81121690947fa3e119e0a906482a3f11ea8cc0548124051f68f4465a40c191ce8e346fa338111ca8e246f2334111b68da46ca328111ae8d646aa32410ff07f63ef1f68f980a7f43f99f74fb27cb053f81fbcfb87d83e51fc41800007d00200003b21d80eac6e4083a91d40e6c714343051d28e8473a368041d18e80738367041cc8e6072e364041ca0e40718361041c90e3c716360041ba8dcc6d236219a828dc06de3661af8cc8146d836b1b28d7866236d061a68d2468a334041a58d20688333041a08d0067e3300419e8cf067632f0400738b989cb8e4271eb88dcc6e5f0873c39ddcece7573a39cd970c71739395429c9ce4872332d5966c9b646b1b58d6c4461a2bf55dea23510a81d3f09c04a1a5052669224700eb875839e1c68d19c9ee431e),
    (54, 0xe5e0172e80b96dc7804e9e734813a75cd004e9c73381399805cca02e640174680ba31d160400000000000000e8001729b95809ca40200e4d017260080391005c62e360271bb8d5c600600e2471781388805c3c02e1d0171500b8a4040000000001a44d2602690b4900800019f8cfd02000000672b3a4099c8ce70200)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot41 : Rows := ([(108, 0xe8901736ba1c09cd6e8502000000734ba6409d3002e6774b8100003a4c040001cf8e7a73d81b9e1cece740373080b969cb204e5101000072580b9280401c8202e3b71d0138d005c6ee3302717389009c5002e2701710b88009ab6d59026ac00b4b9a5804d2b0168a3448099e002cee0165f00b2f00598ccba02000065400b2c195cca603656b2940801944ca00264f80b2699300400c930164880b20805684b400259f80acad652b2803005822c080960202afc57d2be40d4549ed0251427ac09464a264f481800028513ca04a1c50d28493c608a19508a7880c0141ca0c0250580a81540604009fe014fe0080271d38a049c4014df26f13760672f396811cb004e3c71c38d819bcc04df66f9378819be0de0046ef3769bb0dd4086b4350811af0d746b234f821ae4d6269e033581ab8d5a6ab34e829840c1c60d0330017f8bfa065ec2f517a40c4ba25b0212d008930494249031108088a444e21f0311308780843a21b10d0860103c41cf020f507a03c01cd040f3877c398061de0ee076c3b21cb057453a21cd8e860474b3a51ccae9504)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot42 : Rows := ([(84, 0x1958ca9652b21c11940ca10264f00b26193204c92016480080320c0590202b4901005a300ad0c05680b410259f00acc966004b2d596012ca5650b2a035922c8963606b1658a012c300401612b08025812c0c0960002afa57cabec0d462a2c51327cd3d20aa1a50da8594249f14f183286142aa114f8278815418a0d0250500a80d408049fd014fd80a7b13d49e435007381538a9c6024e180a6f13769bd0339980801cc004e5a729397019ca0e5604725391811c80e3e0471a38e1c6ce3a0870a383811c1804e08703381019be4df46f53789b8c14dee6f43781b8810dda6ec3771bacdd46e10635d1aecd6c6b23521a7c18d706b53589a8cd3c0a6ae3569abcd586ab3511a741cc2e61502309184408c1c60d307819808c02045ff2ff17f40cbd65ea2f4818fb87d83e51ec8670144c2020025e0112d895c4b80625612c81094c4a20424e1268109204942491258208e046a042340111908c446006227114088c43e21105112888843c2100410d886843821910c083c183d01e90f207803a41cd060f3078c3be1d10e60287703b61dd0ed07643a01cb077793bc1ddcebc75d3ae1d32e7f7348561d50e9e0c80d405e01f00375b3a61cfce680acba81d3a16eb574bb9f5ccee9f74e033b21d8eec57623b0dd84ec17603afd984a2e7633af9d7ae910f7423a0d97acbb653a8a544ea133791acc4401e1746ba31d16e8110),
    (80, 0x2058ef175d81c0adddeeb9038153bb5d6e0702f0181700c0b40603ae9b0274d00c04c040201602010070100781bc25d5406f02754813c21e02ea7037803c1dd4c06eff752813c19d4804f05751813a8805e08ea1027763bac09dd4ee977401803b680401db202ed8010076b80bb580401daa02ed4769813a39d2404e89017453a200801cee02e7273c39d80c01cc602e6f0173839b8080001abe0200d5c016acb555ab406d546ab8134d40401a6402d2f0169634b409a5402d170168a80b449a2604d026800100000033c4059de02ced0167000b3799b604cda0166c0080335404000199c02cc566032e991408cae657b2a994cc8805)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot43 : Rows := ([(47, 0x1de30230275cc089dde06eb7810bbb40ddca02eaf771013ab1dbe0501c74d8140640602c030120180700c0280600c03002017553c25df806ea977d813c21df404ea6783bbe40dd4aef8020000000076bbb55dac06ecd7653b31d9608ec87623b040dd8eec37633b0011d2ce95020074680ba1c05d0ce8a0274200b9f1cf604e750173a39e009cda02e6c738013999cca04d0d01000067b80bbc9de0eb87543a79d32e7f7348551ddc14ee77723ab9dc209029814409ddccee3756855ddc010f067823bddde8ea37513c15decef509)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot44 : Rows := ([(73, 0x207cf5a79281c0f5eb0f230381e3d5de44070410182000c0fc06058f020277f80c099dfc04efd0177dbb4604606ef8767013db5ee6f14037b63c4c09ed6f7278901bda9e2204f717b4bc400dee0f0f0278700bdbde1a04f6e786013d59eaa04f547a9bd480de8a0200f4401007a180bd080401e8202f400179fbcf809de202ef277801003b9405dceee4027733b8c0801d8a02ebe7643b100dd8eec6761baf41001d52ebb027543af1d7406ea50175000ba7c05d6402eb4758813acdd60040000000000d430169f80b4f804000001a7002d1d68e010033e0059ec02f5c7adbd65e4ef267923c25df8eda7693aa82c0f157818740be053020790bc21df4ed97683a9c2c2f0b780863c81e0eef976c3b3dd4cf0a780043cc9e62f30797bcb9e5af2c795bca9a1cf33794bca1de61ceeb7743b79dbad0c7763ba9dd2edb09)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot45 : Rows := ([(102, 0x1deeef677a81bbbc05ddcef2020077600bbac05dc402ee1773813b99dc004ede0176bbb5809d9aecc76581bb0805d82ec802763bb19d8006eb9754813ae1d50ebc0375780bab9d6804eb3756813a91d46ea2036ec00b6c9aa4ad42b3023679a94040000d956a381363c05afc02d780100006b800b5d1adc0400d6c016b480b59005a9cd4c026062f99570545045fcaf7d56053d045f800afa4057c4be05ee2dd011778b9955114bc11754b9254d149c1174402b9c015caae4d71e06b7e5bbaa34a3408ad9015682b380958602ac7560812b0157cabc0355a2ac955aa8a045532aa9550aa554482aa79538a97035482a51524a8f0444ca1d90504fb04444a1bd0404f30444000a1e4050e487043621190660a851424a04c9cc0883d41b20389c208824411207502080b0540b2069030815407a02818d180267a01339998008cce0266b332811990cc20464a0131f990808c700262e31881187004c4061a02306182408bf85f9022fc17d408b88025b92de0116c4b680456b012b1158008aaa025592a9811548aa054e032a094fca745170429994dca6a53228b0294aca525240328e9484a3e51c0427b93d49e04e326f0293a49da4eb27413889ba0c1890c085e42e208f5c7adbc91e2af09781bbf1db4ed27550571eb218f517a7bc69e980903b81d40e5ea0f4e78c857de9610f6f7b73d7debcf0f7873dc1ec2f6009),
    (26, 0x3d6a06a04f2381a3d600de450337ab81bd3405e30f4a0278bbd240a05c0302b7810140a00604aefe028113bedda20701f0178a3dcdecc06f137b2813c49ee4f6403788bd8c09ee2f6202000000007a0bd01e8406f3679abce1e6e08f327983cb40de62f2f799bcb011e0cf0502)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot46 : Rows := ([(75, 0x15acad80256980ab440559aace56781ab19588ac10355f2afd57aabc0455baabd51806ab55572a2c0d562ab2556aa295660aaa9553aa99550aa5544832a8553204a9f54c012a6d538a9754e822a4d522a905492a3c1512c887427a0ec1000010fe028780143aa1b909083504439a1b508e8340443821b108c83343882a09d03e81240682209503c81140602208504481d408202d0460c81940ba059030815407a0281c00d1268b02000033c19e408cd466833281998ccc4661030000324192408c8264031f81800018d8c6e0463031798b80cc3e61d30d01982cc14609032fd97e8bf2065f72fb17d40c0000b845c3022dd96e8b72065b32d916c40c00ad056a022b280958c04abe5602b0819560aac553032a81544a9e54e042a214f0a320654229d94600ca7c53f29d145ca800a53629a14cca6a53228b0314b8a4c0452c2928114a0a52524295021480a3c51d28f9470149f44f22729380109f04f1272137c109e84f5278138c9bc4f60627613a89d24eb27413889ba0efc57df3ed5f22f8d7c43dcdeccf4579ebc502d0f7d7b6873e1dee4f647a23cede24f7c7b58441060770327c33dc5ec4f4379cbc402d2f7b7b4863e75f36f987cbbe59f2af947c9be49b3ed797ce3e69f32f5d0f7aabd4de90f476d8b675b28d776b7b02d7f0bbb5d4adf55848984442141078672333186caa81887ab3d51ea4f461c),
    (89, 0x40f9ed804f6a0181c3da009ece02f6579e40d40dec6f3a027ff80bfe5f7ef8e037f980bfb405fcefb67c481bf85f62f81037ed3dfc09fb2fdb7bf01bf4def404fd57e93de40dfa2fd47bc01bddc05f98f76027e5bdd409f8ef74027e23f0c09f7afbc7dd81803ebc0401f5802fab01007d380be9805f4afa4027cf80bd71eb604f5a01007a8bd3c09ea0f4e027a680803ca5e64f3003799bcc5e5ef280479700803c55e4ef2603789bc9409e2202f0b0178500bc7de3a04f1e78e013c6c04000001baadd7026d78080364005b1c020000d7d016b9b5c5adc06d6b016b40080359405ac602d51016a780b531a9a04d496a3197c0d812bf75be0180002fbc057d002be55ef2dd80d7c6bdd5ba81af817b8b745f0822ee5750040000ba1015cd80ae6172204b965c8012e4d71eb9403)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot47 : Rows := ([(114, 0x3e05fbefb1037c03ec009efefd7027bf3f6dfac0600f7a7e7813f55f9c04f787ea3f340c01f4ef9f7d301803e89f3cfa37d0823e75f30f9c7ca823e6df2cf93037b83dbc09ec2f607af81bd65eb804f58017ab00bd540401e98f51027a83d2c09e9402f48017a13d0409e70f3779b01bcb5e6404f33798bcb00de5602f2478abc9c0de46f130278d3c7c09e3cf190278c00bc3de1cf0d03701b620d080600d990100006c5361c09b0802c6762b19680d8c6c5332b81b1818a26550362c31558a406c055f699180d800beb32201aff57d46430300005ea2f2cc7a06bcf5e518f00d768b9f31a01aec173a6320300000000004d52668bc8069a74cb97840d3489952ef81a6713329964be0226292fa5d6034c3a5ecba8069834bd174c0d12687d2e001a2410f65be03446a1e8b7a06000086342b96dc0d0c08562db01a1710aa5b503000000000000003fd1f88b5e067eb3f096b80cfce7e02d6819a18d0604680010033819bc08cda0265c32c99580cca064f327019798bc65e02ea821768bb25d82e882129492a4130325112488200649f24810380c92e49424891dc1090a4782028192088ec4030323f11d480406415209103c80808409204101c80008000000000000fc57df3e21efaf737b6bd99e8af3d78a0591f6a18ffe7f93fb1f84fba7c2859df6810fc17dc3e0df6408fcc7e4bf1df8cf777babf2df94fc809),
    (10, 0x20800303d7b60140e80606ef680281a3d95e7807031017dfbfdc09f7202f897f2bed80df08fb302)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot48 : Rows := ([(86, 0x81e008040d8040206602fde017ee80bf700400000001f88fc0027e100befc05f7afb77de01bee9f7204fb67d8813ed1f66fb0037d2be8009f3a02f9a017cc3e5c09f2af947c901803e4005f1c02f8c7c5813e1df12f81037c13e15f08f80047bfbdf1ef4f77047b93dc009ed602f6a017b380bd91ec204f637b0013d6c05eb2f57027aa3d4de8e06f4f7a7013d31e96f49037a23d09e6606f3b79c013ce9e6e04f30797813cb5e58f2a0379300bc91e4404f1d78e013c69e32f17037893c3c09e2af1178701b859c1edae0370a3835b5606e1370636a80dc14da802704b69c09c0eda5026fe37b809bf4df96f681b7dc05beadf4026f937c5bde06de3016f080b78005bbc02ddd016ed80b769bca04dd201006e7b73809b98dcb6e481b72005b7a02dbb6dd0136e1b6edb56da023f69fa6ff97f3bf841607f0398183f61fa0f6e7af3d01e6af0c0b33fe1fccfe00e7ebbf3df94fae7d53e8c2c6ff77f2bf7c29faafd27e73eb1f52f796dfb691ffeffe7fe850431f98fc97d3be89eecff37f93fc421fd4fe97f43f1df8cf9f7cf3dd1c22e107f6bfb1fd61440e)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot49 : Rows := ([(78, 0x2006030020180080c0000400000000000001fc202fe0017ef80bf51f9604fd3017e880bf4005f9efca027e6bf2009f7c02fbd7ddbedc0df74fb8027dabec409f68fb27d801beadf4cf9c037d53e8c09f50fa1027cc3e5809f2af937c901be3405f18f8a027c43e0409f0af837c001bdf5ef4f77037bc3dd409cbee5c71181b969c4204e5870f81393dc9004e4d01725b92409c7a02e3b0171c80b8e1c7e0400e360171a38c809c6202e2a017143899c4a0600e01016ffb7f409bf6dee026fd37e1bda06df6016fab7cc09be4def6f801b791bb404dd1016e6b73c09b94dcc6e481b71c0401b8802dbe6e137000db7802dbb6dc8136d1b70db56db0236b5b52da66d18238b1c3ce1b70a3835bd4de16d58525ff8ff07ef063865c14de86ef36a1ff6fef7ee84402e0150098043975c2ee076f3376db4a14c7fd3fb9fb81ce157093fd9feaff4057f6bfb1fd6fc77e33e7df3cf74708b841fd4fe97f4050c39c1ce0b7043789bbeddc7f23f8dfc41400a)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot50 : Rows := ([(94, 0x20400301f0180f00800000003fd00401fd00200fe201781bbf1d5406f0177d3a9c0de00ef975301bbddd4804ef6751813bd1d4204eec76f013ba9dd2edd0377380bb95dc804ee2770bb7c0dda402ed00176780bb3405d9802eca01764bb5009d900200ec5762013b09d82ebf0375f00bad005d64eb102757bab9d58eab0474200ba31d060400e8901743ba1409cf20200e770173ab9cc080001cde02e6a736b9ac0c01ca002e4e72401393005c92e4a0271f38e009c6a02e337190138c00401c56e2d0271480b895c4ce27037113881c3a06e1a70c01384c05c2402e1001706382409c16e080270000b7f9bfa04df96fc37b40dbe8df3026f8b7c1bde06de96f3b7400dbc0ddd026efb77009b9cdcd026e5b729b9206dc3016e0b70009b74db9026dbb6d9b6a06daa6d38136b1b52da60375b3a81d3ae9873f39a02a701a80bc03e00616e9673e399a03301680740081e04d0258123bf9dfae9473d39902ad01880ac0360021ae9b74d3981cb0e4071cb87e03b01c80dc0520190000d72f404e02501180802bfe9fdcfdc72eb85dc0ede66edb69601700a804c0202961ce5b72cb8f1c75007803401600814809)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot51 : Rows := ([(78, 0x206403031018180080000000406c04020220201009010080280bdb5eccf14037b5bd91e2406f697b13c400dec2f0f027afbc3409ebcf0c027ab3d2009ea8f527a381bd4405e9ef4d027a63d29e9206f3d0179d80bce405e7002f360179a80bcd1e7e0400f32017983cb809e5af2b79501bca405e3e02f1d78d813c69e30f1778b02003bc405ddeeed02775bb7809dd4ee876e81bb9805dcaee3027713b7ddc006ed3764813b1c05d86ec5027603b09d7e06ebd010075d80bad5d72eb70375980bac9d6004eab757bab1d5a08ea9752ba89d3e08e9c0174d00ba5dd2a04e8b741813a2005d0ce850273eb9ec09cec02e747398139b805cd8e6b02733b99409e42f0b7843c05df4ed97683a9c2b702f814c08031e0cef776bbb35d4902e814407c2207103781b3da1ecef0477a3b55d94ea10af40b604f01e0e7813bfe05902b81502c06202b00d800bbf9dfae9473d399204d025812055435df6ef877abb45d9cecb811c08a0421520a)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

def negativePlanPivot52 : Rows := ([(86, 0x81500804090040204202ffd01007f880803fac0401fb2fd67bf01bf49f9cf79037e8bf35ef006fc97bb013f21eea04fc67ba013f0df8004fc1017de3eedf6e06fb97dc013ecdf64fb0037d680bea405f5002fa2017d080be81f4804f9e017cd80803e6405f2ef96027ca3e4df2406f8f017c5be2809f08f837c13e001001eb402f587ab813d55e9004f527a9bd1c0dea002f4d7a7013d29e92f4b0379f3cd009e6202f2f797013cb1e56f2a0379400803c9405e40f2379101bc7805e36f1c0278b3c61e2ef1904789bc45e1cf0a04783bc1409e0002eff0177e80bbe5dec04ef877a813bc005ddceed02774bba1dba06ee4771813b85dc0edf0376c3b59d8c06ecf766013b39d9604ec4761813b05d80ebf0375d00bae1d6e04eb1758013ab9d5aeac037533a8c09d50ea575101be19ef6f717b4bd89e86f39788058a08303b819063dbdebef4179b3c3608103a818843fe1fccfe07ec3f41edcf5e7a03cd5e1816581fc0e60601cf6c7b540fa07b03c05816c09e03cf687b3bc11de8ed57653a8607103781b057439ecaf637b03cf1e74f3781ac0d206615a0a)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 8 13 t.1 t.2)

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
  | 28 => negativePlanPivot28
  | 29 => negativePlanPivot29
  | 30 => negativePlanPivot30
  | 31 => negativePlanPivot31
  | 32 => negativePlanPivot32
  | 33 => negativePlanPivot33
  | 34 => negativePlanPivot34
  | 35 => negativePlanPivot35
  | 36 => negativePlanPivot36
  | 37 => negativePlanPivot37
  | 38 => negativePlanPivot38
  | 39 => negativePlanPivot39
  | 40 => negativePlanPivot40
  | 41 => negativePlanPivot41
  | 42 => negativePlanPivot42
  | 43 => negativePlanPivot43
  | 44 => negativePlanPivot44
  | 45 => negativePlanPivot45
  | 46 => negativePlanPivot46
  | 47 => negativePlanPivot47
  | 48 => negativePlanPivot48
  | 49 => negativePlanPivot49
  | 50 => negativePlanPivot50
  | 51 => negativePlanPivot51
  | 52 => negativePlanPivot52
  | _ => []

set_option maxRecDepth 12000 in
def negativeSeedPart0 : Array ℕ := #[
  0, 1, 0, 0, 2, 5, 7, 17,
  23, 24, 1, 3, 4, 1, 51, 52,
  62, 70, 96, 108, 109, 123, 125, 126,
  134, 142, 145, 148, 150, 165, 167, 168,
  170, 185, 204, 214, 215, 217, 237, 239,
  246, 250, 251, 252, 257, 258, 260, 261,
  263, 273, 274, 275, 279, 282, 283, 285,
  287, 288, 290, 291, 292, 294, 296, 297,
  298, 299, 300, 301, 302, 303, 304, 305,
  306, 307, 308, 309, 310, 311, 312, 313
]

set_option maxRecDepth 12000 in
def negativeSeedPart1 : Array ℕ := #[
  314, 315, 316, 317, 318, 319, 320, 323,
  326, 327, 328, 331, 334, 335, 336, 337,
  338, 341, 344, 345, 346, 349, 352, 353,
  355, 358, 360, 361
]

def negativeSeed : Array ℕ := negativeSeedPart0 ++ negativeSeedPart1

def negativeRead := fun i => negativeIndex.readAt 4 7 (id i)
def negativeBasis : Rows := negativeIndex.rows 4 7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeShape : basisShape negativeBasis 53 4 = true := by decide +kernel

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
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext0 : pivotContext negativeBasis 4 0 = (0, packWords 0 groupColumns0) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt0 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 0) 0 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 0) 4 4 0 0
    groupColumns0 groupContext0 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns1 : List ℕ := [
  0, 0, 0x7ff, 0x1fffffffffff800, 0, 0, 0, 0,
  0, 0x3, 0, 0, 0, 0, 0xfff800, 0,
  0, 0, 0x3000000, 0xfff00383d, 0, 0x700000c0c2, 0x4, 0xf8000000348,
  0, 0xff0301c000000, 0x18000000000, 0, 0, 0, 0, 0,
  0, 0, 0x20000000, 0x30700000070500, 0x10, 0x1800000180200, 0xc00000000004a0, 0x46961004694800,
  0x1300040c0000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0x300000000, 0x521000000, 0, 0x1ca0a8000a00000,
  0x10200848021000, 0x4050800400000, 0x1a948609094a000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x202000000, 0x400000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext1 : pivotContext negativeBasis 4 1 = (57, packWords 57 groupColumns1) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt1 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 1) 1 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 1) 4 4 1 57
    groupColumns1 groupContext1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns2 : List ℕ := [
  0, 0x1, 0xfffe, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000, 0, 0, 0, 0x7ffffffff01fe,
  0, 0, 0, 0, 0, 0, 0x7ffff80000000f0200, 0x78000000f00000,
  0x3fff800000000000000000, 0, 0xc000000000000000000000, 0x1ffc000000180000000001c00, 0x2, 0x6000000000200000000002000, 0x404, 0x1,
  0, 0x3ffa03000000000000000f004000, 0, 0x7fc000000000000000000000000000, 0x7ff800018000003800c00000000000000, 0xff803800000000000000000000000000000, 0x3f0000000000000001c003000000000000000, 0xf0000000,
  0x1ffffffffc70001c000000000000000000000000000000, 0x8, 0x40000000000000000000000, 0x600000000000000000006000000000c000000000008000, 0x810, 0x80000000010000000000000000, 0x1800000000000000000000000000000000000000000b020, 0x1ffffffffe8000000ffc90786483c0000001e4800000000000004200,
  0x20000000006000000000000000000004180000000000000f00000000, 0xffc00000003e00000030040188000c4300000620060000000000000000, 0, 0x3f0000000001c0000000c008061000308c00001840180000000000000000, 0x4000c0000006020000000000000000000000000000000000000000000000, 0xfff8303000001f84400000000000001a0000000000000000000000000000000, 0xf0000000000002000000000f0010000000000000000000000000000000000000, 0x1ffff0000c0c0000fe00880000000003800640000000000000000000000000000000,
  0xf00020000000000000000000000000000000000000, 0xf000000000, 0, 0x40, 0x600000000000000000000000, 0xa44000000000000000000080, 0, 0x20000000018000000000000000001000000000200000030000000000,
  0x2000000000000000000021090000004080040101010000, 0x10000000000001c0000000000, 0x200000000140000000000000000010c6120000218300000202020000, 0x1fe01f100fd5354000000000001f1150012a8289542508002a094a1408000000000000, 0xf040a000000000040002000010000000080000000000000000000, 0x6000e020702aca800000000000e022a002450512280a10001412142810000000000000, 0xe0010000c00000700814000001000080084000422000002100400000000000000000, 0x1a103220191000000801020000322000100000000000000000000000000000000000000,
  0x20620000000005003110000100000000000000000000000000000000000000000000000, 0xc440622000000002040000c44000200000000000000000000000000000000000000, 0x5f94000000030a00ca20001200000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0xe00000000000,
  0x1010100000, 0x1000000000000, 0x202020200000, 0x408000000000000000000100, 0x800000000000000000000000, 0x90404040000, 0x2000000000000, 0,
  0, 0, 0, 0x68015004a80000000040000001500440000000000000000000000000020000000000000, 0xa00080004000015004080000008000400000000000000000000000000000000000000, 0x1008a008500000010480000000a00880000000000000000000000000040000000000000, 0x6541090084800000a008100001090000800000000000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x4000000000000,
  0x404040400000, 0, 0x5808080800000, 0x2120808080000, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext2 : pivotContext negativeBasis 4 2 = (283, packWords 283 groupColumns2) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt2 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 2) 2 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 2) 4 4 2 283
    groupColumns2 groupContext2 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns3 : List ℕ := [
  0x1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext3 : pivotContext negativeBasis 4 3 = (1, packWords 1 groupColumns3) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt3 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 3) 3 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 3) 4 4 3 1
    groupColumns3 groupContext3 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns4 : List ℕ := [
  0, 0x1, 0x1fffe, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000, 0, 0, 0, 0x1fe0000,
  0x3ffe000000, 0, 0x3ffffc0001e0002, 0, 0, 0, 0, 0x1ffffffc0003c001e003fc,
  0, 0x7ffffffffe000000000000000000000, 0x3c00000000000000, 0x1f800000000e0000000000c000e000000, 0x7fe00000000000000000000000000000000, 0xf80600000000030000000000100030000000, 0x7000000000000000000000000000000000000, 0,
  0x1ff808000000000000000003c000000000000400, 0, 0x1, 0x804, 0x1fe018000000000000000000000000600000003000, 0x8, 0x1ffe0006000000000000000000000000180000000c800, 0xe00000000000000000000000000000000000000000,
  0, 0xfffe00000000300038000000000000000000000000000000, 0xf0000000000000000000000003c0000000000000000000000, 0x1ff0000e00000000003800000001c000000000060001c0000000, 0x1e000000000000000000000000000000000000000000000000000, 0x7e600000300000008300c000000006000000000008000600000000, 0, 0x7ffff8fa07103d200000005534a480003fa452000000000001a52000402,
  0x1800000000000000030060000000000000000000003c0000000000000000, 0x300000000000000000000000030000000000000, 0x15010, 0xf80000000000000000000c000000000000000000000000c0000000010000, 0xa020, 0x4200000000000000000000000000000000000000040, 0x200000000000000018018000000000000000000000000000000000000000, 0x80,
  0x64060000000000000000000000000000000000000000, 0x3c00000000000000000, 0, 0x1fff00001f92019f000000000000c001c0000000000000000000000000000000, 0x3c08000000000000000000000000, 0x60000000e0240620000000000000000000000000000000000000000000000000, 0x380070001008000001c400000000000000001c010000000000000000000000000, 0x1c2008000e21008000208000000000050000020020000000000100002800000000,
  0xe08071001000000a824404000000000010901c4400884000000002040084020000, 0xf042010000010000000004020000000040000000000000001000000000, 0x71d638a000000705504a82800000082aca520e2880512800000010c182528040000, 0x80000000000000001003528000000000000000000044250a04000000000, 0x40000000000000008008000000000000000000001c000000000000000000, 0x500000000000000082084a500000000000000000040880a1408000000000, 0x1000000000000000000020000200000000000000, 0,
  0xa00000000000000128528000000000000000000000000000000000000100, 0x800000000000000100100000000000000000000000000000000000000000, 0x50850000000000000000000000000000000000000200, 0x40400400000000200000, 0x180000000000000000000, 0x800800000000400000, 0x640000000000000000000, 0,
  0, 0, 0, 0x3678000032300481840000000000000000000000000000000000000000000000000, 0xc90000004000000000000000000000003240080000000000000000000000000, 0xa1404004400000008100000000000000005011000200000000000000000080000, 0x5a04120050088000000c20000000000000000480100000000000000000000000000, 0,
  0, 0, 0, 0x8110000010000000000, 0x800000000000000000000, 0x830220000020000000000, 0, 0,
  0x1281001000000000800000, 0x1000000000000000000000, 0x502002000000001000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x4900800048800000000000000000000000002002000000000000000000000100000, 0x2401240020010000000000000000000000004900200000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext4 : pivotContext negativeBasis 4 4 = (267, packWords 267 groupColumns4) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt4 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 4) 4 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 4) 4 4 4 267
    groupColumns4 groupContext4 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns5 : List ℕ := [
  0, 0, 0xfff, 0xfffffffffffffff000, 0, 0, 0, 0,
  0, 0, 0x7fff000, 0, 0, 0x3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x18000000,
  0xfffe0000000, 0, 0x70001800003c, 0x40, 0x7f8000e0007185, 0, 0x7ff8000070003864a, 0x380000000000000,
  0, 0, 0, 0, 0, 0, 0, 0x3079203c9000,
  0x180c01800000000000, 0x18800c40010, 0xa80, 0xf80000061003080820, 0x500, 0x1080000000000000, 0x206006000000000000, 0,
  0x19018000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x80400ca8245412000, 0x420020102008100000, 0x520821050482824000, 0x684014200000, 0,
  0xa4a14a000000000000, 0x840040000000000000, 0x14214000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext5 : pivotContext negativeBasis 4 5 = (72, packWords 72 groupColumns5) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt5 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 5) 5 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 5) 4 4 5 72
    groupColumns5 groupContext5 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns6 : List ℕ := [
  0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0x60, 0, 0x180, 0, 0, 0x3ffe00, 0x3c00000, 0xffffc00001,
  0, 0, 0, 0x3ff000c0001e6, 0, 0, 0, 0,
  0, 0, 0xfffffffffc000000000000, 0x3ff0000000000000000000000, 0xfc00000000001c000030000e00, 0x700000000000000000000000000, 0xf800030000000060000040003000, 0x3f0800000000000000030000000008,
  0, 0x2, 0x7c30000000000000000000180000010, 0x4000000000000000000c0000000000, 0, 0x300000000000, 0, 0,
  0, 0xf80000000000000, 0x7ffffff800301c000000000000000000000000, 0x7800000000000000f000000000000000, 0x3fff8000000000c0e0000000000000000000000000, 0x3c00000000000000000000000000000000000000000, 0xfc0003800003800000001c000007000000060001c000, 0,
  0xf00c00c00000c00040300600000180000000800060000, 0x1800000000000000000c00000000000, 0x3fff30f40f48003f488005525a50007e910a40000001a5209, 0x14, 0x180000000000000000003000000000, 0x1400000000a0, 0x2000000000000000001000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x3c1000000000000078200000000000000000,
  0x3fc01f534000000000000000000000000000000000000000000, 0x1c001000071001c02000000000000380400000000000000000, 0xc000e0ac8000000000000000000000000000000000000000000, 0x1064100050090106440110000048080c88022108000210408400, 0x6480622001102008004000000002801000800000004000280000, 0xef88000ca0b20a38880a2004aa92527110144250004c60a52800, 0x1944002004000008000000401000001000000000000100000, 0x4000000000000000002000000000000,
  0xa90000000000000000419084000000, 0x200000000000000000008000000000, 0x5120000000000000002822108000000, 0x2400000000000000001280000000140, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x12000800000005201000000000000a402000000000000000000,
  0xb002a00000000000100000000000000020000400000001000000, 0x9a42090000288024020000000000004804000000000000000000, 0x4011400000040041200040000000008240008800000002000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext6 : pivotContext negativeBasis 4 6 = (208, packWords 208 groupColumns6) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt6 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 6) 6 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 6) 4 4 6 208
    groupColumns6 groupContext6 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns7 : List ℕ := [
  0, 0, 0x7ff, 0x3ffffffffffffff800, 0, 0, 0, 0x3,
  0, 0x4, 0x1, 0, 0, 0, 0x1ff800, 0x3fe00000,
  0, 0x7c0000018, 0, 0, 0, 0x3800001866, 0, 0x7c0000001a0,
  0, 0x7f81800000000, 0xc000000000, 0, 0, 0, 0, 0xff8000000000000,
  0xc0000000, 0, 0x1f038000000e00208, 0x6100038000000e480, 0, 0xc00000030100, 0x180000000000000440, 0x800034b08000d2800,
  0x260000002000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x6000000000000000, 0x1c8000307200000, 0x200, 0x640000019000010, 0, 0x8000000000000000, 0x380005054000140000,
  0x20000100000004000, 0x2028000080000, 0x340004a43000129000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x10080000142000000,
  0x2a10000428400000, 0x9000006a4000000, 0x14420000010800000, 0x9000000000000000, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext7 : pivotContext negativeBasis 4 7 = (70, packWords 70 groupColumns7) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt7 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 7) 7 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 7) 4 4 7 70
    groupColumns7 groupContext7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns8 : List ℕ := [
  0, 0, 0x3ff, 0xffffffffffffc00, 0, 0, 0, 0x1,
  0x2, 0, 0x5, 0, 0, 0, 0x1c00, 0x1ffe000,
  0, 0x3e000038, 0, 0x1ffc000e0ce, 0, 0, 0, 0x60000000100,
  0, 0x380000000000, 0x20000000000, 0, 0, 0, 0, 0x7fc001c0000000,
  0x6000000, 0x40, 0xf81c00000070210, 0x80000600000000, 0, 0x181800000d00, 0, 0x2c0000001400,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x300006000000000, 0xe400058392000, 0x280, 0x32000000c80020, 0xa00000000, 0x400008000000000, 0,
  0, 0x260000001000, 0x100000000800, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x80401000a100000,
  0x1508020a1424000, 0x48000035200000, 0xa21014100848000, 0x480009400000000, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext8 : pivotContext negativeBasis 4 8 = (60, packWords 60 groupColumns8) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt8 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 8) 8 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 8) 4 4 8 60
    groupColumns8 groupContext8 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns9 : List ℕ := [
  0, 0, 0x7, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0x38,
  0, 0x1c0, 0, 0, 0, 0, 0xfffe01, 0x1e00,
  0x7fff000000, 0, 0, 0x8000000000, 0, 0x380000021fa, 0, 0,
  0, 0x3fd0000000004, 0, 0x7fc000000000000, 0x7ff8000c000700c000, 0xff803800000000000000, 0x3f00000000000038030000, 0,
  0x1ffffffffc70001c000000000000000, 0, 0, 0, 0x8000000048, 0x100000040000, 0x2, 0x1ffffffffe000000ffc90786483c0003c9000005,
  0x20000000000, 0x7fe00000003e0000030040188000c4600c40180000, 0, 0x1f8000000001c000000c008061000309803080600000, 0x20006000000602000000000000000000000000000000, 0x7ffc181800001f8440000000000001a0000000000000000, 0x7800000000000200000000f0010000000000000000000000, 0xffff80006060000fe0088000000003800640000000000000000,
  0xf00020000000000000000000000, 0, 0, 0, 0, 0x90, 0, 0,
  0, 0, 0x130000042000, 0xff00f8807ea9aa00000000001f1150012a8289542a45412a94200, 0xf040a00000000040002000010000100000000, 0x3000701038156540000000000e022a002450512281482824528400, 0x7000800060000070081400001000080084000422004200800000, 0xd0819100c880000080102000322000100000000000000000000000,
  0x1031000000000280311000010000000000000000000000000000000, 0x622031100000000204000c44000200000000000000000000000, 0x2fca000000018500ca2000120000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x120, 0, 0, 0, 0,
  0, 0, 0, 0x3400a80254000000004000001500440000000000000000000000800, 0x50004000200001500408000008000400000000000000000000000, 0x804500428000001048000000a00880000000000000000000001000, 0x32a0848042400000a00810001090000800000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext9 : pivotContext negativeBasis 4 9 = (218, packWords 218 groupColumns9) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt9 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 9) 9 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 9) 4 4 9 218
    groupColumns9 groupContext9 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns10 : List ℕ := [
  0, 0x1, 0xffffffffe, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000, 0, 0, 0, 0x3fffffffff000000000,
  0xc000000000000000000, 0, 0, 0, 0, 0, 0x1, 0,
  0x1f000000000000000001e, 0x1fe00000000000000000000, 0x7ffffffffe0000000000000000000000, 0, 0x180000000000000000000000000000000, 0xe00000000000000000000000000000000, 0x1000000000000000000000000000000000, 0x1ffffffffffffff180000000001e3c000000000000000020,
  0, 0, 0, 0xe000000000000060000000000000000000000000000000c0, 0x70000000000000000000000000e0000000000007000000f02, 0x38000000000000018000000000000000000000000000003100, 0x4000000000000000000000000030000000000001800000c004, 0,
  0x3ffff800000000000001e000000000001e0000000000000003f4200, 0xe00000000000000000000000000000000000, 0, 0, 0x3000000000000000000000000000000000000, 0, 0x4000600000000000000000000000000000000, 0xfffffc0007986000000000000000000000000000c0000000000000000000,
  0x3000000000000000000000000000a00000000000000000000000000000020, 0xffff000000000000000000000000000000000007c000000000003e0007c11048, 0x18000000000000000000000000000000000000, 0x3f0000000000000000000000000000000000000078000000000003c00038022090, 0x40000000000c000000000000000060000000000000000000000000000000400000, 0x1ff8000000000f00000000000000007800000000000000000000000000000c8800400, 0x60000000000000000000000000000000000000000038000000000001c000100040000, 0x1fff800000000000f00000000000000007800000000000000000000000000000711008800,
  0xc00000000000060000000080000, 0x3ffe00060007003c000000000043000000000000000000000000000000000000000000000000, 0x380000000000000000780000000000000000000003f488520000001fa4429000000000, 0x78000000000000000000000000000000000000000, 0, 0x380000000000000000000000000000000000000000, 0, 0x1c88001200080000000000204000000000000000000,
  0x2000000000000000000000000000000000000000000, 0x1e110006401500000000000408000000000000000000, 0x800000000000000000000000000000000, 0x1fc00001c003c00000000000038020800000000000000000000000000100000000000000000000, 0xc000f1140000882003e00008a802a000000000000050000000000000000000, 0x200000020004000000000000040000000020000000000000000000000000000000000000000000, 0x1c000004000c00100070228008130c01c000011500540000000000001a0000000000000000000, 0x7c0001e0000000000000000000000000000000000000000003c100000000001e080000a40100000,
  0x8064000000000000000191000000000006440000000000000000000000000000000000002000000, 0x300000e0000000000000000000000000000000000000000001c020000000000e0100000480200000, 0x1c0388000000000000000622000000000018880000000000000000000000000000000000824000000, 0x6504003220c0218090204000000180005000000000000000006440110840000322008842000000000, 0x801800400100800100c00000000200800000000000000000008004000002000400200000000000000, 0x1c44700460020008000000e00042000000000000000038880a21280001c44051094000000000, 0x1636400000000000283200000000001004000000000000000000008000004000000400000000000000, 0,
  0, 0, 0, 0x60004400000000000000000000000000000000000000000, 0, 0x8800000000000000000000000000000000000000000, 0xa0000220000800000000000000800000000000000000000, 0,
  0, 0, 0, 0x88000000800080000041004001000000000100000000000000000000000000000000000000000000, 0xa0000008001004000a8044001020010a000002200080000000000000000000000000000000000, 0x10000000000004182848000000000101200000000000000000000000000000000000000000000, 0x88340000830086000000500881060400014000004400100000000000000000000000000000000000, 0x1b40002901241128000000000002482000000000000000000052010000008002900800000000000000,
  0x2800008000000009410000000000000000000000000000000100002000000008000100000000000, 0x400001200482050008000000000904000000000000000000024020000010001201000000000000000, 0x1925002091000100342820000002000000000000000000000041200044000002090002200000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x80011000000000000000000000000000000000000000000, 0x40000040000000000000000001000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext10 : pivotContext negativeBasis 4 10 = (325, packWords 325 groupColumns10) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt10 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 10) 10 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 10) 4 4 10 325
    groupColumns10 groupContext10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns11 : List ℕ := [
  0, 0, 0x1fffffff, 0x1fffffffffffffffffffffffffffffffffffffffe0000000, 0, 0, 0, 0x7ffe0000000,
  0, 0, 0x3ffff80000000000, 0, 0, 0x3ffc0000000e000001f, 0xffc000000180000000060, 0x7ff000000000000300000380,
  0x3ff800000000000e00000001c01, 0, 0x7fc0000300001c000000000000000, 0, 0, 0, 0, 0xff80000000000000000000000000000,
  0x3fff000000380000c000000000000000000, 0x3fc003000000000c000060003000000006000, 0x1c000000001c00000000000000001c00078400, 0, 0, 0x1fe00001c000000000000000001c000000188082, 0x2000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000,
  0x1c000000e000000000000000000e0000000610004, 0, 0, 0, 0, 0, 0, 0x60000003240000000800000000324200000000000,
  0x78c0600c000078000c000030000000000000000000, 0x7800000000000000000030000180000000000800000, 0x3800000000000188e00000000000000000e003282820, 0x40000000000000000000040000200000000000000000, 0xf8006000000000617000000000000000007000cd05040, 0x700018200000d000000000000000000d00000015020108, 0x80018001803000000000300000c0000000000000000000, 0x1000060000003200000000000000000320000000a040210,
  0xe0046000600c000000000c0000300000000000010000000, 0x2019800000c000000000000180000c00000000000000000, 0x103000000000000000012400000000004000012420000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x200284020054490200005000014001449480000000000, 0x1400003080100000a800100000400000000000000000000, 0x140005188410a892840010a000428002892900000000000, 0x200040000000005000000000000000000000000000000, 0x48400000000000000000000200001000000000000000000,
  0x28012825000000002500149400a0000000000000000, 0x1002000000000200000800000000000000000000, 0x48445000500a000000000a0268281340000000000000000, 0x1a08a8000014000000024800481002408000024940000000, 0x1000000000000000000000000000000000000000000000, 0x110000008000000049000102000810000049280000000, 0x182820000010000000000000400002000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext11 : pivotContext negativeBasis 4 11 = (189, packWords 189 groupColumns11) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt11 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 11) 11 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 11) 4 4 11 189
    groupColumns11 groupContext11 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns12 : List ℕ := [
  0, 0, 0xfffff, 0x7fffffffffffffffffffff00000, 0, 0, 0, 0xfff00000,
  0, 0, 0x7ff00000000, 0, 0, 0x380000300007, 0xfffc00300000038, 0x3000000000400040,
  0x1fffc000001c00000781, 0xe0000000000000000000, 0x1ff00001000180000000000, 0, 0, 0, 0, 0,
  0x7e000001c000c00000000000, 0, 0x800300000000000001801880, 0x1000c00000000000006006108, 0x2000000000000000000000000, 0, 0, 0x60010000e0007000008008000,
  0x380e000000000000e000032802, 0, 0, 0, 0, 0, 0, 0x120000004000012400000000,
  0xd8000000300018000000000000, 0, 0x100006000000000000030050210, 0, 0x2000180000000000000c00a0420, 0x2000000420021000000000000, 0x18000c0000000000000, 0x4c07000600000000700000cd044,
  0x6400320000000000000, 0x3058000a0002000200000000000, 0xa500000000080052900000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x48240000108008424900000000, 0x420000008000400000000000000, 0x4b0480008210410849200000000, 0, 0,
  0x12840942000000000000, 0x10000800000000000000, 0x5080284000000000000, 0, 0, 0x305815a800030003000ad600000, 0x40000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext12 : pivotContext negativeBasis 4 12 = (107, packWords 107 groupColumns12) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt12 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 12) 12 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 12) 4 4 12 107
    groupColumns12 groupContext12 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns13 : List ℕ := [
  0, 0x1, 0xffffffffe, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000, 0, 0, 0, 0,
  0, 0x3000000000, 0x7fffffffffc000000000, 0, 0, 0xf8000000000000000001e, 0, 0x1,
  0, 0x7fffffffffffffff180000000003000000020, 0, 0xff8000000000000000000000000000000000000, 0x3000000000000000000000, 0, 0xc000000000000000000000, 0xf0000000000000000f0000000000000000000000,
  0x1ffffffffff0000000000000000000000000000000000000000, 0, 0xffffe0000000000f000000000000000f00000000000000000003fc0, 0x7000000000000000000000000000000300000000000000000001c000, 0x38000000000000007000000000000000000000000000001c000060042, 0x400000000000000000000000000000004000000000000000000080000, 0x38000000000000003800000000000000000000000000000e0000304084, 0,
  0, 0x38000000000018000000000000000000000000, 0xfc000000000000000000000000000000000000000000000000000000000, 0, 0x1e0000000000000000000000000, 0, 0x1e00000000000000000000000000, 0x300000001e000000ffc9000000000000000000000000003ff24000000000,
  0xfffffc01980000000000000000000000000000000000000000000000000000000, 0x3004000000000000000000000000000c0100000000100, 0x3fff0000030000000000000000000000000000001e000000000000000000007d20000, 0x400000000c00000000000000c00800000000000000000000000000300200000400200, 0x1f8000000000000000000000000000000000000000e0000000000000000000038240000, 0x60000000000000000000000000000000000000000300000000000000000000040000000, 0x1ff8000000000f00000000000000f001000000000000000000000000003c00400188808408, 0x400000000000000000000000000000,
  0x7ffe00000000000f00000000000000f000200000000000000000000000003c000800651090810, 0xe000000000000001c0000000000000000001c8000000000000000000000000000000000020, 0xfff80000063800f0000000043001e000000000000000000000000000000600000000000000000000, 0x64000000000000000000640000001800000000000000000000000000000, 0, 0x1e000000000000000000000000000000, 0, 0,
  0, 0, 0, 0x3000f114008800e0001f115001200000000000000000000007c4540048000000000, 0x7f00000700380400000000002200000200000004001000000000000000000000000001000000000000, 0x70000010008040400702280330010000e022a00240000000000000000000003808a80090000000000, 0x8000000800400000000000000000020400100008002000000000000000000000040002000000000000, 0x1190000000000000001910000000000003220001000000000000000000000000c880004000002001000,
  0x3e00007800000000000000000000000000000000000000000001e0000000000000000000000a80000000, 0x1c0e2000000000000000622000000000000c4400020000000000000000000000031100008000824002000, 0x6000003800000000000000000000000000000000000000000000e00000000000000000000000500000000, 0x8060004001020004018000000000000600000000000000000001000000000000000000000000000000000, 0x32480018886001828820100000000050802000000000000000006220122001100a80000000000000000000, 0x763800000000000180e0000000000043800000000000000000000000000000000800000000000000000000, 0x65119006041000200000000420004000000000000000019440644006200500000000000000000000, 0xa0000000000000000000a101e0002800228015000000000001000000000,
  0x8000000000000000000080000000000000000000000000000000000000, 0x4000000000000000000042060000500045002a000000000002000000000, 0x90000000000000000000900020000000000000000000000000000000000, 0x1a40000000000000000000000000000000000, 0, 0, 0, 0,
  0, 0, 0, 0x28000002001001000a8044000004000150044000000000000000000000000054011000000000000000, 0x810000020008000001000400100000040800800040004000000000000000000000200010000000000000, 0x81d000020c086000000500880000000000a0088000000000000000000000000028022000000000000000, 0x400000000000106084800200004181109000080008000000000000000000042400020000000000000, 0x120000200000000248400000000009208000000000000000000080008000400000000000000000000000,
  0x594000a804a05280000000000000000000000000000000000200a000000000000000000000000000000000, 0x4d240082440010016090800000000002410000000000000002000900090000800000000000000000000000, 0x20000050014085000200000000000008000000000000000000014000000000000000000000000000000000, 0, 0, 0, 0, 0x4800008000880040000000000000000000000,
  0x80000000000000000000000000000000000, 0x1000010001100080000000000000000000000, 0x4500000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext13 : pivotContext negativeBasis 4 13 = (343, packWords 343 groupColumns13) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt13 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 13) 13 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 13) 4 4 13 343
    groupColumns13 groupContext13 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns14 : List ℕ := [
  0, 0, 0x1ffff, 0x7fffffffffffffffffffffffffffffffe0000, 0, 0, 0, 0x3fe0001,
  0x4000000, 0x3ff8000006, 0x4000000000, 0, 0, 0, 0x7f8000000000, 0x7ffff800038060000,
  0, 0x1ff800000780000001fa, 0xfe0000001800000000200, 0x1000000000004004000000, 0x1fe00000000e000000000408, 0, 0x1fe00000000070000000000810, 0x7e0000000000380000000001020,
  0, 0x7800000000780000000000000000, 0, 0, 0, 0, 0, 0xff80e0e0e0600000000001c0180000,
  0x3f000000000000000000000000000000, 0, 0, 0x1c0000001010080000000000200202000, 0xe00038000000000001c00000000004040, 0x1000000000000000000000, 0x70001c000000000000e000000000008080, 0x800000000080000088000000000,
  0x38000000000000003800000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0xc3607000306060300000000000c00c00000, 0x248020202000012492000048000000, 0x73801900780000000000000078000001de05, 0x40000000000000000000000000000000, 0x38c0000e00000001000070000004004012100, 0x8080400000000001001000000, 0x4900080000000000004000000000000000000,
  0x208000001000000008900000110000000000, 0x600100000000000018000000000000000000, 0x5810000002000000001200000220000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x2004828000410100800000000002002000000,
  0x412024901424241200249248004904a0000, 0x10000000000000000000000000000000, 0x2086c24920694948a40049249002922940000, 0x40000009090480000000001201200000, 0, 0x4520180004000000016400000440000000000, 0x1000000000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext14 : pivotContext negativeBasis 4 14 = (147, packWords 147 groupColumns14) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt14 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 14) 14 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 14) 4 4 14 147
    groupColumns14 groupContext14 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns15 : List ℕ := [
  0, 0, 0x3ffff, 0x7ffffffffffffffffffffffffffffffffffffc0000, 0, 0, 0, 0xc0001,
  0x2, 0x300000, 0x5, 0, 0, 0, 0x3c00000, 0x3ffffffc000000,
  0, 0xffffc00000000000f8, 0, 0x1ff00000000001c00070e, 0, 0x10000000000003c0000, 0, 0x1e00000000000000000800,
  0x1000000000000140000, 0x1e000000000000000000000, 0x600000000000000000000, 0, 0, 0, 0, 0x3fffffe000e000000000000000000,
  0x3c0000000000000, 0xc0000000000000000000000001100, 0x7000000e00000000000000e0002010, 0, 0, 0x6000000000000000e80a00, 0x800000000000000000000000000000, 0x80000001b830000000000003400000,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xfff3000000000c0000000000000000000, 0x3000000007f20002003c00007f24000000, 0x7ff00000000000000000000000000000e400, 0x18100000000000018100000020, 0x800000000000000000000000000000000000, 0x7f00000f0001e02000000000001e0200015040, 0x181000000800000008a10000000000001020000,
  0xe0000c00004000000000000c000000000000000, 0x11420000000000002000000, 0x1f000830000080000004000030000000000820000, 0x1000000000000000000000000000000000000000, 0x20180000000000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x3c000e000000400000400100000440000400000000,
  0xc0071101e280400441c0001e28048000000, 0x10000000000200800000040880200800000000, 0xc0002100182606050080188200006050090000000, 0x6600000000000000000000000000000000010000, 0x74000000069001a40100000000001a401000008080, 0x200000000000000000400000000000000000, 0xaa208140000c0000000000014000000000000000, 0x31000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000000, 0, 0x30100000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x400040041020000802000000081100802000000000,
  0x100004400a04028080000000800028080000000000, 0x80000582940025004000000b02225004000000000, 0x600058000408010100000000000010100000000000, 0x8821000000000000000000000000000000000000, 0x4400228000000000000000428000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext15 : pivotContext negativeBasis 4 15 = (167, packWords 167 groupColumns15) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt15 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 15) 15 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 15) 4 4 15 167
    groupColumns15 groupContext15 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns16 : List ℕ := [
  0, 0, 0x7fffffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffff80000000, 0, 0, 0, 0x1,
  0x18000000e, 0, 0x600000071, 0, 0, 0, 0, 0x7ffffffff800000000,
  0, 0x1fffff800000000000003f80, 0, 0x7e0000000000000380000c092, 0x18000000000000000000030000, 0x1fe000000000000001c0001d0124, 0, 0x2000000000000000000000000000,
  0x40000, 0, 0x2060000000000000000000000000, 0, 0, 0, 0, 0xfffffffc380e00000000000000000000000,
  0x7800000000000000000, 0x1f00000000000000000000000000000684000, 0xe00000001c0000000000000000e0000800200, 0x3fff00000003e0000000000000001f00007220448, 0x40000000000000000000000000000000000000000, 0, 0, 0x1fffc0000300000000008000038000000000288000000,
  0x20000000000000000000000000, 0x3e00000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0x3ffc0000000f6000000000c03000000000000000000000000, 0xc00000000000000001fc240802003c00000fe124800000000, 0x3ffc000000700000000000000000000000000000000031908000, 0x60400000000000000302000000000800, 0xc000000001800000000000000000000000000000000002000000, 0x7f000003c000000000000780800000000000003c04000050401000, 0x381401000000e940300500000000018000408000000000780000000,
  0x1c000060000000000000800000000000001800000000000000000000, 0x60000000000e00000c00000000002040000000000000000008000000, 0x38380c190000000000001400000000010006400000000000500000000, 0x420000000001210000000000000000000000000000000000000000000, 0, 0x2420000000000000000000000000000000000000000000, 0x460000000000000000000000000000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x78000e0000000000007008000001001004000040800008000000000000,
  0x6001c40000000120078a004850143800003c500249000000000, 0x100000000000008000000802000000008081004010000000000000, 0x180002080060800000102c018140091a068400000c0a00492000000000, 0x18c8000000000c2000000000000000000000000000000000044000000, 0xe800000001a40000000000069004000000000000348020000020002000, 0x1001000000004000500000000000000080000000000000000000000, 0x2942080a0000141210001a00000000000002810000000000000000000, 0,
  0, 0x400000000003030080000000000000000000000000000000000000000, 0x40000000000800000000000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x8000400204080000020000002008000000010102010040000000000000,
  0x20000420028100000020400a0200100000100000501000800000000000, 0x1000002c0a5000000000000940100000001602044a0080000000000000, 0xc00058000102000002c080040400200000000000202001000000000000, 0x212210000000108010a00000000000000000000000000000000000000, 0x108001140000080400000000000000000085020000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext16 : pivotContext negativeBasis 4 16 = (232, packWords 232 groupColumns16) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt16 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 16) 16 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 16) 4 4 16 232
    groupColumns16 groupContext16 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns17 : List ℕ := [
  0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0x1e0,
  0x7e00, 0, 0x1f81e0, 0, 0, 0, 0x7fe00000, 0x1e00000,
  0x1f80000000, 0x3fffffe000000000, 0, 0x7c000006000018600, 0x780000000000000000, 0xf880000008000020800, 0, 0x3ff0000000000000000001,
  0x800000000000000000, 0x3c000000000000000000000, 0xc0003000000000000000001, 0x300000000000000000000000, 0x3fc0c0f0000000000186000000, 0xc0c00000000000000000000000, 0xf00000000000000000618000000, 0,
  0x3fffff303000000000000000000000000, 0x3fc0000000000000400c000000000000000, 0x1c0000000000000000000000070000000000, 0xfe00c000000000000003000001800000c3000, 0, 0x70200000000000000700010000000000000002, 0x1000000000000000000, 0,
  0, 0x1f900000000000000c000000000000000000000c, 0x810000000000000000000, 0x7e0000000000030c0333800000000001860000000, 0x20000000000000000000, 0x7ff8600000000000000c000000000000000000000000, 0x78000000000000003c000000000000000000000000000, 0x7fff80018000000000000c30000000000000000000000000,
  0x3c0000000000000000000000000000, 0, 0, 0xfff800000000000dc0000000000000008060000000000000000, 0x1e00000000000, 0x3000000000000003000000000000000000000000000000000000, 0x1c00380000000000000700000000000000000000e000000000000, 0xe1004000000000000008000000000000000400010000000104000,
  0x7040388000000000056514000000000001001340e2292000049220, 0x800000000000000080000000000000000000000000000000000000, 0x70eb1c500000000000a8aa80000000000000eec871452c0001b6c42, 0xf80000000078807aa000000003c45555515040000000000aaa200014, 0x20000000000000000000000000000000000000, 0x30000000003810385400000001c08aaaaa2a080000000001554400008, 0xc00800000000000000040000000000000000000000000000000000010, 0x35080000000c880c880300000064400000000000000000000000000000,
  0x4030000000000000000000000000000000000000000000000000000000, 0x311031100c00000188800000000000000000000000000000, 0xb3c8000000000000060000000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x333c00000000000000c000000000000000000000000000000000000, 0x648000000000000000000000000000000001920000000000000, 0x50a02000000000000104000000000000200002808840000000080, 0x5502090000000000000030000000000000000000240000000000000, 0,
  0, 0, 0x8000000000000000f0000000000000000000000000000000000000, 0xdc000000005402540015000002a0110000040000000000000000800000, 0x50000000002000200000000001000000000000000000000000000000, 0x2000000000280428000a00000140220000080000000000000001000000, 0xcaa0000000424042401000000212000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x4480400000000000000000000000000000400001001000000000100, 0x2200920000000000000000000000000000000002480000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext17 : pivotContext negativeBasis 4 17 = (232, packWords 232 groupColumns17) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt17 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 17) 17 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 17) 4 4 17 232
    groupColumns17 groupContext17 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns18 : List ℕ := [
  0, 0, 0x3ffffffff, 0x3ffffffffffffffffffffffffffffffffffffffffffffc00000000, 0, 0, 0, 0x7fffffffc00000000,
  0, 0, 0, 0, 0, 0, 0xf, 0x1,
  0x70, 0x780000000000000000, 0xffffffff800000000000000000, 0, 0, 0, 0, 0xff00000000000000000000000000,
  0, 0x180, 0x300000000000000000000000000, 0x200, 0x71c00000003800000001c00003c92, 0x4400, 0x8000000000c000000006000018024, 0,
  0xffff000000000007800000000003e8800, 0, 0, 0, 0, 0x1f000000000000000000000000000000000, 0x20000000000000000000000000000000000, 0xffe0000300000000000000000000000c00000,
  0x2400000000000000000000000000, 0, 0, 0x3f000000000e0000000f0000000078007024348, 0, 0x7fc000c0000000000000000000000000019001000, 0x180000000000000000000700000000380020040000, 0x3ffe000003000000000000000000000000000e2012000,
  0x1800000000c00000080000, 0x7ffc001800700000000b0000000000000000000000000000, 0xe00000000003c0000007e91480003f48a400000000, 0, 0, 0, 0, 0,
  0, 0x800000000000000000000000000000000000000000000000, 0x407000000000000000000000000000000000, 0xf000003000c0000000c000000000000000000000100000000, 0x9000004900000000000000000000400000, 0x10000004001000000010000000000000000000000000000000, 0x60800000000000012000009200000000000000000100800000, 0xfa0003c000000000000000000007820000003c1000248100000,
  0x1003000000000001800000000000000000000000000000000000, 0x600001c000000000000000000003804000001c02000090200000, 0x3801c000000000006000000000000000000000000000204000000, 0xca08006441808609000006005000c880221006440110800000000, 0x100300080020200100000080400010008000088004000000000000, 0x3888e01180200003800a007110144a038880a25000000000, 0x2c6c80000000000280000000840000010000100008000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x424000000000000000000000000000000000, 0x800000000000018000000000000000000000000000000000, 0x11060000100020000000400000000000000000000000000000000, 0x500000100040a940004100000000000000000000000000000, 0x8000000000000000000000000000000000000, 0x1105a000106021805280418200000000000000000000000000000, 0x36800052024844a0000009210000a4020000252010000000000000,
  0x500001000000000000000000000200000000100000000000000, 0x80000240090814000000242000048040000424020000000000000, 0x324a00412200040340000800000082400080041200040000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext18 : pivotContext negativeBasis 4 18 = (214, packWords 214 groupColumns18) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt18 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 18) 18 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 18) 4 4 18 214
    groupColumns18 groupContext18 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns19 : List ℕ := [
  0, 0, 0xfffff, 0x7fffffffffffffffffffffff00000, 0, 0, 0, 0xfffff00000,
  0, 0, 0x3f0000000000, 0, 0, 0, 0x7, 0x1,
  0x18, 0x1c00000000000, 0x1ffffe000000000000, 0, 0, 0, 0, 0x3e00000000000000000,
  0xfc000000000000000000, 0x20, 0x700600000000000000040, 0, 0x3f80380000e000000700faa, 0x80, 0x40000000030000001803014, 0,
  0x1f80000000001c0000001d100, 0, 0, 0, 0, 0, 0, 0x1b1c000000070000000000,
  0x800000000000000000, 0x64000000190000000240, 0, 0, 0, 0x6000000000000000000020400, 0x180000000001c000000e044000, 0x3e00000000000000000000c2800,
  0x600000030008000, 0xfc18046000000000000000000000, 0x60380000007a520003d2900000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x84a0000000280000000000, 0x909200000020000000000, 0x40000000100000000000, 0x9692400000240000000000, 0x10000000000000000000000,
  0, 0x31c00000000038800001c400b0000, 0x10000000000000000000000, 0x5248a422000048084002404200000, 0x4120880000081000404080000000, 0xcb1584400019052800c829400000, 0x70000120000002000800100000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x4a2c760000014400100a200000000, 0x21000000000020000001000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext19 : pivotContext negativeBasis 4 19 = (115, packWords 115 groupColumns19) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt19 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 19) 19 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 19) 4 4 19 115
    groupColumns19 groupContext19 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns20 : List ℕ := [
  0, 0, 0x1ffff, 0x1ffffffffffffffffffffffffffffffffffe0000, 0, 0, 0, 0xfffffe0000,
  0, 0, 0x3ff0000000000, 0, 0, 0x7c0000000e0003, 0xf80000000000000, 0xf000000000300004,
  0x1f0000000000000000, 0, 0x7fffe0301c000000000000, 0, 0, 0, 0, 0,
  0x1ff8000000000000000000000, 0xe000000000000000000000000, 0x30000000e00000000001c00018, 0x1c000000700000000000e000060, 0x3e06000000030180000000000000, 0x4600000000000000000000000000, 0xc0600000000000000, 0,
  0x1fff80000f80000000001f00000007a9, 0, 0, 0, 0, 0, 0, 0x108000000000210000000000,
  0x1e0078000000000000000000000000000, 0x200001800000000000000000000000000, 0xc00000000000038000000000070000880, 0x3200004048000000100800000000001000, 0xc0000000000001c0000000000380002100, 0, 0, 0x3ff01e0000001f00000000003e0000000e856,
  0x4000000000000000000000000000000000000, 0x7c00cc000001b000000000c060000000000000, 0x649200004000c92420000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x20008000210000000000420000000000, 0x70000380000000000000000000000000000, 0x10040090000420000000000840000000000, 0x80000400000000000000000000000000000, 0x2000000000000000000000000000,
  0x18000200004a4a001a00150a80003400004200, 0x80000000000000000000000000000000000000, 0x600000000034040064000a050000c800009400, 0x32c004400000090002892405028005124950000, 0x301001800000000000000000000000000000, 0x5000880000012000512480a05000a249280000, 0xc80c02006000000000000000000000000010000, 0x400000000000000000000000000000000000000,
  0x1300000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x20080120000840000000001080000000000, 0x1000008000000000000000000000000000000, 0x10c0108640001080000000002100000000000, 0, 0,
  0x2500012800000000000000000000000000000, 0x2000010000000000000000000000000000000, 0x80a03005000000000000000000000000000000, 0x1c00000000000000000000000000000000000000, 0x100000000000000000000000000000000000000, 0, 0x1a00000000000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext20 : pivotContext negativeBasis 4 20 = (157, packWords 157 groupColumns20) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt20 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 20) 20 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 20) 4 4 20 157
    groupColumns20 groupContext20 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns21 : List ℕ := [
  0, 0, 0x7ff, 0x7ffffffffffffffffffffffff800, 0, 0, 0, 0x7ffff800,
  0, 0, 0xf80000000, 0, 0, 0x3000001801, 0x7c000000000, 0x80000002000,
  0x1f00000000000, 0, 0x3fffe083000000000, 0, 0, 0, 0, 0,
  0x7c0000000000000000, 0x1800000000000000000, 0x600000000c002, 0x18000000030004, 0x1ff80000030c000000008, 0x60000600000000c0010, 0x1c70000000000, 0x80000000100000,
  0x7fffe007c0000000f800003f7, 0, 0, 0, 0, 0, 0, 0x40000000080000000,
  0x1e00000000000000000000, 0x18000000000000000000, 0x300000000600020, 0x20000000000000000000, 0xc00000001800040, 0x3000410006000088, 0x8000000000000000000000000, 0,
  0, 0x7800e040000000000000000400, 0xd52a00101aa54800, 0xf80000000000000000000000000, 0x10000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0x200080000000100000000, 0x70000000000000000000000, 0x10400100000000200000000, 0x80000000000000000000000, 0x80000000000000000000,
  0xa814000924028000100, 0, 0xb5028001248050000200, 0x8102140000000000000000000, 0x600000000000000000000000, 0x3380000000032ad40820655ab400, 0x1900100000000000000000000, 0x54a0000000000000000000000000,
  0, 0x940000000000000000000000000, 0x7000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x20800200000000400000000, 0x2000000000000000000000000, 0x20c1000400000000800000000, 0, 0,
  0x4a04000000000000000000000, 0x4000000000000000000000000, 0x1408000000000000000000000, 0, 0, 0x4c70000000000000000000000000, 0x2200000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext21 : pivotContext negativeBasis 4 21 = (111, packWords 111 groupColumns21) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt21 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 21) 21 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 21) 4 4 21 111
    groupColumns21 groupContext21 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns22 : List ℕ := [
  0, 0, 0xff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00, 0, 0, 0, 0x1ffffffffffffffff03,
  0, 0x7ffe000000000000000000, 0, 0, 0, 0xff8000000000000000003f00, 0, 0x1fffffffffffffff00007e000000000000000005,
  0, 0x7ffffffe000000000000000000180000000000000000000, 0x3ffffffffffffff800000000000000000000001f800000000000000000000c, 0xfc000000000000000000000000000000000000f000202000000000000000000, 0xf0000000000000000000000060000000000000f0000000000000000000000000, 0x30000000000000000000000000000000000000300000404000000000000000000, 0x3c0040000000000000000000018000000000003c01000000000000000000000000, 0x3ffc100800000000000000000001e0000000000ffc102000000000000000000000000,
  0, 0, 0x1fc0000000000000000007ff80000000000000000000000000000000000000003ffc000, 0xe0000000000000000000f8000000000000000000000000000000000000000007c000000, 0x700000000000000000003000080000000000000000000000008000000000000180004100, 0x80000000000000000000c000000000000000000000000000000000000000000600000000, 0x30080100000000000000000000000010000000000001804008200, 0xfffffffff0000fffff3c0000000000000000000000000000000000000007e0000000000000000000a,
  0x3fffff000000000863c00000000000000000000000000000000000000000000600000000000000000000000, 0x7000000000c00000000000000000000600000000007000000000000000000000000000000, 0x38000000441000000000000000000000000000000038004410000808000000000000000000, 0x40000000800000000000000000000000000000000040008000000000000000000000000000, 0xc00000000003f88000000000100000000000000000007800000003f88000004000000000000000000000000, 0x1000000000000000000000000000000000000010000000000000000000000000000, 0x30000000001fc0500000000202000000000000000000780000001fc050000208000000000000000000000000, 0,
  0, 0x200000000000000000000000000000000000000000010000, 0x1c00000f000000000000000000000000007fd10000000000000000000000000000000000000003fe880000000, 0x40000400000000000000000000000000000000000002000020000, 0x600000700000000000000000000000001f802200000000000000000000000000000000000000fc01100000000, 0x80000180000000000300000000000000e00000000000000000000000000000000000000000070000000000000, 0x3008080100800000000000000000000000020000000180404008040400, 0x7fffc00000000000000009c000000000000000000000000000000000200000000000800000000000000000000010,
  0xc210104201000000000000000000000000040000000610808210080800, 0, 0, 0x1f80103c00000000000000000300000000000000000000000000000000000000000000000000000000000000000060, 0x604081000002082000000000000000000000000000c04081020820001010000000000000000000, 0x18000000000000fa0002000000000000000000000000000078000001f400020000000000000000000000000000000, 0x1fe000000000000000008100000004000000000000000000000000000000008100040000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x200002000000000000000000000000000000000000010000100000,
  0xe00001e000000000000000000000001f500000000000000000000000000000000000000000fa80000000000000, 0x10020400004000000000000000000000000000000000801020000200000, 0x300000e000000000000000000000000e0a000000000000000000000000000000000000000070500000000000000, 0x10000000000000400000000001000000000000000000000000000000000000000000080000000000000000, 0xd2a40622910000000001a4400000006220440800408000000000000200000000000a80000311022040020401000, 0x200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x194522000000000e40800000019440881008810000000000000000000000000500000ca2044080440802010, 0xc0e000000000000070810202000008104400000000000000003888a2a0e10102020810400020a00000000000000000a0,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3000000000000018102040400001020880000000000000000c111454302020404102080004140000000000000000040, 0x3200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080, 0x10d2c00000000000690400000000000000000000000000000034800000d20800000000000000000000000000000000000, 0x4c00000000000000002040800000020000000000000000000000000000004040800200000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x408000804000000000009000000000080002000020000000000000000000000000000000004000100001000000,
  0x440002a000000000000000000000002a000000000000000000000000000000000000000001500000000000000000, 0x42850209048000000000012000000020900104000040000000000000000000000000000001048008200002000000, 0x8000140000000000000000000000014000000000000000000000000000000000000000000a00000000000000000, 0, 0, 0, 0x200230100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7141480001400000a04081000000140000000000000000000050222081408081000400000000000000000000000000000,
  0x404000000000000020000000000000000000000000000000001000000040000000000000000000000000000000000000, 0x80900002800000408102000000280000000000000000000020444100810102000800000000000000000000000000000, 0x692900000000000094000000000000000000000000000000004a000001280000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext22 : pivotContext negativeBasis 4 22 = (387, packWords 387 groupColumns22) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt22 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 22) 22 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 22) 4 4 22 387
    groupColumns22 groupContext22 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns23 : List ℕ := [
  0, 0, 0x3fff, 0x3ffffffffffffffffffffffffffffffc000, 0, 0, 0, 0x3c000,
  0xc0000, 0x3f00001, 0xc000000, 0, 0, 0, 0x1f0000000, 0x7fffffe0070c000,
  0, 0xfffff8000001f00001ff, 0x300000000000600000000, 0x3c0000000000000c0c0200, 0x1c000000000003800000002, 0, 0xe000000000001c000000004, 0x7000000000000e0000000008,
  0, 0xf800000000000000, 0, 0, 0, 0, 0, 0x3fffffc300000000000003830000,
  0, 0x3800000000000700000000210, 0x4000000000000000000000000000, 0x4000000c00000000000000000000, 0x1c000000000003800000000020, 0x3000000000000000000000, 0xe000000000001c000000000040, 0x800000010000000,
  0xf0000000000000000, 0, 0, 0, 0, 0, 0, 0xf8000000000000000000000000000,
  0x100000000000000000000000000000, 0x7f00000000000300000000000000c00, 0x324924000000064924800900000, 0, 0, 0xd000014000001a0000004040080, 0x1f8600000000000000000000000001000, 0x8000000000000c00000000000000000,
  0xe00000000000001011000000020000000, 0x7000000000000000000, 0x22000000040000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x1000000000000000000000000000000000, 0x838000000000000000000000000000, 0x6030000000000018000000000000002000,
  0x49449248100000289249201214400, 0x40000000000020000000000000000000, 0x1900009289249020000051249240242a800, 0x8600007200002800000640000008081100, 0x26003000000000000000000000000000000, 0x2444000000080000000, 0xa80000000000040000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x920000000000000000000000000000, 0x10000c0000000000000000000000000000, 0x38100000000000080000000000000000000,
  0x2015200000000008100000000000000000, 0x4000000000000000000000000000000, 0x341624000000000b0200000000000000000, 0x888000000000044888000000100000000, 0x400000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext23 : pivotContext negativeBasis 4 23 = (138, packWords 138 groupColumns23) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt23 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 23) 23 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 23) 4 4 23 138
    groupColumns23 groupContext23 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns24 : List ℕ := [
  0, 0, 0x3fff, 0x1ffffffffffffffffffffffffffffffffffffffffffffc000, 0, 0, 0, 0x1c000,
  0, 0xe0000, 0, 0, 0, 0, 0xffff00000, 0x7fff000000000,
  0, 0xff8000000f00007, 0x3000000000000000, 0x5000000000024000, 0x8000000000000000, 0x48000, 0x14000000000000000, 0x1fffe000001f000000039,
  0, 0x1ffe00000078000000000000, 0, 0, 0, 0, 0, 0x7fe000003e0000000000000000,
  0, 0xf80001e0000000000000f0000c8, 0x1a000000000090000, 0x1000000000000000000000000000, 0xffe003e000000000003e0000000342, 0, 0x7ff00007c000000000007c00000000c84, 0x6200000008000031100000,
  0x1f800000380000000000380000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x6000f01e000000003c00000000000000000, 0x7f80000000004200000020000421000000000, 0x1800380000000003a0000000000001d0000510, 0x7e0060000000000000000000000000000001000, 0, 0, 0xfff820000010020000000004000000000000002000,
  0x1000008004800000480048400000490000242200000, 0x3000018000000001c00000000000c00000000000000, 0x9000000100090800000120000484400000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0xc03800e01c0000000038000000000000000000,
  0x3c000000000001002008400000440000842000000000, 0xc000100c00100200000000040000000000000000000, 0x22044010800008880001084000000000, 0x7700000349c0000000001c400001f000000e200fda20, 0x800000000000000000000000000000000000000, 0x1ff82000010012000001a00121000000a40000908802000, 0x200000200400000000080000000000000000000, 0x60080003000000000000000000000000000000000000000,
  0, 0x3c000000000000000000000000000000000000000, 0x3e0f80000000000000000000000000000000000000000000, 0x801001c0000000000000000000000000000000000000000, 0xc07000004000000000000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x10000405000400800000000100000000000000000000,
  0x40000040120044088021000011100002108000000000, 0x60000002000000000000000000000000000000000000, 0x8000584a40588b10042000162200004210000000000, 0xa20000210420000000084000000000000000000, 0, 0x1fa0000649000000000000000000000000000000000000000, 0x9200000000000000000000000000000000000000000000, 0x40000892000000000000000000000000000000000000000,
  0x1512400200000000000000000000000000000000000000000, 0x1018000120000000000000000000000000000000000000000, 0xa04800c00000000000000000000000000000000000000000, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext24 : pivotContext negativeBasis 4 24 = (193, packWords 193 groupColumns24) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt24 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 24) 24 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 24) 4 4 24 193
    groupColumns24 groupContext24 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns25 : List ℕ := [
  0, 0, 0x7, 0xffffffffffffffffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0x78,
  0x3f80, 0, 0x1fc078, 0, 0, 0, 0xffffffe0c188, 0,
  0, 0x3fffffff00001fe00000, 0, 0x7fc0000007000060274e80, 0x18000000000000080000000, 0, 0, 0x7fe0000000018000000000000,
  0, 0x7fff80080c0000fe1000000091210, 0x20000000000000000000000, 0, 0, 0, 0, 0,
  0, 0x3f80038040340000000000720000000, 0xc000040000000003020000800400000, 0x3f008038801800000404000718098b101, 0x7c00100000000000018000000000000000, 0x10000000180c00000000000000000000, 0xf8000200000000000060000000000000000, 0x400201000000000008000000000,
  0xff000f4c80000092500f85002000000122420, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x1f0f18c2c0078c0c060800000000f1840000000, 0xe00000000000000000001080080000001000000, 0x1fff010000040000100000002000000002000000002, 0x2000021100001408810000004100100110202000000, 0,
  0, 0x1e0001e000000b000400325a3d002004008000040841, 0x20000000000000000000000000000000000000000000, 0x20000000000300000000000000000000000000000000, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0xe001607063080038203000000000000704000000000, 0x40200000001000000008200200020004000000, 0x7fc0000000000000000000000000000000000000000000, 0x18014000a8a4ad402b52025440010428408a40408000002, 0x3f8020000000000100000000000000000000000000000004,
  0x6000000000000000000000000000000000000000, 0x200000000000000000000000000000000, 0x1c003c0078000000000000000000000000000000000000004, 0x400040008000000000000000000000000000000000000000, 0x60e9c00380000000000000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x10000808084000040004000000000000800000000000, 0x8001514852800024002800022850810480010000000, 0xfc00000000000000000000000000000000000000000000000, 0x122480c92000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000,
  0xaa44901124000000000000000000000000000000000000000, 0x8316001800000000000000000000000000000000000000000, 0x5081200240000000000000000000000000000000000000000, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext25 : pivotContext negativeBasis 4 25 = (196, packWords 196 groupColumns25) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt25 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 25) 25 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 25) 4 4 25 196
    groupColumns25 groupContext25 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns26 : List ℕ := [
  0, 0, 0x7, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0x38,
  0x3fffc0, 0, 0x1fffc00038, 0, 0, 0, 0x3fffffffffffe007c007c8, 0,
  0, 0x7ffffffc000000000ffe000000000, 0, 0x78000000c000000003002018401840, 0xff80000000000000003c000000000000, 0x7f018000000300000001c4004060806080, 0x8000000000000000000200000000000000, 0x1fff00020000001c0000000000000000008000,
  0x20000300000000000000000440000000000000, 0x1ffffffe0008d1c98003fe140000000000003a8072810, 0x1000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0xfe000007c003240028000000000000f881000000000000, 0xf0000000800000000000040200000010000008000000000, 0x7002000070400000240000804000000e0808010481090100, 0x7f800400008000000000000300000000100000000000000001, 0xf800000000780a0008008000000800000f01610020102020202, 0x7ff000001800000000000040001c00000000000000000800100000, 0x1800000000000000000000000000000000000000000000000000000,
  0x7ffe00000071e2000000000072a167e0c0028000000000001450285022, 0x8000000000000000000000000000000000000000000000000000000000, 0x800380000000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0x3e007001910000f918001c480050000000001f230102000000000000, 0x2001000000000000040000000000, 0xc0018002260003022000600000000000000060440000000000000000, 0x102000000002004080100000000004002000081002000080000000000, 0xe440e90000a4839100203a500d2008404040722004020101a04348401,
  0x10000000000000000000000000000000000000000000000000000000000, 0, 0, 0x1ff0000000004000000000000000000000000000000000000000000000004, 0x480000000000000000000000000000000000000000000000000, 0x8001000c00000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x33003200184000cc04400c800000000000001980880000000000000000, 0x8000000000000200000000000010008000004000000200000000000, 0x400040000080010000001000000000000000200000000000000000000, 0x509051202a8495424004144a0000020910082848008000400000000000, 0x10000000044000000000000000000000000000000000000000000000000,
  0, 0x7e008001800a00000000000000000000000000000000000000000000000004, 0x40000000000000000000000000000000000000000000000000, 0x182060000000000000000000000000000000000000000000000000000000000, 0, 0x380000000000000000000000000000000000000000000000000000000000, 0x79e000000000000000000000000000000000000000000000000000000000000, 0x204c00000000000000000000000000000000000000000000000000000000000,
  0x860080000000000000000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x4800480020000120000012000000000000002400000000000000000000, 0x2020204011000080800008100000041220101010000000800000000000, 0, 0, 0xe81520000000000000000000000000000000000000000000000000000000000,
  0x28000000000000000000000000000000000000000000000000000000000000, 0x100a40000000000000000000000000000000000000000000000000000000000, 0xc51000000000000000000000000000000000000000000000000000000000000, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext26 : pivotContext negativeBasis 4 26 = (252, packWords 252 groupColumns26) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt26 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 26) 26 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 26) 4 4 26 252
    groupColumns26 groupContext26 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns27 : List ℕ := [
  0, 0, 0x1f, 0x7ffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0,
  0, 0, 0xffe0, 0, 0, 0, 0x3f0000, 0x70000,
  0xfc00020, 0, 0, 0, 0, 0, 0, 0x1ffff0400000,
  0x7fe00000800000, 0x180000000000000, 0x1ffe0000fff1400000, 0x200200200010000040, 0x7c00080070002080000, 0x8400400400020000080, 0x30000000000004100000, 0,
  0xfffd0800800800040000100, 0, 0, 0x100000000000000000000000, 0xe00000000000000000000000, 0x1f000000000000000000000000, 0, 0x3e000000107fe7fe0000180ffe3,
  0x1000000000000000000000000, 0x3c00000000180000000000000004, 0x6000000000000090080000001, 0x1c000000048200100180008200000, 0x1001001020100000200, 0xfe4000000002002002000200000400, 0x7000000000380000000000000000000, 0x3ff008000000024004004000400000800,
  0x1c00000000000000000000, 0, 0, 0, 0, 0, 0, 0x400000000600000000000000000000000,
  0, 0x7fc00000000100000000000000000000008, 0xa000000000000000000000000, 0, 0, 0x1800390fc01800e4fee0018014080e390006, 0x200000000000000000000000000000000000, 0xe800c8320c60032000000000000000000000,
  0x80000000008008001000001000, 0x310c433800c4000000000000000000000, 0xd80000010000000000010010002000002000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x800000000000000000000000,
  0x400000000300000000000000000000000, 0x1f000000000000000000000000000000000000, 0x20000000000015c00000000000000000000008, 0xe06001425015200509000a0020004000024010, 0x1800000000000000000000000000000000, 0x800284a02a400a1200140040008000048000, 0x30710e020080000008000000000000000000010, 0x101002000000000000000000000000000000000,
  0x4f8030000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x700000000000000000000000000000000000000,
  0x4a054800000000000000000000000000000000, 0x40000000000000000000000000000000000, 0x694029000000000000000000000000000000000, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext27 : pivotContext negativeBasis 4 27 = (155, packWords 155 groupColumns27) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt27 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 27) 27 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 27) 4 4 27 155
    groupColumns27 groupContext27 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns28 : List ℕ := [
  0, 0, 0xf, 0x1ffffffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0, 0x3fffff0, 0, 0, 0, 0xc000010, 0x4000000,
  0x1f0000060, 0, 0, 0, 0, 0, 0, 0x3ffe10000000,
  0x1ffffc00068000000, 0x400000000080, 0xffffe000007ff90000000, 0x60001800200000300, 0x3000000000180000000000, 0x180006000400000c00, 0, 0,
  0x1c000600018000800003000, 0, 0, 0, 0, 0xe0000000000000000000000, 0x700000000000000000000000, 0x180101faa07ea8000a00fd521,
  0xe020000000000000000000002, 0x10000020000000000000000000, 0xe00c0000000000281000000005, 0x200000000000, 0x3040800820102000104000, 0x100000081001040004000208000, 0x200004000000000000000000000, 0x600000102002080008000410000,
  0x8000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x22300000000000000000000000, 0x40000000000000000000000, 0x1800502fc055f81540014bf02ad6, 0x2000000000000000000000000000, 0, 0, 0x1fe044000000000000000000000008,
  0x800800204004100010000820000, 0x1d11810000000000000000000000, 0x408008200020001040000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x400000000000000000000000, 0x222a0000000000000000000000, 0x20cc000000000000000000000000, 0, 0xfe0171101c830010400040006080008, 0x88000000000000000000000000, 0x10204000000000000000000000000000,
  0, 0x38000000000000000000000000000, 0x11e00000000000000000000000000000, 0x4c0000000000000000000000000000, 0x6008000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x10154000000000000000000000000000, 0xa800000000000000000000000000000, 0x80a0000000000000000000000000000, 0x5100000000000000000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext28 : pivotContext negativeBasis 4 28 = (125, packWords 125 groupColumns28) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt28 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 28) 28 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 28) 4 4 28 125
    groupColumns28 groupContext28 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns29 : List ℕ := [
  0, 0, 0x7ff, 0x1ffffffffffffffffffffffffffffffffffffffffffffff800, 0, 0, 0, 0x1ffff800,
  0, 0, 0xffe0000000, 0, 0, 0x30000000000, 0x7fc0000000001, 0x18000000000001,
  0x3fe0000000000000, 0x3c000000000000000, 0xffffc0000000000000000, 0, 0, 0, 0, 0xf000000000000000000000,
  0x7ff0000000000000000000000, 0xf8000000000008010000000000, 0xff0000f000000000000000000002, 0x30000000000000000000000000000, 0x7c00380000000000f81f0000000000, 0x19c0000000000000000000000000000, 0xf01e00000000000, 0x100200000000000,
  0x3fe00000000000003c00000000000001c, 0, 0, 0, 0, 0, 0, 0x1fc00000f001f00000000000003e0000000,
  0xe0000000000000000000000000000000000, 0xf00000600000610000000010020c20000022, 0x7000c00000000000000000000000000000000, 0x1000018300c0000000003006000000000000, 0, 0x78000000000000000000000000000000000040, 0x180100000a500480000001c1222440000003884, 0x1fe00000000000000000000000000000000000180,
  0x48001000000060044088000000c008, 0x1fe0180000000000000000000000000000000000000, 0xe0000001e00000000000fa400000000001f4800, 0, 0, 0, 0, 0,
  0, 0, 0, 0x1e000003060000007003a00000000000007400000000, 0x1000000100021000000000000040000000, 0xfe2000000202000000000400000000000000800000200, 0x4000000004000001200842000000000001080000000, 0,
  0, 0x701c0e000001d0011200a0000070802885100000e10170, 0x8000000000000000000000000000000000000000000000, 0x39000323098c00060000000000190080000000003201000, 0x404200000082000000000201004000000004020000, 0x1c5c160000380000000000e2050000000001c40a000, 0x33000000000000004000000000002008000000000040000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x4000000004080000008004000000000000008000000000, 0xa00000122a400002401084000000000002100000000, 0xfc0000000000000000000000000000000000000000000000, 0x30040100000060d080000c80610800000000000c200000200, 0x1f018000909428400128000000000484010000000009080400,
  0x20000000000000000000000000000000000000000000, 0x20001212850800250000000000908020000000012100000, 0x1c21c0080000000000000000000040000000000000800400, 0x40040000000000000000000000000000000000000000000, 0xd600600000000000000000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0x14a80aa0000000000000000000000000000000000000000000, 0x12800800000000000000000000000000000000000000000000, 0x8500500000000000000000000000000000000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext29 : pivotContext negativeBasis 4 29 = (197, packWords 197 groupColumns29) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt29 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 29) 29 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 29) 4 4 29 197
    groupColumns29 groupContext29 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns30 : List ℕ := [
  0, 0, 0x7ff, 0xffffffffffffffffffffffffffffffffffffffffffff800, 0, 0, 0, 0x1ff800,
  0, 0, 0x1ffffe00000, 0, 0, 0x1e0000000000, 0x3e00000000001, 0x3c000000000001,
  0x7c0000000000000, 0x3800000000000000, 0xffc000000000000000, 0, 0, 0, 0, 0xf000000000000000000,
  0xfffff0000000000000000000, 0x3000000000004020000000000, 0x1ffc00000f00000000000000000e, 0, 0x1fe0030000000000fc7e0000000000, 0x6000000000000000000000000000, 0x703800000000000, 0x100800000000000,
  0x3e00000000000003800000000000030, 0, 0, 0, 0, 0, 0, 0xc00003c0007f000000000000fe00000,
  0x3ff0000000000000000000000000000000, 0x18000001810000008040030200002, 0xfc00c0000000000000000000000000000c0, 0x7000300200000060200000100800c0400144, 0x40000000000000000000000000000, 0x800000000000000000000000000000000000, 0x300000008a00100000001c241200000003b10, 0x3c000000000000000000000000000000000200,
  0x13400200000006048240000000c020, 0xc3000000000000000000000000000000000000, 0xc000000e000000000003a4000000000074800, 0, 0, 0, 0, 0,
  0, 0, 0, 0xc1d00001c007a800000000000f50000000, 0xf00100000000004000041000000000000800000, 0x3001106200002001850000000000030a0000000, 0x48008082000000000101000000, 0x1d00001a401c000069010000002010d202000088,
  0x2000000000000000000000000000000000000000, 0, 0, 0x3ffe001020000000400000000008000000000001400, 0x54200001200000000000480800000000090000, 0xf2e00003000000000000c5000000000018a000, 0x400000000000101000000000020000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x400042800000800a00000000000014000000000, 0x1000004084000090020204000000000404000000, 0x1800001000000000400000000000008000000000, 0x20005a508000b20940408000000012808000000, 0x20000a0000001400000000000000000000000000,
  0, 0xffc0000a8c00002800000000000a02000000000140400, 0x80000001000000000000000000000000000, 0x300400c000000000000000000000000000000000000000, 0, 0xf0000000000000000000000000000000000000000, 0x1f07c000000000000000000000000000000000000000000, 0x4008700000000000000000000000000000000000000000,
  0x60380010000000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0xfd001924000000000000000000000000000000000000000, 0x490000000000000000000000000000000000000000000, 0x2002248000000000000000000000000000000000000000, 0xa8920800000000000000000000000000000000000000000, 0x80c00480000000000000000000000000000000000000000, 0x50243000000000000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext30 : pivotContext negativeBasis 4 30 = (188, packWords 188 groupColumns30) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt30 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 30) 30 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 30) 4 4 30 188
    groupColumns30 groupContext30 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns31 : List ℕ := [
  0, 0, 0x7, 0x7ffffffffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0x7ffff8,
  0, 0, 0, 0, 0, 0x7f800018, 0x180000000, 0x1f80000020,
  0, 0x3fe000800000, 0x7fffc00203000000, 0, 0, 0, 0, 0,
  0, 0, 0x3ff8000c020000000c0, 0x7c000003004000000300, 0x80000000000000000000, 0, 0, 0,
  0x3ffff0c0180003fe00c800000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x4000000060000000000000000, 0x3f800030000000c008000000c00, 0x1c08000000080000000000000000, 0xe000000c00000030010000003000, 0xf0000001080000040020000004001, 0x300400006000000000000000000000, 0x7ff16030000030300000000c30000000,
  0x18000000000000000000000, 0x780008040000040400000001040000000, 0x3c120101e15941087d540041507d548, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x800000180000001800000000000000000,
  0x84400000220000000880040000088000, 0xfff808020004400000000000000000000002, 0x110800800840000001100080000110000, 0, 0, 0x7f400d863a00a6861782a801a6a782ab1, 0x1000000000000000000000000000000000000, 0x10000000c0000000000000000000000000000,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x200000002000000000000000000,
  0xa2912008548a000822200100080220000, 0x3fe000000000000000000000000000000000000, 0xc0000044220170a1140030c4400200100440002, 0x1fc01000000040000000000000000000000000004, 0x3000000000000000000000000000000000, 0x80000000000000000000000000000, 0xe001e03c000000000000000000000000000000004, 0x20002004000000000000000000000000000000000,
  0x3074e01c0000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x7e0000000000000000000000000000000000000000, 0x9124649000000000000000000000000000000000, 0x200000000000000000000000000000000000, 0x552248892000000000000000000000000000000000, 0x418b00c00000000000000000000000000000000000, 0x284090120000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext31 : pivotContext negativeBasis 4 31 = (167, packWords 167 groupColumns31) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt31 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 31) 31 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 31) 4 4 31 167
    groupColumns31 groupContext31 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns32 : List ℕ := [
  0, 0, 0x7, 0x1fffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0x7ff8,
  0, 0, 0, 0, 0, 0x78008, 0x380000, 0x780000,
  0, 0xfff808000, 0x7ff000010000, 0, 0, 0, 0, 0,
  0, 0, 0x3fff801000800010, 0x4000002001000020, 0xf8000800000420000, 0x100000004002000040, 0x4000000, 0,
  0x3fff04001000ffb848000, 0, 0, 0, 0, 0, 0, 0,
  0, 0xe000000000000, 0xffc00208000008008000080, 0x100c00000030000000000000, 0xe00000410000010010000100, 0x820000020020000200, 0x1f100003000000000000000001, 0x3e3000000000000000044000002,
  0x1c040000000000000000, 0xc00000000000000000000000000, 0x3e0fa40017ff000057ffa, 0x1000000000000000000000000000, 0x4e0000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x70000001c0000000000000,
  0x1e000000020000000040080000400, 0x6004618000000600000000000000, 0x40000000080100000800, 0x3a000a694840d9a529002004a1001, 0x40000000000000000000000000000, 0, 0, 0x7ffc0008000000000000000000000004,
  0x120000000000000000000000000, 0x1b00000000000000000000000000, 0x40000000000000000000000000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x80000a0000002800000000000000,
  0x20001002109000084200400102000, 0x30000840000001000000000000000, 0x4006594a12002528400800204000, 0x40018000000000000000000000000, 0, 0x1ff80001e80000000000000000000000004, 0x10000000000000000000000000, 0x60080180000000000000000000000000000,
  0, 0x1e00000000000000000000000000000, 0x3e0f80000000000000000000000000000000, 0x8010e000000000000000000000000000000, 0xc07000200000000000000000000000000000, 0x1018002400000000000000000000000000000, 0x501230000000000000000000000000000000, 0,
  0, 0, 0, 0x1fa0054880000000000000000000000000000, 0xa400000000000000000000000000000000, 0x40029100000000000000000000000000000, 0x1a14840000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext32 : pivotContext negativeBasis 4 32 = (145, packWords 145 groupColumns32) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt32 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 32) 32 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 32) 4 4 32 145
    groupColumns32 groupContext32 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns33 : List ℕ := [
  0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0x1fffe0,
  0, 0x7ffe00000, 0xe0, 0, 0, 0, 0, 0xfffffffffffff803e01f20,
  0, 0x7ffff0000000000000004000000, 0x1f800000000000000007800000000, 0x7fe1800000000000000078818206100, 0x78000000010000000000380000000000, 0x780000000000000000000c00060418200, 0x7800060000020000000007008000000000, 0x1ffff81801800001c0000000ff8410000000000,
  0, 0, 0, 0, 0, 0, 0, 0x1ffffffe00ffbab86ae8000000000000000003a80ea040,
  0x2000000000000000800000000000000000000000000000, 0x600000001000000200000003000000000000000, 0x1e00000380100c84801200000000001c009081480920400, 0x20000004002010000000000000000020010000000000000, 0xfc40001f8800000002200001c00000fc4000020000000000, 0x4020000000000000000000020000000000000, 0x3f028007e0500000060440000e00003f028000840000000000, 0,
  0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000, 0x380000000000000000000000000000000000000000000000000, 0x7c00000000000000000000000000000000000000000000000000,
  0, 0xf800f3fe00000007f004546951000000000000000000450114083, 0x400000000000000000000000000000000000000000000000000, 0xf00030c00000000180000000000000000000000000000000000004, 0x18000000182082000410100040000000c1041042102101040801, 0x3380000101e8002000000000000070000f40010000000000000000, 0xf000001040000410008080000000000000002080080000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x10000180000000000000000000000000000000000000000000000000, 0, 0x1fff0000040000000000000000000000000000000000000000000000008, 0x2800000000000000000000000000000000000000000000000000, 0,
  0, 0x3006000000620820400102021008192673104102104204206081006, 0x20000000000000000000000000000000000000000000000000000000000, 0x2000dcc0000001a1000000000000000068000d080000000000000000000, 0x8002080041040010200000000000000208200200000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x200000000000000000000000000000000000000000000000000, 0x100000c0000000000000000000000000000000000000000000000000, 0x7fc0000000000000000000000000000000000000000000000000000000000, 0x18000000005700000000000000000000000000000000000000000000000008, 0x3f80200045500145008820800a0400000000224884410400400000000000010,
  0x60000000000000000000000000000000000000000000000000000000, 0x8aa0028a01104100140800000000449108820800800000000000000, 0x1c003c0782000000000400000000000000000100002000000000000000000010, 0x400040080000000000000000000000000000000000000000000000000000000, 0x60e9c03800000000000000000000000000000000000000000000000000000000, 0x831600c000000000000000000000000000000000000000000000000000000000, 0x2820480900000000000000000000000000000000000000000000000000000000, 0,
  0, 0, 0, 0xfc00000000000000000000000000000000000000000000000000000000000000, 0x142915220000000000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000, 0xd28520a440000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext33 : pivotContext negativeBasis 4 33 = (256, packWords 256 groupColumns33) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt33 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 33) 33 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 33) 4 4 33 256
    groupColumns33 groupContext33 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns34 : List ℕ := [
  0, 0, 0xf, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff0, 0, 0, 0, 0x3ffff0,
  0, 0xfffc00000, 0xf0, 0, 0, 0, 0, 0x1fffffffff003c00f10,
  0, 0x3e000000000000000000, 0x1fc0000000007000000000, 0x7ffe1c000000007901c407100, 0x78000000000000180000000000, 0x1f800000000000006000e0838200, 0x1e00000e000000001808000000000, 0x1ffffe03800700020000fe210000000000,
  0, 0, 0, 0, 0, 0, 0, 0x3fffe000fe64981926400000000003240c9020,
  0xc0000000000000600004000000000000000000, 0x2000000000000000000100000000000000, 0x3fc001c00303a068001a00000e02882d01340400, 0xc00002000c040000000000001004000000000000, 0x7f03003c400000000188000801e200020000000000, 0x30080000000000000008000000000000, 0x3f80cc03c28000001c061000101e1400440000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0x1c0000000000000000000000000000000000000000000,
  0xe00000000000000000000000000000000000000000000, 0x30038755400001d5008922a24880000000000448112041, 0x1c040000000000000000000000000000000000000000002, 0x20004080000000200000000000000000000000000000000, 0x1c018000000c442000104010000400622111104202080805, 0x623000003034010000000000000021a00800000000000000, 0x8910000880440200000000000044020000000000000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x44600000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000, 0x600a3870aa80001c2a011245449104000000000890224086,
  0x800000000000000000000000000000000000000000000000, 0, 0, 0xfff888000000008000000000000000000400000000000000008, 0x201011220011100880400000000000888040000000000000, 0xf000000000000000000000000000000000000000000000000, 0x3ff000000000000000000000000000000000000000000000000000, 0x3070000000000000000000000000000000000000000000000000,
  0x7c00001000000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x800000000000000000000000000000000000000000000, 0x44540000000000000000000000000000000000000000000, 0x998000000000000000000000000000000000000000000000,
  0, 0x19c3d0004220264c002220130080000000003b110080000000000008, 0x110000000000000000000000000000000000000000000000, 0xc4180000000000000000000000000000000000000000000000000, 0, 0x40292000000000000000000000000000000000000000000000000, 0x2a508400000000000000000000000000000000000000000000000000, 0x38000024000000000000000000000000000000000000000000000000,
  0x4a10a00000000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0x26382d48000000000000000000000000000000000000000000000000, 0x11020000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext34 : pivotContext negativeBasis 4 34 = (222, packWords 222 groupColumns34) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt34 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 34) 34 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 34) 4 4 34 222
    groupColumns34 groupContext34 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns35 : List ℕ := [
  0, 0, 0x3ff, 0x7fffffffffffffffffffffffffffffffffffffffc00, 0, 0, 0, 0,
  0x400, 0, 0x800, 0, 0, 0, 0x3ff000, 0x3ffffc00000,
  0, 0xfffc000001f00f, 0, 0x700000000000c00, 0, 0, 0, 0xfff800000007c00011,
  0, 0x1f0000007c0000000000, 0, 0, 0, 0, 0, 0xfffe000f800000000000000,
  0, 0x100000000000000, 0, 0x200000000000000, 0xff003e00000000000f8000022, 0x400000000000000, 0xff0007c00000000001f00000044, 0x1000000040000021000,
  0xf000000000000007800000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x7f00f0f000000f0000000000000000, 0x3800000008420000800002108400000, 0xfc00f00000001f0000000000003e00f0, 0x700030000000000000000000000000000, 0x78003c00000f800000070003e000000c88, 0x8000000000000000000000000000000000, 0x800c000000000000000018000000000000,
  0x10001000000002000020880000042000, 0x700000000000000000e0000000000000, 0x2000000004000001100000084000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x13b01800707000000700000000000000000,
  0x40010110840011000004210800000, 0x1fff0080400000000000000000000000000100, 0x800080121221080122000008421000000, 0, 0, 0x2400400000000800004a200000108000, 0xfe01e0000000000000000000000000000000200, 0x60020000000000000000000000000000000000,
  0x1ff000e00000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x4402000808000000800000000000000000,
  0x11180d10242442100244000010842000000, 0x6073a0000000000000000000000000000000000000, 0x808000006603220c8c884200c88000021084000100, 0x3878000008048008000000010000094400000210200, 0x3000000000000000000000000000000000000, 0x4000000000000000000000000000000000000, 0x5291489240000000000000000000000000000000000, 0x7e00018000000000000000000000000000000000000,
  0x122900480000000000000000000000000000000000, 0, 0, 0, 0, 0x4180c40000000000000000000000000000000000000, 0x2444216900000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext35 : pivotContext negativeBasis 4 35 = (171, packWords 171 groupColumns35) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt35 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 35) 35 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 35) 4 4 35 171
    groupColumns35 groupContext35 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns36 : List ℕ := [
  0, 0, 0x1f, 0xfffffffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0x20,
  0, 0, 0x20, 0, 0, 0, 0x7fffc0, 0,
  0, 0x7fff8001c0, 0, 0, 0, 0, 0, 0x1fffff8007800000,
  0, 0x7ffe000000038000000, 0xf8000800000, 0, 0, 0, 0, 0,
  0, 0x7f800e000708000000e00, 0x800000000000000000000, 0x1000000000800000000000, 0x1fe0180000000000c0000000, 0x1000000000000, 0x1ffe010e0000000000700000000, 0x1e000200f201e10010900f240,
  0xfe00000300000000001800000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x10606206000310062010000031000, 0xe0000000000000000002000000000, 0x3ff00808408800420084020000042001, 0x20010010000000100000000000000, 0x7fc0000000000000000000000000000000,
  0x780000d3262062549904620204a52190481, 0x18000010000000400000000004000000000, 0xcd8c18ca966098c04014a4660900, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x780000000000000000000000000000000000, 0x1ff800000000000000000000000000000000000, 0x80000450a08a0002840a08040000284000, 0xfe00780000000000000000000000000000000002, 0, 0, 0x3f06018e000000000000000000000000000000000c,
  0x100000000000000000000000000000, 0x300000003c1f00000000000000000000000000000, 0xc00000000000000000000000000000000000000000, 0x440000001c0e000000000000000000000000000000, 0x1010000020040200000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x2083a1e800000000000000000000000000000000000, 0x4100000000000000000000000000000000000000000, 0x620100000aa151151005081511882000508022, 0xa280000000000000000000000000000000000000000, 0x1c00020002492400000000000000000000000000014, 0x4884100000000000000000000000000000000000, 0x4924800000000000000000000000000008,
  0xe009108200000000000000000000000000000000010, 0x60000041209000000000000000000000000000000, 0x1800000006030000000000000000000000000000000, 0, 0, 0xc30c5c1000000000000000000000000000000000000, 0x2010400000000000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext36 : pivotContext negativeBasis 4 36 = (172, packWords 172 groupColumns36) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt36 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 36) 36 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 36) 4 4 36 172
    groupColumns36 groupContext36 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns37 : List ℕ := [
  0, 0, 0xf, 0x7ffffffffffff0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x70, 0x80, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x1f00, 0, 0x1fe081,
  0x300, 0x2030, 0, 0x40, 0x2090, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x3e00000, 0xfc000000, 0x304000000, 0x7fc00e00000, 0x1f8030700c006, 0x400, 0,
  0, 0x1c61, 0x6180000000000, 0x2080000074000, 0x8200000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x10401c38000000, 0x20802101000000, 0x181e000000000, 0x50000000000000, 0xe000000090008, 0x24448200902, 0x120000,
  0x7004889040120c, 0x40000, 0xc300000188000, 0, 0, 0x600600c0000000, 0x1411222800000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext37 : pivotContext negativeBasis 4 37 = (55, packWords 55 groupColumns37) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt37 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 37) 37 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 37) 4 4 37 55
    groupColumns37 groupContext37 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns38 : List ℕ := [
  0, 0, 0x1f, 0x3ffffffffffffffe0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0xe0, 0x3f00, 0xc000, 0,
  0x30700, 0x14100, 0x41800, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x780000, 0x1ff800000, 0x20,
  0xfe00780001, 0x3f000007c002, 0x40, 0x7c00000000000, 0x8000000002aa2, 0x2000, 0x69400, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x30001e0f800000, 0xc0000000000000, 0x308000c1,
  0x330000000000000, 0, 0, 0x3d5800224108000c, 0x10000000000, 0x401cf0000000000, 0x4000000000000000, 0x4006300000000000,
  0x408420000000000, 0x1800000000000000, 0x18000000000000000, 0xa000000000000000, 0x20800000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0x3c000e1d0000000, 0x402100000, 0x3c002940020000014,
  0x4884200000, 0x5280000000008, 0x2a0009108400010, 0x3000000000000000, 0x30000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext38 : pivotContext negativeBasis 4 38 = (66, packWords 66 groupColumns38) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt38 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 38) 38 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 38) 4 4 38 66
    groupColumns38 groupContext38 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns39 : List ℕ := [
  0, 0, 0xf, 0x3ffffffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0, 0x7ff0, 0, 0, 0, 0x8000, 0x8000,
  0, 0, 0, 0, 0, 0, 0, 0x3f0000,
  0x1ffc00000, 0, 0x1ffe003f0000, 0, 0, 0, 0, 0,
  0xfe00600c10030, 0, 0, 0, 0, 0, 0, 0x3ff020fa1f4007d0,
  0x3c000400000000000, 0x3c0000010000000000, 0x3c001f0a00000000000, 0, 0, 0xc404010020821020840, 0x10000001000000000000, 0x70808020041042041080,
  0x2000000000000, 0, 0, 0, 0, 0xf80000000000000000000, 0x3f000000000000000000000, 0xc1000000000000000000000,
  0x1ff00380000000000000000000, 0x3e0000000000000000000000000, 0, 0x7c00000003c3c000de05e0807821, 0x60000000000000000000000000, 0x4000000000c0600000000000000, 0, 0x8000000024100804000000000000,
  0xc00000001051240082084082100, 0x800000048203008000000000000, 0x8000000002020080104108104200, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x3000070e000000000000000000000, 0xc0000840400000000000000000000, 0x140007800000000000000000000000,
  0x210000000000000000000000000000, 0x3d610000c1c00000000000000000006, 0x80000000000000000000000000, 0, 0, 0x838000007c382d0f018010208401, 0x4400000000000000000000000000000, 0x4407000000000000000000000000000,
  0, 0, 0x19800000000000000000000000000000, 0x8800000000000000000000000000000, 0x22000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0x280018030000000000000000000000, 0x120001182880000000000000000000, 0x3c002000000000000000000000000008,
  0x12a214100000000000000000002, 0x4000000000000000000000000000, 0x29025442820000000000000000000c, 0, 0x33000000000000000000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext39 : pivotContext negativeBasis 4 39 = (126, packWords 126 groupColumns39) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt39 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 39) 39 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 39) 4 4 39 126
    groupColumns39 groupContext39 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns40 : List ℕ := [
  0, 0, 0x7, 0x1fffffffffffffffffffffffffffffffffff8, 0, 0, 0, 0,
  0, 0, 0x3ffff8, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x7c00000,
  0x3ffff8000000, 0, 0x1ffffc00007c00000, 0, 0, 0, 0, 0,
  0x1fe0003c00078400078, 0, 0, 0, 0, 0, 0, 0x3e02003c400788000788,
  0x7ffc01c0000000000000000, 0x40000000000000000000, 0x7ff8001ee20000000000000000, 0, 0, 0x803803820001c4003880803880, 0, 0x101c01c04000e0801c10101c100,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xe00000000000000000000000000, 0xff000000000000000000000000000, 0x100006486480243240864810064810, 0x7e00f80000001000000000000000001, 0x3f8200188908901484481089020089022, 0x10010000000000000000000000, 0xfc00000000000000000000000000000000,
  0x70000100022022028009010120202120202, 0x10000100000000020000000000000000000, 0x20004c04c0100160202c04042c0400, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x80001c0f000000000000000000000000000, 0x100000000000000000000000000000000000, 0x10000031071271240918902312040312041, 0x280000000000000000000000000000000000, 0, 0, 0x1fe0002442200000000000000000000000004,
  0x8000000000000000000000000000000, 0xc01c78000000000000000000000000000000, 0, 0x1006180000000000000000000000000000000, 0x420410000000000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x3000060d0000000000000000000000000000,
  0x804400000000000000000000000000, 0xaaa0020000000000000000000000000004, 0x5088800000000000000000000000000, 0x1845140000000000000000000000000000000, 0x8200000000000000000000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext40 : pivotContext negativeBasis 4 40 = (145, packWords 145 groupColumns40) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt40 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 40) 40 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 40) 4 4 40 145
    groupColumns40 groupContext40 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns41 : List ℕ := [
  0, 0, 0x3, 0x3fffffffffffffffffffffffffc, 0, 0, 0, 0xffc,
  0, 0, 0, 0, 0, 0, 0x1f004, 0x1f004,
  0, 0xe0000, 0x1ff01000, 0, 0, 0, 0, 0,
  0, 0, 0xfe0300018, 0, 0, 0, 0, 0,
  0x7fff0000e0000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x380001e0100008, 0x1c0000000400020, 0, 0, 0x1e00000000000000, 0xe000007000000000, 0x7fe000000000000000,
  0x78000000000, 0x3800040008220002000, 0x300003800038001c0, 0, 0, 0, 0, 0,
  0, 0x3c000000000000000000, 0x3c0000000000000000000, 0xc40000000000000000000, 0x3f00c000000000000000000, 0x1c0000000000000000000000, 0, 0x7e000000001c0000e00600031,
  0x40000000000000000000000, 0x2000000c0618c00000000000, 0, 0x8000000900821000004000200, 0x20000125228a491448824440, 0x3601006000018000c00, 0x8000000004100122881048080, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x10003180000000000000000000, 0x20004410000000000000000000, 0x6001c000000000000000000000, 0, 0x3f0c00c70000000000000000002, 0x80000000000000000000000, 0,
  0, 0x8180002da9c35a44116090b01, 0x180000000000000000000000000, 0x83400000000000000000000000, 0x200000000000000000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0x20200000000000000000000,
  0x500098a4000000000000000000, 0x5000000000000000000000000, 0x172308000000000000000002, 0x2000000000000000000000000, 0x304800000000000000000000000, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext41 : pivotContext negativeBasis 4 41 = (106, packWords 106 groupColumns41) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt41 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 41) 41 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 41) 4 4 41 106
    groupColumns41 groupContext41 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns42 : List ℕ := [
  0, 0, 0x1f, 0xfffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0xfffe0,
  0, 0, 0, 0, 0, 0, 0xf00020, 0xf00020,
  0, 0x3000000, 0xfffc100000, 0, 0, 0, 0, 0,
  0, 0, 0x3ffff007c0007c0, 0, 0, 0, 0, 0,
  0x7fc00010003000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0xe0004000040, 0x1fff80400000780007800, 0xe00380000700088000880, 0x3000000000000800008000, 0x400000800000000000, 0x1c600001800000000000000, 0x6c000800001000000000000,
  0xe000000000000000, 0x18100708200e120000200000, 0x20000030000003000030000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0xe00000000000000000000000, 0x1f000000000000000000000000, 0x19000032000110001100,
  0x1e0e80000000000004000040001, 0x7fe20093022000044004a2004a202, 0x40000080000000000000, 0xff80000000000000000000000000000, 0x30000000164a88154910249001490002, 0x140800040000008000080000, 0x2001a530229260482002820000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xc0000000000000000000000000000000, 0x300000000000000000000000000000000, 0, 0xcc0000000000000000000000000000000, 0x30000001cf000000000000000000000000, 0, 0x110001c4c00789810440004401,
  0x3000000000000000000000000000000000, 0, 0, 0x1d57000004220000000000000000000000c, 0x200000000000000000000000000, 0xc000783e00000000000000000000000000, 0x60000000000000000000000000000000000, 0x3000381c000000000000000000000000000,
  0x84010080400000000000000000000000000, 0, 0, 0, 0, 0, 0, 0xf00000000000000000000000000000000,
  0, 0xe0004924810000000000000000000000014, 0x84400000000000000000000000, 0x9249000000000000000000000000008, 0x2a80000108800000000000000000000010, 0x18022412000000000000000000000000000, 0xc000c060000000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext42 : pivotContext negativeBasis 4 42 = (140, packWords 140 groupColumns42) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt42 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 42) 42 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 42) 4 4 42 140
    groupColumns42 groupContext42 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns43 : List ℕ := [
  0, 0, 0xf, 0x7ffffffffff0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x70, 0x80, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x700, 0x3800, 0x4800,
  0xf8300, 0x1f00000, 0, 0x1fe000081, 0x300000, 0x2000030, 0, 0x40,
  0x2000090, 0, 0, 0, 0, 0, 0, 0,
  0, 0x600000000, 0x1800000000, 0x2800000000, 0x4200000000, 0x800001b000, 0x10000024400, 0x100000e0000,
  0x8000000000, 0xf2c0c004c06, 0x400000, 0, 0, 0x1c00061, 0x360000000000, 0x120074000000,
  0x480000000000, 0, 0, 0, 0, 0, 0, 0x5000000000,
  0x2400000000, 0x700090000008, 0x949102, 0x120000000, 0xd20129220c, 0x40000000, 0x6c0188000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext43 : pivotContext negativeBasis 4 43 = (47, packWords 47 groupColumns43) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt43 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 43) 43 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 43) 4 4 43 47
    groupColumns43 groupContext43 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns44 : List ℕ := [
  0, 0, 0x1f, 0x1ffffffffffffffffe0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0xe0, 0x3f00,
  0xc000, 0, 0x30700, 0x14100, 0x41800, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x780000, 0x1ff800000, 0x20, 0xfe00780001, 0x3ff000007c002, 0x40, 0x7fc000000000000,
  0x1800000000002aa2, 0x2000, 0x69400, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x6000001e0f800000, 0x18000000000000000, 0x308000c1, 0x66000000000000000, 0, 0, 0x3ab80000224108000c,
  0x10000000000, 0x18003c1f0000000000, 0xc00000000000000000, 0x6001c0e00000000000, 0x1080804020000000000, 0x301048240000000000, 0x1800603000000000000, 0,
  0, 0x7800000e1d0000000, 0x402100000, 0x1c00291480020000014, 0x4884200000, 0x522900000000008, 0x54000009108400010]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext44 : pivotContext negativeBasis 4 44 = (73, packWords 73 groupColumns44) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt44 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 44) 44 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 44) 4 4 44 73
    groupColumns44 groupContext44 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns45 : List ℕ := [
  0, 0, 0xf, 0x3fffffffffffffffffffffffffffffffff0, 0, 0, 0, 0xf0,
  0, 0, 0xf0, 0, 0, 0, 0, 0xffff10,
  0, 0x1ff000000, 0, 0, 0, 0, 0, 0xfffe01001f00,
  0, 0, 0, 0, 0, 0, 0, 0x7ff003e00000020,
  0x2000000, 0, 0, 0x180100c200002100, 0x7e00e00000401c000, 0x30400000200, 0x1f818710000080e2000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x1fe38e8001d4010000040, 0x600000080000020100000, 0x7800410000200000000000, 0x1800e000000000050000000, 0x20830000300000080600000, 0x482028a2012440800024400, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xf80000000000000000000000, 0x3f000000000000000000000000, 0xc1000000000000000000000000, 0x1ff00380000000000000000000000, 0x3e0000000000000000000000000000, 0, 0x3fc00000038601861080c28062100081,
  0x60000000000000000000000000000, 0x4000000030c0000000000000000000, 0, 0x44100000400000100800000, 0x400000031455144124881000248800, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0xc000070e000000000000000000000000, 0x300000840400000000000000000000000, 0x500007800000000000000000000000000, 0x840000000000000000000000000000000, 0x75818000c1c00000000000000000000006, 0x80000000000000000000000000000, 0,
  0, 0x3800000469a861864830218dc91001, 0x1b000000000000000000000000000000000, 0x900e800000000000000000000000000000, 0x24000000000000000000000000000000000, 0x2000000000000000000000000000000, 0x36031000000000000000000000000000000, 0,
  0, 0xa00018030000000000000000000000000, 0x480001182880000000000000000000000, 0x38014000000000000000000000000000008, 0x12a214100000000000000000000002, 0x28000000000000000000000000000000, 0xa4025442820000000000000000000000c]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext45 : pivotContext negativeBasis 4 45 = (138, packWords 138 groupColumns45) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt45 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 45) 45 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 45) 4 4 45 138
    groupColumns45 groupContext45 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns46 : List ℕ := [
  0, 0, 0x1f, 0xfffffffffffffffffffffffffffffffffffffe0, 0, 0, 0, 0x7e0,
  0, 0, 0x7e0, 0, 0, 0, 0, 0x1fff820,
  0, 0xffe000000, 0, 0, 0, 0, 0, 0x7ffff000007800,
  0, 0, 0, 0, 0, 0, 0, 0x1ff8000f000000040,
  0xe000000, 0, 0, 0x1e00800f1000008800, 0xfe00300000000030000, 0xf02000001000, 0x7f01e0c800000000c8000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x3830620003110010000080, 0x1fc0000070000000e0700000, 0x4000000000000000000000, 0x7e01800000000000710000000, 0x18002000008000000000800000, 0x20e389d3a0051d004000052000, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x3c0000000000000000000000000, 0xffc00000000000000000000000000, 0x9248244841024220122100100,
  0x7f003e0000000010000000801000001, 0x1ff8000020410081092008440a45200202, 0x2080000000000000000000000, 0x3fe000000000000000000000000000000000, 0xc0000000001d14362c408a620080008a4002, 0x301e0f8000000000000000000000000000000, 0xc000000000000000000000000000000000000, 0x140e0700000000000000000000000000000000,
  0x21402008000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0xc0000000f07c00000000000000000000000000, 0x300000000000000000000000000000000000000, 0x184169a450a104050880488400401,
  0xcc0000000000000000000000000000000000000, 0, 0, 0x553c0000112084000000000000000000000000c, 0x10000000000000000000000000000000, 0x124920000000000000000000000000000004, 0xa80000002241080000000000000000000000010, 0x12848240000000000000000000000000000000,
  0x28301800000000000000000000000000000000, 0, 0, 0xf000000070e8000000000000000000000000000, 0x402100000000000000000000000000, 0x2c291480010000000000000000000000000018, 0x4884200000000000000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext46 : pivotContext negativeBasis 4 46 = (156, packWords 156 groupColumns46) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt46 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 46) 46 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 46) 4 4 46 156
    groupColumns46 groupContext46 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns47 : List ℕ := [
  0, 0, 0xf, 0x3ffffffffffffffffffffffffffffff0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0x7ff0, 0,
  0, 0x7fffff80f0, 0, 0, 0, 0, 0, 0xff80000f8000,
  0, 0x7f000000f00000, 0x18000008000, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0xf80000007000000, 0, 0x7f000000078000000, 0x3003060008110310,
  0xf80000000380000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x1f39d39d3a8000001d00, 0x20000000000000000000, 0x43000000000c00000000, 0, 0x4000000001000000000,
  0xe94a44a4482491222420, 0x98000000006000000000, 0x948948900122444840, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x1f00000000000000000000, 0x7e000000000000000000000, 0x182000000000000000000000,
  0x3fe00700000000000000000000, 0x7c0000000000000000000000000, 0, 0x3f8000000e0c62c62c50000006201, 0xc0000000000000000000000000, 0x700000016210210205a44881081, 0x3c0000000000000000000000000000, 0xc7800000000000000000000000000,
  0xc00000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x3000000e1c000000000000000000000, 0xc000001080800000000000000000000, 0x1400000f000000000000000000000000,
  0x21000000000000000000000000000000, 0x16548800183800000000000000000006, 0x100000000000000000000000000, 0, 0, 0x11000000000000000000000000000, 0x2900025222410000000000000000000a, 0x2000000000000000000000000000,
  0xf38000000000000000000000000000, 0, 0, 0x28000030060000000000000000000000, 0x12000004509200000000000000000000, 0xaa4000000000000000000000000008, 0x4a8850400000000000000000004]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext47 : pivotContext negativeBasis 4 47 = (126, packWords 126 groupColumns47) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt47 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 47) 47 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 47) 4 4 47 126
    groupColumns47 groupContext47 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns48 : List ℕ := [
  0, 0, 0x3f, 0x3fffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x3ffc0, 0x1c0000, 0x7e00000,
  0xf80007c0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x1f00000000, 0x7e000000000, 0x1f86000000000,
  0x3e000300000000, 0x7c0000000000000, 0x3f800000000000000, 0x800000000000000, 0x3fc03c0000000000000, 0x1c0004000000381c0003, 0xc3040000000000000, 0xe00000000000c0000004,
  0x70c080000000000841, 0x6c000000000000e07800, 0x8040080, 0x90000000000003018000, 0x24000000000050281100, 0, 0, 0,
  0, 0, 0, 0, 0, 0x300000006098000000000, 0xc00000000300c00000000, 0x8000000000000,
  0x3300000000c80000000000, 0x955000000000000008, 0x1500000012028100000010, 0x1200000000000000000, 0x2a0000052c050200000028, 0, 0, 0x383020000000542a206,
  0, 0xd80000000000a2914400, 0x4020000, 0x3c00000030562400000000, 0x1001000000000, 0x24aa801a05800000030, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext48 : pivotContext negativeBasis 4 48 = (86, packWords 86 groupColumns48) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt48 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 48) 48 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 48) 4 4 48 86
    groupColumns48 groupContext48 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns49 : List ℕ := [
  0, 0, 0x3f, 0x3fffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x7c0, 0x3f800, 0x800,
  0x3fc03c0, 0x3fc000000, 0xc00000000, 0x7000000000, 0x3803c000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x7c0000000000, 0x1f800000000000, 0x7e1800000000000, 0xf8000c0000000000, 0x1c7001, 0x71806040000000002, 0x600000,
  0x38e018080000000445, 0x3c00000018c00000418, 0x849080, 0x3c000000020000000020, 0x45292108, 0x44000000031c0000000, 0x8408000000, 0x4200000000,
  0x4400000031890000000, 0x19800000000000000000, 0, 0x22000000000000000000, 0x8800000000000000000, 0, 0, 0,
  0, 0x9282a000000000000, 0x1200c0300000000000, 0x4000000000000000, 0x2d0320000000000000, 0x540d00003838806, 0, 0,
  0, 0x6322524230, 0, 0x33000000000000000000, 0, 0x369295200000000000, 0x400400000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext49 : pivotContext negativeBasis 4 49 = (78, packWords 78 groupColumns49) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt49 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 49) 49 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 49) 4 4 49 78
    groupColumns49 groupContext49 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns50 : List ℕ := [
  0, 0, 0x7f, 0x3fffffffffffffffffffff80, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0xf80, 0x3f000, 0xfc3000,
  0x1f000180, 0x1e0000000, 0x3e00000000, 0x200000000, 0x7c0e0000000, 0xf80000000000, 0x7000000000000, 0,
  0xf8780000000000, 0xfff00000000000000, 0x700000000000000000, 0x1f800000000000000000, 0x3e0001f00000000000000, 0, 0, 0,
  0, 0, 0, 0, 0, 0xc0000000000000304c000, 0x3000000000000000180600, 0x4000000,
  0xcc00000000000000640000, 0xcc00000001, 0x5400000000000009014082, 0x10000000000, 0xa800000000000136028105, 0x3f000100000008, 0x25440000000, 0xc0000000000000,
  0x8da880000008, 0x700e0700000800000000030, 0x9100000000000, 0x380300000000000000000040, 0x2152200000000010, 0x1b000381e000000000000000, 0x20100200000000000000, 0x24000c060000000000000000,
  0x90140a04400000000000000, 0, 0, 0, 0, 0xf0000000000000182b1200, 0x800800, 0x63200d02c06,
  0, 0, 0, 0x150a88a4400000000060, 0, 0x36028a451000000000000000, 0x10080000000000000000]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext50 : pivotContext negativeBasis 4 50 = (94, packWords 94 groupColumns50) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt50 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 50) 50 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 50) 4 4 50 94
    groupColumns50 groupContext50 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns51 : List ℕ := [
  0, 0, 0x3f, 0x3fffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0x1c0, 0xe00, 0x7200,
  0x380c0, 0x7c0000, 0x3f800000, 0x800000, 0x3fc03c0000, 0x3ffc000000000, 0x1c000000000000, 0x7e0000000000000,
  0xf80007c000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x30000000000000000, 0xc0000000000000000, 0, 0x330000000000000000, 0xc00000000000019c00, 0x2100, 0x20000,
  0xc00000000000005000, 0x1c7000001, 0x550000000000008442, 0x600000000, 0xaa0000000000470885, 0x700381c000000400018, 0x849080000, 0x3800c000000000000020,
  0x85292100008, 0x1b0000e0780000000000, 0x804008000000000, 0x24000301800000000000, 0x9005028110000000000, 0x3600a150a20000000000, 0x402000000000000, 0x3c0000000000000000,
  0, 0x3838806306, 0, 0, 0, 0x683442524200030, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext51 : pivotContext negativeBasis 4 51 = (78, packWords 78 groupColumns51) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt51 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 51) 51 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 51) 4 4 51 78
    groupColumns51 groupContext51 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
def groupColumns52 : List ℕ := [
  0, 0, 0x3f, 0x3fffffffffffffffffffc0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0x7c0, 0x1f800, 0x7e1800, 0xf8000c0, 0x1f0000000, 0xfe00000000, 0x200000000,
  0xff00f0000000, 0xfff000000000000, 0x7000000000000000, 0x1f8000000000000000, 0x3e0001f000000000000, 0x3c0381e0000000000000, 0x201001000000000000, 0xc00c0600000000000000,
  0xcc0a022000000000000, 0, 0, 0, 0, 0, 0, 0,
  0, 0x300000000000001826000, 0xc000000000000000c0300, 0x2000000, 0x3300000000000000320000, 0x71c00000001, 0x150000000000000480a042, 0x180000000000,
  0x2a0000000000011b014085, 0x55607000000100000018, 0x212420000000, 0xaa800000000000000020, 0x444a4840000008, 0x150a88949080000030, 0, 0xf30a4510000000000000,
  0x100800000000000000, 0x3c0000000000000c158900, 0x400400, 0xe0e200681606, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext52 : pivotContext negativeBasis 4 52 = (86, packWords 86 groupColumns52) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt52 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 52) 52 = true :=
  @groupClosure_sound negativeRead negativeBasis (negativePlan 52) 4 4 52 86
    groupColumns52 groupContext52 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
theorem negativeChecks (i : ℕ) (h : i < 53) : (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) i = true := by
  have ranges : List.range 53 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] := by decide +kernel
  have all : (List.range 53).all (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) = true := by
    simp only [ranges, List.all_cons, List.all_nil, groupAt0, groupAt1, groupAt2, groupAt3, groupAt4, groupAt5, groupAt6, groupAt7, groupAt8, groupAt9, groupAt10, groupAt11, groupAt12, groupAt13, groupAt14, groupAt15, groupAt16, groupAt17, groupAt18, groupAt19, groupAt20, groupAt21, groupAt22, groupAt23, groupAt24, groupAt25, groupAt26, groupAt27, groupAt28, groupAt29, groupAt30, groupAt31, groupAt32, groupAt33, groupAt34, groupAt35, groupAt36, groupAt37, groupAt38, groupAt39, groupAt40, groupAt41, groupAt42, groupAt43, groupAt44, groupAt45, groupAt46, groupAt47, groupAt48, groupAt49, groupAt50, groupAt51, groupAt52, Bool.true_and]
  exact List.all_eq_true.mp all i (List.mem_range.mpr h)

theorem negative : ¬ derive (formula (ring 7 18) 0 9) 4 ∅ := by
  rw [← formulaZip_eq]
  apply project_lower _ (negativeBase.map ofCodes) negativeRename 4 (projectionHint_sound negativeProject)
  exact no_derivation_groups negativeBase 4 53 4 4 7 negativeIndex id
    negativeShape negativeNodup negativeSeed negativeCovered negativePlan negativeChecks

end
end PEqualNP.Outside.L_lib_28423_aux

theorem PEqualNP.Outside.L_lib_28423 :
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
    ¬ Der (Cls (Ring 7 18) 0 9) 4 ∅ := by
  exact PEqualNP.Outside.L_lib_28423_aux.negative
