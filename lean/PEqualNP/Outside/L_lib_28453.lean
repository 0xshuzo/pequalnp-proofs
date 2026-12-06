import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_28453_aux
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


def pointBit (word i : ℕ) : Bool :=
  (word / 2^i % 2) == 1

lemma pointBit_eq (word i : ℕ) : pointBit word i = word.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp [pointBit, Nat.testBit_eq_decide_div_mod_eq]

def withoutPoint (word i : ℕ) : ℕ :=
  2^(i+1) * (word / 2^(i+1)) + word % 2^i

lemma withoutPoint_keep (word i j : ℕ) (ne : j ≠ i) :
    (withoutPoint word i).testBit j = word.testBit j := by
  have small : word % 2^i < 2^(i+1) :=
    (Nat.mod_lt _ (Nat.two_pow_pos i)).trans
      (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [withoutPoint, Nat.testBit_two_pow_mul_add _ small]
  by_cases before : j < i+1
  · have past : j < i := by omega
    simp [before, Nat.testBit_mod_two_pow, past]
  · have h : j-(i+1)+(i+1) = j := by omega
    simp [before, Nat.testBit_div_two_pow, h]

-- Clear only the indicated right parent after witnessing its resolvent.
def scanPoints (radix : ℕ) (ok : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], need => need == 0
  | e :: es, need =>
    forceWord need fun n =>
      if n = 0 then true else
        forceWord e fun word =>
          forceWord (word / radix) fun pos =>
            pointBit n pos && ok word pos &&
              scanPoints radix ok es (withoutPoint n pos)

lemma scanPoints_sound {radix : ℕ} {ok : ℕ → ℕ → Bool} {es : List ℕ} {need j : ℕ}
    (yes : scanPoints radix ok es need = true) (hj : need.testBit j = true) :
    ∃ e ∈ es, ok e j = true := by
  induction es generalizing need with
  | nil =>
    have hz : need = 0 := beq_iff_eq.mp yes
    simp [hz] at hj
  | cons e es ih =>
    have nz : need ≠ 0 := by rintro rfl; simp at hj
    simp only [scanPoints, forceWord_eq, if_neg nz, Bool.and_eq_true_iff] at yes
    by_cases same : j = e / radix
    · exact ⟨e, List.mem_cons_self, by simpa only [same] using yes.1.2⟩
    · have bit' : (withoutPoint need (e / radix)).testBit j = true :=
        (withoutPoint_keep _ _ _ same).trans hj
      obtain ⟨t, ht, hit⟩ := ih yes.2 bit'
      exact ⟨t, List.mem_cons_of_mem _ ht, hit⟩

def hitPoint (read : ℕ → Option (List ℕ)) (stride : ℕ) (occ : ℕ → ℕ)
    (a : List ℕ) (e j : ℕ) : Bool :=
  if j < stride then
    match read e with
    | none => false
    | some row => row.all (fun l => a.contains l || pointBit (occ l) j)
  else false

lemma hitPoint_sound {read : ℕ → Option (List ℕ)} {stride : ℕ} {occ : ℕ → ℕ}
    {a : List ℕ} {e j : ℕ} (yes : hitPoint read stride occ a e j = true) :
    (coveredBy read (2^stride-1) occ a e).testBit j = true := by
  have bound : j < stride := by
    by_contra h
    simp [hitPoint,h] at yes
  unfold hitPoint at yes
  rw [if_pos bound] at yes
  cases h : read e with
  | none => simp [h] at yes
  | some row =>
    simp only [h, coveredBy] at *
    apply (allBits_read _ _ _ _).mpr
    refine ⟨by simp [bound], ?_⟩
    intro l hl
    obtain ⟨mem, missing⟩ := List.mem_filter.mp hl
    have hit := List.all_eq_true.mp yes l mem
    have no : a.contains l = false := by simpa using missing
    simpa only [no, Bool.false_or, pointBit_eq] using hit

def pointClosure (read : ℕ → Option (List ℕ)) (w bound stride radix : ℕ)
    (left tape : Rows) (words : List ℕ) : Bool :=
  checkPairs (fun a es =>
    let get := fun j => words.getD j 0
    let occ := fun l => get (bound+1+l)
    scanPoints radix (hitPoint read stride occ a) es (groupCandidate get occ w bound a)) left tape

lemma pointClosure_sound {read : ℕ → Option (List ℕ)} {db tape : Rows}
    {w bound x stride radix : ℕ} (words : List ℕ)
    (same : pivotContext db bound x = (stride, packWords stride words))
    (fit : words.all (fun a => decide (a < 2^stride)) = true)
    (run : pointClosure read w bound stride radix (posRows db x) tape words = true) :
    bitClosureAt read db w bound tape x = true := by
  unfold bitClosureAt
  rw [same]
  apply closureFromWords words fit
  unfold closureUsingWords
  apply pairChecker_mono _ run
  intro a es yes
  simp only [groupCandidate_eq] at yes
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases hj : (eligibleBits (fun i => words.getD i 0)
      (fun l => words.getD (bound+1+l) 0) w bound a).testBit j with
  | false => rfl
  | true =>
    obtain ⟨e,he,hit⟩ := scanPoints_sound yes hj
    have h := hitPoint_sound hit
    exact (anyBits_read _ _ _).mpr ⟨e,he,h⟩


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
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart2 : List ℕ := [
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  4, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 2, 58, 6, 58, 58, 58,
  8, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 14, 58,
  18, 58, 20, 58, 13, 58, 10, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart3 : List ℕ := [
  58, 58, 29, 58, 26, 23, 32, 25,
  36, 58, 38, 17, 42, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 47, 58,
  44, 31, 48, 35, 50, 41, 54, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 53, 58, 57, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart4 : List ℕ := [
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58
]

def negativeImage : List ℕ := negativeImagePart0 ++ negativeImagePart1 ++ negativeImagePart2 ++ negativeImagePart3 ++ negativeImagePart4

def negativeRename (v : ℕ) : ℕ := (0xdef7bdef7bdef5adef7bdef7bdef7bdef7bdef5adef7bdef7bdef7bdef7bdef5adef7bdef7bdef7bdef7bdef5adef7bdef7bce739ce739ce738bdab49ca598c6318c6318c1ee7358b52531294a5294a5294a422107398c50000000000014a420c63188400000000000014a5294a528420 / 2^(5*v)) % 2^5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem negativeProject : projectionHintCheck (negativeBase.map ofCodes) negativeRename
    (formulaZip (ring 9 20) 0 1) negativeImage = true := by decide +kernel

def basisPage0 : GroupPages := .literal [
  [0], [3], [4,10], [5,11], [52,55], [53,54], [4,7,13], [4,7,34], [4,8,29], [4,12,34], [4,30,33], [5,6,12],
  [5,6,35], [5,9,28], [5,13,35], [5,31,32]]
def basisPage1 : GroupPages := .literal [
  [6,9,17], [6,9,25], [6,9,27], [6,10,12], [6,10,35], [6,12,34], [6,17,24], [6,17,26], [6,25,26], [7,8,16], [7,8,24], [7,8,26],
  [7,11,13], [7,11,34], [7,13,35], [7,16,25]]
def basisPage2 : GroupPages := .literal [
  [7,16,27], [7,24,27], [8,11,29], [8,17,24], [8,17,26], [8,25,26], [9,10,28], [9,16,25], [9,16,27], [9,24,27], [10,13,35], [10,31,32],
  [11,12,34], [11,30,33], [12,15,19], [13,14,18]]
def basisPage3 : GroupPages := .literal [
  [14,17,21], [14,17,23], [14,21,22], [15,16,20], [15,16,22], [15,20,23], [16,21,22], [16,25,26], [17,20,23], [17,24,27], [18,21,37], [18,32,35],
  [18,33,50], [18,35,50], [19,20,36], [19,32,51]]
def basisPage4 : GroupPages := .literal [
  [19,33,34], [19,34,51], [20,39,40], [21,38,41], [22,25,41], [23,24,40], [24,43,44], [25,42,45], [26,29,45], [27,28,44], [28,31,47], [28,31,49],
  [28,47,48], [29,30,46], [29,30,48], [29,46,49]]
def basisPage5 : GroupPages := .literal [
  [30,47,48], [31,46,49], [32,35,51], [33,34,50], [36,39,49], [36,39,51], [36,39,53], [36,39,55], [36,48,51], [36,49,52], [36,49,54], [36,51,52],
  [36,51,54], [37,38,48], [37,38,50], [37,38,52]]
def basisPage6 : GroupPages := .literal [
  [37,38,54], [37,48,53], [37,48,55], [37,49,50], [37,50,53], [37,50,55], [38,48,51], [38,49,52], [38,49,54], [38,51,52], [38,51,54], [39,48,53],
  [39,48,55], [39,49,50], [39,50,53], [39,50,55]]
def basisPage7 : GroupPages := .literal [
  [40,43,53], [40,43,55], [41,42,52], [41,42,54], [44,47,53], [44,47,55], [45,46,52], [45,46,54], [48,51,53], [48,51,55], [49,50,52], [49,50,54],
  [4,6,17,29], [4,6,17,42], [4,6,17,44], [4,6,25,29]]
def basisPage8 : GroupPages := .literal [
  [4,6,25,42], [4,6,25,44], [4,6,27,29], [4,6,27,44], [4,6,29,43], [4,6,29,45], [4,6,43,44], [4,7,8,42], [4,7,8,44], [4,7,15,19], [4,7,15,30], [4,7,15,32],
  [4,7,15,50], [4,7,18,30], [4,7,18,32], [4,7,18,50]]
def basisPage9 : GroupPages := .literal [
  [4,7,30,51], [4,7,32,51], [4,8,17,42], [4,8,17,44], [4,8,25,42], [4,8,25,44], [4,8,27,44], [4,8,31,47], [4,8,31,49], [4,8,33,47], [4,8,33,49], [4,8,43,44],
  [4,8,47,48], [4,9,13,17], [4,9,13,25], [4,9,13,27]]
def basisPage10 : GroupPages := .literal [
  [4,9,17,34], [4,9,25,34], [4,9,27,34], [4,12,15,30], [4,12,15,32], [4,12,15,50], [4,12,18,30], [4,12,18,32], [4,12,18,50], [4,12,30,51], [4,12,32,51], [4,13,17,24],
  [4,13,17,26], [4,13,17,29], [4,13,17,42], [4,13,17,44]]
def basisPage11 : GroupPages := .literal [
  [4,13,25,26], [4,13,25,29], [4,13,25,42], [4,13,25,44], [4,13,27,29], [4,13,27,44], [4,13,29,43], [4,13,29,45], [4,13,43,44], [4,14,18,30], [4,14,18,32], [4,14,18,34],
  [4,14,18,50], [4,14,30,51], [4,14,32,51], [4,14,33,34]]
def basisPage12 : GroupPages := .literal [
  [4,14,34,51], [4,16,25,29], [4,16,25,42], [4,16,25,44], [4,16,27,29], [4,16,27,44], [4,16,29,43], [4,16,29,45], [4,16,43,44], [4,17,24,34], [4,17,26,34], [4,17,29,34],
  [4,17,34,42], [4,17,34,44], [4,18,30,35], [4,19,30,51]]
def basisPage13 : GroupPages := .literal [
  [4,24,27,29], [4,24,27,44], [4,24,29,43], [4,24,29,45], [4,25,26,34], [4,25,29,34], [4,25,34,42], [4,25,34,44], [4,27,29,34], [4,27,34,44], [4,28,33,47], [4,28,33,49],
  [4,29,34,43], [4,29,34,45], [4,29,42,45], [4,30,35,51]]
def basisPage14 : GroupPages := .literal [
  [4,33,46,49], [4,34,43,44], [5,6,9,43], [5,6,9,45], [5,6,14,18], [5,6,14,31], [5,6,14,33], [5,6,14,51], [5,6,19,31], [5,6,19,33], [5,6,19,51], [5,6,31,50],
  [5,6,33,50], [5,7,16,28], [5,7,16,43], [5,7,16,45]]
def basisPage15 : GroupPages := .literal [
  [5,7,24,28], [5,7,24,43], [5,7,24,45], [5,7,26,28], [5,7,26,45], [5,7,28,42], [5,7,28,44], [5,7,42,45], [5,8,12,16], [5,8,12,24], [5,8,12,26], [5,8,16,35],
  [5,8,24,35], [5,8,26,35], [5,9,16,43], [5,9,16,45]]
def basisPage16 : GroupPages := .literal [
  [5,9,24,43], [5,9,24,45], [5,9,26,45], [5,9,30,46], [5,9,30,48], [5,9,32,46], [5,9,32,48], [5,9,42,45], [5,9,46,49], [5,12,16,25], [5,12,16,27], [5,12,16,28],
  [5,12,16,43], [5,12,16,45], [5,12,24,27], [5,12,24,28]]
def basisPage17 : GroupPages := .literal [
  [5,12,24,43], [5,12,24,45], [5,12,26,28], [5,12,26,45], [5,12,28,42], [5,12,28,44], [5,12,42,45], [5,13,14,31], [5,13,14,33], [5,13,14,51], [5,13,19,31], [5,13,19,33],
  [5,13,19,51], [5,13,31,50], [5,13,33,50], [5,15,19,31]]
def basisPage18 : GroupPages := .literal [
  [5,15,19,33], [5,15,19,35], [5,15,19,51], [5,15,31,50], [5,15,32,35], [5,15,33,50], [5,15,35,50], [5,16,25,35], [5,16,27,35], [5,16,28,35], [5,16,35,43], [5,16,35,45],
  [5,17,24,28], [5,17,24,43], [5,17,24,45], [5,17,26,28]]
def basisPage19 : GroupPages := .literal [
  [5,17,26,45], [5,17,28,42], [5,17,28,44], [5,17,42,45], [5,18,31,50], [5,19,31,34], [5,24,27,35], [5,24,28,35], [5,24,35,43], [5,24,35,45], [5,25,26,28], [5,25,26,45],
  [5,25,28,42], [5,25,28,44], [5,26,28,35], [5,26,35,45]]
def basisPage20 : GroupPages := .literal [
  [5,28,35,42], [5,28,35,44], [5,28,43,44], [5,29,32,46], [5,29,32,48], [5,31,34,50], [5,32,47,48], [5,35,42,45], [6,8,12,29], [6,8,29,35], [6,9,10,43], [6,9,10,45],
  [6,9,15,20], [6,9,15,22], [6,9,15,38], [6,9,15,40]]
def basisPage21 : GroupPages := .literal [
  [6,9,21,22], [6,9,21,38], [6,9,21,40], [6,9,23,40], [6,9,29,43], [6,9,29,45], [6,9,39,40], [6,9,43,44], [6,10,14,18], [6,10,14,31], [6,10,14,33], [6,10,14,51],
  [6,10,19,31], [6,10,19,33], [6,10,19,51], [6,10,31,50]]
def basisPage22 : GroupPages := .literal [
  [6,10,33,50], [6,11,17,29], [6,11,17,42], [6,11,17,44], [6,11,25,29], [6,11,25,42], [6,11,25,44], [6,11,27,29], [6,11,27,44], [6,11,29,43], [6,11,29,45], [6,11,43,44],
  [6,12,15,30], [6,12,15,32], [6,12,15,50], [6,12,17,29]]
def basisPage23 : GroupPages := .literal [
  [6,12,17,42], [6,12,17,44], [6,12,18,30], [6,12,18,32], [6,12,18,50], [6,12,25,29], [6,12,25,42], [6,12,25,44], [6,12,27,29], [6,12,27,44], [6,12,29,43], [6,12,29,45],
  [6,12,30,33], [6,12,30,51], [6,12,32,51], [6,12,43,44]]
def basisPage24 : GroupPages := .literal [
  [6,14,17,39], [6,14,17,41], [6,14,18,30], [6,14,18,32], [6,14,18,34], [6,14,18,50], [6,14,30,33], [6,14,30,51], [6,14,32,51], [6,14,33,34], [6,14,34,51], [6,15,20,24],
  [6,15,20,26], [6,15,20,39], [6,15,20,41], [6,15,22,24]]
def basisPage25 : GroupPages := .literal [
  [6,15,22,26], [6,15,22,41], [6,15,24,38], [6,15,24,40], [6,15,26,38], [6,15,26,40], [6,15,38,41], [6,17,20,39], [6,17,20,41], [6,17,22,41], [6,17,28,42], [6,17,28,44],
  [6,17,29,35], [6,17,35,42], [6,17,35,44], [6,17,38,41]]
def basisPage26 : GroupPages := .literal [
  [6,17,42,45], [6,18,30,35], [6,19,30,33], [6,19,30,51], [6,21,22,24], [6,21,22,26], [6,21,22,41], [6,21,24,38], [6,21,24,40], [6,21,26,38], [6,21,26,40], [6,23,26,40],
  [6,24,39,40], [6,25,28,42], [6,25,28,44], [6,25,29,35]]
def basisPage27 : GroupPages := .literal [
  [6,25,35,42], [6,25,35,44], [6,26,29,43], [6,26,39,40], [6,26,43,44], [6,27,29,35], [6,27,35,44], [6,28,43,44], [6,29,35,43], [6,29,35,45], [6,30,33,35], [6,30,33,50],
  [6,30,35,51], [6,35,43,44], [7,8,11,42], [7,8,11,44]]
def basisPage28 : GroupPages := .literal [
  [7,8,14,21], [7,8,14,23], [7,8,14,39], [7,8,14,41], [7,8,20,23], [7,8,20,39], [7,8,20,41], [7,8,22,41], [7,8,28,42], [7,8,28,44], [7,8,38,41], [7,8,42,45],
  [7,9,13,28], [7,9,28,34], [7,10,16,28], [7,10,16,43]]
def basisPage29 : GroupPages := .literal [
  [7,10,16,45], [7,10,24,28], [7,10,24,43], [7,10,24,45], [7,10,26,28], [7,10,26,45], [7,10,28,42], [7,10,28,44], [7,10,42,45], [7,11,15,19], [7,11,15,30], [7,11,15,32],
  [7,11,15,50], [7,11,18,30], [7,11,18,32], [7,11,18,50]]
def basisPage30 : GroupPages := .literal [
  [7,11,30,51], [7,11,32,51], [7,13,14,31], [7,13,14,33], [7,13,14,51], [7,13,16,28], [7,13,16,43], [7,13,16,45], [7,13,19,31], [7,13,19,33], [7,13,19,51], [7,13,24,28],
  [7,13,24,43], [7,13,24,45], [7,13,26,28], [7,13,26,45]]
def basisPage31 : GroupPages := .literal [
  [7,13,28,42], [7,13,28,44], [7,13,31,32], [7,13,31,50], [7,13,33,50], [7,13,42,45], [7,14,21,25], [7,14,21,27], [7,14,21,38], [7,14,21,40], [7,14,23,25], [7,14,23,27],
  [7,14,23,40], [7,14,25,39], [7,14,25,41], [7,14,27,39]]
def basisPage32 : GroupPages := .literal [
  [7,14,27,41], [7,14,39,40], [7,15,16,38], [7,15,16,40], [7,15,19,31], [7,15,19,33], [7,15,19,35], [7,15,19,51], [7,15,31,32], [7,15,31,50], [7,15,32,35], [7,15,33,50],
  [7,15,35,50], [7,16,21,38], [7,16,21,40], [7,16,23,40]]
def basisPage33 : GroupPages := .literal [
  [7,16,28,34], [7,16,29,43], [7,16,29,45], [7,16,34,43], [7,16,34,45], [7,16,39,40], [7,16,43,44], [7,18,31,32], [7,18,31,50], [7,19,31,34], [7,20,23,25], [7,20,23,27],
  [7,20,23,40], [7,20,25,39], [7,20,25,41], [7,20,27,39]]
def basisPage34 : GroupPages := .literal [
  [7,20,27,41], [7,22,27,41], [7,24,28,34], [7,24,29,43], [7,24,29,45], [7,24,34,43], [7,24,34,45], [7,25,38,41], [7,26,28,34], [7,26,34,45], [7,27,28,42], [7,27,38,41],
  [7,27,42,45], [7,28,34,42], [7,28,34,44], [7,29,42,45]]
def basisPage35 : GroupPages := .literal [
  [7,31,32,34], [7,31,32,51], [7,31,34,50], [7,34,42,45], [8,10,12,16], [8,10,12,24], [8,10,12,26], [8,10,16,35], [8,10,24,35], [8,10,26,35], [8,11,17,42], [8,11,17,44],
  [8,11,25,42], [8,11,25,44], [8,11,27,44], [8,11,31,47]]
def basisPage36 : GroupPages := .literal [
  [8,11,31,49], [8,11,33,47], [8,11,33,49], [8,11,43,44], [8,11,47,48], [8,12,16,29], [8,12,16,34], [8,12,24,29], [8,12,24,34], [8,12,26,29], [8,12,26,34], [8,13,29,35],
  [8,14,17,39], [8,14,17,41], [8,15,20,24], [8,15,20,26]]
def basisPage37 : GroupPages := .literal [
  [8,15,20,39], [8,15,20,41], [8,15,22,24], [8,15,22,26], [8,15,22,41], [8,15,24,38], [8,15,24,40], [8,15,26,38], [8,15,26,40], [8,15,38,41], [8,16,29,35], [8,17,20,39],
  [8,17,20,41], [8,17,22,41], [8,17,28,42], [8,17,28,44]]
def basisPage38 : GroupPages := .literal [
  [8,17,38,41], [8,17,42,45], [8,21,22,24], [8,21,22,26], [8,21,22,41], [8,21,24,38], [8,21,24,40], [8,21,26,38], [8,21,26,40], [8,23,26,40], [8,24,29,35], [8,24,39,40],
  [8,25,28,42], [8,25,28,44], [8,26,29,35], [8,26,29,43]]
def basisPage39 : GroupPages := .literal [
  [8,26,39,40], [8,26,43,44], [8,28,43,44], [8,29,31,32], [8,29,32,46], [8,29,32,48], [8,31,32,47], [8,31,32,49], [8,32,47,48], [9,10,16,43], [9,10,16,45], [9,10,24,43],
  [9,10,24,45], [9,10,26,45], [9,10,30,46], [9,10,30,48]]
def basisPage40 : GroupPages := .literal [
  [9,10,32,46], [9,10,32,48], [9,10,42,45], [9,10,46,49], [9,11,13,17], [9,11,13,25], [9,11,13,27], [9,11,17,34], [9,11,25,34], [9,11,27,34], [9,12,28,34], [9,13,17,28],
  [9,13,17,35], [9,13,25,28], [9,13,25,35], [9,13,27,28]]
def basisPage41 : GroupPages := .literal [
  [9,13,27,35], [9,14,21,25], [9,14,21,27], [9,14,21,38], [9,14,21,40], [9,14,23,25], [9,14,23,27], [9,14,23,40], [9,14,25,39], [9,14,25,41], [9,14,27,39], [9,14,27,41],
  [9,14,39,40], [9,15,16,38], [9,15,16,40], [9,16,21,38]]
def basisPage42 : GroupPages := .literal [
  [9,16,21,40], [9,16,23,40], [9,16,29,43], [9,16,29,45], [9,16,39,40], [9,16,43,44], [9,17,28,34], [9,20,23,25], [9,20,23,27], [9,20,23,40], [9,20,25,39], [9,20,25,41],
  [9,20,27,39], [9,20,27,41], [9,22,27,41], [9,24,29,43]]
def basisPage43 : GroupPages := .literal [
  [9,24,29,45], [9,25,28,34], [9,25,38,41], [9,27,28,34], [9,27,28,42], [9,27,38,41], [9,27,42,45], [9,28,30,33], [9,28,33,47], [9,28,33,49], [9,29,42,45], [9,30,33,46],
  [9,30,33,48], [9,33,46,49], [10,12,16,25], [10,12,16,27]]
def basisPage44 : GroupPages := .literal [
  [10,12,16,28], [10,12,16,43], [10,12,16,45], [10,12,24,27], [10,12,24,28], [10,12,24,43], [10,12,24,45], [10,12,26,28], [10,12,26,45], [10,12,28,42], [10,12,28,44], [10,12,42,45],
  [10,13,14,31], [10,13,14,33], [10,13,14,51], [10,13,19,31]]
def basisPage45 : GroupPages := .literal [
  [10,13,19,33], [10,13,19,51], [10,13,31,50], [10,13,33,50], [10,15,19,31], [10,15,19,33], [10,15,19,35], [10,15,19,51], [10,15,31,50], [10,15,32,35], [10,15,33,50], [10,15,35,50],
  [10,16,25,35], [10,16,27,35], [10,16,28,35], [10,16,35,43]]
def basisPage46 : GroupPages := .literal [
  [10,16,35,45], [10,17,24,28], [10,17,24,43], [10,17,24,45], [10,17,26,28], [10,17,26,45], [10,17,28,42], [10,17,28,44], [10,17,42,45], [10,18,31,50], [10,19,31,34], [10,24,27,35],
  [10,24,28,35], [10,24,35,43], [10,24,35,45], [10,25,26,28]]
def basisPage47 : GroupPages := .literal [
  [10,25,26,45], [10,25,28,42], [10,25,28,44], [10,26,28,35], [10,26,35,45], [10,28,35,42], [10,28,35,44], [10,28,43,44], [10,29,32,46], [10,29,32,48], [10,31,34,50], [10,32,47,48],
  [10,35,42,45], [11,12,15,30], [11,12,15,32], [11,12,15,50]]
def basisPage48 : GroupPages := .literal [
  [11,12,18,30], [11,12,18,32], [11,12,18,50], [11,12,30,51], [11,12,32,51], [11,13,17,24], [11,13,17,26], [11,13,17,29], [11,13,17,42], [11,13,17,44], [11,13,25,26], [11,13,25,29],
  [11,13,25,42], [11,13,25,44], [11,13,27,29], [11,13,27,44]]
def basisPage49 : GroupPages := .literal [
  [11,13,29,43], [11,13,29,45], [11,13,43,44], [11,14,18,30], [11,14,18,32], [11,14,18,34], [11,14,18,50], [11,14,30,51], [11,14,32,51], [11,14,33,34], [11,14,34,51], [11,16,25,29],
  [11,16,25,42], [11,16,25,44], [11,16,27,29], [11,16,27,44]]
def basisPage50 : GroupPages := .literal [
  [11,16,29,43], [11,16,29,45], [11,16,43,44], [11,17,24,34], [11,17,26,34], [11,17,29,34], [11,17,34,42], [11,17,34,44], [11,18,30,35], [11,19,30,51], [11,24,27,29], [11,24,27,44],
  [11,24,29,43], [11,24,29,45], [11,25,26,34], [11,25,29,34]]
def basisPage51 : GroupPages := .literal [
  [11,25,34,42], [11,25,34,44], [11,27,29,34], [11,27,34,44], [11,28,33,47], [11,28,33,49], [11,29,34,43], [11,29,34,45], [11,29,42,45], [11,30,35,51], [11,33,46,49], [11,34,43,44],
  [12,15,16,37], [12,15,21,37], [12,15,23,37], [12,15,31,32]]
def basisPage52 : GroupPages := .literal [
  [12,15,31,50], [12,15,32,35], [12,15,33,50], [12,15,35,50], [12,16,25,29], [12,16,25,34], [12,16,25,42], [12,16,25,44], [12,16,27,29], [12,16,27,34], [12,16,27,44], [12,16,28,34],
  [12,16,29,43], [12,16,29,45], [12,16,34,43], [12,16,34,45]]
def basisPage53 : GroupPages := .literal [
  [12,16,43,44], [12,17,19,21], [12,17,19,23], [12,17,19,36], [12,17,21,37], [12,17,23,37], [12,18,31,32], [12,18,31,50], [12,19,21,22], [12,19,22,36], [12,19,31,34], [12,21,22,37],
  [12,24,27,29], [12,24,27,34], [12,24,27,44], [12,24,28,34]]
def basisPage54 : GroupPages := .literal [
  [12,24,29,43], [12,24,29,45], [12,24,34,43], [12,24,34,45], [12,26,28,34], [12,26,34,45], [12,28,34,42], [12,28,34,44], [12,29,42,45], [12,31,32,34], [12,31,32,51], [12,31,34,50],
  [12,34,42,45], [13,14,17,36], [13,14,20,36], [13,14,22,36]]
def basisPage55 : GroupPages := .literal [
  [13,14,30,33], [13,14,30,51], [13,14,32,51], [13,14,33,34], [13,14,34,51], [13,16,18,20], [13,16,18,22], [13,16,18,37], [13,16,20,36], [13,16,22,36], [13,17,24,28], [13,17,24,35],
  [13,17,24,43], [13,17,24,45], [13,17,26,28], [13,17,26,35]]
def basisPage56 : GroupPages := .literal [
  [13,17,26,45], [13,17,28,42], [13,17,28,44], [13,17,29,35], [13,17,35,42], [13,17,35,44], [13,17,42,45], [13,18,20,23], [13,18,23,37], [13,18,30,35], [13,19,30,33], [13,19,30,51],
  [13,20,23,36], [13,25,26,28], [13,25,26,35], [13,25,26,45]]
def basisPage57 : GroupPages := .literal [
  [13,25,28,42], [13,25,28,44], [13,25,29,35], [13,25,35,42], [13,25,35,44], [13,27,29,35], [13,27,35,44], [13,28,43,44], [13,29,35,43], [13,29,35,45], [13,30,33,35], [13,30,33,50],
  [13,30,35,51], [13,35,43,44], [14,17,19,36], [14,17,25,39]]
def basisPage58 : GroupPages := .literal [
  [14,17,25,41], [14,17,27,39], [14,17,27,41], [14,17,39,40], [14,18,31,32], [14,18,31,50], [14,19,22,36], [14,21,24,38], [14,21,24,40], [14,21,25,26], [14,21,26,38], [14,21,26,40],
  [14,22,25,39], [14,22,39,40], [14,23,25,26], [14,23,26,40]]
def basisPage59 : GroupPages := .literal [
  [14,24,39,40], [14,25,26,39], [14,25,26,41], [14,26,39,40], [14,31,32,51], [15,16,18,37], [15,16,24,38], [15,16,24,40], [15,16,26,38], [15,16,26,40], [15,16,38,41], [15,18,23,37],
  [15,19,30,33], [15,19,30,51], [15,20,24,27], [15,20,25,39]]
def basisPage60 : GroupPages := .literal [
  [15,20,25,41], [15,20,27,39], [15,20,27,41], [15,22,24,27], [15,22,27,41], [15,23,24,38], [15,23,38,41], [15,24,27,38], [15,24,27,40], [15,25,38,41], [15,27,38,41], [15,30,33,50],
  [16,19,22,36], [16,21,24,38], [16,21,24,40], [16,21,26,38]]
def basisPage61 : GroupPages := .literal [
  [16,21,26,40], [16,22,25,39], [16,22,39,40], [16,23,26,40], [16,24,39,40], [16,25,28,42], [16,25,28,44], [16,25,29,35], [16,25,35,42], [16,25,35,44], [16,26,29,43], [16,26,39,40],
  [16,26,43,44], [16,27,29,35], [16,27,35,44], [16,28,43,44]]
def basisPage62 : GroupPages := .literal [
  [16,29,35,43], [16,29,35,45], [16,35,43,44], [17,18,23,37], [17,20,25,39], [17,20,25,41], [17,20,27,39], [17,20,27,41], [17,22,27,41], [17,23,24,38], [17,23,38,41], [17,24,28,34],
  [17,24,29,43], [17,24,29,45], [17,24,34,43], [17,24,34,45]]
def basisPage63 : GroupPages := .literal [
  [17,25,38,41], [17,26,28,34], [17,26,34,45], [17,27,28,42], [17,27,38,41], [17,27,42,45], [17,28,34,42], [17,28,34,44], [17,29,42,45], [17,34,42,45], [18,21,33,39], [18,21,33,41],
  [18,21,33,43], [18,21,33,48], [18,21,33,52], [18,21,33,54]]
def basisPage64 : GroupPages := .literal [
  [18,21,35,39], [18,21,35,41], [18,21,35,43], [18,21,35,48], [18,21,35,52], [18,21,35,54], [18,21,39,49], [18,21,39,51], [18,21,39,53], [18,21,39,55], [18,21,41,42], [18,21,41,49],
  [18,21,41,51], [18,21,41,53], [18,21,41,55], [18,21,43,49]]
def basisPage65 : GroupPages := .literal [
  [18,21,43,51], [18,21,43,53], [18,21,43,55], [18,21,48,51], [18,21,49,52], [18,21,49,54], [18,21,51,52], [18,21,51,54], [18,33,36,39], [18,33,36,48], [18,33,36,52], [18,33,36,54],
  [18,33,38,48], [18,33,38,52], [18,33,38,54], [18,33,39,40]]
def basisPage66 : GroupPages := .literal [
  [18,33,40,43], [18,33,40,48], [18,33,40,52], [18,33,40,54], [18,33,42,48], [18,33,42,52], [18,33,42,54], [18,33,48,53], [18,33,48,55], [18,35,36,39], [18,35,36,48], [18,35,36,52],
  [18,35,36,54], [18,35,38,48], [18,35,38,52], [18,35,38,54]]
def basisPage67 : GroupPages := .literal [
  [18,35,39,40], [18,35,40,43], [18,35,40,48], [18,35,40,52], [18,35,40,54], [18,35,42,48], [18,35,42,52], [18,35,42,54], [18,35,48,53], [18,35,48,55], [18,37,39,40], [18,37,40,43],
  [18,37,40,48], [18,37,40,50], [18,37,40,52], [18,37,40,54]]
def basisPage68 : GroupPages := .literal [
  [18,37,42,48], [18,37,42,50], [18,37,42,52], [18,37,42,54], [18,39,40,49], [18,39,40,51], [18,39,40,53], [18,39,40,55], [18,40,43,49], [18,40,43,51], [18,40,48,51], [18,40,49,52],
  [18,40,49,54], [18,40,51,52], [18,40,51,54], [18,42,48,51]]
def basisPage69 : GroupPages := .literal [
  [18,42,49,52], [18,42,49,54], [18,42,51,52], [18,42,51,54], [19,20,32,38], [19,20,32,40], [19,20,32,42], [19,20,32,49], [19,20,32,53], [19,20,32,55], [19,20,34,38], [19,20,34,40],
  [19,20,34,42], [19,20,34,49], [19,20,34,53], [19,20,34,55]]
def basisPage70 : GroupPages := .literal [
  [19,20,38,48], [19,20,38,50], [19,20,38,52], [19,20,38,54], [19,20,40,43], [19,20,40,48], [19,20,40,50], [19,20,40,52], [19,20,40,54], [19,20,42,48], [19,20,42,50], [19,20,42,52],
  [19,20,42,54], [19,20,48,53], [19,20,48,55], [19,20,49,50]]
def basisPage71 : GroupPages := .literal [
  [19,20,50,53], [19,20,50,55], [19,32,37,38], [19,32,37,49], [19,32,37,53], [19,32,37,55], [19,32,38,41], [19,32,39,49], [19,32,39,53], [19,32,39,55], [19,32,41,42], [19,32,41,49],
  [19,32,41,53], [19,32,41,55], [19,32,43,49], [19,32,43,53]]
def basisPage72 : GroupPages := .literal [
  [19,32,43,55], [19,32,49,52], [19,32,49,54], [19,34,37,38], [19,34,37,49], [19,34,37,53], [19,34,37,55], [19,34,38,41], [19,34,39,49], [19,34,39,53], [19,34,39,55], [19,34,41,42],
  [19,34,41,49], [19,34,41,53], [19,34,41,55], [19,34,43,49]]
def basisPage73 : GroupPages := .literal [
  [19,34,43,53], [19,34,43,55], [19,34,49,52], [19,34,49,54], [19,36,38,41], [19,36,41,42], [19,36,41,49], [19,36,41,51], [19,36,41,53], [19,36,41,55], [19,36,43,49], [19,36,43,51],
  [19,36,43,53], [19,36,43,55], [19,38,41,48], [19,38,41,50]]
def basisPage74 : GroupPages := .literal [
  [19,38,41,52], [19,38,41,54], [19,41,42,48], [19,41,42,50], [19,41,48,53], [19,41,48,55], [19,41,49,50], [19,41,50,53], [19,41,50,55], [19,43,48,53], [19,43,48,55], [19,43,49,50],
  [19,43,50,53], [19,43,50,55], [20,22,25,39], [20,23,25,26]]
def basisPage75 : GroupPages := .literal [
  [20,23,26,40], [20,25,26,39], [20,25,26,41], [20,32,35,36], [20,32,35,38], [20,32,35,40], [20,32,35,42], [20,32,35,49], [20,32,35,53], [20,32,35,55], [20,33,36,39], [20,33,36,48],
  [20,33,36,50], [20,33,36,52], [20,33,36,54], [20,33,38,48]]
def basisPage76 : GroupPages := .literal [
  [20,33,38,50], [20,33,38,52], [20,33,38,54], [20,33,40,43], [20,33,40,48], [20,33,40,50], [20,33,40,52], [20,33,40,54], [20,33,42,48], [20,33,42,50], [20,33,42,52], [20,33,42,54],
  [20,33,48,53], [20,33,48,55], [20,33,49,50], [20,33,50,53]]
def basisPage77 : GroupPages := .literal [
  [20,33,50,55], [20,35,36,39], [20,35,36,48], [20,35,36,50], [20,35,36,52], [20,35,36,54], [20,35,38,48], [20,35,38,50], [20,35,38,52], [20,35,38,54], [20,35,40,43], [20,35,40,48],
  [20,35,40,50], [20,35,40,52], [20,35,40,54], [20,35,42,48]]
def basisPage78 : GroupPages := .literal [
  [20,35,42,50], [20,35,42,52], [20,35,42,54], [20,35,48,53], [20,35,48,55], [20,35,49,50], [20,35,50,53], [20,35,50,55], [20,36,39,42], [20,37,40,43], [20,37,40,48], [20,37,40,50],
  [20,37,40,52], [20,37,40,54], [20,37,42,48], [20,37,42,50]]
def basisPage79 : GroupPages := .literal [
  [20,37,42,52], [20,37,42,54], [20,39,42,48], [20,39,42,50], [20,39,42,52], [20,39,42,54], [20,40,43,49], [20,40,43,51], [20,40,48,51], [20,40,49,52], [20,40,49,54], [20,40,51,52],
  [20,40,51,54], [20,42,48,51], [20,42,49,52], [20,42,49,54]]
def basisPage80 : GroupPages := .literal [
  [20,42,51,52], [20,42,51,54], [21,22,24,27], [21,22,27,41], [21,23,24,38], [21,24,27,38], [21,24,27,40], [21,32,37,38], [21,32,37,49], [21,32,37,51], [21,32,37,53], [21,32,37,55],
  [21,32,39,49], [21,32,39,51], [21,32,39,53], [21,32,39,55]]
def basisPage81 : GroupPages := .literal [
  [21,32,41,42], [21,32,41,49], [21,32,41,51], [21,32,41,53], [21,32,41,55], [21,32,43,49], [21,32,43,51], [21,32,43,53], [21,32,43,55], [21,32,48,51], [21,32,49,52], [21,32,49,54],
  [21,32,51,52], [21,32,51,54], [21,33,34,37], [21,33,34,39]]
def basisPage82 : GroupPages := .literal [
  [21,33,34,41], [21,33,34,43], [21,33,34,48], [21,33,34,52], [21,33,34,54], [21,34,37,38], [21,34,37,49], [21,34,37,51], [21,34,37,53], [21,34,37,55], [21,34,39,49], [21,34,39,51],
  [21,34,39,53], [21,34,39,55], [21,34,41,42], [21,34,41,49]]
def basisPage83 : GroupPages := .literal [
  [21,34,41,51], [21,34,41,53], [21,34,41,55], [21,34,43,49], [21,34,43,51], [21,34,43,53], [21,34,43,55], [21,34,48,51], [21,34,49,52], [21,34,49,54], [21,34,51,52], [21,34,51,54],
  [21,36,41,42], [21,36,41,49], [21,36,41,51], [21,36,41,53]]
def basisPage84 : GroupPages := .literal [
  [21,36,41,55], [21,36,43,49], [21,36,43,51], [21,36,43,53], [21,36,43,55], [21,37,38,43], [21,38,43,49], [21,38,43,51], [21,38,43,53], [21,38,43,55], [21,41,42,48], [21,41,42,50],
  [21,41,48,53], [21,41,48,55], [21,41,49,50], [21,41,50,53]]
def basisPage85 : GroupPages := .literal [
  [21,41,50,55], [21,43,48,53], [21,43,48,55], [21,43,49,50], [21,43,50,53], [21,43,50,55], [22,25,43,53], [22,25,43,55], [22,25,45,46], [22,25,45,53], [22,25,45,55], [22,25,47,53],
  [22,25,47,55], [22,41,43,44], [22,41,44,47], [22,41,44,52]]
def basisPage86 : GroupPages := .literal [
  [22,41,44,54], [22,41,46,52], [22,41,46,54], [22,43,44,53], [22,43,44,55], [23,24,42,52], [23,24,42,54], [23,24,44,47], [23,24,44,52], [23,24,44,54], [23,24,46,52], [23,24,46,54],
  [23,40,42,45], [23,40,45,46], [23,40,45,53], [23,40,45,55]]
def basisPage87 : GroupPages := .literal [
  [23,40,47,53], [23,40,47,55], [23,42,45,52], [23,42,45,54], [24,26,29,43], [24,27,29,35], [24,27,35,44], [24,27,39,40], [24,29,35,43], [24,29,35,45], [24,40,43,46], [24,41,44,47],
  [24,41,44,52], [24,41,44,54], [24,41,46,52], [24,41,46,54]]
def basisPage88 : GroupPages := .literal [
  [24,43,46,52], [24,43,46,54], [25,26,28,34], [25,26,34,45], [25,26,38,41], [25,27,28,42], [25,28,34,42], [25,28,34,44], [25,40,45,46], [25,40,45,53], [25,40,45,55], [25,40,47,53],
  [25,40,47,55], [25,41,42,47], [25,42,47,53], [25,42,47,55]]
def basisPage89 : GroupPages := .literal [
  [26,29,30,36], [26,29,30,38], [26,29,30,50], [26,29,30,53], [26,29,30,55], [26,29,36,49], [26,29,36,51], [26,29,37,38], [26,29,37,53], [26,29,37,55], [26,29,38,49], [26,29,38,51],
  [26,29,39,53], [26,29,39,55], [26,29,47,53], [26,29,47,55]]
def basisPage90 : GroupPages := .literal [
  [26,29,49,50], [26,29,49,53], [26,29,49,55], [26,29,51,53], [26,29,51,55], [26,31,36,49], [26,31,36,51], [26,31,37,38], [26,31,37,45], [26,31,37,53], [26,31,37,55], [26,31,38,49],
  [26,31,38,51], [26,31,39,45], [26,31,39,53], [26,31,39,55]]
def basisPage91 : GroupPages := .literal [
  [26,31,45,47], [26,31,45,49], [26,31,45,51], [26,31,45,52], [26,31,45,54], [26,31,47,53], [26,31,47,55], [26,31,49,50], [26,31,49,53], [26,31,49,55], [26,31,51,53], [26,31,51,55],
  [26,36,39,45], [26,36,45,52], [26,36,45,54], [26,37,45,48]]
def basisPage92 : GroupPages := .literal [
  [26,37,45,50], [26,38,45,52], [26,38,45,54], [26,39,45,48], [26,39,45,50], [26,45,47,48], [26,45,48,51], [26,45,48,52], [26,45,48,54], [26,45,50,52], [26,45,50,54], [26,47,48,53],
  [26,47,48,55], [27,28,31,37], [27,28,31,39], [27,28,31,51]]
def basisPage93 : GroupPages := .literal [
  [27,28,31,52], [27,28,31,54], [27,28,36,39], [27,28,36,52], [27,28,36,54], [27,28,37,48], [27,28,37,50], [27,28,38,52], [27,28,38,54], [27,28,39,48], [27,28,39,50], [27,28,46,52],
  [27,28,46,54], [27,28,48,51], [27,28,48,52], [27,28,48,54]]
def basisPage94 : GroupPages := .literal [
  [27,28,50,52], [27,28,50,54], [27,30,36,39], [27,30,36,44], [27,30,36,52], [27,30,36,54], [27,30,37,48], [27,30,37,50], [27,30,38,44], [27,30,38,52], [27,30,38,54], [27,30,39,48],
  [27,30,39,50], [27,30,44,46], [27,30,44,48], [27,30,44,50]]
def basisPage95 : GroupPages := .literal [
  [27,30,44,53], [27,30,44,55], [27,30,46,52], [27,30,46,54], [27,30,48,51], [27,30,48,52], [27,30,48,54], [27,30,50,52], [27,30,50,54], [27,36,44,49], [27,36,44,51], [27,37,38,44],
  [27,37,44,53], [27,37,44,55], [27,38,44,49], [27,38,44,51]]
def basisPage96 : GroupPages := .literal [
  [27,39,44,53], [27,39,44,55], [27,44,46,49], [27,44,49,50], [27,44,49,53], [27,44,49,55], [27,44,51,53], [27,44,51,55], [27,46,49,52], [27,46,49,54], [28,31,36,51], [28,31,37,38],
  [28,31,37,45], [28,31,37,53], [28,31,37,55], [28,31,38,51]]
def basisPage97 : GroupPages := .literal [
  [28,31,39,45], [28,31,39,53], [28,31,39,55], [28,31,45,51], [28,31,45,52], [28,31,45,54], [28,31,51,53], [28,31,51,55], [28,34,43,44], [28,36,39,45], [28,36,39,47], [28,36,44,47],
  [28,36,45,52], [28,36,45,54], [28,36,47,52], [28,36,47,54]]
def basisPage98 : GroupPages := .literal [
  [28,37,45,48], [28,37,45,50], [28,37,47,50], [28,38,44,47], [28,38,45,52], [28,38,45,54], [28,38,47,52], [28,38,47,54], [28,39,45,48], [28,39,45,50], [28,39,47,50], [28,44,47,50],
  [28,45,48,51], [28,45,48,52], [28,45,48,54], [28,45,50,52]]
def basisPage99 : GroupPages := .literal [
  [28,45,50,54], [28,47,50,52], [28,47,50,54], [29,30,36,39], [29,30,36,44], [29,30,36,52], [29,30,36,54], [29,30,37,50], [29,30,38,44], [29,30,38,52], [29,30,38,54], [29,30,39,50],
  [29,30,44,50], [29,30,44,53], [29,30,44,55], [29,30,50,52]]
def basisPage100 : GroupPages := .literal [
  [29,30,50,54], [29,35,42,45], [29,36,44,49], [29,36,44,51], [29,36,46,51], [29,37,38,44], [29,37,38,46], [29,37,44,53], [29,37,44,55], [29,37,45,46], [29,37,46,53], [29,37,46,55],
  [29,38,44,49], [29,38,44,51], [29,38,46,51], [29,39,44,53]]
def basisPage101 : GroupPages := .literal [
  [29,39,44,55], [29,39,45,46], [29,39,46,53], [29,39,46,55], [29,44,49,50], [29,44,49,53], [29,44,49,55], [29,44,51,53], [29,44,51,55], [29,45,46,51], [29,46,51,53], [29,46,51,55],
  [30,36,39,45], [30,36,39,47], [30,36,44,47], [30,36,45,52]]
def basisPage102 : GroupPages := .literal [
  [30,36,45,54], [30,36,47,52], [30,36,47,54], [30,37,45,48], [30,37,45,50], [30,37,47,50], [30,38,44,47], [30,38,45,52], [30,38,45,54], [30,38,47,52], [30,38,47,54], [30,39,45,48],
  [30,39,45,50], [30,39,47,50], [30,44,47,50], [30,45,48,51]]
def basisPage103 : GroupPages := .literal [
  [30,45,48,52], [30,45,48,54], [30,45,50,52], [30,45,50,54], [30,47,50,52], [30,47,50,54], [31,36,44,49], [31,36,44,51], [31,36,46,51], [31,37,38,44], [31,37,38,46], [31,37,44,53],
  [31,37,44,55], [31,37,45,46], [31,37,46,53], [31,37,46,55]]
def basisPage104 : GroupPages := .literal [
  [31,38,44,49], [31,38,44,51], [31,38,46,51], [31,39,44,53], [31,39,44,55], [31,39,45,46], [31,39,46,53], [31,39,46,55], [31,44,49,50], [31,44,49,53], [31,44,49,55], [31,44,51,53],
  [31,44,51,55], [31,45,46,51], [31,46,51,53], [31,46,51,55]]
def basisPage105 : GroupPages := .literal [
  [32,35,37,38], [32,35,37,49], [32,35,37,53], [32,35,37,55], [32,35,38,41], [32,35,39,49], [32,35,39,53], [32,35,39,55], [32,35,41,42], [32,35,41,49], [32,35,41,53], [32,35,41,55],
  [32,35,43,49], [32,35,43,53], [32,35,43,55], [32,35,49,52]]
def basisPage106 : GroupPages := .literal [
  [32,35,49,54], [32,39,40,49], [32,39,40,51], [32,39,40,53], [32,39,40,55], [32,40,43,49], [32,40,43,51], [32,40,48,51], [32,40,49,52], [32,40,49,54], [32,40,51,52], [32,40,51,54],
  [32,42,48,51], [32,42,49,52], [32,42,49,54], [32,42,51,52]]
def basisPage107 : GroupPages := .literal [
  [32,42,51,54], [33,34,36,39], [33,34,36,48], [33,34,36,52], [33,34,36,54], [33,34,38,48], [33,34,38,52], [33,34,38,54], [33,34,39,40], [33,34,40,43], [33,34,40,48], [33,34,40,52],
  [33,34,40,54], [33,34,42,48], [33,34,42,52], [33,34,42,54]]
def basisPage108 : GroupPages := .literal [
  [33,34,48,53], [33,34,48,55], [33,38,41,48], [33,38,41,50], [33,38,41,52], [33,38,41,54], [33,41,42,48], [33,41,42,50], [33,41,48,53], [33,41,48,55], [33,41,49,50], [33,41,50,53],
  [33,41,50,55], [33,43,48,53], [33,43,48,55], [33,43,49,50]]
def basisPage109 : GroupPages := .literal [
  [33,43,50,53], [33,43,50,55], [34,39,40,49], [34,39,40,51], [34,39,40,53], [34,39,40,55], [34,40,43,49], [34,40,43,51], [34,40,48,51], [34,40,49,52], [34,40,49,54], [34,40,51,52],
  [34,40,51,54], [34,42,48,51], [34,42,49,52], [34,42,49,54]]
def basisPage110 : GroupPages := .literal [
  [34,42,51,52], [34,42,51,54], [35,38,41,48], [35,38,41,50], [35,38,41,52], [35,38,41,54], [35,41,42,48], [35,41,42,50], [35,41,48,53], [35,41,48,55], [35,41,49,50], [35,41,50,53],
  [35,41,50,55], [35,43,48,53], [35,43,48,55], [35,43,49,50]]
def basisPage111 : GroupPages := .literal [
  [35,43,50,53], [35,43,50,55], [36,39,41,42], [36,39,45,46], [36,40,43,49], [36,40,43,51], [36,44,47,49], [36,44,47,51], [37,38,40,43], [37,38,44,47], [37,41,42,48], [37,41,42,50],
  [37,45,46,48], [37,45,46,50], [38,40,43,49], [38,40,43,51]]
def basisPage112 : GroupPages := .literal [
  [38,44,47,49], [38,44,47,51], [39,41,42,48], [39,41,42,50], [39,45,46,48], [39,45,46,50], [40,43,45,46], [40,43,49,50], [41,42,44,47], [41,42,48,51], [44,47,49,50], [45,46,48,51]]
def negativeIndex : GroupPages := (.pair 896 (.pair 448 (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage0 (.pair 16 basisPage1 basisPage2)) (.pair 32 (.pair 16 basisPage3 basisPage4) (.pair 16 basisPage5 basisPage6))) (.pair 48 (.pair 16 basisPage7 (.pair 16 basisPage8 basisPage9)) (.pair 32 (.pair 16 basisPage10 basisPage11) (.pair 16 basisPage12 basisPage13)))) (.pair 112 (.pair 48 (.pair 16 basisPage14 (.pair 16 basisPage15 basisPage16)) (.pair 32 (.pair 16 basisPage17 basisPage18) (.pair 16 basisPage19 basisPage20))) (.pair 48 (.pair 16 basisPage21 (.pair 16 basisPage22 basisPage23)) (.pair 32 (.pair 16 basisPage24 basisPage25) (.pair 16 basisPage26 basisPage27))))) (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage28 (.pair 16 basisPage29 basisPage30)) (.pair 32 (.pair 16 basisPage31 basisPage32) (.pair 16 basisPage33 basisPage34))) (.pair 48 (.pair 16 basisPage35 (.pair 16 basisPage36 basisPage37)) (.pair 32 (.pair 16 basisPage38 basisPage39) (.pair 16 basisPage40 basisPage41)))) (.pair 112 (.pair 48 (.pair 16 basisPage42 (.pair 16 basisPage43 basisPage44)) (.pair 32 (.pair 16 basisPage45 basisPage46) (.pair 16 basisPage47 basisPage48))) (.pair 48 (.pair 16 basisPage49 (.pair 16 basisPage50 basisPage51)) (.pair 32 (.pair 16 basisPage52 basisPage53) (.pair 16 basisPage54 basisPage55)))))) (.pair 448 (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage56 (.pair 16 basisPage57 basisPage58)) (.pair 32 (.pair 16 basisPage59 basisPage60) (.pair 16 basisPage61 basisPage62))) (.pair 48 (.pair 16 basisPage63 (.pair 16 basisPage64 basisPage65)) (.pair 32 (.pair 16 basisPage66 basisPage67) (.pair 16 basisPage68 basisPage69)))) (.pair 112 (.pair 48 (.pair 16 basisPage70 (.pair 16 basisPage71 basisPage72)) (.pair 32 (.pair 16 basisPage73 basisPage74) (.pair 16 basisPage75 basisPage76))) (.pair 48 (.pair 16 basisPage77 (.pair 16 basisPage78 basisPage79)) (.pair 32 (.pair 16 basisPage80 basisPage81) (.pair 16 basisPage82 basisPage83))))) (.pair 224 (.pair 112 (.pair 48 (.pair 16 basisPage84 (.pair 16 basisPage85 basisPage86)) (.pair 32 (.pair 16 basisPage87 basisPage88) (.pair 16 basisPage89 basisPage90))) (.pair 48 (.pair 16 basisPage91 (.pair 16 basisPage92 basisPage93)) (.pair 32 (.pair 16 basisPage94 basisPage95) (.pair 16 basisPage96 basisPage97)))) (.pair 112 (.pair 48 (.pair 16 basisPage98 (.pair 16 basisPage99 basisPage100)) (.pair 32 (.pair 16 basisPage101 basisPage102) (.pair 16 basisPage103 basisPage104))) (.pair 64 (.pair 32 (.pair 16 basisPage105 basisPage106) (.pair 16 basisPage107 basisPage108)) (.pair 32 (.pair 16 basisPage109 basisPage110) (.pair 16 basisPage111 basisPage112)))))))

set_option maxRecDepth 22000 in
def negativePlanPivot0 : Rows := ([(1, 0x0)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot1 : Rows := ([] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot2 : Rows := ([(9, 0x158cd8119e012e20058c22b9a0553340467404b8001620a0467004b7801610692f2d11de2139b3f71478dc0a15e13abb103761a68828c30239a0356e046e804be0002d1ed2dad65ad1d36c396ce70d98ddb29b364356c668d88cdaf9935d3169e60d38bda5973492d68a3c92875240e246056d206a28040a8002c2ed09d59d3a10a6e204d43e96879248ea471c48a0a9cc11258114901290000886b4a3259432368cc69170ca2d184522e8a059130aa251444426850490988a100546006734000e90423e8827cd00f51f9e93e3d07a790f0f19d9e21b3ea347c464f80c1ef173dc2c7b454f60a1eb133ce2479844f2829f20403c06730000e176b5f8d4beda57d342f9675f0ccbdd957b322f5635e8c4bcd8579302f15f5e0bcbbd75772e2ed5b5d8b4bad65752c2e9575d0acb9d55732a2e5535c8a4b8d4571282e14f5c09cb7d356f262dd4b5b894b6d256d242d9475b08cb5d156b222d5435a884b4d0569202d13f5a07cb3cf5671e2cd3b59874b2ce5651c2c9375906cb1cd5631a2c53358864b0cc561182c12f5805cafcb55f162832b50454a04a5401427f274fc4c9f4953e1227b234f4449e4851c902381f46e3c8d8751a8e2341b3b03475c64eb0c1d5173a82c74c54e90a1d1133a02473c44e7081600f2be1c57834ae8615c0b2b61456824ac84158072960c52814158202a0304c040500409eb),
    (69, 0xc2f592dec96b470063a1181eaa5bd82d68c00c70225bd72d68800c6c19eb740b31400c6819e3730a31200c6419eb720b3100aed0018c043d6e21661c018b835874a10614018b030830800c541041830574800c50184182006260999cb8239d006240c11cc803110408e600188020472c00c3c1023950061c0985c8823940061a0d81c802393006180c11c90030b04bee3d79c68238e006141159c102385006120d5dc32ab810470800c202023830060e0951c029b7e046fe00c1822937d516f8a0de811bd803050a0ada804bf0030406025f4018182586ae025d0018103056ac025cc018083012e400c00125343496848ed0004b7002ff0a90d04159f8096d005fc1004b6002fd0406acc0144820356200a20101aa60050e08114801a8f0050c0c114701a8d0050a0c114601a8b005080da93c0024404cc9c80121820048404012081054ee00900102a760047e08011f01614da008f413026c0047809592f8023b04ae985552f0023a060a8c400f082003c005610c001df040a85c00ef02003ba05290624a0b474120077022420a054100076c1801da028c81d150322205434080076428d1c90037e086ce58c9c80037c0d98db831570237a025fc00b585072aa046e404bd8016a080c55008dc0097a002d21008db00979002d00c08da80978002ce0d84d7011b1012ee005982301ad02360025d800b2840235e025d400b203),
    (30, 0xcd860019d822c57a00ce810239c0237800ce41b5e41577f074da0ad5d0da2f0067018019b810066c040d5c803350406ae0019a02006660401990161b0e00cc413058600660080197815fb06bd6080197035daf2a4fb4d5b092ab01644800cb432e578517d868d8091578aa2300658196abb1935e006560d6aba9935c006540d19dea038b0e34600ca42023890234200ca01ab3f70064e095dfcaabf60064c0c019281547e4a6fc4019203527dea2fb941f58032308ccf7d39f1183502254a248580191064f7c262d348d5189a12006421539f01834c22544248440190054c7bc5cd28018f834c7ba5cd20018f03)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot3 : Rows := ([(11, 0x465838bb05156120659404b17d95ec2ec981d8aebae59752a4e3d45c69c2f0375de3a4ec709d040370771c0ccb81585020250206e023500058188c7e516fc549c028b7e385ca6eb9074980e12f076fe0cc90158302024030480232800560f897df10fba1df6c33ec857d6a0df53dbe2737a365c66ab88d1708d92e1a25a324b0281c83b7b066460ac1410120182301192002acb4b36c956d726da645b3c83668c6cb16d9225b1c4362856bef8d69dda7bb34e7369660a2829ae84b490868a0c0b0112501a480248c02024bb7adb6d5b2d2b58ed7e1d2f6395ea70bd0dd799b2ee355da68bb0cd70192df315bc14bac256e842dc07054088e40d1c012370005458ed659d2ca3959270b20dd639b2c63558a68b10cd61192c13158014b0c255f842be0446c068d4091a00809251eada395ac6ab48455d06ab609563f2a863536c4a69794b2d292305665ea3c281484828080500ea40194482a86011440027cac52b28155700aa9f553b0a9960530baa556548982b12f51a120a0201383a8e065100aa1404508009e2260a98bd4585039075180ca1c1542008a00013a21bc9336924692424051c7ca08f1401d27e384f86c9c8d1381926e304ac5c950b1290a26c124a020938380e0501c083f40c7e010fb2c404587c8a8f1141d226384486c888d1101921e304345c860b10b0a21c1242820848302c041f4063e4087c12),
    (77, 0x128da911820a8aa0686c0c5054820124da21db0bab4d070cd81d1a6020a6bc12d2810535c096900821a3810868c0421a2017b6ae84c084c54037a6ac82c0448538340600222981000001bda1b73426c6807ebfc4052856d682d6cfcf97f078a4087abf4385182796444490c199d82b120924ce21d96bab210666e0ac442c332c746400ccd81588042247c14cac258f833330561e14299504b1e066640ac3821123d0863a0ccc41586842147810c70199802b0c0810c6c199782b0b06448ec199382b0906428e8199302b08060cc941583826e5b4aeb4c14aafa7b5d2d8b615969046a5ae9ab441342d54c5a009f17533ad44b59e0d1d67014659a0515660100f2a940bc2a4645380a495d43ab0755460e1957ba2a204feaa5c950afa9706e2a81714a027053eb6a4c1006653c05954e810000ed411c27d364f8669e821aa7b324f2081d258226e034d4049682022490348e049141b71255723c0a54a2bd9346c246ac4742351224d23809a0902611b04f84d59c8fa591a068e4640a3118028a45c0802020e3a4086c808c0ff08344005c7f02791901826c0470800b8092437a1c69ba8c7011ba002dc2c30d27418c02370005b040c12c143442462808d90016a142868048c4011b0002d0206095081860235c0059840b12810308046b000b20810304046a800b1061824c0466800af06162480466000ae060232c005682),
    (63, 0x3cbe20773a090d9c8a0df077380db9e5abb9b040ee680c964187af2eaf841dcc8486af0e8f801dcc0391c30f2f7d51cb9d2f72c4e43e508305576097bc0ee58185575097ba0ee541bcbdc044e209e1edb23b3044e00e1aba3a3da044de0c21ec83b940410f601dc982087ae0ee48148d875472274bc8b1368f93d087ac1a42c346d855372072bc4ad360f13c087aa1de1ea323b00aaee069ac23fcb0727a6beebc113484717a0b8eac1134037079eb6ea81133837179cb8ea02a8301a6608e0f356dd385505034ca12128195264040898c085502034c409a9dea6b8b436522833c2343bc4c714090194088ce077120e59fcc93f88f7eab0e18ed7417261202661e39fa453f02d4c00c1dc28107708041dc181917eea8e08e9739625f1f2641641fb46bf35370272b98ad2f0f1310d08fa0a92e82837cf02f94a52e03827cd00f90a12d838e79514f2595dd16a5908ccee4112c02657700895c1333b70a790069581b2bb60a78e069541c23c42a4a8081129810a78606948141bc281780529441c13c18077e5094018224f0214ef80d2702476e80cc68046003466e60cc64045f83947688edc9118c0a8be088edc50d8b8a0bd068cdc00bdba54262c262f01833150117609e9d220b14121740d0189888b904c6e8985d01324d06c8e8d89d0b039f2549811e5a801)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot4 : Rows := ([(36, 0x2da1c5a436b28681a6a004b3fc093900a61ff4a3fa0d24fe241fb473f40d18fca29f8443ee867d8200004c6e494dc019b50235e0267029317b252f4065e008ba8096f0a284fc009f0213272244e01c9b0013708224ac4095031280524e004a428a11300224084c88891100721c0043c20890d102180c42814848010b0a015c641408604de381ac6d826a1b4040000d1b2142d41c68830c50310614306b848b305186042042060d6091640a3080840040b19a102bc043f030b198102b8043e83000192c231d825d964b92c56657a5bb24a7628eeb90dd4a038e3f71a74cb8dd8517af01427618350245802837045de04060040c0013a2cb0fc4f9bf9eb7e396486cc18bd728a1300b194102b01172010180102e004bc6b13ed617d8b0facf9bd9eb7a396466cc14b97196ae21325c244b42c64840ab0707208b840c1c808160025849b19c3132d61658aac8551901db323a65e72c94e1871bb0b3660e4c5a894b483b2a0663c0ac6c0cb381164012c24cbcea95228293dc283d0141b821d4001e61d891230a232e3a65a748a911149eb131e4243c41c1083021043a2003c062ba165642aaa8495108a9a0f5241ca28354101a7a022c3a05673ca908149e5111de203b81c10830200503e087380076946c1bcc434d84692a8c75418c4c2149442068d80c1aa1632c285a048b10815a0e3401862028c103104041fc043e13),
    (66, 0x63b0e7ee4415eb022f20235c004f433358563b0c7ee4015ea822f10235a004f03ab3d44e7604e6b01ebb8462af2c35e01eba835b960a6f4d25d7921ab08a4f4119d5919aa06a2f3d15d5111a906a4f3919d4119a807a0c1145e6a2ba72234e0f4142305032134c0884d281213480f4081363f8687ea68ba06499809a00acefd191f80099f06b0fdcf5c1022e701336004c82b33f3587ec7ae0411730099a002621981f40099904bef9d75f28099806bcf9971f20099706aaf8551f0033dd057ae119de5323c94f7743e6582283b92032a093ddc0f99404a0edc80c983bc8069eed87cc903bc706c0f1078c8821e3200478c783bc304bef0975e00e98e06bcf0571df8e98d063a63008e98b0777c0935d125ba0013020d39d1a63a14a73e02600221395407247ce0c19e3640200f1af83b5d04c4d8585b003b5c0678d2c19a482b4506aad3551a603348056881002bb22282d609bd9d35b3504d4cd00800076ccce18783b2b0663e065a029d3313761a0ac7408b3043a6606ec30158e011650872c9cd984809630672c98d98400962065ebd01179822e5dc5abb41d75822ec0858b80ad6f832dd055b808b78297ac80458e08b96316ac50758608b102162c22b5820cafc155f022c00ad88bda1161a1d8191ee119d15b222704548b8a4f8821d7001ec1199151522d293e008758007a8560442057d102ea1e04bc87d710e82),
    (10, 0x335f6305181000066be460a202325f02e50c100577be506dc117b8014208aef70a0da02567b69cecc9cd98361ae8a8f6894d903)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot5 : Rows := ([(11, 0x124c482986001cc0c0072814630a8a61110c1a1982001c8143caa800e3042055c38aa000e20690ed111d21a36a316ac5ccfc893b90a761b4623085c550402369034e6048c004f90000f1ed2e7161c4a139d4173280e60fdcb1f3953d72878e4cedc91d38e3970a70e10ddc19b37f356f652a40a14713a8c057340692c040f0000e2ecaae5915c162b32b56254a98a5479428d275160aadc1145011cd01398000346b49bc58342206f43cdc871b80d36c186d42cd8851b00935e106781cce8319c0537406524000610342fc665f4c8ba18973302e45e5b8b8b69696c102fe1e5ec38bd069790c2f0165dc28bb04975082e20e5c018b78297c0402a065200005976b1c2d4381a46fb40de671bacc371946db20da631b2c4361846bb00d65f1aabc3517469ae0d25b1a2b43416467ac0ce5719aac3315465aa0ca53192a43214463a80c64f18a9c3113461a60c24b18294301245fa40be4717a8c2f1145da20ba43172842e1045ba00b63f16a7c2d0f4599e0b23b162742c0e4579c0ae3715a6c2b0d4559a0aa33152642a0c453980a62f14a5c290b451960a22b14254280a44f9409e2713a4c270944d9209a2313244260844b900961f12a3c25074498e0921b1223424064478c08e1711a2c23054458a08a13112242204443880860f10a1c2103441860820b10214200243f8407e070fa0c1f0140502009030100401c04036b),
    (69, 0xa2f84009582527c4a0f8000950300252053def273dd002500d35eca63d84b7ae0049c217b431641800498197b42164160af2c0092842e6822a8280092032f6802c8240091835977a2681c0091031340c00484109a050577800480189a040023e0815cd809f40023c0c04f98011d04b2e2c04f50011c060ae2804f48011b06027a0008d024a6e890dc91db8809e4002321525b982b70013c6004602009e20022e09a1b40236c0022c0c11b3801150408d98008a02046ca0044c102364002240975b082363002220d71b002362002200c11af8010f04b6d7969ae0235d0021c1145a68234f0021a0d49a82834c0469c0043020234b00216093da5273480469200428226b474c68c96d1011a2801090ad4af4008402685740041c1001060200414082abc0020808155d8010304004080aeab0002020971578010004a2a8c007f825254aa0a88007f03034dc003f4101a6a001f8080d2d000fb04089280d24800fa06089200d23800f906089180d22800f806d08bc44e581233013ea003dc2891c90245c027c4007b0411390048b404f8000f508048a404f7800f406048a004f7000f306ba8900913009ed001e411711181225013d8003c4201222013d6003c01a8a12024280279c0077845242ca08440909809e6001dc140908009e5001da0c14dd800ec04003ac0ac9a3001d40814d1000e904003a00a518a483108e61c007384),
    (28, 0xd190400a382264f00051810236b0246400514181a7500288080d3a0014304d786149efa1397254e4206dc00a106002820400a0010027e04009f0161b0e9af58f5c88fa6d0b35c004f43305864c7aa78e407936051ad00278197ac19d38f002760d7ac11d38d002740d76bc8013904b95e0009c020026e056ebb2d5750026c0c11ad012190026a0d19d29935719430004d02343f8567f270e187130839a000266195dfb9cb821d4be1066c009905567ec70e04712f0399a002621551f91b380002600d51f89b37e0025e0d75f6a9bef356fa004b822e3ec537dc6adf0009684537d66ade8009603)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot6 : Rows := ([(53, 0x446e0610debf1b7532d62c21822c98803066f1c8d1ac18707046ee04dd389a25730c1200dca916a1510a0dfcdc28969141080df4db28168131060df0daa7967121040decd8bc1ae4e2cc2220423d1b07735a9a5944040047935e985903c3f830530a0414c181703420a60813619e693369458c343f046d340d6675a0cd249620c0fa15a8ce241610b0f80c00000685240b6933331ee0251c1bf1427827ad24c8bc7b009410aee4f1a098970f50128011d89db39302d1e8024fc23a13a6525e583cc049f046425c563c8049c836325a543c4049c0361258523c0049b830126c0494778092b04483b8049502231da024a4100928020249c0808fd02023f00808fb02b22f8004882831bee433d605e80090080a2f000478205174002381380ce051720023418008c020022c08008a02e4ef5c5de21ad7425aa82b50a10393a0526408384886c900d11f045ac0681808ec8092100112416d8d2d31953676a4cdd459b283334f6649ccc535982632f4b65c94c9d259324325476488cc8cdd449b2883550e0ac54080e8001d2cb662968c482984068a58110afa195e422ba8257100ad9f95a3e2b20a560100a00814163c3b074758e0ea1b1d2343a064738c0e6171ca0a390100a0080c16b6301685f8b0e1151ba283704c6c890d8111ae203583c6a870d40d19a183302c65850ca09192102881c50830a00517604074000396),
    (80, 0x36bf93346609117d18a321d28a0d65da1823104608c00c06416d7f0a4ce0cd178a8de0afd861e2c3b4bf72f45c11dec3343f62e45a0ddac1b3bf22d4520dd2c132bf12c4500d91f795a2604c6fb8a9128280af2c8fb5499695a24151a615febc31bec516585488c506905617d65288813ed7650656263441807caea9eca84868030082ba8990c8d13506c0f3159d3020088ba4c50c0e9340574a10c10b82ba404def8c0805473c04000847c4fcf7d4d91122161619014950a01244260601f0a9321254242a31c23fbe051640488445063042342005f5ef2831f1318a0c03e3dd4f63c243101bdbd9787ac9cc744461847a7b0eef55358e080c20801e5eba631b0f1820c116d81a0c0124c0e09e5a2ada324163c4942022d903414024901a22d8314123a48c19820802deeec0805e76a05658c011e10506ce5c994ac317023c010158b011df040ac5008ef02706500ac4c08ee83023b80408ed81023b405b574199d8045f80df97bbc2f2695ce5e75c117b05775e2d0b98b8eb022f508ecbc19d72969d5045e811d177b2ae42c3a808bcc2322e32b3a608bb81b1ae22a3a408bb41b0ae1293a208bb01822eb024a7401170022439e08b7c1119ce045bc08116e81045b804f1599d2b13854c3e734200344dc0401a26a0200d12d010447204111c01)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot7 : Rows := ([(105, 0x34d77587a87a9ac88d6045a7a67e9a490d581cb008072bc0813d202c12b809e8825a7a07e9a090d5035979e7c99c8cd48300d341961e71ea662235011a282b35045779a7899484d3850279800d64129357475d2628603c9a04516ac6085c1006b7e8cafa18df383627cc05a9f830be504c0f9008035302000005e71605b1cdaeb8a0404de4081b8c016f0080000098c10a0f0825e65296c0c9cf0034d6045277c1004c60250778125b00273ba09196881495a688b40123ad24359e0909520b15604d6ad5955731aad06c4ab00b52b26155609815501425422c54c0d548303550040d5381425402c548120a9f152a208000404c076974e12e03374b604ad0a816b456ca8858d10036243e05a913b0a1e04c0874095a0f03438080d0d810343404ad07012a41a040002f3d404ccfa169e904627ccc0f9161e80680728ece39c1c6066e7140819c40200000182fc0578d18b97d04d86ed74d10b97c06325d0080182e6045cb9012533e4066474cc031c32e0518af01492c08857412395f432b80800711c0222478308d820f23a164681070ea02223b03074820f1d6163a0100000024550309104bc33c20548289006142a01c4782001229c1847020814c0a234132d0364a049ed6ced321d263394c4406987cd28f1a4142a0040d801ac0c677d4ccfa571f1a83550307000d48327b54006a20971c42b3770370e04dd805ba85),
    (4, 0x516d4608c412d3db3f4e0486cc1b55846196409825881)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot8 : Rows := ([(31, 0x104d80802122c3c44c7088831b22004808a8f9141d2243443c20410e020084838f1021c2020038c20d900001c408107e818fc04083e80c7c82211ee3c3d07079031b1e204807b0f8f51d1e6343c020c8e1141701a26c2c4304841bcf234c5c6e890b70910a15e0690b8dc1216c1221020c8d91416a1a2582c41840d10a2e360485a04882081a010646b8a0b30d12a1620420c0d61316418250284004171aa242c4243f837eb06fb609f2c238cb270962d6ec9a9d8b138f6171cc0e35499726b0a485e08ebbc789d8e93a161a8222c01e57833ae0575208094080c0001830e940d65adab3583a4c858698228102832044c60698808d2809a4002a031d1e21d2542c32210f0c112981a52023200263c00a68973784e4f05c5e0383bf394a270940acc71518d0877c0e0d4112781a4e023180262c00a60f8156d00ad5fd5a3a2ae7355ae4ab1b54db629a4356684a410547a02893f50c1e288384f84029075500ca581549008290002455f15938aab70554d6a65a94c21ab14251c82a3501441fa850f1421c2781d5383295055220406000089181459008adfd153a22173440e487db500361ff080420e86c18fd829f70304235f113b8a1e7043ad67f9a8fe83a1a063f40a7d81012893e3967a728f0e49d9c83a38e72718e0e29b9c3363846a6fcd0df068880c10e100841ce2031c1053800806c0c0d13),
    (82, 0x3ad0408a0a0ae9c0d32809a70ad2e9961ac8280794f8f25d9e31ea593232c14112c01195040895c08ca02087900695804c9837578a10f1c0d2a8099208deeec0adb6f02b6db81dc6026f71004003b87024e5fc0c2b6c7e6caf6d8c1bd3620308da1e5b09297b06f0d8094bd02836cf04d99f5b23bb5f43514149cbc8435e0410d74092978086b8089cbb81262ec0401297502b4cf9659e8255676a0c48d5219216b0908ce1e596a9b374e622445a82bc32c5366c9cc4088b48455666a0c3cd51f1216808656154d992730e222ce10ca822ab315061a6a8f490b304546609ec30d11e1196508a6cbd3985911640696bf1217a232ee068abb40a52f6495ea8ebcd117604085d604025acb485908cb181a2ac50294b292564a3ac74458810216181000055c0b729c002ac0a115d3cab0002aa0de15780154040eaa4194b80153060aa5000a902055260054410014f02005380a5a82484fa8c9f000a584454f600528132a4b2f292089b80d35040449406920112948044920691c1822390347008111b01a350401b9008185466fc8a5ed13037a44a061117bca2404f088c0c1a2e8245afa8a1dd11219cd0a0e87018fe02053f20414fc010001a0fab11ef5f3da0d78f601643e2c67c180f72e1eb41398152cec241d5463a60d14e9014a3ae927591cea221d1084251c789f8e13906364e00901411f2803a4f8689b84),
    (21, 0x19dce989bd0509905e6bcb2b992f37211e2bc32b982f3700e0f0c323974a5ee789c8b8db901420ccee58c4db0457606cae54bcda8457506089c408da026e766089c008d98378ae8089bc08d90367728626c4133393303600995c9179af050761d91c8a52f23c4da5c6b8809e8682b0cff6158dc824af13b4d85a6b47c9e076e760115dc0d35809ac080f2c019d7822690235611b9d6817095cd4eb0102bab044d0046a8182baa044ce046a4184506057500699804d404)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot9 : Rows := ([(66, 0x7490081d230207488081d210207480081d1f0254d5408033e0200cf00800276804c1ce17b9a040005c601006ade4080b78025cdac01a0022e6d204da8019f83286720400231a0363208098c012862e04017f810260800bf8114303005fa089d7d11ad8205a42457c20fa321b412307cc18fa301b410307c8091884173b8045ced811e104507805ced02163782a6e81000431406624101188022c61c54c302002dc0408bf0016d042c5f454be0016c062856c4cad09159062251434918511d071d6102473840e6071ca0c186f8100083000c5f820217c04185e810014a040855000a4040c2a40051820511804144581091040c2401445028fde31dbc23777c56ec89dd711baa1773c0ee3539cea53994672a64e0489b88735c956d8ea0c0f24c0334c01a1938fda31db423767c56cc89d9711b2a1763c0ec3539a0a533d4667264c94898a87300cde597b9b245b442b4c71058c9f4153762658038928591e081d80614c065e0034238c9a818f4fb169e61d3ac1a717f4daf69a5dd32b9a616f4bad69659d2ab1a515f49ab69255d22a9a40ee5c9d4b83996e712d8de5a9b4b4255b23a8283c92010520196600d04eb452967a50cd4999692abd0b56a14ab42152839635b296a80949c0e8f015090067a38c9b798b6d306e25edc0896710acd205983479064f18c1e20c23216460288b82374036e604dc805b711),
    (78, 0x9d4041370816b0069b4001370016af06ebb7d9357274ff06e9b798f56a6cfe0709c252e7e826dd02d58112a7e026dc02d560d267d826db02d540dd76d326a94a9f40dd36cb1ea8499f20d1e7c026d802d4e0df77aa34f704dae05a98246f077cde8e3b598352a34f60ad9b556f52026bda8b5a8c1026d302d4409ab692cea1049d3c40a6cf0030bbed32778284df4973b81254ed02933b00a44eb028f3a80a34e90202337743ee9509c80e2f76c36e84f9c60d3a71014d9c206137325cdf04953780a4cdd028f36c0a34da02020f72a2cd90505b91126c0280dc485358100cd50203350080cd202033440c66ce87d92a13340f60848bd9b0db213e6601ec0089d32c0f5f824d99407af81426c64b99007af41a54c703d7809266301ebb048f3100f5d024698607ae4101eb80307b15166101eb70705b11126081eb60701b090a5f81eb50607ad0065f0203d66032f4101eb201976080f5880cba04094ec0a8e8204a740547013ad3964a3609d29c31d1a04094dc0a8c828faab19549fea239d3662a30163aaa45d517ea86e54d5868b857da84094d00a8b038daa6f9505c699b051509155421ea6bdd4070a64bf4502c4d4f86a98f54fdbe98af5130af34f81298015120711539e29eb752f5da221216a5c254a77a78db4b97288056ca5ab743c135d2c5aa1c0812958150d04d54a9668602)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot10 : Rows := ([(75, 0x4f4a9999480800098946065e5101000000000092840824a0020927c08249e0307245fe473d48a7690c120a483f48d79912eb214243493859250123df2463bc887390819ee458100e520c12438265900c31f5723cac47508c91fd823e2dc78578e811a24133c81628fcbd1ed663baac730cbb1e8080548e4091d81283e8047e800e881803a10208fc001d0020073e0541e2023ca040011e48100a6f2149e3a7bc306000dc401026f2040dbb813760402dbc01b6825055c3ca6c115a831e53404754c822b2043aa600912a12052e0e54c18f296023aa5408c25d044c00093418024c0230950112c8200389606d2b8ba530634958652a8b25206a088445000222b06227fc0881fe0444e0840fe811541e267f01089fb02207e808c1c70f386087281879c2021e7040851990433e00604180180021464410cb02001c65434ca04990061864c2cc90418f060e53c18a70294d06f5b55e76a3c6d377da4d9ae173522dea35ad44b3a854ebba04473f88c7d114f6221bc303183e60f6cb9ea163b32976044a90814e0e2701a4d62a8544d00871b30c3580e5580e1d013d20175a00e8d0c8c9d909391f26e3a4d46c998c9311725e2a4b44c95266b248d4c124a013cc0174c00e787a8be9256aa48d4811f501be3000621945e291b3e0478c06eec2183b92f7705cedcb5db11b3c2253c42a7455018a2020477406ed4081a0c),
    (88, 0x88dc2d5ac13a298387dc0d3abd36290386dbed1ab932288385dbccfab52e280397e1309b759b562544f0911b71ab55a744e070fb6da75526c4d070db69a354a644c070bb659f5425c4b0709b619b53a544a0729bfe3f7ac0ed763d4c8f1242d070793dfd1dbd2036b316a5468901800098e06065f810103886040e210198df60710414befa03880080e1f810387c040e1e8103878064b7c01c3b0513bc80d16f19ddd80a87784e6eb0541bbe6f75029fddd35ba4ea1c839eddb33ba0ea1c033c86e04ee1b0198dce065f731d43504790d009dc330200ea19013986204f217826e504770b813720204dc604ea16826e204790b009dc2b0200ea150137852068b68ceecc0543b42736582a0d9f37b2814fece9ad92dfb04d214049ed9b33b21bf601a42708e3afcda130270d7c6b09414c6c7032fb19bf5e9a42406e3af0da118270d766b0881006fd74690841376b93384009c75b9b41e04d8a0dc35b1ac1d04d880c1361816fd6a6907013610371d686d06c1386b33583408037eb23483209b35898c1804cba79874dae69758d2611934eb069a5bd2cafa482346a067d3ec5a717b4cace9555d2219774c0100a9a40134a020054ec812c2022a76204c1e9963af1c4d21c6ac2153ae0204f4405d602a295b3b2a0150cac9c94e0a8255cdca6053f2aa6a5282)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot11 : Rows := ([(56, 0xbebf812eafc04b6be812caf804aebd81006b63009a58b026762809958902636200800000a28281d06044d2c451550621d027c802efc292bf4027ce00e881913db13548168540dea04000085e500bc20440f1c0de400bbe063cecc494e052010376000e8c28ebb110530107f401cf840073c0471bc011b6ee34dd410e36e006da0865aa0bb3d0430d4c08c351022aab4454d82001e9a0094265034cc0895300125c0049a0c852c80a51041e960052782204aa069580527030d440128001039c606386080029aa025069c0cd4022533e0466000c0832132c02638102995013180880c901993013160c10a9010429e025301134b2257e042f2475d90a2ab105321887820ff013e50178000e805943cd227a026a802d0701bce0a44ee485dd103b61f76a2ecf04d4f05a030376e020cc4943a71e7563aea4494a08a9210522147e424fb841f60638006ea000180c)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot12 : Rows := ([(25, 0x74898d10d0722c0c6886011f22a3c45070890d10b083442808e9020720e083fc007184041fc0038810d8fb031fa08687c018fa043a3d01c7b810ef06043b808f8f61e1ea383cc087684171ba2631c405b84085071bc145c6e098c61016c1021020c8d91518a242d4304b050830a2e3604c62080b4081041064668c0cc171962c3283850051215e222b84056878ac0d13a16130c3cd6478ac6e0f89b5efb039d5d72eb0d41519da83224d62492bdcd9391a2432a37a4e6dc94bf9116b1f284323845464090b80c136142181aae82bdc0454a069c4090b009b4002ae7e26b8c457087adf0d5ba16b6bacb06575e7eaa4f14b97a1c2c3f80f5b015e9822a1034d20483c04d5801532504fcdcdfa393e7717ccc4e8985d083bf5067d0000484c12b44356a84acd0556a02ac3f5507ca6cf54d1e2963b52474a40e5479c2893750c1c288344f83ab60655c080a00814000122ae6981c92e38a5b6249ac2930d92f9aa5e34476668e8304985892074c20c9740c12008241f048a8c91598a203043e5e86cb900169ff2c3f6567dc1d1603221040500408069b1c935390686fcccdf191ca3138c60714bce2171c32d38458704ace0060880b10e0e72c18e38281b03036040649b999f72330e265d88c0b09802a33c52674a0ce1399b263344a5c490b81196f222c64258880b08507e090fa101f01cd003199030480205c000818),
    (74, 0x18dd59da942b3f20d8dd51da932b3f00d6dc003b86040181c2afb845e706b4dfce946055d704b8e0565bf1ca8b0900d9559a783b6c06acd380aab4d232f60eda01aab4c232f40a11b3c1b667f6c8acd2d094505586944a5e412b34902aad208cbc025266e9cc852d889016a0767015499b273204b620405a422a3335063e9ac3cd11f111680aa4cc9398f25b0e202ce115193a9b265264aa2c90e143854d61298c212d83a530637508151d7a22ae0075f80d156f81495ec90bd51979a2ade088ab740a3ae5075d008024ae7485cc8cb901a3ac8445840eb2c1a22c10292b292164a32c74458011115f810757408a8c00aa830454400550123a7d07504089e800a584044f200528101a7002dc969792594149034dc100d3401034ce04193201a6304069600b5259034ae08192a01a5304d2945a12801a4f06ac9180d25025548a465200d24834546e068e41222340346c0a011483a33024280c0909810745e0484810121103088ba0d16bfa284239a048402ad9ef073ea0479c1811e602ba7c570f82c9ee39398047942a39d5073b0047401811cf029275d20eb231d40239c1004d98015604026a800a90201352005441031a60134a005401809950029e09a8cb009940029c0c18c8809900029a0da4c73418d013180053020e93f1b2560e51c18d92a023e50478a00e13e1b252106c94011d2600e4cc1001f2643c4c4709783),
    (42, 0x3562020d584083560020d57c0c570806abc0a1783016e7c2bce64a0dc83e4108dcf8179cc141b80601c1ef303962a36c0db9eeaf3952836a0c15ed01a6f013640c0000000003d73020f5c808000001a8181807e40efe4100077f0040423f7837ecfefc5095304737d405ade902bdb0454804854202bd00454004838182bcf0453e048341806a79405a9e3010678805a5e1343c1040aee4114f0120306d4ee815dc0229d024041199d9b23ad617467aa70b50085)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot13 : Rows := ([(37, 0xa0ec011d3013a00c98eb031d7023a20273820e9bd1b2fe325ac2043031b7002ae1998d60015604386e068bd0c169071080055028015302c66a000a9026234e005441309a660348005401ab1930029e095ccb2a9920029c0d50c8a998f0029a0d48c72898d503160053020b93916256085c9b8b129062820c03393c0627a097c998292e04ba4c418990292c062a4445086821521e2842c188a833920e084040c7f800e3082e3f0587d82151f2283e01140f7021e4023bc1930f5061ec043c0047684131ae243542c50831319a2432c2c50028c9081a2cc30588509e061a2bc30568509d051561192bcafbf8587c298e6525b0a334d4466e84cb501909f31139574508bc70dc8d17b182d4243744069870c70c16e0e21415f6822b0035460489005090015534cef5565ecac3d74868e8ed1519a220b1d4063678b70e95f0b127142121e30c3860833d60304e0207c001392674d8528f4244a8326d0103e157d30af2605d4bcb89756d2e2d25b4f49a9c930a51d84893064be0a08c08118d2937e5072c9ce5131c82538e487188ce2911c421386407087ce08f1c0091100c72414118101a01032459cd68e9b11c35e365dc68ba8c966182c8102041c3f831ae0304e0004462f9a05e33eba66970ccad9985a32e9e60538c00e99e1c338365c468b78c963182c2101f81c3e0319b0502c08058000814),
    (67, 0x179f82bbc9385644e89c20067b0c6cac41ac38364af092d810996080d2057d808abc0911875b7caa4f00d1559221e08b4f9145df99aaa2343a10c9549121c0464a9c890d025f7f20afbc12ebf63654c0cfdc15f584597c490d410591078c8067be06a94050b07667a806a90050a83587c08cd310190070c60354402844301aa10141e098de701aa00141c0d89e681a9f0141a0d59db81a9e014060d5ddd2abb60353a028082333b04e74660a708100844f74062a6484ff034e73e60a6080fe832f52e3e7f0117a951f3f4098dd4172941e3f20d89d3972931e3f00cb9488f1f6040135ca263922d51c0d9dc81628d067220d7dc302b7d049ae1531c196a8c056f61175c09628b067040ade82253634769e0929afa3b4b365140cd9c222b314465e56a201a2b274464a56a1c1591843f61a7cc2ca942833f6127cc1ca94202b05087abb8f170023d5d878b78197b0300cebc41979025f5d00ab8c12eae6065ce0ab8419dac63a58408ed621d2c0065940ce5410227c034f40052c214a43091360c9c81b326b020191352c25a4c49638524200634cc05893281614c8c098812b25602ae965552a82544a8a6948129251514a0a09381a52484748c092523a32451a2900cf51c1e23704768d4e91a022846604898050a033639a4c8b41917012220142014a0fa811ed013ce0cb0e6131f0063e2047ac04f285),
    (61, 0x1279cdf3180292ce4f78bc148e717ac5c0a43383ce2d051f9bde31602010f9b1d7148286cd6e98a0142e6873c4a0a1333b96240505991c7108281cc6e18801406606fc3a09ff2fb761c04fb971b70c82a2d18d585c150e8b6ac2c0a8345019fd12067b44010001b30a816bc2805ab09810002734234e120537a0da7088269c20066b40b560f0533a000cc67c68c1c0a5f3db460d04d18300cb67968c160a573bb560a05299d80d1658034395c0d0656033f9540cf654020004e650033793c0cd64d03339300cc648032f91c0cb645032b90c0ca64203198f80c5e3d03279024b1fc563c87c77058dc2c2e3a84c73078e01c06367fc6afd8d1f71984)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot14 : Rows := ([(60, 0x28f4004a820147800250100a3b0012609c13080a3a001240c01ba33026e8b0081229026c898d51282344286684c100373ea0408f781363da6a7b011a1e7333cc0801b9d8020475409b1d3353a408d0e8199cf04000009bf0011008dce5809be0010e0cc4de979b42b2fe4c5ac84ab848860c5c6c4a4bb921660710210b8d814976242ca0e20021699e282e24658c183f04703405a674a0b811962060fa140009828e04f87e8113f040000113b02e84e5cc9c391363d1f81003813302044c00b792e6e25a09b495b612a6b250d249cf07d8500c645809d0fa02226098888b09106021c723e422f90d5e218ba42970849c0f80a00dc7b81021e804d8791a8f104683bccc7702051c00026810009903097320ee5a4afb424f03c5181028015c501488002704d6e8aacd1357a228f404ce7687b730d6e216dbbfdab7ab4a809dc1428815b101480002607c25b683b6a809d80ad800a3f0012e1abf03d7606adc0b59812af01d3e01a6c01497fe8eff4fdfd9ebf9397ee6afd4cdf995be3297c24ef7c7de88bbc6e55d9adef33396606bcbad296199aa32b5063e98c3cc0db15179252d0323645468888c50d16a1020c1701025ee03bda028f8004b294950290a011d412327c454f6889e90d3c9114b212940aa0c113f81a7e024fa351c83a310145200883fd0c7f110e3211c43c418748282908042080640c08810d),
    (91, 0x163a3abb45c45ba06056d00815b30361a340ad902aad0f4fa120ad783a9d0d4da0e06d703a8d0a056b4152e82a4d03016b01d167f9fcf8fd6a81d0e7e9ecf6fb6a41d067d02b500a773d4e6797cb4e0e6f3c4d6777bb4c0e5efc0196bee0412fb0104bea0412fa0105c12077cc102e0803be40a4af60104bd60646f50190bd2063af38104bcc0636f2818cbc8062af101000000000aecc4606b8257660303581005765c303500ac1835364e283341383f95364c283301b83f502a6c905065013f206defbdb9f729b231419211b1f1353dc5e6a0a2c890d5299a16121901da5ecae3474f63a2030c234bd85c68c9ec704061046773a9ac48385c036572896c343059836572696c303059036571c96c2830580138f08c8e152984858af06e0e1991c2253080b15c1191bfa53060b15804e00237b7d6e6f8c8ded2982858ab0a018db6013a49404d94131363616c4c0d74e524045f69ebcd3975a4ae3453848c14159d00a4204029040800130bf009f239025e808000025e005d17739aed725d67a8e0200705d0040972816f5c6dcb88136ae06c5bed6b75a56e1e2370a018d65813a46c04b201312c66158ac0b0ce51a845f584bcb05755fae2be3846814155e810008af00d5d824756c0561448c8a204aea206050825350e282801332904c50c1a27c1b2a8e4b50a182781b228c4a508162741803f4e20290c004d83),
    (28, 0x4be75032d9d00cbe7302b940a5b39015c904099c40ae40204ce00571c15870b04cde057181d5f0a93cdc0a4b3681a8e0b259b00ae203a8e08099ac0ae18391cd40643348191cd00570814866702b820a9380d1f009cdf31f9982476650341bf63b32015c00741bf01331815bf071b9880c6661031b9800adf028ccbe056f414d6f799ded179781c565d0351bce2b2e015bc06b2cec687082b2d1f5fa3226dd83)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot15 : Rows := ([(96, 0x76ca80400000df935bb2633e45060000065c86c990810055bc20552f00155bbe0552ef0153bba0556ee0260904a976c1304027ac0ef1815cb00b55fd08f3819df0238e0069bf811db018100098080a95da02a57640aadd802a975c0b7dff6ebfccf7ec1a8dd602a37540aadd402a974c0b2dfa64bf2094ae90150b489d6892ecfa259d3fb32153ed1a6da14ab3c87670facc054cb400506cda059a3cb2e0ceecb1d5950460d08ad6d0da0b0e24a10a96b8ca070d2440ca96a8ca050d2400c014ad3183e818478180285a22c7a82c8e03285a02c7a42c8d830072dc89d670a9e40a232109d668a9e30a2300c0000072c6009c3163762808d582013260462c041182ff2f5fc080022bd0206ae4095c020150204114180a80044078408e9df1c3bc086cee0d1db193b20c00a160091d80800995e081d4084cae840e90400e4c40915b071ce0c48ad038e60470614dcc189158071c810d4bf0100645d0c4b982302dc5e5b41001060208420008282000001c8be02702f0dc5d023515404c854188a70460294bc5202201220474478e08e043623068458c88906977312ae5a2dc5254f044910144e0104c015f600518492275015f2005101bee5b7ccb4f7965d729ba65273ca2e1939b725b664a6bc92d19199b22122740409e02be000a1902348444904119d01b350266814184d02899041c00636c086d05),
    (30, 0xb190102c6205871824dca04c18bd22e48261c5c9372013062d48b8e09ef85afe2c47b8c0ddb850162b04058a80b9f055cc52857101b9f045cc508570c18162702058980b0e2549b84098312245c104dfc05bb8033ef902c46100b11016bdfab1884f6e0036bdf8b1880f6df8302c3e040b0f0161c3a936f813061c48b7a09977bb26f602c360c0b0d0173de6b98650ade030001eb2c3c65672ca0d592023ce5777caae393da72384)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot16 : Rows := ([(72, 0x7228081c8902072200c1ca1829410327e024f01c870a07218081c850207210081c8302cf1c5923701c5f06cd1c18e3681c5e06cb1bc0e2e82628d8c31ad82352fc69038b8157a342ec675c8ccb71956a3201c5b0cb318d62312bc61568c0071682800274a04d1ba19b712959c38790388c850008dac0dad02026ae04c9a1813268004b98d00b17045cc54098b00b130602c0c0813020160008c97f80afd04000002d5b658b58113a7f0250a0c993f02214880a2701112400613008851f82897040000000088c80d0c82024300481060fa0604408247d02021e3e63a7a070f103013c00408ef809dd04407707cec809da06306285cc38995b0b1ce1060c20b982132b01639008c285162fa0458b90117404645b858b602000000912611242089c8201282104c40c1038c00017a081c5d810bc001720c00548102150002981190a500146080048010211e0023411008c1f1120022819b39c1a37802ce4006f843877a6ae2cb16b952d11f40e3a7a864d18a15e112441e470307501841016520033c7284394f8709d0dd361b264354b868950cd261924431478608d0bd16172242d43858850ad0615204293f80a7d010f6019e4023b80275000d9c48d1a10207a02ca000671c2d5b058b50ad69152cf295982a57c50ae09959045f406ba809748b122462247c408e8791a0e22e1a3ac3074058e50428a064d4089a0b),
    (72, 0xfbb858a80a745306f9b81868026c5206fbb7d8a7fa745106f9b79867f26c500709c25ef6eafcfd4c89e11eb6e2f4fc4b89c0de76daecfb4a89a0deb6d2f4fa4b8980de76caecf94a8960de36c2dcf8498940ddf6bad4f7488920e3783bbed65a9ec9112023b6d54788e09db6a23c4604edb4d1e228276da48f110100011fbc63377028ede117bb4146eef0315bb21f748289dd70dba01446ea030bb9e1373020000041ee582dc903b8e03710400000006ea767f05c136d3a3e82c09ba9c9fc1504db4e0fa0a026ca6e7b04c147d558caa4d74d8f209048eaa917545ae9a9e41108d74d0f208028daa6d74ccf207838aaa10f535aa991dc0e091353e1aa6355313b81a11aa981dc0c0511539aa979dc0b070b52e12a53552e3b81411a6969d40904d34b0ea040269a567501c134d2a3a80c09a2948168a5005a2938168a4c05a29281679cec93901334e6639c609967281629c4c338582702fcdf08bd379766eae4dc5b9b6b53682accd9589b0af35d5a6b04559aaa93514e69a94d2519a2140e498103924063e56c64aa039220e3a5645ca9039200e365581c8f05152a21e5281c8e071329e1a5201c8d07112980e460285947092880e4583)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot17 : Rows := ([(41, 0xa04488a74c6079019ed093e88d10e90b8f1033d8110ce88b0f0033d60cb502019e804cc84904e80a0ef033ce119d0b32a114039e263b80cf3053f39c243b40cf2830339804acc383988022b60039c215186022b4003981911820630a0a60c08ac000e40a1e48c189a0091d001d610348f8091a001d00d9c642f8b82c10c0e846f500d36618eb82dca442859f1a4ca3196c5b14084093c3459062ad0b527106127468318c4591684c2082310c3581664a2041b08c257164482001b00c156162461fc1aa8b002a62bc843f025215c401f41288ad1f0f8094056014f15604245e838be0400205c830bc051740ce44f813813c04dc4e81c2da383b430367deeccbcd9777b2ae363da6c39c9a13733e6a674acc99198b19302225e2eb9b4e68478b68bd05951bb0f24a0c0f01169819f4022c00247800761b5e71698ca4e96b96a072b3461a48824678383f045a2067a808af0091c001d43575c51d2d52d40a546883490022d0033d204574048d800e9149cbfd357f263034b6000ec10198102b01000162130f0259dd2f3b85c76cb4ec839e1063be0a7780c0e0081c149c5b934b69617f2b2fa545f0a4bd9417a272f24c5e094bb92176232ea445c884b8901701f2de3c5201cbf03174052e60404c0005964e14a9a2902454840a6071540c2a0145381013105e230b8459688909120102341c488308f0511c080180c030a),
    (66, 0x12f1b25a35cac6a948d3051582c9c68928cf2319a4232c7c64818aa1a3a31c6c628c8c317182022a05a17f0a4e192974101a01d266154dc124ae721336384c8229381485cc406686c9884507008eb94689803506fc8cb90649783a07da9edf515718c12e093efb13dbe222e21725a113dbd21ae1162580d79b883b720459c06790048c855d6e008b340cf1809180942da129658e916069cd0019ab824d67e0eda815ab0349594384541242c91b228091d640d113048cb1c648902a06c28ab186088839f6c088b145c8803435882c43c14f35e9d6b884b0c54870400ccd3505610a10d06ced4195a6202c11321810fd600910b04c8d298da41f2bf112141189a3b0b46606887aaf840848567644bec48b0b583a167140cb59990ae311292d4167d9632b205b620505a424f32b6463eb4c3c9cb4049d654c6c7965871316708c4c7561869296606c2c715d861216506c0c6d59859196406aac280a9b09212c60949841016204a2c1c7cb0825060c053d82814c62e0ec601004b6260cc58158a033c5b00cba411690115f0874b5011678115c0672a3c09c28d026ea2c0803950c04e142813750804d924992360c1f40cd52398a350b1f20cd122982340a1f00e8517a51d81d1ee067d4217a0906430067cc197208074620a85c0cf904493ae383d80cf883483ac363d40cf803473aa343d00cf783463a8323cc0cf703),
    (80, 0x163aa24a7cbc44b07213e1de2503ea7071f3ddda2483ea60781c1ebb52c7cf67689012a7523ac470551a8dd623027588a0fa88153ea1758880aff675d6c99999afd0a025f6cdb9d9131331f6138497996f909814b4ca7b84a0adf634a4c87a8480e4e63bcc230525319e2110290988ef084147cc37684009d60f81b6d8b1d309d20f03b5d891b305ce0e83b3d85172fdca0e038a97ce306c144cbd708340a1e5db7c19050d2e9ba0c02677bebee5d257b961b71c2841589eb2c391495e44a6b8709e85617aaaee412178921ad1b2781555c7a3af01a2760d55c6a32ef192740db60b83d1d04d90581e8e02b2a36db054158d1a6c82809ae0983d190585556fea9585186a8241306aa5f551afa2ed504423541007a2c0b02a9d75156a81e0ef6a85d54dada28d303825e54fb9a995944da60684698180f44815dd4eaba22d302c1dc54bb7a9555441a60504a9a1ed102415450e6881009a20383d0d054f431a20302a5a160692850107a12068e8401a2a0e05b5ff816c7fc05adfe816a7f805a5fd81687f40405948203632040e14adbf955612001e0cacbe9535f1fc1e04abae8fc0af6545d4a5ad8fa0ef253dcca4ac8f80eee5355c7b057128ede515547a07531e40d4478034f1dc0db4a1b59416927ece4f534760b4b1d40d247403471cc0d147203391c6663742c5907371c26236c245807351be0e2b82),
    (8, 0x4bd017c8a60fac01cb5007b8a40fabc1d96ae979fef91441d8ead969fcf71401dbf09949faf513c1f5604939f8f31381f5583929f6f11341f5503b2d53273e9e62603)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot18 : Rows := ([(33, 0x92461047b0794c0db651b64a2044721c7e3b024a1039400527c064f061e86e350d0121780405083b0d8661981c2e00808106e1a8bc32068720b0e00616804030c2b0c00200021e84c3508c120f003ff083b094661101c1d007fc106e120bc21068500b09c060e003fd0c2b07c01fd020000008b870220dd808837502000000f6b00439a906b5104714ecca8e97d012b9f83d14c6a2702805040d4061a804350041716714e8ca8e175002a9f63b148662683004040d4061a404348041616cfa80de9c98d1b2f9fe573e89249904821e8a23513020028387b040d0061a0083d804151ecfa7cde9c18d1a2e9fc553e49249104811d8a03312c24020387a040d00619c083d004141eddc2db384ae66f51c58917d11aeea1dc638a6e65464b27e944f81b89e2f128183c82878040d4061a404330041326d3a5d9743b16845bca6b194143092660142b5e7d674ea969a50f26914451e456238486f080de0e1bc18360286c0081251a34b3268661d06b59495f27a7e114bc00836b8f6ce1cd2c33a1c4b224863c0ac46090de101b81c370306c050d601020a1c52b32a1a2b114183c828780080e199f4a9bd2a31a1849220823b8ac44090de101b81c3680406145f1b0ba3596c6a2c8d2571a0aa3394c66288ca4f1909a2f92c5e248ba471688a2c90c58208ae3f150263884470078de0d1b8163682463038c40518406301a),
    (55, 0x2a63f03c7209631f2be3d55c70a98f022a63b02a78c813138253c620789812963051c5c9d85413128452c5ea38b53b0a01e2408d788d4f158253c54054b14a8e284ec200d430ba7e164ec269b83d16e7854cc0e978192aff834cc0a978112aff03e0308937e122fb025ea06937dd22fa81de906997c52ef8255e849bde917b82a4dec48bd6091ef0a35df45ba209760223de046bbc8b7400eeb8447bb48d76516e70344b948772102da025c208897250ee3a05b303b821112e221dc340b5a0d0adda0dba40b647f6b02215b941b70816c4fed583db70a7d690f6d19e59b067d688f6d09e59a07b401152c91f5943db267964421dd493aa6c6946026aa835520082418eea41cd3533a2e1155016a8804110c7751ce29a195160082010eea31bd3331a2a0f54c0207853aa646945026a80354d0081c14e69899d1308a9e0b53002068538a606544802060337a5e634441ea70040b08db52db2a50040a065f3d4ba7a16cf32c9e410be7115cde049b20cba70954dd039b00cb67014cdc099ce113981e72814d70c5937ca26d834e4059c6033582802f9965731c1261032e994553180e60832d992533142668044cf0799c053003164c8289880d334166600cbf0a01a65cb44b86796ecd2d021349122900132b41a550425920431fc225602ca9080092479047e079560c9a471147d099500d294212c8d218f81129c165204),
    (24, 0x6be0205af8003f0a04d5bfc9e7b8b44906d5bf89e7b0b44807e0e11bf82b770463d0ab3944236f036ce0408d692026b7046b48c0f5b0235a440db04176000eb5086b47c0b2e8f64d1cc7a3583410462d18c3a2d7f408362d14c3a257f4003e8808bd9d41335025ece8079a412ee735cce2099a01aee725cce00799c1b5e665ecdc097b36815dcd8b99ac12de5b5acb4b39655b270458cb0af95d57268358cacaf955572603e5408a9900131d02)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot19 : Rows := ([(45, 0x58f08095bc002b4f20b1df0200000183b9025eedc0953ab2975208a1d4012255a3ca6c110aab1d532088150012053c047d4a0f2921d5220c7134011b4cc04692e0c24d043294408e2581949e086d2b0ca4e042e8804d00021643c247f810aa0e022a80c08a1f9133ee247d840e0041138c2070c1079aa021c6a00869980b3020830c7010f32a186301071930c3160828a9010c2981453c147edc89d56af4ed4a8ea85013f89c6d05c140281805020b802170027e0c8fdb713aa95e9d2951c4fa007f134da0b03004040080416c042d804fb191db6a2354c2ea056a72a346d427fa2c93429047d130d60a84005070f606014082e0085a009f4423b6cc46a885d3ead4e1468d27cfe4592485204fa259ac14090080e1e810020105b010b2013e484b70b94e131fb622753bee6f71c58d17d196eeb0dc657a6ea5465367e9fc4a368260c1e4143c02079030f004160027c14509e27b0fc20028387b0500a013b4327cf03d87c120101c3d03004009d81a5f7ecaefb7fccafd991d71bb9e2272c42d379d9aeb315c04e9de7b0f4243284064070c60c1941432004eb252dbf2537d3ee6371c40d179996eab0dbf4d9dc7b0f0243284064060c40a18402750e95a972952a4a9e2cd3258a62af4c15a97aad2054a28a744d4a8928d113881c6f034da061ac0b3480266fec26a80454f07a9c0d53416a60254003a7e054f8069e9b),
    (58, 0x35df16abe0d37bda2f733de30acd78596efb25d463ba2119af032dde64ba6c77402315ca61b90c16f976da0462b92c371d82deaedb308bf6ed7add2edb202b4c117edcaf5b85db620f6dc06d2855fb54bd6a576d4035cb48b768c0acb035cb44b76841ed000d9508b96656ecc0275b24e964172ca2dd9308932c8a5d90259a6ca9460e20904d5506aa40951032c53553a2e6f04422aa02d5103a86195e9a29516368200550822b53351a2a6b03c1ea980d410a016694ac52857a4ead499568f0554a16a74294a84a8d0808b5418080509c497354026f034f9c297350026e834e9c09734c2673844e6079ca01370326cdf4b9a40d3901671804db0aa132d2a5f004c7069f3292a5e804c6069d3252a5e04cd00899e0f3380262864d990952ec1a6682ccc00988161e5cc34b88596e972cc025a850002565184ca80894e0f29824a4a20694a0b2901c949504932072600a4b80c960a8f2391a46a2c8c068f2191a42a2c8406891f50e3e2147b06891d50e3a2147306a11b00234024f8d60119c12746a098e2111c01e37804660a9b1a41a3702c6d008ca111e2fa345e458ba0116c222459438b08515c022a843c868770b0d202833c866770acd202033c864770a8d201834390587014ea119cc1b337fe0cea111cc1a337fc0cea109cc19337fa0d0a0161385327ce48e88118be52374008000307a004bde701),
    (49, 0xb7b8107e1403bd8147ed789d4c7f1240b7a804f70b1db5a23529f44807e0e03bd0027b06007b0ec0274820002577384eec08dd60fba824a6e606dd20bba0180012bb1c2766046cb07d94125363036c905d900e375e466b455a480e375dc66b355a460e375d466b255a440db0417600587d370da6a174c8387d270da4a17488384d1f07a3a0b46816780903a320345816770703a2a034483e8801cec12133fc1e7e82cfa0e073e4067b04ff9d5f331027fce8f998413f6737dce2f79801bf6727dce0f797c1bfe6e7ccbc09eb2dbce5a78cb20591023be5876cae0590c1bbe5676caa0f9500721047ac96f3929e3248377c90ed91c13ae4074c6c09d71fba63504ef8f9db1ebae3c74c6811cf193861f04e78c5c30f0272c60e38b9bf0eb661508e58bdc716b7e1c6cc2811cf15b861b04dd85db70b3661363b9e058282b760e6dc1ad98318ee6846bc0ed58180afd036bc0ad58101f0180df908d77f5aafe0269bf0d17d99ef28369beed17d59ef203)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot20 : Rows := ([(81, 0x3a82e0714c11d416028a408e60a81c5104730500a28029f89e7504c11d410027303c09e409027702009d4070273018081c4302051080cdc41033510008001230bcde0281c3707210b8de0201436072b0e6521c494358e85a6f00c29bc02026f0000c341e367fe070981c2c1d367fc050941c54288984f0f0920e0e1b3fd0a6cff009b3fa0200000017a20401e7810079a04bde3963c32b77c0ca5dc012976c04a1d8810050eb8080bac0250ea401d5020074e049dd09339f17498086002112a82154e080000053e04a54e81205343ea601102961f52a0881490fa91005260c000003c98c0133821e4c40099410d257194a63093c18d255194a430938189a1b124341a7101800000834094a0202227fc40fe861c206227ec40fd061c106227dc40fb061c0003f010000001669400d4820b3480069c103994063200a6301839920631e0a62c180001654000a8820729c0c53414a60398de32bbba3768c56ce82d3ce3591c2aab6d5269a88c94d97a8c2bcad54954992751a48a0c803c8240355c02a49397de129bb6336844ecd81d3ae358dbeaa3655168a86c74d5768bab4ac539529727116482047f3b8220355802a4137bad6f55a9e6b4bc56877ace66fa4b5e281d6602aca0141054ecf39c9e5333a1625898be6307c856f04a9df912ac215543696c612809a1f1243a1a71420cb8298d039ea053d0065714),
    (79, 0x25b77c5ecf6eaa6ab2ac20000a8e0402a30100a8a059ea12549b04cd505264d0262a7607b8413153a02dc009869ca249303dbe0d869c2249202dbc0e7f6eb153704c54d00b0d334491e099296a348a04c74b116448262a5605869522488050dadd7e9201ebf070bad97e91816be0715b06276043ebd83d6abf4882afd2102bf47c0ae51d03d6009728e016af0501a816e8d9fc8203d5c12034fadd1a3f90205ab424feac5ca3209728b0180d38b7454fe3f0382d2ebd43d063c8381d2cbb439023c035ca1a06034aadd0c3f8ee0df6c780d5c04fb63806ad8201ab40406ac8101ab005eec0bd58004000000000001d7302ae409668100505040740408150002073fc0814fe033f3f408000073c40814f003373bc0cd4ee0202466c81ce205213600a7082989cf2f39a5a72c9ce08f9ae1656724a4e3929bf1d358200869840732c142cc1029940a3668464cf8b99d113261260058a99b133321e6441cbf08020a5cc0cb88096eff2d9fa5a055895e05423181c6c049f1880a3582578e2ad1c15637a946a4e8c215523729c6d518d29b180200468be8b179122ea1c5c428b415062ca04583f8ae7d158f62a05)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot21 : Rows := ([(89, 0xb50cd520202a3873450e16a192a40308b308d4dff8259844a6ff814e4289b84eb30854dfe845881caf0355a062ac0b54802a6fec3293ef02a2fb40ca3f7527d608000507b29ef5ce16e0a127089cf580a5b944a7240925c881486fa052dc2a5383486f60d25c12437a048ed8d11a782466c286d3474bd83946ce8ed7d11a5834568e88d150da21b2be1221215059ba032d3e64278c446cb5054266282cbc1293234264e82c9419fb1d3e63608f5869e30b0490c14f5849e3070674bb8e170023b5ec74bb0e16f033b5e404e571813b5ce72b8411bac63658408ed651bac4365800cd55819aa3192aa0c000324f8629e860a583304da0401825f025a8f4096a3b0258898a50a022b4485084814a22e2c44452840180004e7b498f382493e24e7ac98f283253a64874011d9d7253a2487381803039204b4df8123362446bc1109ae02008ccf1119c044266c08f1771d2ea0878b88e96f04385986cb2021c2c63658410b13914256085ca08b137142520c5c9e811525c045c990a92c04264444886821722a2643c48858311202203fc3471830f1e41c3bc10b8f60f1e01c3b41858dd0a1a61031c185b818850a1835c2c6a8252192183342c658309186103041038b306162092055838af0615a0c144a81051260414440104102061fc10207e030f80a4ebfc656000afa0e4abf4655f00af80eb2c445d5a8aab20562806c485),
    (85, 0x232af0057b040000000029b7652eeba4dd40e8f74d16e80543b71e69d82a1db6f34e81506da78a72c524c1d06d978a70c52481d0ed879a6e0a7f664f6cb9dd940e7364cdec80535af1de92029ad76ef48c14e6c19bd8135ae9de910499d56e947414ceaa74a380a6354caea073a36bf20824c6a895d3ee74697e408499d4ee946414be9b96d352ba641c85794f7c294e6488dc848bab80563014555b01b160804a5870200000acada055bc06b70393ad6015a414956a00ad00a26a84454f87a9c0e1aa6c2d4c04ff501fa9fbed3e7ca7a11ee993d53179a60f14bdde900576a28eb44dd28939d1108e53f00b94fb02e33e80b8cf902e53e008000000384ed02e13b00b84eb02e13a80806f9bc05be6e81a69cf4b39a9272b7cdc09473928a71b7cdb06dd31c0b74c6033f3427a67cecce6e98a127266cdccc6e9880e5e5ccb4b89596edf2d4236ca86c94ed72981b54a56994809a24cb3c986692ecb25823248e6391ac52301b0c7d608f8bf1ec1af46802bd19c0b6c716c8e0d71bd7a33046a8dcd31b57a3283648bec71798a2eaf45b08c3165822c2fc575e8aa1176272b41704bb1355a0b025c898ab05412e44b558280976252b41304b70fc0adc3e02b70f40adc3c02b50d1520282)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot22 : Rows := ([(72, 0x96c400a5b0e02b4c292d858030c06b2c2161832bb054b60e100252f5495e68ebb10d6f04485de00bc41232e6455c888b841a12c94158e80b10fd60043b5446e9e43c7f0300029bc08026c026c97808000008f009b23a026a8b4c91418a222f42010bd09972112a3cc4c73c2c77052d3e0587b8acf5951e50852758a0ea139d12639c1094e4012537c0490dc0100486d40809b202486bc00d8020035a0490ce1199d044666809117a02445e0091175002ec088cb81116f04425a4090967024259000b282232c4425841101541f294143881801e2803a4f86c9b8b92908384e8009e021a262324bc609603162282a44850878990b081c3d43479860f00b1da10206e01081b005b46a040d5001ac0c1c680162198be3297864840cb080c3180830c4020c3040061020516c04145a015a1600a2c40059035915cb02b15c55828ad0800000094026c248092887020821008208202081fc004002230fa081f0140dcc73b6ce1631a6b8b2d5c01b3e0163c3c0dcb73b6adf62da2b83255b01b3c016383ccde198bc12f77e5aef4addd94bb5277664aec48dd790bad1f7563aea46dd38cba5177462ae844dcf88b9d0f73581f99eab433454077700aed8058533695e9b2bc2f3ee5d7d8aedf14db1293604d6588ebb51171202c53c55e709ecc512982232b3d84e7486c9c0c12d14220204003078838d203b020560006ba1a),
    (101, 0xe96e40ba5b802e96dc0d6e8788c24e56bc1d6e8688c22e56b81d768289c1eeb6b01ba5ab03599fe1f0738daa07599fa1f06b8da907599ea1f05b8da7075d9e227053ada606e96940d5e75aace94d9b68b3284a4cd5479a41506629fcc33d9741cee5b01b480a772d00da30403688080da102036800ce65301b3a0a732900d9c053b93806cd8201b34066f2580d99053792806cc029bc8c0365c14ee4401b2c0806ca8101b280406c981abc81558fe9b1dd163701b2416931d51e3901b220e831b4fe359ec660364024ce3298c63298aa43110492c4f2389814761f8dc3d19868180000000000078240b0402000000000000000000055df8aabef4d7b28af384a9bed517d69efa52deba1bcc140ef9815f205497aa8ef482a0bcb3f7927af1036db0401618101d7f02055f80806caea8ebac6c9b036bacc075ac13556502ad408032d5702c9558081d62020558408000c4fd97df8af3eb06b8f810d6f8b92a060171eea1add172500c05ed015c7ae86b705c93803d80800f540adb9802016dca815b724b4e3801c9835a71a00e4012db8359708b0dfd5dbd8459702b0df95dbd03566cca8d914dafa8b4b08a6d7549ae202c31421c1145a72834c3f58226430228b49506907eafc4c85045168aa0d10fd5f099090068c15399b014e66405b5972732f006600d3595016264cbec917991a73250898c800a631e0298c6c018e02),
    (9, 0x16340800000000aed1f1385dd6dd83aed1d13859d6dd03)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot23 : Rows := ([(69, 0x477180b3780e2c0600eb3617629044770c0b3580e28066d990ab108223b7e0598c07100332cb84d8641115bb04d180185c190dba03d16018581905b200c26088ad78268400c240c86d701e8300c220c82d6806100485a0403078222b54099f003070321b52079ec03068320b500183012067900c1608ff3b8060a043f690132c021eb460795c1001fb3a0994010f59c03c9e0802164d023f6641324021eb300791c10040c8a04ff218100011301a0dfe3ebf2098140f02053dbf0737a8d6f2815f608797dce2f49a5e402bea10eef79bde833bc6097c40ef8015ee0c63784b6ec14dd401bbe017442985e02cbae5174c06ef005d00a3562866c482000062be8118af80400bd6f16adc0856b48115ad00452b00114abe044ead095590422cd42d2102105f2043d5c810f56e04af01001050204093f810e4ea1a9cc10494402002483010220804206d8309a047b9cce7341ae6031c605b894a70e91dc820b68059c407170061516799c8e3339a65f30c5e59890a30e11dc720b66059c00716806141689a2107401f67622b72436e082d886a770a4800a260134501e890009631132a20e4c3ec843f6887ad08265603caa1cf7201e63f3bc78758ece71d1c63937c706d8dcd71b1a63533c68658cc7eca0f59304c7c078f4082711)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot24 : Rows := ([(17, 0x1286044082811020604344c8609704d9a319f2c306075ab76a96901c0202004030ae05a3c072d8061716d7a2d9b2bafe0659b74a768c200282805030ac05a38072d0061616f7b55cf52376976cd08cf9418300ad5af54b3a8d4b502879748a288f23d11c660485004090de0c1bc10020185702d0e0394c0309167bda8e7a8dbb4b35e8366c9ebf80166d729d9c46a5881438ba44944781e88c330202c028486e060dc0a0140c2b0168601ca401844b4370185dfed3a059326ae5ff56b58a366d36a38406a070d20a1a810348168201c9c0183c7b6e936ccf8cf92182fead5aa54b328b4a4fe8596c86278ea14010243783804060ca059fc07258060e22dba49af3db36475fbf8b36a54ecc22d283fa145b2149e3a05805090dc1001418320167e01c94018348c36f985df0dba41a73cb26455cbf6ad69d46cba6d4545a4a7f41cb64193c720b0c01417c20300385f060bc059e807230060b2b09bde0f7ab467763c86b77e956d3285964ca84974f8d24d99c97080d40e1a4142e0205b030aa059e007220060a27119ba1b334265e0bcea159d027368466a07cd20d99417310266103cba319f1f3363d65c78c98e18f1a2a59453b26a564946c8a85900bc80158fc271d8463a07c720d8dc171b0263503c6602134a4462b86c470986c5d9a0aab80e1b4178c82b1884e2a08c4e0f8981b1102e1f04c3c07868002510),
    (60, 0x9d53d2e9fa3d3141a26350342a754b4ba788f4b906880d40a0a954ed269d2453447a608d4ad1693864aa489348d2290a3d2046a3e8b47832251d43a388545906892050d3fa1218fa809ed0004793f0ee7d9d4f7067d3d4f67a04cf3039d010fa789ecf0069de0cf2769dcec3a9d20d3ac21cce73797208e6731bcb8047d388f6709cce03796c10f26f1dcdd3a9b473370de5a85399ae6f2d0226c83cd8087334cde5982cd5049a80734429c4d0027133c09f4cb3d9947132419e4c73b98c7530ce2628438980113081e6083389780b2f8125e81cba086d2b4d24e984912a90010da561a49c30920551fc21aca8339325f238a63e843594e67260be4694c7c086b28cce4a97c8b298f410d64f99c942f90e531d8225083ca00c4d1c4962f92459064d1c0962f12458067d1b0f6359346a258b84915829e4683b8ce751909a3312c5b248aa189a3092c5a248a81118c1e3105238a645148110c4e2089a3f1247a228423886451081a20832187e410f87e1d8f43a0687a140002386e450d8110c34208663f0c47a18040885e0f0b8102c2c04856070a418000470988a128221846410887e100f41f08110781e0e8205836090680e0c031d82e390586e080d40c1980e1476028e4041b804350046600051d7fe38ff86dfe0d3fb197f414000af8022caec555b821450004513f01134ec044d3980a740424904451f82),
    (60, 0x168d01cb208004f0503de605a1407288409e0607bc81036fd02cfa039241836fb0305bc5c34f0282de0e1a74140eec6fd360a0775b7e9a0503b9dbf4c0281dc6dfa50237283ee40901b85ff70027edb8fbb6df36bbded308f5b440bd6d002f3b300bcecb02f3b1c0bcec308d8a0fb101800101afdff5f027ed78fbaedf35cbdeb80811adc1f5b0205d6809acc0f588378d60efabc13b6ab75d54e9a99cf51040bce6119a01730030ace40f99c132f8300139b00f2e0206cc8042f180462505c3a0185420562f07c4809870030a0400c2604271481e1900c200c1b108060c04c57cc2efc045ea05bca1186f9055f707bd20979020060be2bf7c17af7aeded5cbd0b778c304dec03bc4081af38162bb81778422ec02dd400ba21586ed855e007bae0974c02e80500b9e0426ed01dd200b9c0c1aeb005cd04b56d952cf8259b6aa767812bdb40bb941170816df0457b66157241ee0825bd08af6c80abdb002af6b426e201dbc06af6a01ae0024faaa9b52532a22453642a3037048327d544da909950d229aa15171b822193aa825d4047a64834506a0705)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot25 : Rows := ([(10, 0x95dab1ba923343c4e8482ca6ff941e30939e016bb5ecd6756a96a9d0f4188e770242c360506c05008081b00c2b8169701914011e4b4aed48dd4717a1a2341c0e527ec9eef845cb00355ae65b38b54b14e8720c463b810161b0283583005040d6061580b4b00c89008f05a576946ea15aa54a743106221dc06060b40a1640c2a0169501910011dc64667f89cf90592dff243c60e73bfad76a99accacd2952a1616188283104004070c405a4c06430047523179fa233dc0e4a7ec8eef835cafe355a965b30b34a14a85058620a0c2120141c30816920190a011d08acd2652a10121a020338169101908011cc3d06f99fdf10f9ea1b3cbee467cc8aeb82dc6fdb45a764b2ec55156692a95070b0c41418424300405f070ba05a400641804722b39afe6f5f4d6bd99d7931aee5f5d4b6b995d70bf4917a91aed225ca42b74816a8facd1e366e660c6480c4890bf0bd8215b00275b846b607d6a0dad01759826b203d6202100ea44374786c8d0d5161a2243343864850c50618204053f8087d00cf6011e4013b80070e24c994111a11419c170e42a1c04c2f0885c0f0b41a1602c2b04854070a4081d9c4884c8f0951a1222c2344844870850a1020c1f407fe7eff8f9fe9ebfc3c7f676fe82e14054270983c110741e0e0341b05834090640e0c17),
    (65, 0x2549d0b954032440240044a938152a406480047f089526806478047e06932642e5280c8e008fa11264c054a40191a011f0224c9601918011ec1d0ca24992a0322c023d044992813284225003c9e0190e011d8305c6e018be0116418546d018bc01160180c5d008ae0946362846b4f8d203170022b054e8d09b19d3232a5c64018b601154304c63088c40f180062d004540a9110d1e2123440068b0fd121f21c3c42876830e829d3bc0272e9009c39a3771468dc0199b69016b408cdab010268204019b3f0260c54bd8a17313065ac04b180022d5fc58bf4100aea0200ad6b012d90456b54095ad40254b40a566822a59e52b301142300143208a10b812740c04828113a0502508209d0202263d24a78c1141f2263d04a7881921de233ba089cec921db233b40c88dd109a21e30c385f02101841f3063c60868ac0a8e40a3a5cc70b9021d2da385b010d95d1a2b4086cae0d15904024d4080192420449010c920023247c08c11b1723008608d0b917042c3a4547302161d02a3941090bb11174202e41878a70e14c083c52070a3041a238304682271121a22c3045039cdbf33b6a535748ea95fa72b146d467fa74fa488a28b131020a84868080d00c168142d0185a02d400324c0241139bdbd31b664f56c86a85ea70af469427f26cf9478a08912cfe0a04868080ce0c168142c8185902d3e03248024093),
    (64, 0x233482e6105079c427340366007079c0233382e5f074199a7b2f0203cba060f3581e5c04020f31817fcacfd955f3263d64208138e81b1b0208c720b8d413fe3e7ec7af98e1eb1a0403c6604004e2706c3e08231302e1e04f38b9db0a84e2506c3a11e716bb61408c480b8702506239ec36080f0d0179c50ed8400f0c8300f3881db060273c0ae5811c6ff385f908df7d826f5035e506df7d422f482de406e77c5caf838de870bc6df7b82b7deb03bc409bef3016ebbedb74426ec035d408dd779b6e8045d705ba611baecb6dce03ba40dbaeab6dcd04d9721a6da04dc206b7c11b2e3b4db308b820b6f42365c369b5a076f01b65bf69b5009aedcb55b869b62d16ad9ed28566b44cb68592cd31d9508cd65196c9b259163b20118aa4b0d445ca6cab460f60905d520cc552186a1ae53555a2e7b0442aa88662a8cc35057299aad153d81e1582a02dd3254a28790382ea68560a7eb74c552899e40d0aa9815829eadd2f54a227902c250d4a60a78b74b952881e40a0aa33d5427a27cf2039d0114678a84f04f9dc0d3a76a6cec4c9d4973a4205ce402972082a71814b804052dc0a8ce2509c29f37c0a5b044e9bc9b375326da5cda0296a14266c844d8079ac052d02034d5059a8093480e68814b30a173340854cc02014665a84ca4f9900d3a63a6cc64c9889730c204cc2089820f2fc1834be0597a092ec0e5d04),
    (24, 0xa0e013dbd814fefe9dde92db5a3b52a5cf6428901a8b824568580ca207bcc250f0203de40a8b7e4567d80c920e877d010bddc05a781056ed02d3a080b4e010bdd205a6c1056e802d34080b4c81a1dcc05a60104ee508dc80fb880b4a040bd9c042b66810017b240856c8020287630109d8a11b101f610389d1511a261b404267608139a81b3102)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot26 : Rows := ([(7, 0xdbb9db373346c767d8cc7a60f6c69954b31a945d4f0b297145101e9463b2886e4a8cc8b158f415028238483f0805e0609c080f7d816fa01de4001cccb06825fd02b39396326a8e0f4ebfe916b10ecd98547080cc0fc041b7f81066000d4397b402be4c4dbfc8f6ad0acd1854607e000dbf80c318006814c3a416f3d2d67954c8ca79153f05a5dfb44b4e7f65cc2a29552526a0e2f20c4e390406607df20dbe00c2f0105d000c051833c2fe7759c88b190d4705275fa48b4c87658bea11753e1c9363725c202c03ef706dea08160042a8005c24bd9d95f2126df947b4a85654bea09753d1c934372581f7b036f4050da02150002d0e6fde2ddbb9b776366e96bdaad5b45a767346cc67d92cdb0597523269e63d36c5a5d8749b068f5fd18bda297743ae6845bcfeb59f1672dac65857cacad94d57282a64b53c90a58f9470ba86124fc1c9d81d3702a66014bbfa957c526e6245bb47b728d6d916d7a25aa43b488568906cfa059d3fb327d650f6c79e58c3bb14755c4e6b79c56437ab86d568d6ab9a55533aa465540c6a6985492fa885d500b69b165322ba5a554a4a68c1451427a1e4d42c9673924e4239a045334865c904ad1f9543d2a076528e49d1b9323524466470c48a1790c2d200563e8a479138ea251c446370845f0f8b21d11c361c864280b82415038260484079070ea0c1c414378206c030ca04188042bef),
    (43, 0x14d1628a244f4349a848451900a3a18a68a9451127a184d420028d85089fa014041004ff02113e01a7b804fc060d3d8027d02059e6093c80674004f508073bc0a77004f1060d3a40e75814ea009da109670124df2196c01388212cdc249b6432d41a6d004de0a4b35c926b10cb4009b2109669924d22196603344026a8523992453200265832398a453101a61804c708473008a5f804c206472f08a5d80cba0097c107a4f8ec9e1b9283321c563b004a10c3523c66460c4881790821174024986168fc2b1ec523b89c730f8ae0120830946a118d2211703e2b0046c0a2519846328845b0f8aa0d190023406128c223180422d07c54008c6142227804530401144087445088940d1240227040e8880d12002260303882051000221830e8740d0ec0e1e8143c0087e14361a80437041d0c0361903431008681036168042f041b0a806148042c06190900213020e83e190841a10004230819070020f020c83203060020d830b820150302603844130082e142e078540b0980c01054206c030b804150042600004050a18ff42dfe053fb097f400ffc2b7eef6ddd4d5b3da3652f68857ca89b80d1edba15a034aa665538967291cce209563d2984a3783f0a06e0e0a1b40c318086d000f6598346aee855bcfab39655b28aa6493bb10735b4daac0470b06e0c0bc14138201efd02df803bcc003b91),
    (62, 0x1b771b66e263d2801b942046dd00dc208036f816bda611b601b6b806dc08d7b481b6b006da06d1b0d9f61006c506cdaf4035f826bd70cdae81b5c806bc08cdad4035b8266d6403ac4035a0308d5801ac01006ae02cba882353836a600d56119750836a500d520d934e31e9962d2ac3a44865b806a00c0f9b8173681e6500cea10173601e6400ce60c23378266b02cc6019c4203e6600cd40803340107cbc0397403310301cb80198012963c3eb240b8ec0f1b806400aa58e0fac88063a06a58d0fac800e3300c6c101f1582e2a03c44018c8202e2903c42018c018462c04c500588003170407c460189c100625020f86c070d0061f0603864030e8251c26a18413f0600615089b8080304824abde0b7b00ef3805f808957b822fa025eb02bcc017d82a55ed00be6092af4005ea049578c06f1005e5060b7680eeb005e1061177412ec815d500bbe1002ee0100bb00406e9005d404a373d42e727dcd00ba21016e201dc000b940d26e2845c604b86056fc02e40500b840406de005be04916c91ed8a35b045b5a896a002da0606af40160410057f020f5ec02be8239ad8015cc10056b020f59c02b48200acc0402b10138aba0f57802b0032da68594c0ae959552708a6e014ec316d332ca5e574a8aa93005390acd488b690965202ba3e55478029206)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

def negativePlanPivot27 : Rows := ([(7, 0xdbb9db373346c767d8cc7a60f6c69954b31a945d4f0b297145101e9463b2886e4a8cc8b158f415028238483f0805e0609c080f7d816fa01de4001c8cb06825fd02b39396326a8e0f4ebfe916b10ecd98547080cc0fc041b7f81066000d2397b402be4c4dbfc8f6ad0acd1854607e000dbf80c318006714c3a416f3d2d67954c8ca79153f05a5dfb44b4e7f65cc2a29552526a0e2f20c4e390406607df20dbe00c2f0105d000be51833c2fe7759c88b190d4705275fa48b4c87658bea11753e1c9363725c202c03ef706dea08160042a8005b24bd9d95f2126df947b4a85654bea09753d1c934372581f7b036f4050da02150002c8e6fde0ddbb5b775b66e86bda8d5b41a766b46cb67d90cdb019751b269d63d34c5a5987493068e5fd16bda2577432e6835bcfcb59ed672d2c65757caaad9495727aa64a53c8ea58f5470b286114fc1a9d8193702266004bbf8957c126e5a45ba47b708d6d516d7225a943b468568506cf2059c3fb307d64cf6c71e58b3bb12755c0e6b71c56337ab66d564d6ab1a55433aa26553cc6a6185482fa865d4fcb69a965312ba58554a0a68b9451327a1c4d4289673124e32399e45330865c104ac1f9523d29c76520e49c1b9303524066468c4891790a2d1fc563e0a478138e8251c046368845e0f8b01d118361c064270b82215034260404078070e80c1c014370206b030c804184042b6f),
    (43, 0x14d1628a244f4349a848451900a3818a68a9451127a184d420028d05089fa014001004fe02113e01a7b804fb060d3d8027c82059e6093c80674004f408073bc0a77004f0060d3a40e75814ea009d8109670124df2196c01384212cdc249b6432d41a6d004dd0a4b35c926b10cb4009b0109669924d22196603344026a0523992453200265032398a453101a61804c608473008a5f804c106472f08a5d80cba0097a107a4f8ec9e1b9283321c563b004a00c3523c66460c4881790821174024906168fc2b1ec523b89c730f8ae0120430946a118d2211703e2b0046b0a2519846328845b0f8aa0d190023386128c223180422d07c54008c4142227804520401140087445088940d1240226840e8880d12002258303882051000221030e8740d0ec0e1e8143c0087c14361a80436041d0c0361903431008661036168042e041b0a806148042b06190900212820e83e190841a10004220819070020e820c83203060020d030b820150302603844130082c142e078540b0980c01050206c030b804150042600004040a18ff42dfe053fb097f400ff82b7eef6ddd4d5b3da3652f68857ca89b80d1edba15a034aa665538967291cce209563d2984a3783f0a06e0e0a1b40c318086d000f4598346aee855bcfab39655b28aa6493bb10735b4daac0470b06e0c0bc14138201efd02df803bcc003b11),
    (62, 0x1b771b66e263d2801b902046dd00dc008036f016bda611b601b6b806db08d7b481b6b006d906d1b0d9f61006c406cdaf4035f026bd70cdae81b5c806bb08cdad4035b0266d6403ac403598308d5801abc1006ad02cba882353836a600d54119750836a500d500d934e31e9962d2ac3a44865b8069f0c0f9b8173681e6500ce810173601e6400ce40c23378266b02cc6019c0203e6600cd20803338107cbc0397403308301cb80197c12963c3eb240b8ec0f1b8063f0aa58e0fac88063906a58d0fac800e3300c6a101f1582e2a03c44018c4202e2903c42018bc18462c04c500588003168407c4601898100624020f86c070d0061e0603864030e0251c26a18413f0600614089b8080304024abde0b7b00ef3805f708957b822fa025eb02bcc017d42a55ed00be4092af4005e9049578c06f1005e4060b7680eeb005e0061177412ec815d500bbc1002ed8100bae0406e9005d304a373d42e727dcd00ba01016e201dc000b920d26e2845c604b86056fc02e38500b820406de005bd04916c91ed8a35b045b5a896a002d98606af40160010057e020f5ec02be0239ad8015c810056a020f59c02b40200aca0402b08138aba0f57802af832da68594c0ae959552708a6e014e8316d332ca5e574a8aa93005380acd488b690965202ba3e55478029186)] : List (ℕ × ℕ)).flatMap (fun t => unpackGroups 7 19 t.1 t.2)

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

def negativeRead := fun i => negativeIndex.readAt 4 6 ((fun i => i % 2048) i)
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext0 : pivotContext negativeBasis 4 0 = (0, packWords 0 groupColumns0) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt0 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 0) 0 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 0) 4 4 0 0 2048
    groupColumns0 groupContext0 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext1 : pivotContext negativeBasis 4 1 = (1, packWords 1 groupColumns1) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt1 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 1) 1 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 1) 4 4 1 1 2048
    groupColumns1 groupContext1 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext2 : pivotContext negativeBasis 4 2 = (108, packWords 108 groupColumns2) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt2 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 2) 2 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 2) 4 4 2 108 2048
    groupColumns2 groupContext2 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext3 : pivotContext negativeBasis 4 3 = (151, packWords 151 groupColumns3) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt3 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 3) 3 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 3) 4 4 3 151 2048
    groupColumns3 groupContext3 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext4 : pivotContext negativeBasis 4 4 = (112, packWords 112 groupColumns4) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt4 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 4) 4 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 4) 4 4 4 112 2048
    groupColumns4 groupContext4 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext5 : pivotContext negativeBasis 4 5 = (108, packWords 108 groupColumns5) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt5 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 5) 5 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 5) 4 4 5 108 2048
    groupColumns5 groupContext5 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext6 : pivotContext negativeBasis 4 6 = (133, packWords 133 groupColumns6) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt6 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 6) 6 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 6) 4 4 6 133 2048
    groupColumns6 groupContext6 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext7 : pivotContext negativeBasis 4 7 = (109, packWords 109 groupColumns7) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt7 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 7) 7 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 7) 4 4 7 109 2048
    groupColumns7 groupContext7 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext8 : pivotContext negativeBasis 4 8 = (134, packWords 134 groupColumns8) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt8 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 8) 8 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 8) 4 4 8 134 2048
    groupColumns8 groupContext8 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext9 : pivotContext negativeBasis 4 9 = (144, packWords 144 groupColumns9) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt9 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 9) 9 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 9) 4 4 9 144 2048
    groupColumns9 groupContext9 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext10 : pivotContext negativeBasis 4 10 = (163, packWords 163 groupColumns10) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt10 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 10) 10 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 10) 4 4 10 163 2048
    groupColumns10 groupContext10 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext11 : pivotContext negativeBasis 4 11 = (56, packWords 56 groupColumns11) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt11 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 11) 11 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 11) 4 4 11 56 2048
    groupColumns11 groupContext11 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext12 : pivotContext negativeBasis 4 12 = (141, packWords 141 groupColumns12) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt12 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 12) 12 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 12) 4 4 12 141 2048
    groupColumns12 groupContext12 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext13 : pivotContext negativeBasis 4 13 = (165, packWords 165 groupColumns13) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt13 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 13) 13 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 13) 4 4 13 165 2048
    groupColumns13 groupContext13 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext14 : pivotContext negativeBasis 4 14 = (179, packWords 179 groupColumns14) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt14 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 14) 14 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 14) 4 4 14 179 2048
    groupColumns14 groupContext14 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext15 : pivotContext negativeBasis 4 15 = (126, packWords 126 groupColumns15) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt15 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 15) 15 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 15) 4 4 15 126 2048
    groupColumns15 groupContext15 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext16 : pivotContext negativeBasis 4 16 = (144, packWords 144 groupColumns16) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt16 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 16) 16 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 16) 4 4 16 144 2048
    groupColumns16 groupContext16 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext17 : pivotContext negativeBasis 4 17 = (195, packWords 195 groupColumns17) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt17 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 17) 17 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 17) 4 4 17 195 2048
    groupColumns17 groupContext17 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext18 : pivotContext negativeBasis 4 18 = (112, packWords 112 groupColumns18) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt18 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 18) 18 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 18) 4 4 18 112 2048
    groupColumns18 groupContext18 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext19 : pivotContext negativeBasis 4 19 = (152, packWords 152 groupColumns19) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt19 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 19) 19 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 19) 4 4 19 152 2048
    groupColumns19 groupContext19 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext20 : pivotContext negativeBasis 4 20 = (160, packWords 160 groupColumns20) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt20 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 20) 20 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 20) 4 4 20 160 2048
    groupColumns20 groupContext20 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext21 : pivotContext negativeBasis 4 21 = (174, packWords 174 groupColumns21) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt21 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 21) 21 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 21) 4 4 21 174 2048
    groupColumns21 groupContext21 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext22 : pivotContext negativeBasis 4 22 = (182, packWords 182 groupColumns22) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt22 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 22) 22 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 22) 4 4 22 182 2048
    groupColumns22 groupContext22 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext23 : pivotContext negativeBasis 4 23 = (69, packWords 69 groupColumns23) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt23 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 23) 23 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 23) 4 4 23 69 2048
    groupColumns23 groupContext23 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext24 : pivotContext negativeBasis 4 24 = (137, packWords 137 groupColumns24) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt24 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 24) 24 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 24) 4 4 24 137 2048
    groupColumns24 groupContext24 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext25 : pivotContext negativeBasis 4 25 = (163, packWords 163 groupColumns25) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt25 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 25) 25 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 25) 4 4 25 163 2048
    groupColumns25 groupContext25 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext26 : pivotContext negativeBasis 4 26 = (112, packWords 112 groupColumns26) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt26 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 26) 26 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 26) 4 4 26 112 2048
    groupColumns26 groupContext26 (by decide +kernel) (by decide +kernel)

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupContext27 : pivotContext negativeBasis 4 27 = (112, packWords 112 groupColumns27) :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem groupAt27 : bitClosureAt negativeRead negativeBasis 4 4 (negativePlan 27) 27 = true :=
  @pointClosure_sound negativeRead negativeBasis (negativePlan 27) 4 4 27 112 2048
    groupColumns27 groupContext27 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
theorem negativeChecks (i : ℕ) (h : i < 28) : (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) i = true := by
  have ranges : List.range 28 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide +kernel
  have all : (List.range 28).all (fun x => bitClosureAt negativeRead negativeBasis 4 4 (negativePlan x) x) = true := by
    simp only [ranges, List.all_cons, List.all_nil, groupAt0, groupAt1, groupAt2, groupAt3, groupAt4, groupAt5, groupAt6, groupAt7, groupAt8, groupAt9, groupAt10, groupAt11, groupAt12, groupAt13, groupAt14, groupAt15, groupAt16, groupAt17, groupAt18, groupAt19, groupAt20, groupAt21, groupAt22, groupAt23, groupAt24, groupAt25, groupAt26, groupAt27, Bool.true_and]
  exact List.all_eq_true.mp all i (List.mem_range.mpr h)

theorem negative : ¬ derive (formula (ring 9 20) 0 1) 4 ∅ := by
  rw [← formulaZip_eq]
  apply project_lower _ (negativeBase.map ofCodes) negativeRename 4 (projectionHint_sound negativeProject)
  exact no_derivation_groups negativeBase 4 28 4 4 6 negativeIndex (fun i => i % 2048)
    negativeShape negativeNodup negativeSeed negativeCovered negativePlan negativeChecks

end
end PEqualNP.Outside.L_lib_28453_aux

theorem PEqualNP.Outside.L_lib_28453 :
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
    ¬ Der (Cls (Ring 9 20) 0 1) 4 ∅ := by
  exact PEqualNP.Outside.L_lib_28453_aux.negative
