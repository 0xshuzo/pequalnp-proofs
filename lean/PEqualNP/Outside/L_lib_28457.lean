import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_28457_aux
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


def unpackPlan (lenBits idBits : ℕ) : ℕ → ℕ → Rows
  | 0, _ => []
  | n+1, value =>
    let count := value % (2^lenBits)
    let row := (List.range count).map fun i =>
      (value / 2^(lenBits + idBits*i)) % (2^idBits)
    row :: unpackPlan lenBits idBits n (value / 2^(lenBits + idBits*count))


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


lemma codeFlip_decode (l : ℕ) :
    decodeLit (codeFlip l) = ((decodeLit l).1, !(decodeLit l).2) := by
  cases h : decodeLit l with
  | mk v b =>
    have e : encodeLit (v,b) = l := by rw [← h, encode_decode]
    rw [← e, flip_encode, decode_encode]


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


inductive ResidueTrie where
  | z
  | e (later : ResidueTrie)
  | b (key : ℕ) (take skip : ResidueTrie)

def ResidueTrie.has : ResidueTrie → List ℕ → Bool
  | .z, _ => false
  | .e later, r => r.isEmpty || later.has r
  | .b _ _ skip, [] => skip.has []
  | .b key take skip, x :: r =>
    if x = key then take.has r else skip.has (x :: r)

def edgeCost (a : List ℕ) (l : ℕ) : ℕ := if a.contains l then 0 else 1

def extraCost (a : List ℕ) : List ℕ → ℕ
  | [] => 0
  | l :: ls => edgeCost a l + extraCost a ls

lemma extraCost_length (a b : List ℕ) :
    extraCost a b = (b.filter (fun l => !a.contains l)).length := by
  induction b with
  | nil => rfl
  | cons l ls ih =>
    rw [extraCost, ih, List.filter_cons]
    by_cases h : l ∈ a <;> simp [edgeCost, h, Nat.add_comm]

lemma extraCost_card (a b : List ℕ) (hn : b.Nodup) :
    extraCost a b = (b.toFinset \ a.toFinset).card := by
  have eq : (b.filter (fun l => !a.contains l)).toFinset = b.toFinset \ a.toFinset := by
    ext l
    simp
  rw [← eq, List.toFinset_card_of_nodup (hn.filter _), extraCost_length]

def edgeAllowed (a : List ℕ) (l budget : ℕ) : Bool :=
  !(a.contains (codeFlip l)) && decide (edgeCost a l ≤ budget)

def directWitness (read : ℕ → Option (List ℕ)) (a acc : List ℕ) (i : ℕ) : Bool :=
  match read i with
  | none => false
  | some row => row.all (fun l => a.contains l || acc.contains l)

def trieWalk (read : ℕ → Option (List ℕ)) (a : List ℕ) :
    ResidueTrie → List ℕ → ℕ → List ℕ → Option (List ℕ)
  | .z, _, _, tape => some tape
  | .e later, acc, budget, i :: tape =>
    if directWitness read a acc i then trieWalk read a later acc budget tape else none
  | .e _, _, _, [] => none
  | .b l take skip, acc, budget, tape =>
    match trieWalk read a skip acc budget tape with
    | none => none
    | some tail =>
      if edgeAllowed a l budget then
        trieWalk read a take (l :: acc) (budget - edgeCost a l) tail
      else some tail

lemma directWitness_sound {db : Rows} {read : ℕ → Option (List ℕ)}
    (hRead : ∀ i r, read i = some r → r ∈ db) {a acc : List ℕ} {i : ℕ}
    (h : directWitness read a acc i = true) :
    ∃ r ∈ db, ∀ l ∈ r, l ∈ a ∨ l ∈ acc := by
  cases e : read i with
  | none => simp [directWitness, e] at h
  | some r =>
    have hm : r.all (fun l => a.contains l || acc.contains l) = true := by
      simpa [directWitness, e] using h
    exact ⟨r, hRead i r e, fun l hl => by
      simpa [Bool.or_eq_true_iff, List.contains_iff_mem] using List.all_eq_true.mp hm l hl⟩

lemma trieWalk_sound {db : Rows} {read : ℕ → Option (List ℕ)}
    (hRead : ∀ i r, read i = some r → r ∈ db) {a : List ℕ} {trie : ResidueTrie}
    {acc bs tape result : List ℕ} {budget : ℕ}
    (hasB : trie.has bs = true) (hBudget : extraCost a bs ≤ budget)
    (hClean : ∀ l ∈ bs, codeFlip l ∉ a)
    (check : trieWalk read a trie acc budget tape = some result) :
    ∃ r ∈ db, ∀ l ∈ r, l ∈ a ∨ l ∈ acc ++ bs := by
  induction trie generalizing acc bs tape result budget with
  | z => simp [ResidueTrie.has] at hasB
  | e later ih =>
    cases tape with
    | nil => simp [trieWalk] at check
    | cons i tape =>
      have ok : directWitness read a acc i = true := by
        by_contra h
        simp [trieWalk, h] at check
      have sub : trieWalk read a later acc budget tape = some result := by
        simpa [trieWalk, ok] using check
      cases bs with
      | nil =>
        obtain ⟨r,hr,ha⟩ := directWitness_sound hRead ok
        exact ⟨r,hr,fun l hl => by simpa using ha l hl⟩
      | cons l bs =>
        have m : later.has (l::bs) = true := by simpa [ResidueTrie.has] using hasB
        exact ih m hBudget hClean sub
  | b key take skip iht ihs =>
    cases hSkip : trieWalk read a skip acc budget tape with
    | none => simp [trieWalk, hSkip] at check
    | some tail =>
      cases bs with
      | nil =>
        have m : skip.has [] = true := by simpa only [ResidueTrie.has] using hasB
        exact ihs m hBudget hClean hSkip
      | cons l bs =>
        by_cases e : l = key
        · subst l
          have m : take.has bs = true := by simpa [ResidueTrie.has] using hasB
          have budget' : edgeCost a key + extraCost a bs ≤ budget := by
            simpa only [extraCost] using hBudget
          have ok : edgeAllowed a key budget = true := by
            have b : edgeCost a key ≤ budget := by omega
            have cleanKey := hClean key List.mem_cons_self
            simp [edgeAllowed, b, cleanKey]
          have sub : trieWalk read a take (key::acc) (budget-edgeCost a key) tail = some result := by
            simpa [trieWalk, hSkip, ok] using check
          obtain ⟨r, hr, hSub⟩ := iht m (by omega)
            (fun l hl => hClean l (List.mem_cons_of_mem _ hl)) sub
          exact ⟨r,hr,fun l hl => by
            simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using hSub l hl⟩
        · have m : skip.has (l::bs) = true := by simpa [ResidueTrie.has, e] using hasB
          exact ihs m hBudget hClean hSkip

def trieCheck (read : ℕ → Option (List ℕ)) (w : ℕ) (trie : ResidueTrie)
    (left tape : Rows) : Bool :=
  checkPairs (fun a ids => (trieWalk read a trie [] (w-a.length) ids).isSome) left tape

-- The trie can contain extra rows; every genuine right parent must be represented.
lemma trieClosure_sound {read : ℕ → Option (List ℕ)} {db queue : Rows} {trie : ResidueTrie}
    {w x : ℕ} (hRead : ∀ i r, read i = some r → r ∈ db)
    (hRight : (negRows db x).all trie.has = true)
    (hLeft : trieCheck read w trie (posRows db x) queue = true)
    {A B : List ℕ} (hA : A ∈ db) (hB : B ∈ db) (aN : A.Nodup) (bN : B.Nodup)
    (ap : 2*x ∈ A) (bn : 2*x+1 ∈ B)
    (hc : clean (ofCodes (join x A B))) (hw : (ofCodes (join x A B)).card ≤ w) :
    invariant db (ofCodes (join x A B)) := by
  let a := remove (2*x) A
  let b := remove (2*x+1) B
  have aMem : a ∈ posRows db x := List.mem_map.mpr
    ⟨A, List.mem_filter.mpr ⟨hA, List.contains_iff_mem.mpr ap⟩, rfl⟩
  have bMem : b ∈ negRows db x := List.mem_map.mpr
    ⟨B, List.mem_filter.mpr ⟨hB, List.contains_iff_mem.mpr bn⟩, rfl⟩
  have rightFound := List.all_eq_true.mp hRight b bMem
  obtain ⟨i,hi,hiRead⟩ := List.mem_iff_getElem.mp aMem
  have eq : (posRows db x).getD i [] = a := (List.getD_eq_getElem _ _ hi).trans hiRead
  have ok := checkPairs_at hLeft hi
  rw [eq] at ok
  change (trieWalk read a trie [] (w-a.length) (queue.getD i [])).isSome = true at ok
  have width : (a.toFinset ∪ b.toFinset).card ≤ w := by
    rw [join_card] at hw
    rw [← List.toFinset_append, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact hw
  have disjoint : Disjoint a.toFinset (b.toFinset \ a.toFinset) := by
    rw [Finset.disjoint_left]
    exact fun l ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have union : a.toFinset ∪ (b.toFinset \ a.toFinset) = a.toFinset ∪ b.toFinset := by
    ext l
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim Or.inl (fun h => Or.inr h.1)
    · intro mem
      rcases mem with ha | hb
      · exact Or.inl ha
      · by_cases ha : l ∈ a.toFinset
        · exact Or.inl ha
        · exact Or.inr ⟨hb,ha⟩
  have total := Finset.card_union_of_disjoint disjoint
  have aDistinct : a.Nodup := aN.filter _
  have bDistinct : b.Nodup := bN.filter _
  rw [union, List.toFinset_card_of_nodup aDistinct, ← extraCost_card a b bDistinct] at total
  have budget : extraCost a b ≤ w-a.length := by omega
  have good (l : ℕ) (hl : l ∈ b) (op : codeFlip l ∈ a) : False := by
    have ha : decodeLit (codeFlip l) ∈ ofCodes (join x A B) := by
      rw [← decode_mem, codes_of, List.mem_toFinset]
      exact List.mem_dedup.mpr (List.mem_append_left _ op)
    have hb : decodeLit l ∈ ofCodes (join x A B) := by
      rw [← decode_mem, codes_of, List.mem_toFinset]
      exact List.mem_dedup.mpr (List.mem_append_right _ hl)
    rw [codeFlip_decode] at ha
    cases e : (decodeLit l).2
    · exact hc ⟨(decodeLit l).1, by simpa [e] using ha, by
        rw [← Prod.eta (decodeLit l), e] at hb; exact hb⟩
    · exact hc ⟨(decodeLit l).1, by
        rw [← Prod.eta (decodeLit l), e] at hb; exact hb, by simpa [e] using ha⟩
  cases run : trieWalk read a trie [] (w-a.length) (queue.getD i []) with
  | none => rw [run] at ok <;> cases ok
  | some leftOver =>
    obtain ⟨r,hr,sub⟩ := trieWalk_sound hRead rightFound budget good run
    refine ⟨r,hr,?_⟩
    rw [codes_of]
    intro l hl
    have hv := sub l (List.mem_toFinset.mp hl)
    simpa [join, List.mem_dedup, List.mem_toFinset, List.mem_append, a, b] using hv

theorem no_derivation_trie (F : Rows) (w n maxLen : ℕ) (data : RowIndex)
    (hShape : basisShape data.rows n maxLen = true)
    (hNodup : data.rows.all (fun r => decide r.Nodup) = true)
    (hints : Array ℕ) (hBase : baseHintsCheck F data.get hints = true)
    (T : ℕ → ResidueTrie) (P : ℕ → Rows)
    (hRight : ∀ x < n, (negRows data.rows x).all (T x).has = true)
    (hLeft : ∀ x < n, trieCheck data.get w (T x) (posRows data.rows x) (P x) = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  have hn (r : List ℕ) (hr : r ∈ data.rows) : r.Nodup :=
    of_decide_eq_true (List.all_eq_true.mp hNodup r hr)
  apply no_derivation_of F w n maxLen data.rows hShape hn (baseHints_sound data.sound hBase)
  intro x hx A B ha hb aN bN _ _ ap bn cl wd
  exact trieClosure_sound data.sound (hRight x hx) (hLeft x hx) ha hb aN bN ap bn cl wd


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
  58, 58, 58, 58, 58, 58, 58, 58,
  3, 58, 7, 58, 58, 58, 9, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 16, 58,
  19, 58, 22, 58, 11, 58, 12, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 27, 58, 28, 21,
  33, 24, 37, 58, 40, 15, 43, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart1 : List ℕ := [
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 45, 58, 46, 30, 49, 34,
  51, 39, 55, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 52,
  58, 56, 58, 58, 58, 58, 58, 58,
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
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 4, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 2, 58,
  6, 58, 58, 58, 8, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58
]

set_option maxRecDepth 12000 in
def negativeImagePart3 : List ℕ := [
  58, 58, 58, 58, 14, 58, 18, 58,
  20, 58, 13, 58, 10, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 29, 58, 26, 23, 32, 25,
  36, 58, 38, 17, 42, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  47, 58, 44, 31, 48, 35, 50, 41,
  54, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 53, 58, 57
]

set_option maxRecDepth 12000 in
def negativeImagePart4 : List ℕ := [
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58, 58, 58,
  58, 58, 58, 58, 58, 58
]

def negativeImage : List ℕ := negativeImagePart0 ++ negativeImagePart1 ++ negativeImagePart2 ++ negativeImagePart3 ++ negativeImagePart4

def negativeRename (v : ℕ) : ℕ := (0x37bdef7bdef7bdef5adef7bdef7bdef7bdef7bdef7bd6b7bdef7bdef7bdef7bdef7bdef5adef7bdef7bdef7bdef7bdef7bd6b7bdef7bdef39ce739ce739ce738bdab49ca598c6318c6318c6307b9cd62d494c4a5294a5294a5294a422107398c50000000000000052908318c62100000000000000014a5294a528420 / 2^(5*v)) % 2^5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem negativeProject : projectionHintCheck (negativeBase.map ofCodes) negativeRename
    (formulaZip (ring 9 22) 0 1) negativeImage = true := by decide +kernel

def negativeRows0 : RowIndex := .block [[0], [3], [4,10], [5,11], [52,55], [53,54], [4,7,13], [4,7,34], [4,8,29], [4,12,34], [4,30,33], [5,6,12], [5,6,35], [5,9,28], [5,13,35], [5,31,32]]

def negativeRows1 : RowIndex := .block [[6,9,17], [6,9,25], [6,9,27], [6,10,12], [6,10,35], [6,12,34], [6,17,24], [6,17,26], [6,25,26], [7,8,16], [7,8,24], [7,8,26], [7,11,13], [7,11,34], [7,13,35], [7,16,25]]

def negativeRows2 : RowIndex := .block [[7,16,27], [7,24,27], [8,11,29], [8,17,24], [8,17,26], [8,25,26], [9,10,28], [9,16,25], [9,16,27], [9,24,27], [10,13,35], [10,31,32], [11,12,34], [11,30,33], [12,15,19], [13,14,18]]

def negativeRows3 : RowIndex := .block [[14,17,21], [14,17,23], [14,21,22], [15,16,20], [15,16,22], [15,20,23], [16,21,22], [16,25,26], [17,20,23], [17,24,27], [18,21,37], [18,32,35], [18,33,50], [18,35,50], [19,20,36], [19,32,51]]

def negativeRows4 : RowIndex := .block [[19,33,34], [19,34,51], [20,39,40], [21,38,41], [22,25,41], [23,24,40], [24,43,44], [25,42,45], [26,29,45], [27,28,44], [28,31,47], [28,31,49], [28,47,48], [29,30,46], [29,30,48], [29,46,49]]

def negativeRows5 : RowIndex := .block [[30,47,48], [31,46,49], [32,35,51], [33,34,50], [36,39,49], [36,39,51], [36,39,53], [36,39,55], [36,48,51], [36,49,52], [36,49,54], [36,51,52], [36,51,54], [37,38,48], [37,38,50], [37,38,52]]

def negativeRows6 : RowIndex := .block [[37,38,54], [37,48,53], [37,48,55], [37,49,50], [37,50,53], [37,50,55], [38,48,51], [38,49,52], [38,49,54], [38,51,52], [38,51,54], [39,48,53], [39,48,55], [39,49,50], [39,50,53], [39,50,55]]

def negativeRows7 : RowIndex := .block [[40,43,53], [40,43,55], [41,42,52], [41,42,54], [44,47,53], [44,47,55], [45,46,52], [45,46,54], [48,51,53], [48,51,55], [49,50,52], [49,50,54], [4,6,17,29], [4,6,17,42], [4,6,17,44], [4,6,25,29]]

def negativeRows8 : RowIndex := .block [[4,6,25,42], [4,6,25,44], [4,6,27,29], [4,6,27,44], [4,6,29,43], [4,6,29,45], [4,6,43,44], [4,7,8,42], [4,7,8,44], [4,7,15,19], [4,7,15,30], [4,7,15,32], [4,7,15,50], [4,7,18,30], [4,7,18,32], [4,7,18,50]]

def negativeRows9 : RowIndex := .block [[4,7,30,51], [4,7,32,51], [4,8,17,42], [4,8,17,44], [4,8,25,42], [4,8,25,44], [4,8,27,44], [4,8,31,47], [4,8,31,49], [4,8,33,47], [4,8,33,49], [4,8,43,44], [4,8,47,48], [4,9,13,17], [4,9,13,25], [4,9,13,27]]

def negativeRows10 : RowIndex := .block [[4,9,17,34], [4,9,25,34], [4,9,27,34], [4,12,15,30], [4,12,15,32], [4,12,15,50], [4,12,18,30], [4,12,18,32], [4,12,18,50], [4,12,30,51], [4,12,32,51], [4,13,17,24], [4,13,17,26], [4,13,17,29], [4,13,17,42], [4,13,17,44]]

def negativeRows11 : RowIndex := .block [[4,13,25,26], [4,13,25,29], [4,13,25,42], [4,13,25,44], [4,13,27,29], [4,13,27,44], [4,13,29,43], [4,13,29,45], [4,13,43,44], [4,14,18,30], [4,14,18,32], [4,14,18,34], [4,14,18,50], [4,14,30,51], [4,14,32,51], [4,14,33,34]]

def negativeRows12 : RowIndex := .block [[4,14,34,51], [4,16,25,29], [4,16,25,42], [4,16,25,44], [4,16,27,29], [4,16,27,44], [4,16,29,43], [4,16,29,45], [4,16,43,44], [4,17,24,34], [4,17,26,34], [4,17,29,34], [4,17,34,42], [4,17,34,44], [4,18,30,35], [4,19,30,51]]

def negativeRows13 : RowIndex := .block [[4,24,27,29], [4,24,27,44], [4,24,29,43], [4,24,29,45], [4,25,26,34], [4,25,29,34], [4,25,34,42], [4,25,34,44], [4,27,29,34], [4,27,34,44], [4,28,33,47], [4,28,33,49], [4,29,34,43], [4,29,34,45], [4,29,42,45], [4,30,35,51]]

def negativeRows14 : RowIndex := .block [[4,33,46,49], [4,34,43,44], [5,6,9,43], [5,6,9,45], [5,6,14,18], [5,6,14,31], [5,6,14,33], [5,6,14,51], [5,6,19,31], [5,6,19,33], [5,6,19,51], [5,6,31,50], [5,6,33,50], [5,7,16,28], [5,7,16,43], [5,7,16,45]]

def negativeRows15 : RowIndex := .block [[5,7,24,28], [5,7,24,43], [5,7,24,45], [5,7,26,28], [5,7,26,45], [5,7,28,42], [5,7,28,44], [5,7,42,45], [5,8,12,16], [5,8,12,24], [5,8,12,26], [5,8,16,35], [5,8,24,35], [5,8,26,35], [5,9,16,43], [5,9,16,45]]

def negativeRows16 : RowIndex := .block [[5,9,24,43], [5,9,24,45], [5,9,26,45], [5,9,30,46], [5,9,30,48], [5,9,32,46], [5,9,32,48], [5,9,42,45], [5,9,46,49], [5,12,16,25], [5,12,16,27], [5,12,16,28], [5,12,16,43], [5,12,16,45], [5,12,24,27], [5,12,24,28]]

def negativeRows17 : RowIndex := .block [[5,12,24,43], [5,12,24,45], [5,12,26,28], [5,12,26,45], [5,12,28,42], [5,12,28,44], [5,12,42,45], [5,13,14,31], [5,13,14,33], [5,13,14,51], [5,13,19,31], [5,13,19,33], [5,13,19,51], [5,13,31,50], [5,13,33,50], [5,15,19,31]]

def negativeRows18 : RowIndex := .block [[5,15,19,33], [5,15,19,35], [5,15,19,51], [5,15,31,50], [5,15,32,35], [5,15,33,50], [5,15,35,50], [5,16,25,35], [5,16,27,35], [5,16,28,35], [5,16,35,43], [5,16,35,45], [5,17,24,28], [5,17,24,43], [5,17,24,45], [5,17,26,28]]

def negativeRows19 : RowIndex := .block [[5,17,26,45], [5,17,28,42], [5,17,28,44], [5,17,42,45], [5,18,31,50], [5,19,31,34], [5,24,27,35], [5,24,28,35], [5,24,35,43], [5,24,35,45], [5,25,26,28], [5,25,26,45], [5,25,28,42], [5,25,28,44], [5,26,28,35], [5,26,35,45]]

def negativeRows20 : RowIndex := .block [[5,28,35,42], [5,28,35,44], [5,28,43,44], [5,29,32,46], [5,29,32,48], [5,31,34,50], [5,32,47,48], [5,35,42,45], [6,8,12,29], [6,8,29,35], [6,9,10,43], [6,9,10,45], [6,9,15,20], [6,9,15,22], [6,9,15,38], [6,9,15,40]]

def negativeRows21 : RowIndex := .block [[6,9,21,22], [6,9,21,38], [6,9,21,40], [6,9,23,40], [6,9,29,43], [6,9,29,45], [6,9,39,40], [6,9,43,44], [6,10,14,18], [6,10,14,31], [6,10,14,33], [6,10,14,51], [6,10,19,31], [6,10,19,33], [6,10,19,51], [6,10,31,50]]

def negativeRows22 : RowIndex := .block [[6,10,33,50], [6,11,17,29], [6,11,17,42], [6,11,17,44], [6,11,25,29], [6,11,25,42], [6,11,25,44], [6,11,27,29], [6,11,27,44], [6,11,29,43], [6,11,29,45], [6,11,43,44], [6,12,15,30], [6,12,15,32], [6,12,15,50], [6,12,17,29]]

def negativeRows23 : RowIndex := .block [[6,12,17,42], [6,12,17,44], [6,12,18,30], [6,12,18,32], [6,12,18,50], [6,12,25,29], [6,12,25,42], [6,12,25,44], [6,12,27,29], [6,12,27,44], [6,12,29,43], [6,12,29,45], [6,12,30,33], [6,12,30,51], [6,12,32,51], [6,12,43,44]]

def negativeRows24 : RowIndex := .block [[6,14,17,39], [6,14,17,41], [6,14,18,30], [6,14,18,32], [6,14,18,34], [6,14,18,50], [6,14,30,33], [6,14,30,51], [6,14,32,51], [6,14,33,34], [6,14,34,51], [6,15,20,24], [6,15,20,26], [6,15,20,39], [6,15,20,41], [6,15,22,24]]

def negativeRows25 : RowIndex := .block [[6,15,22,26], [6,15,22,41], [6,15,24,38], [6,15,24,40], [6,15,26,38], [6,15,26,40], [6,15,38,41], [6,17,20,39], [6,17,20,41], [6,17,22,41], [6,17,28,42], [6,17,28,44], [6,17,29,35], [6,17,35,42], [6,17,35,44], [6,17,38,41]]

def negativeRows26 : RowIndex := .block [[6,17,42,45], [6,18,30,35], [6,19,30,33], [6,19,30,51], [6,21,22,24], [6,21,22,26], [6,21,22,41], [6,21,24,38], [6,21,24,40], [6,21,26,38], [6,21,26,40], [6,23,26,40], [6,24,39,40], [6,25,28,42], [6,25,28,44], [6,25,29,35]]

def negativeRows27 : RowIndex := .block [[6,25,35,42], [6,25,35,44], [6,26,29,43], [6,26,39,40], [6,26,43,44], [6,27,29,35], [6,27,35,44], [6,28,43,44], [6,29,35,43], [6,29,35,45], [6,30,33,35], [6,30,33,50], [6,30,35,51], [6,35,43,44], [7,8,11,42], [7,8,11,44]]

def negativeRows28 : RowIndex := .block [[7,8,14,21], [7,8,14,23], [7,8,14,39], [7,8,14,41], [7,8,20,23], [7,8,20,39], [7,8,20,41], [7,8,22,41], [7,8,28,42], [7,8,28,44], [7,8,38,41], [7,8,42,45], [7,9,13,28], [7,9,28,34], [7,10,16,28], [7,10,16,43]]

def negativeRows29 : RowIndex := .block [[7,10,16,45], [7,10,24,28], [7,10,24,43], [7,10,24,45], [7,10,26,28], [7,10,26,45], [7,10,28,42], [7,10,28,44], [7,10,42,45], [7,11,15,19], [7,11,15,30], [7,11,15,32], [7,11,15,50], [7,11,18,30], [7,11,18,32], [7,11,18,50]]

def negativeRows30 : RowIndex := .block [[7,11,30,51], [7,11,32,51], [7,13,14,31], [7,13,14,33], [7,13,14,51], [7,13,16,28], [7,13,16,43], [7,13,16,45], [7,13,19,31], [7,13,19,33], [7,13,19,51], [7,13,24,28], [7,13,24,43], [7,13,24,45], [7,13,26,28], [7,13,26,45]]

def negativeRows31 : RowIndex := .block [[7,13,28,42], [7,13,28,44], [7,13,31,32], [7,13,31,50], [7,13,33,50], [7,13,42,45], [7,14,21,25], [7,14,21,27], [7,14,21,38], [7,14,21,40], [7,14,23,25], [7,14,23,27], [7,14,23,40], [7,14,25,39], [7,14,25,41], [7,14,27,39]]

def negativeRows32 : RowIndex := .block [[7,14,27,41], [7,14,39,40], [7,15,16,38], [7,15,16,40], [7,15,19,31], [7,15,19,33], [7,15,19,35], [7,15,19,51], [7,15,31,32], [7,15,31,50], [7,15,32,35], [7,15,33,50], [7,15,35,50], [7,16,21,38], [7,16,21,40], [7,16,23,40]]

def negativeRows33 : RowIndex := .block [[7,16,28,34], [7,16,29,43], [7,16,29,45], [7,16,34,43], [7,16,34,45], [7,16,39,40], [7,16,43,44], [7,18,31,32], [7,18,31,50], [7,19,31,34], [7,20,23,25], [7,20,23,27], [7,20,23,40], [7,20,25,39], [7,20,25,41], [7,20,27,39]]

def negativeRows34 : RowIndex := .block [[7,20,27,41], [7,22,27,41], [7,24,28,34], [7,24,29,43], [7,24,29,45], [7,24,34,43], [7,24,34,45], [7,25,38,41], [7,26,28,34], [7,26,34,45], [7,27,28,42], [7,27,38,41], [7,27,42,45], [7,28,34,42], [7,28,34,44], [7,29,42,45]]

def negativeRows35 : RowIndex := .block [[7,31,32,34], [7,31,32,51], [7,31,34,50], [7,34,42,45], [8,10,12,16], [8,10,12,24], [8,10,12,26], [8,10,16,35], [8,10,24,35], [8,10,26,35], [8,11,17,42], [8,11,17,44], [8,11,25,42], [8,11,25,44], [8,11,27,44], [8,11,31,47]]

def negativeRows36 : RowIndex := .block [[8,11,31,49], [8,11,33,47], [8,11,33,49], [8,11,43,44], [8,11,47,48], [8,12,16,29], [8,12,16,34], [8,12,24,29], [8,12,24,34], [8,12,26,29], [8,12,26,34], [8,13,29,35], [8,14,17,39], [8,14,17,41], [8,15,20,24], [8,15,20,26]]

def negativeRows37 : RowIndex := .block [[8,15,20,39], [8,15,20,41], [8,15,22,24], [8,15,22,26], [8,15,22,41], [8,15,24,38], [8,15,24,40], [8,15,26,38], [8,15,26,40], [8,15,38,41], [8,16,29,35], [8,17,20,39], [8,17,20,41], [8,17,22,41], [8,17,28,42], [8,17,28,44]]

def negativeRows38 : RowIndex := .block [[8,17,38,41], [8,17,42,45], [8,21,22,24], [8,21,22,26], [8,21,22,41], [8,21,24,38], [8,21,24,40], [8,21,26,38], [8,21,26,40], [8,23,26,40], [8,24,29,35], [8,24,39,40], [8,25,28,42], [8,25,28,44], [8,26,29,35], [8,26,29,43]]

def negativeRows39 : RowIndex := .block [[8,26,39,40], [8,26,43,44], [8,28,43,44], [8,29,31,32], [8,29,32,46], [8,29,32,48], [8,31,32,47], [8,31,32,49], [8,32,47,48], [9,10,16,43], [9,10,16,45], [9,10,24,43], [9,10,24,45], [9,10,26,45], [9,10,30,46], [9,10,30,48]]

def negativeRows40 : RowIndex := .block [[9,10,32,46], [9,10,32,48], [9,10,42,45], [9,10,46,49], [9,11,13,17], [9,11,13,25], [9,11,13,27], [9,11,17,34], [9,11,25,34], [9,11,27,34], [9,12,28,34], [9,13,17,28], [9,13,17,35], [9,13,25,28], [9,13,25,35], [9,13,27,28]]

def negativeRows41 : RowIndex := .block [[9,13,27,35], [9,14,21,25], [9,14,21,27], [9,14,21,38], [9,14,21,40], [9,14,23,25], [9,14,23,27], [9,14,23,40], [9,14,25,39], [9,14,25,41], [9,14,27,39], [9,14,27,41], [9,14,39,40], [9,15,16,38], [9,15,16,40], [9,16,21,38]]

def negativeRows42 : RowIndex := .block [[9,16,21,40], [9,16,23,40], [9,16,29,43], [9,16,29,45], [9,16,39,40], [9,16,43,44], [9,17,28,34], [9,20,23,25], [9,20,23,27], [9,20,23,40], [9,20,25,39], [9,20,25,41], [9,20,27,39], [9,20,27,41], [9,22,27,41], [9,24,29,43]]

def negativeRows43 : RowIndex := .block [[9,24,29,45], [9,25,28,34], [9,25,38,41], [9,27,28,34], [9,27,28,42], [9,27,38,41], [9,27,42,45], [9,28,30,33], [9,28,33,47], [9,28,33,49], [9,29,42,45], [9,30,33,46], [9,30,33,48], [9,33,46,49], [10,12,16,25], [10,12,16,27]]

def negativeRows44 : RowIndex := .block [[10,12,16,28], [10,12,16,43], [10,12,16,45], [10,12,24,27], [10,12,24,28], [10,12,24,43], [10,12,24,45], [10,12,26,28], [10,12,26,45], [10,12,28,42], [10,12,28,44], [10,12,42,45], [10,13,14,31], [10,13,14,33], [10,13,14,51], [10,13,19,31]]

def negativeRows45 : RowIndex := .block [[10,13,19,33], [10,13,19,51], [10,13,31,50], [10,13,33,50], [10,15,19,31], [10,15,19,33], [10,15,19,35], [10,15,19,51], [10,15,31,50], [10,15,32,35], [10,15,33,50], [10,15,35,50], [10,16,25,35], [10,16,27,35], [10,16,28,35], [10,16,35,43]]

def negativeRows46 : RowIndex := .block [[10,16,35,45], [10,17,24,28], [10,17,24,43], [10,17,24,45], [10,17,26,28], [10,17,26,45], [10,17,28,42], [10,17,28,44], [10,17,42,45], [10,18,31,50], [10,19,31,34], [10,24,27,35], [10,24,28,35], [10,24,35,43], [10,24,35,45], [10,25,26,28]]

def negativeRows47 : RowIndex := .block [[10,25,26,45], [10,25,28,42], [10,25,28,44], [10,26,28,35], [10,26,35,45], [10,28,35,42], [10,28,35,44], [10,28,43,44], [10,29,32,46], [10,29,32,48], [10,31,34,50], [10,32,47,48], [10,35,42,45], [11,12,15,30], [11,12,15,32], [11,12,15,50]]

def negativeRows48 : RowIndex := .block [[11,12,18,30], [11,12,18,32], [11,12,18,50], [11,12,30,51], [11,12,32,51], [11,13,17,24], [11,13,17,26], [11,13,17,29], [11,13,17,42], [11,13,17,44], [11,13,25,26], [11,13,25,29], [11,13,25,42], [11,13,25,44], [11,13,27,29], [11,13,27,44]]

def negativeRows49 : RowIndex := .block [[11,13,29,43], [11,13,29,45], [11,13,43,44], [11,14,18,30], [11,14,18,32], [11,14,18,34], [11,14,18,50], [11,14,30,51], [11,14,32,51], [11,14,33,34], [11,14,34,51], [11,16,25,29], [11,16,25,42], [11,16,25,44], [11,16,27,29], [11,16,27,44]]

def negativeRows50 : RowIndex := .block [[11,16,29,43], [11,16,29,45], [11,16,43,44], [11,17,24,34], [11,17,26,34], [11,17,29,34], [11,17,34,42], [11,17,34,44], [11,18,30,35], [11,19,30,51], [11,24,27,29], [11,24,27,44], [11,24,29,43], [11,24,29,45], [11,25,26,34], [11,25,29,34]]

def negativeRows51 : RowIndex := .block [[11,25,34,42], [11,25,34,44], [11,27,29,34], [11,27,34,44], [11,28,33,47], [11,28,33,49], [11,29,34,43], [11,29,34,45], [11,29,42,45], [11,30,35,51], [11,33,46,49], [11,34,43,44], [12,15,16,37], [12,15,21,37], [12,15,23,37], [12,15,31,32]]

def negativeRows52 : RowIndex := .block [[12,15,31,50], [12,15,32,35], [12,15,33,50], [12,15,35,50], [12,16,25,29], [12,16,25,34], [12,16,25,42], [12,16,25,44], [12,16,27,29], [12,16,27,34], [12,16,27,44], [12,16,28,34], [12,16,29,43], [12,16,29,45], [12,16,34,43], [12,16,34,45]]

def negativeRows53 : RowIndex := .block [[12,16,43,44], [12,17,19,21], [12,17,19,23], [12,17,19,36], [12,17,21,37], [12,17,23,37], [12,18,31,32], [12,18,31,50], [12,19,21,22], [12,19,22,36], [12,19,31,34], [12,21,22,37], [12,24,27,29], [12,24,27,34], [12,24,27,44], [12,24,28,34]]

def negativeRows54 : RowIndex := .block [[12,24,29,43], [12,24,29,45], [12,24,34,43], [12,24,34,45], [12,26,28,34], [12,26,34,45], [12,28,34,42], [12,28,34,44], [12,29,42,45], [12,31,32,34], [12,31,32,51], [12,31,34,50], [12,34,42,45], [13,14,17,36], [13,14,20,36], [13,14,22,36]]

def negativeRows55 : RowIndex := .block [[13,14,30,33], [13,14,30,51], [13,14,32,51], [13,14,33,34], [13,14,34,51], [13,16,18,20], [13,16,18,22], [13,16,18,37], [13,16,20,36], [13,16,22,36], [13,17,24,28], [13,17,24,35], [13,17,24,43], [13,17,24,45], [13,17,26,28], [13,17,26,35]]

def negativeRows56 : RowIndex := .block [[13,17,26,45], [13,17,28,42], [13,17,28,44], [13,17,29,35], [13,17,35,42], [13,17,35,44], [13,17,42,45], [13,18,20,23], [13,18,23,37], [13,18,30,35], [13,19,30,33], [13,19,30,51], [13,20,23,36], [13,25,26,28], [13,25,26,35], [13,25,26,45]]

def negativeRows57 : RowIndex := .block [[13,25,28,42], [13,25,28,44], [13,25,29,35], [13,25,35,42], [13,25,35,44], [13,27,29,35], [13,27,35,44], [13,28,43,44], [13,29,35,43], [13,29,35,45], [13,30,33,35], [13,30,33,50], [13,30,35,51], [13,35,43,44], [14,17,19,36], [14,17,25,39]]

def negativeRows58 : RowIndex := .block [[14,17,25,41], [14,17,27,39], [14,17,27,41], [14,17,39,40], [14,18,31,32], [14,18,31,50], [14,19,22,36], [14,21,24,38], [14,21,24,40], [14,21,25,26], [14,21,26,38], [14,21,26,40], [14,22,25,39], [14,22,39,40], [14,23,25,26], [14,23,26,40]]

def negativeRows59 : RowIndex := .block [[14,24,39,40], [14,25,26,39], [14,25,26,41], [14,26,39,40], [14,31,32,51], [15,16,18,37], [15,16,24,38], [15,16,24,40], [15,16,26,38], [15,16,26,40], [15,16,38,41], [15,18,23,37], [15,19,30,33], [15,19,30,51], [15,20,24,27], [15,20,25,39]]

def negativeRows60 : RowIndex := .block [[15,20,25,41], [15,20,27,39], [15,20,27,41], [15,22,24,27], [15,22,27,41], [15,23,24,38], [15,23,38,41], [15,24,27,38], [15,24,27,40], [15,25,38,41], [15,27,38,41], [15,30,33,50], [16,19,22,36], [16,21,24,38], [16,21,24,40], [16,21,26,38]]

def negativeRows61 : RowIndex := .block [[16,21,26,40], [16,22,25,39], [16,22,39,40], [16,23,26,40], [16,24,39,40], [16,25,28,42], [16,25,28,44], [16,25,29,35], [16,25,35,42], [16,25,35,44], [16,26,29,43], [16,26,39,40], [16,26,43,44], [16,27,29,35], [16,27,35,44], [16,28,43,44]]

def negativeRows62 : RowIndex := .block [[16,29,35,43], [16,29,35,45], [16,35,43,44], [17,18,23,37], [17,20,25,39], [17,20,25,41], [17,20,27,39], [17,20,27,41], [17,22,27,41], [17,23,24,38], [17,23,38,41], [17,24,28,34], [17,24,29,43], [17,24,29,45], [17,24,34,43], [17,24,34,45]]

def negativeRows63 : RowIndex := .block [[17,25,38,41], [17,26,28,34], [17,26,34,45], [17,27,28,42], [17,27,38,41], [17,27,42,45], [17,28,34,42], [17,28,34,44], [17,29,42,45], [17,34,42,45], [18,21,33,39], [18,21,33,41], [18,21,33,43], [18,21,33,48], [18,21,33,52], [18,21,33,54]]

def negativeRows64 : RowIndex := .block [[18,21,35,39], [18,21,35,41], [18,21,35,43], [18,21,35,48], [18,21,35,52], [18,21,35,54], [18,21,39,49], [18,21,39,51], [18,21,39,53], [18,21,39,55], [18,21,41,42], [18,21,41,49], [18,21,41,51], [18,21,41,53], [18,21,41,55], [18,21,43,49]]

def negativeRows65 : RowIndex := .block [[18,21,43,51], [18,21,43,53], [18,21,43,55], [18,21,48,51], [18,21,49,52], [18,21,49,54], [18,21,51,52], [18,21,51,54], [18,33,36,39], [18,33,36,48], [18,33,36,52], [18,33,36,54], [18,33,38,48], [18,33,38,52], [18,33,38,54], [18,33,39,40]]

def negativeRows66 : RowIndex := .block [[18,33,40,43], [18,33,40,48], [18,33,40,52], [18,33,40,54], [18,33,42,48], [18,33,42,52], [18,33,42,54], [18,33,48,53], [18,33,48,55], [18,35,36,39], [18,35,36,48], [18,35,36,52], [18,35,36,54], [18,35,38,48], [18,35,38,52], [18,35,38,54]]

def negativeRows67 : RowIndex := .block [[18,35,39,40], [18,35,40,43], [18,35,40,48], [18,35,40,52], [18,35,40,54], [18,35,42,48], [18,35,42,52], [18,35,42,54], [18,35,48,53], [18,35,48,55], [18,37,39,40], [18,37,40,43], [18,37,40,48], [18,37,40,50], [18,37,40,52], [18,37,40,54]]

def negativeRows68 : RowIndex := .block [[18,37,42,48], [18,37,42,50], [18,37,42,52], [18,37,42,54], [18,39,40,49], [18,39,40,51], [18,39,40,53], [18,39,40,55], [18,40,43,49], [18,40,43,51], [18,40,48,51], [18,40,49,52], [18,40,49,54], [18,40,51,52], [18,40,51,54], [18,42,48,51]]

def negativeRows69 : RowIndex := .block [[18,42,49,52], [18,42,49,54], [18,42,51,52], [18,42,51,54], [19,20,32,38], [19,20,32,40], [19,20,32,42], [19,20,32,49], [19,20,32,53], [19,20,32,55], [19,20,34,38], [19,20,34,40], [19,20,34,42], [19,20,34,49], [19,20,34,53], [19,20,34,55]]

def negativeRows70 : RowIndex := .block [[19,20,38,48], [19,20,38,50], [19,20,38,52], [19,20,38,54], [19,20,40,43], [19,20,40,48], [19,20,40,50], [19,20,40,52], [19,20,40,54], [19,20,42,48], [19,20,42,50], [19,20,42,52], [19,20,42,54], [19,20,48,53], [19,20,48,55], [19,20,49,50]]

def negativeRows71 : RowIndex := .block [[19,20,50,53], [19,20,50,55], [19,32,37,38], [19,32,37,49], [19,32,37,53], [19,32,37,55], [19,32,38,41], [19,32,39,49], [19,32,39,53], [19,32,39,55], [19,32,41,42], [19,32,41,49], [19,32,41,53], [19,32,41,55], [19,32,43,49], [19,32,43,53]]

def negativeRows72 : RowIndex := .block [[19,32,43,55], [19,32,49,52], [19,32,49,54], [19,34,37,38], [19,34,37,49], [19,34,37,53], [19,34,37,55], [19,34,38,41], [19,34,39,49], [19,34,39,53], [19,34,39,55], [19,34,41,42], [19,34,41,49], [19,34,41,53], [19,34,41,55], [19,34,43,49]]

def negativeRows73 : RowIndex := .block [[19,34,43,53], [19,34,43,55], [19,34,49,52], [19,34,49,54], [19,36,38,41], [19,36,41,42], [19,36,41,49], [19,36,41,51], [19,36,41,53], [19,36,41,55], [19,36,43,49], [19,36,43,51], [19,36,43,53], [19,36,43,55], [19,38,41,48], [19,38,41,50]]

def negativeRows74 : RowIndex := .block [[19,38,41,52], [19,38,41,54], [19,41,42,48], [19,41,42,50], [19,41,48,53], [19,41,48,55], [19,41,49,50], [19,41,50,53], [19,41,50,55], [19,43,48,53], [19,43,48,55], [19,43,49,50], [19,43,50,53], [19,43,50,55], [20,22,25,39], [20,23,25,26]]

def negativeRows75 : RowIndex := .block [[20,23,26,40], [20,25,26,39], [20,25,26,41], [20,32,35,36], [20,32,35,38], [20,32,35,40], [20,32,35,42], [20,32,35,49], [20,32,35,53], [20,32,35,55], [20,33,36,39], [20,33,36,48], [20,33,36,50], [20,33,36,52], [20,33,36,54], [20,33,38,48]]

def negativeRows76 : RowIndex := .block [[20,33,38,50], [20,33,38,52], [20,33,38,54], [20,33,40,43], [20,33,40,48], [20,33,40,50], [20,33,40,52], [20,33,40,54], [20,33,42,48], [20,33,42,50], [20,33,42,52], [20,33,42,54], [20,33,48,53], [20,33,48,55], [20,33,49,50], [20,33,50,53]]

def negativeRows77 : RowIndex := .block [[20,33,50,55], [20,35,36,39], [20,35,36,48], [20,35,36,50], [20,35,36,52], [20,35,36,54], [20,35,38,48], [20,35,38,50], [20,35,38,52], [20,35,38,54], [20,35,40,43], [20,35,40,48], [20,35,40,50], [20,35,40,52], [20,35,40,54], [20,35,42,48]]

def negativeRows78 : RowIndex := .block [[20,35,42,50], [20,35,42,52], [20,35,42,54], [20,35,48,53], [20,35,48,55], [20,35,49,50], [20,35,50,53], [20,35,50,55], [20,36,39,42], [20,37,40,43], [20,37,40,48], [20,37,40,50], [20,37,40,52], [20,37,40,54], [20,37,42,48], [20,37,42,50]]

def negativeRows79 : RowIndex := .block [[20,37,42,52], [20,37,42,54], [20,39,42,48], [20,39,42,50], [20,39,42,52], [20,39,42,54], [20,40,43,49], [20,40,43,51], [20,40,48,51], [20,40,49,52], [20,40,49,54], [20,40,51,52], [20,40,51,54], [20,42,48,51], [20,42,49,52], [20,42,49,54]]

def negativeRows80 : RowIndex := .block [[20,42,51,52], [20,42,51,54], [21,22,24,27], [21,22,27,41], [21,23,24,38], [21,24,27,38], [21,24,27,40], [21,32,37,38], [21,32,37,49], [21,32,37,51], [21,32,37,53], [21,32,37,55], [21,32,39,49], [21,32,39,51], [21,32,39,53], [21,32,39,55]]

def negativeRows81 : RowIndex := .block [[21,32,41,42], [21,32,41,49], [21,32,41,51], [21,32,41,53], [21,32,41,55], [21,32,43,49], [21,32,43,51], [21,32,43,53], [21,32,43,55], [21,32,48,51], [21,32,49,52], [21,32,49,54], [21,32,51,52], [21,32,51,54], [21,33,34,37], [21,33,34,39]]

def negativeRows82 : RowIndex := .block [[21,33,34,41], [21,33,34,43], [21,33,34,48], [21,33,34,52], [21,33,34,54], [21,34,37,38], [21,34,37,49], [21,34,37,51], [21,34,37,53], [21,34,37,55], [21,34,39,49], [21,34,39,51], [21,34,39,53], [21,34,39,55], [21,34,41,42], [21,34,41,49]]

def negativeRows83 : RowIndex := .block [[21,34,41,51], [21,34,41,53], [21,34,41,55], [21,34,43,49], [21,34,43,51], [21,34,43,53], [21,34,43,55], [21,34,48,51], [21,34,49,52], [21,34,49,54], [21,34,51,52], [21,34,51,54], [21,36,41,42], [21,36,41,49], [21,36,41,51], [21,36,41,53]]

def negativeRows84 : RowIndex := .block [[21,36,41,55], [21,36,43,49], [21,36,43,51], [21,36,43,53], [21,36,43,55], [21,37,38,43], [21,38,43,49], [21,38,43,51], [21,38,43,53], [21,38,43,55], [21,41,42,48], [21,41,42,50], [21,41,48,53], [21,41,48,55], [21,41,49,50], [21,41,50,53]]

def negativeRows85 : RowIndex := .block [[21,41,50,55], [21,43,48,53], [21,43,48,55], [21,43,49,50], [21,43,50,53], [21,43,50,55], [22,25,43,53], [22,25,43,55], [22,25,45,46], [22,25,45,53], [22,25,45,55], [22,25,47,53], [22,25,47,55], [22,41,43,44], [22,41,44,47], [22,41,44,52]]

def negativeRows86 : RowIndex := .block [[22,41,44,54], [22,41,46,52], [22,41,46,54], [22,43,44,53], [22,43,44,55], [23,24,42,52], [23,24,42,54], [23,24,44,47], [23,24,44,52], [23,24,44,54], [23,24,46,52], [23,24,46,54], [23,40,42,45], [23,40,45,46], [23,40,45,53], [23,40,45,55]]

def negativeRows87 : RowIndex := .block [[23,40,47,53], [23,40,47,55], [23,42,45,52], [23,42,45,54], [24,26,29,43], [24,27,29,35], [24,27,35,44], [24,27,39,40], [24,29,35,43], [24,29,35,45], [24,40,43,46], [24,41,44,47], [24,41,44,52], [24,41,44,54], [24,41,46,52], [24,41,46,54]]

def negativeRows88 : RowIndex := .block [[24,43,46,52], [24,43,46,54], [25,26,28,34], [25,26,34,45], [25,26,38,41], [25,27,28,42], [25,28,34,42], [25,28,34,44], [25,40,45,46], [25,40,45,53], [25,40,45,55], [25,40,47,53], [25,40,47,55], [25,41,42,47], [25,42,47,53], [25,42,47,55]]

def negativeRows89 : RowIndex := .block [[26,29,30,36], [26,29,30,38], [26,29,30,50], [26,29,30,53], [26,29,30,55], [26,29,36,49], [26,29,36,51], [26,29,37,38], [26,29,37,53], [26,29,37,55], [26,29,38,49], [26,29,38,51], [26,29,39,53], [26,29,39,55], [26,29,47,53], [26,29,47,55]]

def negativeRows90 : RowIndex := .block [[26,29,49,50], [26,29,49,53], [26,29,49,55], [26,29,51,53], [26,29,51,55], [26,31,36,49], [26,31,36,51], [26,31,37,38], [26,31,37,45], [26,31,37,53], [26,31,37,55], [26,31,38,49], [26,31,38,51], [26,31,39,45], [26,31,39,53], [26,31,39,55]]

def negativeRows91 : RowIndex := .block [[26,31,45,47], [26,31,45,49], [26,31,45,51], [26,31,45,52], [26,31,45,54], [26,31,47,53], [26,31,47,55], [26,31,49,50], [26,31,49,53], [26,31,49,55], [26,31,51,53], [26,31,51,55], [26,36,39,45], [26,36,45,52], [26,36,45,54], [26,37,45,48]]

def negativeRows92 : RowIndex := .block [[26,37,45,50], [26,38,45,52], [26,38,45,54], [26,39,45,48], [26,39,45,50], [26,45,47,48], [26,45,48,51], [26,45,48,52], [26,45,48,54], [26,45,50,52], [26,45,50,54], [26,47,48,53], [26,47,48,55], [27,28,31,37], [27,28,31,39], [27,28,31,51]]

def negativeRows93 : RowIndex := .block [[27,28,31,52], [27,28,31,54], [27,28,36,39], [27,28,36,52], [27,28,36,54], [27,28,37,48], [27,28,37,50], [27,28,38,52], [27,28,38,54], [27,28,39,48], [27,28,39,50], [27,28,46,52], [27,28,46,54], [27,28,48,51], [27,28,48,52], [27,28,48,54]]

def negativeRows94 : RowIndex := .block [[27,28,50,52], [27,28,50,54], [27,30,36,39], [27,30,36,44], [27,30,36,52], [27,30,36,54], [27,30,37,48], [27,30,37,50], [27,30,38,44], [27,30,38,52], [27,30,38,54], [27,30,39,48], [27,30,39,50], [27,30,44,46], [27,30,44,48], [27,30,44,50]]

def negativeRows95 : RowIndex := .block [[27,30,44,53], [27,30,44,55], [27,30,46,52], [27,30,46,54], [27,30,48,51], [27,30,48,52], [27,30,48,54], [27,30,50,52], [27,30,50,54], [27,36,44,49], [27,36,44,51], [27,37,38,44], [27,37,44,53], [27,37,44,55], [27,38,44,49], [27,38,44,51]]

def negativeRows96 : RowIndex := .block [[27,39,44,53], [27,39,44,55], [27,44,46,49], [27,44,49,50], [27,44,49,53], [27,44,49,55], [27,44,51,53], [27,44,51,55], [27,46,49,52], [27,46,49,54], [28,31,36,51], [28,31,37,38], [28,31,37,45], [28,31,37,53], [28,31,37,55], [28,31,38,51]]

def negativeRows97 : RowIndex := .block [[28,31,39,45], [28,31,39,53], [28,31,39,55], [28,31,45,51], [28,31,45,52], [28,31,45,54], [28,31,51,53], [28,31,51,55], [28,34,43,44], [28,36,39,45], [28,36,39,47], [28,36,44,47], [28,36,45,52], [28,36,45,54], [28,36,47,52], [28,36,47,54]]

def negativeRows98 : RowIndex := .block [[28,37,45,48], [28,37,45,50], [28,37,47,50], [28,38,44,47], [28,38,45,52], [28,38,45,54], [28,38,47,52], [28,38,47,54], [28,39,45,48], [28,39,45,50], [28,39,47,50], [28,44,47,50], [28,45,48,51], [28,45,48,52], [28,45,48,54], [28,45,50,52]]

def negativeRows99 : RowIndex := .block [[28,45,50,54], [28,47,50,52], [28,47,50,54], [29,30,36,39], [29,30,36,44], [29,30,36,52], [29,30,36,54], [29,30,37,50], [29,30,38,44], [29,30,38,52], [29,30,38,54], [29,30,39,50], [29,30,44,50], [29,30,44,53], [29,30,44,55], [29,30,50,52]]

def negativeRows100 : RowIndex := .block [[29,30,50,54], [29,35,42,45], [29,36,44,49], [29,36,44,51], [29,36,46,51], [29,37,38,44], [29,37,38,46], [29,37,44,53], [29,37,44,55], [29,37,45,46], [29,37,46,53], [29,37,46,55], [29,38,44,49], [29,38,44,51], [29,38,46,51], [29,39,44,53]]

def negativeRows101 : RowIndex := .block [[29,39,44,55], [29,39,45,46], [29,39,46,53], [29,39,46,55], [29,44,49,50], [29,44,49,53], [29,44,49,55], [29,44,51,53], [29,44,51,55], [29,45,46,51], [29,46,51,53], [29,46,51,55], [30,36,39,45], [30,36,39,47], [30,36,44,47], [30,36,45,52]]

def negativeRows102 : RowIndex := .block [[30,36,45,54], [30,36,47,52], [30,36,47,54], [30,37,45,48], [30,37,45,50], [30,37,47,50], [30,38,44,47], [30,38,45,52], [30,38,45,54], [30,38,47,52], [30,38,47,54], [30,39,45,48], [30,39,45,50], [30,39,47,50], [30,44,47,50], [30,45,48,51]]

def negativeRows103 : RowIndex := .block [[30,45,48,52], [30,45,48,54], [30,45,50,52], [30,45,50,54], [30,47,50,52], [30,47,50,54], [31,36,44,49], [31,36,44,51], [31,36,46,51], [31,37,38,44], [31,37,38,46], [31,37,44,53], [31,37,44,55], [31,37,45,46], [31,37,46,53], [31,37,46,55]]

def negativeRows104 : RowIndex := .block [[31,38,44,49], [31,38,44,51], [31,38,46,51], [31,39,44,53], [31,39,44,55], [31,39,45,46], [31,39,46,53], [31,39,46,55], [31,44,49,50], [31,44,49,53], [31,44,49,55], [31,44,51,53], [31,44,51,55], [31,45,46,51], [31,46,51,53], [31,46,51,55]]

def negativeRows105 : RowIndex := .block [[32,35,37,38], [32,35,37,49], [32,35,37,53], [32,35,37,55], [32,35,38,41], [32,35,39,49], [32,35,39,53], [32,35,39,55], [32,35,41,42], [32,35,41,49], [32,35,41,53], [32,35,41,55], [32,35,43,49], [32,35,43,53], [32,35,43,55], [32,35,49,52]]

def negativeRows106 : RowIndex := .block [[32,35,49,54], [32,39,40,49], [32,39,40,51], [32,39,40,53], [32,39,40,55], [32,40,43,49], [32,40,43,51], [32,40,48,51], [32,40,49,52], [32,40,49,54], [32,40,51,52], [32,40,51,54], [32,42,48,51], [32,42,49,52], [32,42,49,54], [32,42,51,52]]

def negativeRows107 : RowIndex := .block [[32,42,51,54], [33,34,36,39], [33,34,36,48], [33,34,36,52], [33,34,36,54], [33,34,38,48], [33,34,38,52], [33,34,38,54], [33,34,39,40], [33,34,40,43], [33,34,40,48], [33,34,40,52], [33,34,40,54], [33,34,42,48], [33,34,42,52], [33,34,42,54]]

def negativeRows108 : RowIndex := .block [[33,34,48,53], [33,34,48,55], [33,38,41,48], [33,38,41,50], [33,38,41,52], [33,38,41,54], [33,41,42,48], [33,41,42,50], [33,41,48,53], [33,41,48,55], [33,41,49,50], [33,41,50,53], [33,41,50,55], [33,43,48,53], [33,43,48,55], [33,43,49,50]]

def negativeRows109 : RowIndex := .block [[33,43,50,53], [33,43,50,55], [34,39,40,49], [34,39,40,51], [34,39,40,53], [34,39,40,55], [34,40,43,49], [34,40,43,51], [34,40,48,51], [34,40,49,52], [34,40,49,54], [34,40,51,52], [34,40,51,54], [34,42,48,51], [34,42,49,52], [34,42,49,54]]

def negativeRows110 : RowIndex := .block [[34,42,51,52], [34,42,51,54], [35,38,41,48], [35,38,41,50], [35,38,41,52], [35,38,41,54], [35,41,42,48], [35,41,42,50], [35,41,48,53], [35,41,48,55], [35,41,49,50], [35,41,50,53], [35,41,50,55], [35,43,48,53], [35,43,48,55], [35,43,49,50]]

def negativeRows111 : RowIndex := .block [[35,43,50,53], [35,43,50,55], [36,39,41,42], [36,39,45,46], [36,40,43,49], [36,40,43,51], [36,44,47,49], [36,44,47,51], [37,38,40,43], [37,38,44,47], [37,41,42,48], [37,41,42,50], [37,45,46,48], [37,45,46,50], [38,40,43,49], [38,40,43,51]]

def negativeRows112 : RowIndex := .block [[38,44,47,49], [38,44,47,51], [39,41,42,48], [39,41,42,50], [39,45,46,48], [39,45,46,50], [40,43,45,46], [40,43,49,50], [41,42,44,47], [41,42,48,51], [44,47,49,50], [45,46,48,51]]

def negativeIndex : RowIndex := (.fork 896 (.fork 448 (.fork 224 (.fork 112 (.fork 48 (.fork 16 negativeRows0 (.fork 16 negativeRows1 negativeRows2)) (.fork 32 (.fork 16 negativeRows3 negativeRows4) (.fork 16 negativeRows5 negativeRows6))) (.fork 48 (.fork 16 negativeRows7 (.fork 16 negativeRows8 negativeRows9)) (.fork 32 (.fork 16 negativeRows10 negativeRows11) (.fork 16 negativeRows12 negativeRows13)))) (.fork 112 (.fork 48 (.fork 16 negativeRows14 (.fork 16 negativeRows15 negativeRows16)) (.fork 32 (.fork 16 negativeRows17 negativeRows18) (.fork 16 negativeRows19 negativeRows20))) (.fork 48 (.fork 16 negativeRows21 (.fork 16 negativeRows22 negativeRows23)) (.fork 32 (.fork 16 negativeRows24 negativeRows25) (.fork 16 negativeRows26 negativeRows27))))) (.fork 224 (.fork 112 (.fork 48 (.fork 16 negativeRows28 (.fork 16 negativeRows29 negativeRows30)) (.fork 32 (.fork 16 negativeRows31 negativeRows32) (.fork 16 negativeRows33 negativeRows34))) (.fork 48 (.fork 16 negativeRows35 (.fork 16 negativeRows36 negativeRows37)) (.fork 32 (.fork 16 negativeRows38 negativeRows39) (.fork 16 negativeRows40 negativeRows41)))) (.fork 112 (.fork 48 (.fork 16 negativeRows42 (.fork 16 negativeRows43 negativeRows44)) (.fork 32 (.fork 16 negativeRows45 negativeRows46) (.fork 16 negativeRows47 negativeRows48))) (.fork 48 (.fork 16 negativeRows49 (.fork 16 negativeRows50 negativeRows51)) (.fork 32 (.fork 16 negativeRows52 negativeRows53) (.fork 16 negativeRows54 negativeRows55)))))) (.fork 448 (.fork 224 (.fork 112 (.fork 48 (.fork 16 negativeRows56 (.fork 16 negativeRows57 negativeRows58)) (.fork 32 (.fork 16 negativeRows59 negativeRows60) (.fork 16 negativeRows61 negativeRows62))) (.fork 48 (.fork 16 negativeRows63 (.fork 16 negativeRows64 negativeRows65)) (.fork 32 (.fork 16 negativeRows66 negativeRows67) (.fork 16 negativeRows68 negativeRows69)))) (.fork 112 (.fork 48 (.fork 16 negativeRows70 (.fork 16 negativeRows71 negativeRows72)) (.fork 32 (.fork 16 negativeRows73 negativeRows74) (.fork 16 negativeRows75 negativeRows76))) (.fork 48 (.fork 16 negativeRows77 (.fork 16 negativeRows78 negativeRows79)) (.fork 32 (.fork 16 negativeRows80 negativeRows81) (.fork 16 negativeRows82 negativeRows83))))) (.fork 224 (.fork 112 (.fork 48 (.fork 16 negativeRows84 (.fork 16 negativeRows85 negativeRows86)) (.fork 32 (.fork 16 negativeRows87 negativeRows88) (.fork 16 negativeRows89 negativeRows90))) (.fork 48 (.fork 16 negativeRows91 (.fork 16 negativeRows92 negativeRows93)) (.fork 32 (.fork 16 negativeRows94 negativeRows95) (.fork 16 negativeRows96 negativeRows97)))) (.fork 112 (.fork 48 (.fork 16 negativeRows98 (.fork 16 negativeRows99 negativeRows100)) (.fork 32 (.fork 16 negativeRows101 negativeRows102) (.fork 16 negativeRows103 negativeRows104))) (.fork 64 (.fork 32 (.fork 16 negativeRows105 negativeRows106) (.fork 16 negativeRows107 negativeRows108)) (.fork 32 (.fork 16 negativeRows109 negativeRows110) (.fork 16 negativeRows111 negativeRows112)))))))

set_option maxRecDepth 12000 in
def plan0 : Rows := [
  []]

set_option maxRecDepth 12000 in
def plan1 : Rows := [
  ]

set_option maxRecDepth 12000 in
def plan2 : Rows := [
  [764,763,762,43,761,760,759,758,757,756,755,754,753,752,751,750,749,748,747,746,745,744,743,742,741,740,739,738,737,736,735,734,733,732,731,730,729,728,727,726,725,724,42,723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705,704,703,702,643,642,641,640,639,638,38,637,636,635,634,633,569,568,567,566,565,564,472,471,470,469,468,467,466,465,464,463,462,20,352,351,350,349,348,347,346,345,344,19,331,330], [498,30,500,499,490,489,488,484,483,482,28,460,501,497,496,495,494,493,492,491,487,486,485], [562,560,537,29,461,563,558,557,553,552,550,549,546,532,531,528], [627,629,628,587,34,622,618,602,585,583,581,329,328], [875,873,858,876,871,870,869,868,867,866,863,861,847,846,843,841,837,44,650,586,584,582,21], [971,956,922,923,906,880,45,700,699,695,442,443,418,390,380], [353,412,367], [416,410,354,413,368], [411,355,414,369], [356,431,373], [429,357,432,374], [430,358,433,375],
  [359,437,376], [360,438,377], [361,440,378,340], [362,441,379,341], [439,363,445,383,343], [446,459,456], [447,457], [519,518,517,516,473], [474], [520,522,475], [524,523,521,476], [477],
  [535,478], [536,479], [480], [561,481], [609,606,570], [607,571], [620,572], [621,573], [574], [630,575], [631,576], [577],
  [578], [626,579], [632,580], [652,644,651], [654,645,653], [656,646,655], [647,678], [648,689], [649,691], [765,364], [831,833,766,365], [835,834,832,767,366],
  [768,370], [854,769,371], [855,770,372], [771,381], [874,772,382], [893,892,890,891,773], [896,894,895,774], [899,775], [902,897,900,776], [898,901,777], [911,909,910,778], [914,779],
  [912,915,780], [913,916,781], [917,782], [918,783], [920,784], [921,785], [919,925,786], [787,386], [932,788,387], [789,388], [933,790,389], [881,791,391],
  [948,882,792,392], [883,793,393], [884,794,394], [983,836,795], [981,984,838,796], [982,985,839,797], [989,840,798], [990,842,799], [992,844,800,674,529], [993,845,801,675,530], [991,994,848,802,677,534], [1007,1006,1003,803],
  [1010,1009,804], [805], [1017,1014,806], [1015,807], [905,808,417], [957,907,809,419], [1397,860,810], [1398,862,811], [1400,1004,864,812,687,547], [1401,1005,865,813,688,548], [1411,1410,814], [815],
  [1414,816], [1415,817], [818], [819], [820,696], [821,697], [822], [823], [1601,1016,872,824,698,559], [924,825,444], [826,701], [1560,827]]

set_option maxRecDepth 12000 in
def plan3 : Rows := [
  [270,266,265,44,250,249,248,278,277,276,275,274,273,272,271,269,268,267], [310,296,295,294,292,289,14,14,253,252,251,327,321,320,319,318,313,312,311,299,298,297], [57,652,647,644,678,651,160,157], [690,683,682,679,40,39,665,664,661,657,654,648,645,689,653,161,158], [694,693,692,41,686,685,684,680,40,40,667,666,662,658,656,649,646,691,655,162,159], [707,703,702,715,714,713,712,711,710,709,708,706,705,704,566,565,564,9], [747,733,732,731,729,726,42,764,758,757,756,755,750,749,748,736,735,734,569,568,567,42], [876,875,873,871,870,869,868,867,866,863,861,858,847,846,843,841,837,44,650,586,584,582,9], [1007,1006,1005,1004,1003,57,891,893,892,890,803,773,739,738,737,36,35,302,301,300,201,171], [1010,1009,895,896,894,804,774,741,740,36,36,304,303,202,172], [1411,1410,1412,1202,1201,1199,55,946,945,942,937,910,911,909,814,778,752,751,37,55,315,314,212,176], [203,173],
  [204,174,146], [205,175,147], [193,213,177], [194,214,178,148], [195,215,179,149], [208,196,216,180], [209,197,217,181,150], [210,198,220,182], [222,211,199,221,183], [200,225,184,155], [256,254], [263,258,257,255],
  [], [279], [280], [281], [309,287,282], [288,283], [290,284], [325,308,291,285], [293,286], [585,583,581], [587,622,618,602], [635,633],
  [642,637,636,634], [], [], [669], [670], [], [671,659], [672,660], [681,673,663], [687,674], [698,688,675], [676,668],
  [677], [], [716], [717], [718], [746,724,719], [725,720], [727,721], [762,745,728,722], [730,723], [805,775], [806,776,570],
  [807,777,571], [795,815,779], [796,816,780,572], [797,817,781,573], [810,798,818,782], [811,799,819,783,574], [812,800,822,784], [824,813,801,823,785], [802,827,786,579], [765,163], [833,831,766,164], [835,834,832,767,165],
  [], [], [], [768,166], [854,769,167], [855,770,168], [836], [838], [839], [860,840], [862,842], [864,844],
  [872,865,845], [], [771,169], [874,772,170], [848], [931,929,927,588], [930,928,589], [787,185], [932,788,186], [789,187], [933,790,188], [880],
  [881,791,189], [948,882,792,190], [883,793,191], [884,794,192], [958,590], [591], [961,959,592], [962,960,593], [963,594], [595], [964,596], [967,950,597],
  [968,951,598], [952,599], [953,600], [970,969,954,601], [998,996,603], [999,997,604], [1000,605], [1014,1011,897,742,606,305], [1015,898,743,607,306], [899], [900], [901],
  [1012,1008,608], [1017,1016,1013,902,744,609,307], [905,808,206], [956,906], [957,907,809,207], [1282,610], [611], [1283,612], [1285,973,935,613], [1286,974,936,614], [975,938,615], [976,939,616],
  [1200,979,943,617], [1399,980,944,619], [1414,1413,981,912,753,620,316], [1415,982,913,754,621,317], [983,914], [984,915], [985,916], [1396,986,623], [987,947,624], [988,625], [1397,989,917], [1398,990,918],
  [1560,991,919,759,626,322], [1400,992,920], [1601,1401,993,921], [922], [971,923], [924,825,223], [994,925]]

set_option maxRecDepth 12000 in
def plan4 : Rows := [
  [222,211,210,208,199,198,196,193,133,132,130,127,124,216,213,203,180,177,173], [33,534,533,530,529,32,31,527,526,525,515,514,462,464,463,528,485,237,239,238], [548,547,33,33,465,467,466,546,491,240,242,241], [55,468,469,552,494,243,244], [824,813,812,810,801,800,798,795,818,815,805,782,779,775,362,361,359,356,353], [1005,1004,57,1003,891,890,803,773,737,739,738,57,22,300,302,301,201,171], [1009,895,894,804,774,740,741,24,23,303,304,202,172], [1412,1410,1202,1201,1199,55,946,945,942,937,910,909,814,778,751,752,24,24,314,315,212,176], [], [], [125,204,174], [126,205,175],
  [194,128,214,178], [195,129,215,179], [209,197,131,217,181], [], [], [218], [224,219], [200,134], [], [266,265,267,269,268], [270,271,273,272], [274,275],
  [296,295,297,299,298], [310,311,313,312], [318,319], [379,378,376,373,367], [441,440,437,431,412], [], [], [505,504,503,502], [508,507,506], [513,511,509], [512,510], [540,539,538],
  [543,541], [544,542], [545], [554,470,557,496,245], [471,558,497,246], [555,551], [559,556,472,247], [703,702,704,706,705], [707,708,710,709], [711,712], [733,732,734,736,735], [747,748,750,749],
  [755,756], [806,776,354], [807,777,355], [796,816,780,357], [797,817,781,358], [811,799,819,783,360], [], [], [820], [826,821], [802,363], [],
  [845,844,840,836], [841,837,843], [865,864,860], [861,863], [], [868], [917,914,899], [931,929,927,384], [930,928,385], [958,395], [396], [961,959,397],
  [962,960,398], [963,399], [400], [964,401], [967,950,402], [968,951,403], [952,404], [953,405], [970,969,954,406], [993,992,989,983], [998,996,407], [999,997,408],
  [1000,409], [1011,1014,897,742,410,305], [1015,898,743,411,306], [1012,1008,415], [1016,1013,744,416,307], [1282,420], [421], [1283,422], [1285,973,935,423], [1286,974,936,424], [975,938,425], [976,939,426],
  [1200,979,943,427], [1401,1400,1397], [1399,980,944,428], [1413,1414,981,912,753,429,316], [1415,982,913,754,430,317], [], [1396,986,434], [987,947,435], [988,436], [991,759,439,322], [], [760,323],
  [761,324], [], [], [763,326]]

set_option maxRecDepth 12000 in
def plan5 : Rows := [
  [225,224,223,10,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184,183,182,181,180,179,178,177,176,175,174,173,172,171,9,170,169,168,167,166,165,164,163,162,161,160,159,158,157,156,155,154,153,152,151,8,150,149,148,147,146,7,145,144,143,142,141,140,139,138,137,6,136,135,134,133,132,131,130,129,128,127,126,125,124], [380,21,382,381,372,371,370,366,365,364,328,383,379,378,377,376,375,374,373,369,368,367,11], [444,442,417,329,445,441,440,438,437,433,432,431,414,413,412,12], [695,697,696,650,691,689,678,655,653,651,461,460,13], [924,922,905,925,921,920,918,917,916,915,914,910,901,900,899,895,891,656,654,652,587,30,14], [948,932,873,874,854,831,631,630,627,560,561,535,520,498,15], [343,340,226], [341,227], [389,388,387,386,228], [229], [390,393,230], [394,392,391,231],
  [232], [418,233], [419,234], [235], [443,236], [528,485,237], [534,529,531,486,238], [530,532,487,239], [546,491,240], [547,549,492,241], [548,550,493,242], [552,494,243],
  [553,495,244], [557,496,456,245], [558,497,457,246], [559,563,501,459,247], [582,581,248], [584,583,249], [586,585,250], [602,251], [618,252], [622,253], [677,674,254], [675,255],
  [687,256], [688,257], [258], [699,259], [700,260], [261], [262], [698,263], [701,264], [839,838,836,837,265], [842,840,841,266], [843,267],
  [848,844,846,268], [845,847,269], [862,860,861,270], [863,271], [864,866,272], [865,867,273], [868,274], [869,275], [870,276], [871,277], [872,876,278], [482,279],
  [880,883,483,280], [884,882,881,484,281], [488,282], [906,489,283], [907,490,284], [499,285], [923,500,286], [516,287], [956,517,288], [518,289], [957,519,290], [832,521,291],
  [833,522,292], [971,834,523,293], [835,524,294], [985,984,983,295], [990,989,296], [297], [994,992,298], [993,299], [1003,890,300], [1004,1006,892,301], [1005,1007,893,302], [1009,894,303],
  [1010,896,304], [1014,897,606,410,305], [1015,898,607,411,306], [1016,1017,902,609,416,307], [933,855,536,308], [858,537,309], [1398,1397,310], [311], [1400,312], [1401,313], [1410,909,314], [1411,911,315],
  [1414,981,912,620,429,316], [1415,982,913,621,430,317], [318], [319], [320], [321], [1560,991,919,626,439,322], [628,323], [629,324], [875,562,325], [632,326], [1601,327]]

set_option maxRecDepth 12000 in
def plan6 : Rows := [
  [192,191,187,29,225,221,220,217,216,215,214,213,212,205,204,203,202,201,162,161,160,7], [228,20,12,236,235,234,233,232,231,230,229], [344,20,352,351,350,349,348,347,346,345,20], [394,393,388], [794,793,789,827,823,822,819,818,817,816,815,814,807,806,805,804,803,649,648,647,29,29], [957,956,726,727,725,724,518,519,517,516,473,289,290,288,287,137], [138], [139], [140], [206,185,141], [186,142], [188,143],
  [223,207,189,144], [190,145], [251], [252], [253], [295], [296], [237,297], [238,298], [239,299], [310], [300,240,311],
  [301,241,312], [302,242,313], [314,303,243,318], [315,304,244,319], [316,305,245,320], [322,317,306,246,321], [307,247,327], [329], [], [], [], [412,353,124],
  [416,413,410,354,125], [414,411,355,126], [417,386], [387], [389], [431,356,127], [432,429,357,128], [433,430,358,129], [437,359,130], [438,360,131], [440,361,132], [441,362,133],
  [443,442,418,390], [444,419,391], [392], [445,439,363,134], [567], [568], [569], [602], [], [618], [], [622],
  [], [691,689,678,461], [732], [733], [734,462], [735,463], [736,464], [747], [737,748,465], [738,749,466], [739,750,467], [751,740,755,468],
  [752,741,756,469], [753,742,757,470], [759,754,743,758,471], [744,764,472], [474], [475], [476], [808,787,477], [788,478], [790,479], [825,809,791,480], [792,481],
  [949], [], [955], [520], [728,521,291], [729,522,292], [971,730,523,293], [731,524,294], [983,795,193], [], [984,981,796,194], [985,982,797,195],
  [989,798,196], [], [990,799,197], [528], [992,800,529,198], [993,801,530,199], [531], [532], [994,991,802,534,200], [], [], [926],
  [], [995], [932,535], [933,745,536,308], [], [972,934], [746,537,309], [], [1397,810,208], [], [1398,811,209], [1003,546],
  [1400,1004,812,547,210], [1401,1005,813,548,211], [1006,549], [1007,550], [1410,1009,552], [1411,1010,553], [1414,1014,557], [1560,1415,1015,558], [1601,1016,824,559,222], [560], [948,561], [762,562,325],
  [1017,563]]

set_option maxRecDepth 12000 in
def plan7 : Rows := [
  [903,904,886,885,887], [852,849], [1002,1001,56,995,853,850], [1283,1282,54,859,856,612,611,610,422,421,420,336], [166,141], [167,142], [], [168,143], [207,169,144], [170,145], [], [],
  [], [235,232], [236,233], [234], [285,282], [286,283], [284], [], [351,348], [352,349], [350], [407],
  [415,409,408], [370], [371], [], [372], [443,418,380], [419,381], [382], [], [], [], [452],
  [453], [458,455,454], [499,498,488], [500,489], [490], [], [], [525], [526], [538], [539], [540,527],
  [541], [551,542], [543], [555,545,544], [533], [603], [608,605,604], [], [], [671,337], [672,338], [679],
  [680], [681,673,339], [682], [690,683], [684], [693,686,685], [676,342], [722,719], [723,720], [721], [768,477], [769,478],
  [], [770,479], [809,771,480], [772,481], [], [], [], [908,888], [889], [923,906], [907], [],
  [], [], [851], [996], [1008,997], [998], [1012,1000,999], [], [854,535], [855,745,536,308], [972,857], [1285,1284,973,613,423],
  [1286,974,614,424], [], [975,615,425], [976,616,426], [1198,977], [978], [1199], [1200,979,617,427], [1399,980,619,428], [1201], [1412,1202], [987,624,435],
  [874,561]]

set_option maxRecDepth 12000 in
def plan8 : Rows := [
  [33,452,449,448,459,458,457,456,27,26,455,454,453,451,450,447,446,136,135], [551,542,541,538,510,509,506,502,37], [556,555,554,33,545,544,543,539,512,511,507,503,33], [690,683,682,679,665,664,661,657,689,654,653,648,645,24,17,161,158], [694,693,692,41,686,685,684,680,667,666,662,658,691,656,655,649,646,41,18,162,159], [958,962,961,960,959,53,591,590,593,592,396,395,398,397,332], [963,964,595,594,596,400,399,401,333], [1282,1283,50,859,856,611,610,612,421,420,422,336], [1411,1410,1412,1202,1201,1199,946,945,942,937,911,910,909,814,778,752,751,37,24,24,315,314,212,176], [213,177,127], [214,178,148,128], [215,179,149,129],
  [208,216,180,130], [209,217,181,150,131], [210,220,182,132], [222,211,221,183,133], [225,184,155,134], [246,245,243,240], [241], [247,244,242], [250,249], [253,252], [226,256], [227,263,258,257],
  [], [270], [277,276,274,271], [272], [278,275,273], [], [310], [321,320,318,311], [312], [327,319,313], [471,470,468,465], [466],
  [472,469,467], [497,496,494,491,460], [492], [501,495,493], [], [], [504], [505], [540,508], [558,557,552,546,461], [547], [559,548],
  [549], [563,553,550], [513], [], [566,565], [569,568], [585,583,328], [586,584], [587,622,618,329], [635,330], [642,637,636,331], [334],
  [335], [659,337], [660,338], [681,663,339], [687,340], [698,688,341], [668,342], [343], [], [707], [714,713,711,708], [709],
  [715,712,710], [], [747], [758,757,755,748], [749], [764,756,750], [815,779,356], [816,780,572,357], [817,781,573,358], [810,818,782,359], [811,819,783,574,360], [812,822,784,361],
  [824,813,823,785,362], [827,786,579,363], [830,829], [373], [], [374], [375], [860,376], [861], [862,377], [871,870,868,863,650], [864,378],
  [872,865,379], [866], [876,869,867], [383], [903], [], [904], [908,878], [879], [955], [967,965,597,402], [968,598,403],
  [599,404], [600,405], [970,969,966,601,406], [934,857], [1285,1284,935,613,423], [1286,936,614,424], [938,615,425], [939,616,426], [1198,940], [941], [1200,943,617,427], [1399,944,619,428],
  [1414,1413,912,753,620,429,316], [1415,913,754,621,430,317], [914,431], [915,432], [916,433], [1396,623,434], [947,624,435], [625,436], [1397,917,437], [1398,918,438], [1560,919,759,626,439,322], [1400,920,440],
  [1601,1401,921,441], [925,445]]

set_option maxRecDepth 12000 in
def plan9 : Rows := [
  [884,883,882,878,879,877,881,880,718,717,716,484,483,482,281,280,279], [1319,1321,1320,1318,1317,1310,1289,1291,1290,1288,1287,859,852,829], [82,1696,1695,1694,1693,1692,1691,1690,1689,1688,1687,1686,1685,1684,1683,1682,1681,1680,1203,1209,1208,1207,1206,1205,1204,833,729,522,292], [1745,1744,1743,1740,1739,1738,1735,1731,83,1232,1231,1230,1225,1221,1216,1212,971,923,834,730,723,523,500,443,352,293,286,236], [1777,1776,1775,1772,1771,1770,1767,1763,1255,1254,1253,1248,1244,1239,1235,835,731,524,294], [144,138], [145,139], [140], [163,169], [170,164], [165], [189],
  [190], [192,191], [], [223], [231,230,229], [325,291,285,235], [347,346,345], [364,381,380], [382,365], [366], [391,390], [392],
  [394,393], [], [444,442], [480,474], [481,475], [476], [561,560,520,498], [562,521,499], [762,728,722,351], [765,771], [772,766], [767],
  [791], [792], [794,793], [], [825], [874,873,831], [875,832], [888], [889], [], [908], [],
  [924,922], [948], [], [828], [830], [853], [1311], [1312], [1313], [1314], [1315], [1316],
  [], [], [], [], [], [], [1322,1292], [1323,1293], [1324,1294], [1325,1295], [1355,1354,1340,1326,1296], [1358,1341,1327,1297],
  [1342,1328,1298], [1359,1356,1343,1329,1299], [1360,1357,1344,1330,1300], [1363,1345,1331,1301], [1346,1332,1302], [1364,1361,1347,1333,1303], [1365,1362,1348,1334,1304], [1335,1305], [1336,1306], [1337,1307], [1338,1308], [1339,1309],
  [1713,1210], [1714,1211], [1715,1213], [1716,1214], [1730,1717,1215], [1732,1718,1217], [1733,1719,1218], [1720], [1721,1219], [1722,1220], [1723,1222], [1724,1223],
  [1734,1725,1224], [1726,1226], [1727,1227], [1741,1736,1728,1228], [1742,1737,1729,1229], [1233], [1234], [1236], [1237], [1762,1238], [1764,1240], [1765,1241],
  [], [1242], [1243], [1245], [1246], [1766,1247], [1249], [1250], [1773,1768,1251], [1774,1769,1252], [], [1257],
  [1258], [1259], [1260], [1261], [1786,1262], [1787,1263], [1264], [1265], [1746,1697], [1747,1698], [1748,1699], [1749,1700],
  [1799,1780,1750,1701,1270], [1781,1751,1702,1271], [1752,1703,1272], [1753,1704,1273], [1754,1705,1274], [1755,1706,1275], [1756,1707,1276], [1801,1757,1708,1277], [1758,1709,1278], [1759,1710,1279], [1760,1711,1280], [1761,1712,1281]]

set_option maxRecDepth 12000 in
def plan10 : Rows := [
  [954,949,953,952,951,950,52,828,670,669,515,514], [966,965,955,830], [1002,1001,995,49,853,850], [1172,1181,1180,1179,1178,1177,1176,1175,1174,1173,972,934,926,857,851], [1749,1748,1747,1746,1720,1700,1699,1698,1697,1399,1095,1094,1093,1092,1082,1072,1055,987,980,978,947,944,941,931,676,668,624,619,533,513,435,428,342], [335,334,333], [403,402,399], [405,404,400], [], [406,401], [384], [415,385,409],
  [449], [450], [458,455,451], [506], [507], [527,508], [509], [551,510], [511], [555,545,512], [598,597,594], [600,599,595],
  [], [601,596], [588], [608,589,605], [661], [662], [673,663,339], [664], [690,665], [666], [693,686,667], [879,877],
  [887,886], [889], [904], [], [968,967,963], [], [969], [], [970,964], [927], [1008,928], [929],
  [1012,1000,930], [1142,1138], [], [1146], [1154,1153,1150,1147,1143,1139], [1151,1148,1144,1140], [1152,1149,1145,1141], [1159,1155], [], [1163], [1171,1170,1167,1164,1160,1156], [1168,1165,1161,1157],
  [1169,1166,1162,1158], [1182], [1183], [1184], [1185], [], [], [], [], [], [1186], [1187],
  [], [], [1193,1188], [1194,1189], [1195,1190], [1196,1191], [1197,1192], [977,940], [942], [979,943,617,427], [945], [1412,946],
  [], [1684,1680], [], [1688], [1696,1695,1692,1689,1685,1681], [1693,1690,1686,1682], [1694,1691,1687,1683], [1713,1048], [1714,1049], [], [1715,1050], [1716,1051],
  [1730,1717,1052], [1731], [1732,1718,1053], [1733,1719,1054], [1721,1056], [1722,1057], [], [1723,1058], [1724,1059], [1734,1725,1060], [1735], [1726,1061],
  [1727,1062], [1741,1736,1728,1063], [1742,1737,1729,1064], [1743,1738], [1744,1739], [1745,1740], [1065], [1066], [], [1067], [1068], [1762,1069],
  [1763], [1764,1070], [1765,1071], [1073], [1074], [], [1075], [1076], [1766,1077], [1767], [1078], [1079],
  [1773,1768,1080], [1774,1769,1081], [1775,1770], [1776,1771], [1777,1772], [1778], [1784,1083], [1084], [1085], [1086], [1087], [1786,1088],
  [1787,1089], [1090], [1091], [1794], [1795], [], [], [1799,1790,1780,1750,1701,1096], [1791,1781,1751,1702,1097], [1752,1703,1098], [1753,1704,1099], [1754,1705,1100],
  [1755,1706,1101], [1756,1707,1102], [1801,1757,1708,1103], [1758,1709,1104], [1759,1710,1105], [1760,1711,1106], [1761,1712,1107]]

set_option maxRecDepth 12000 in
def plan11 : Rows := [
  [936,935,939,937,48,660,658,657,505,503,502,448], [951,953,954,950,51,949,828,670,515], [974,973,976,672,526], [1202,1008,997,969,960,946,928,683,665,542,510], [332,335], [338], [403,402,395], [396,405], [406,398], [415,408,385], [424,423], [426],
  [], [454,451], [544,512], [598,597,590], [591,600], [601,593], [608,604,589], [614,613], [616], [], [685,667], [849],
  [851], [852,829], [877,878], [887,885], [888], [926], [945,927,664,509], [944,947,931,668,513], [968,967,958], [970,962], [], [],
  [980,987,676,533], [1012,999,930], [1201,996,959,682,541], [1286,1285], [], [], [], [1416], [1417], [1418], [1419], [1420],
  [], [1403], [1404], [1405], [1406], [1407], [], []]

set_option maxRecDepth 12000 in
def plan12 : Rows := [
  [416,409,415,408,407,385,384,36,414,413,412,411,410,23,369,368,367,355,354,353,16,126,125,124], [459,455,27,457,456,27,447,446,458,454,453,452,25,451,450,449,448,136,135], [556,554,545,40,555,544,543,539,32,512,511,507,503], [609,605,608,604,603,589,588,607,606,36,571,570,36,147,146], [694,692,686,693,691,685,684,680,40,667,666,662,658,656,655,649,646,40,18,162,159], [1013,1011,1000,1012,999,998,930,929,18], [1388,1393,1392,1391,1390,1389,1200,979,943,681,673,663,617,540,527,508,427,339], [1560,1380,1379,1373,994,991,988,925,919,848,827,802,786,759,677,626,625,579,534,445,439,436,383,363,343,322,225,200,184,155,134], [175,174,173,172,157], [205,204,203,202,160], [216,196,180,130], [217,197,181,150,131],
  [220,198,182,132], [222,221,199,183,133], [237,246,245,243], [238], [247,239,244], [250,248], [253,251], [254,226], [263,255,227,258], [266], [277,276,274,267], [268],
  [278,275,269], [306,305,303], [], [307,304], [296], [321,320,318,297], [298], [327,319,299], [398,397,396,332], [401,400,333], [406,404,334], [405,335],
  [422,421,336], [425,337], [426,338], [435,342], [471,470,468,462], [463], [472,469,464], [497,496,494,460,485], [486], [501,495,487], [558,557,552,461,528], [529],
  [559,530], [531], [563,553,532], [564,566], [567,569], [581,585,328], [582,586], [593,592,591], [596,595], [601,599], [600], [612,611],
  [615], [616], [602,587,622,329], [624], [633,330], [642,637,634,331], [674,340], [698,675,341], [703], [714,713,711,704], [705], [715,712,706],
  [743,742,740], [], [744,741], [733], [758,757,755,734], [735], [764,756,736], [777,776,775,774,644], [807,806,805,804,647], [818,798,782,359], [819,799,783,574,360], [822,800,784,361],
  [824,823,801,785,362], [840,376], [841], [842,377], [871,870,868,843,650], [844,378], [872,845,379], [846], [876,869,847], [898,897,894,651], [901,900,899,895,652], [],
  [902,896], [938,659,504], [939,660,505], [947,941,931,668,513], [952,954,669,514], [953,670,515], [962,961], [964], [966], [970], [], [975,671,525],
  [976,672,526], [987,978,676,533], [1002], [1015,1014,1009,678], [], [1016], [], [1017,1010], [1283], [], [], [],
  [1394], [1395], [], [], [], [], [], [986,623,434], [989,917,437], [990,918,438], [], [992,920,440],
  [1601,993,921,441], [1798], [1800,1374], [1375], [1376], [1377], [1378], [], []]

set_option maxRecDepth 12000 in
def plan13 : Rows := [
  [411,416,415,410,22,409,408,407,385,384,22,414,412,369,367,355,353,16,126,124], [430,429,39,433,431,375,373,358,356,17,129,127], [457,35,447,459,458,456,26,455,454,453,452,25,451,450,449,448,136], [607,609,608,606,35,605,604,603,589,588,571,35,147], [621,620,573,31,149], [982,981,985,983,839,837,836,797,795,732,702,39,31,39,295,265,195,193], [1401,1016,1005,993,921,865,845,823,813,801,785,698,688,675,559,548,530,441,379,362,341,221,211,199,183,133], [171,175,173,157], [179,177,158], [201,205,203,160], [215,213,161], [246,245,240,237],
  [247,242,239], [249,248], [252,251], [263,257,255,227], [277,271,267], [273,269], [306,305,300], [307,302], [317,316], [], [321,311,297], [313,299],
  [398,397,395,332], [401,399,333], [406,402,334], [403,335], [422,420,336], [423,337], [424,338], [339], [440,378,361,340,132], [428,342], [439,445,383,363,343,134], [471,470,465,462],
  [472,467,464], [497,460,496,491,485], [501,493,487], [558,461,557,546,528], [563,550,532], [565,564], [568,567], [583,581,328], [584,582], [593,592,590], [596,594], [601,597],
  [598], [612,610], [613], [614], [], [618,602,587,329], [], [619], [626,579,155], [642,636,634,331], [714,708,704], [710,706],
  [743,742,737], [744,739], [754,753], [], [758,748,734], [750,736], [773,777,775,644], [781,779,645], [803,807,805,647], [817,815,648], [871,863,843,650], [867,847],
  [898,897,890,651], [891,901,899,652], [902,893], [913,912,653], [916,914,654], [], [657,502], [935,659,504], [936,660,505], [661,506], [663,508], [927,664,509],
  [928,665,510], [944,931,668,513], [954,950,669,514], [951,670,515], [973,671,525], [974,672,526], [673,527], [992,844,800,674,529,198], [980,676,533], [991,994,848,802,677,534,200], [1015,1014,1003,678], [1017,1007],
  [679,538], [681,540], [996,959,682,541], [997,960,683,542], [1400,1004,864,812,687,547,210], [1415,1414,689], [], [1008,969,690,551], [1590,1589,1588,1587], [1594,1593,1592], [1600,1599,1596,1595,1591], [1597],
  [1598], [1602], [1603], [1605], [1607], [1608], [1612], [1613], [1615], [1616], [], [],
  [1620], [1621], [1622], [1623], [1624], [1654], [1655,1546], [1657,1547], [1548], [1659,1549], [1660,1550], [1664],
  [1665,1551], [1552], [1667,1553], [1668,1554], [], [], [1555], [1556], [1557], [], [], [1672],
  [1673], [1674], [1675,1558], [1676,1559], [1628,1561], [1631,1564], [1632,1565], [1635,1568], [1636,1569], [1639,1572], [1640,1573], [1643,1576],
  [1644,1577], [], [1647,1580], [1648,1581], [1649,1582], [1650,1583], [1651,1584], [], []]

set_option maxRecDepth 12000 in
def plan14 : Rows := [
  [264,260,259,258,263,257,256,255,254,227,226,262,261], [643,639,638,637,641,640,642,636,635,634,633,331,330], [1538,1543,1542,1541,1540,1539,1537,1536,1535,1534,1533,1532,1531,1530,1529,1518,1517,1521,1520,1519,1512,1507,1398,990,918,862,842,819,811,799,783,574,438,377,360,217,209,197,181,150,131], [1462,1461,1456,630,575,151], [81,1674,1673,1672,1664,1654,1465,1464,1463,1457,1451,1445,631,576,152], [80,1484,1483,1477,763,632,580,326,156], [153], [224,154], [239,238], [242,241], [244], [247],
  [], [269,268,266,265,248], [273,272,270,249], [275,250], [278], [], [299,298,296,295,251], [302,301], [304], [307], [], [313,312,310,252],
  [315], [], [], [319,253], [327], [], [], [416,413,368,354,125], [414,369,355,126], [432,374,357,128], [433,375,358,129], [445,436,383,363,343,134],
  [446,459,135], [447,136], [], [], [464,463], [467,466], [469], [472], [], [487,486], [493,492], [495],
  [501], [], [532,531], [550,549], [553], [556], [563], [], [609,570,146], [571,147], [572,148], [573,149],
  [625,579,155], [], [652,644,157], [654,645,158], [656,646,159], [647,160], [648,161], [649,162], [694], [700,699], [], [701],
  [706,705,703,702,564], [710,709,707,565], [712,566], [715], [], [736,735,733,732,567], [739,738], [741], [744], [], [750,749,747,568], [752],
  [], [], [756,569], [764], [], [], [577], [826,578], [847,846,841,837,582], [867,866,861,584], [869,586], [876],
  [], [893,892,891,773,171], [896,895,774,172], [902,900,776,174], [901,777,175], [911,910,778,176], [915,780,178], [916,781,179], [925,786,184], [984,838,796,194], [985,839,797,195], [994,988,848,802,677,534,200],
  [1007,1006,803,201], [1010,804,202], [1013], [1017,806,204], [807,205], [1411,814,212], [], [816,214], [817,215], [], [], [],
  [], [], [1506], [1508], [1509], [1510], [1511], [1513], [1514], [1515], [1516], [1544,1522],
  [1545,1523], [1524], [1525], [1526], [1527], [1528], [1656,1655,1446], [1658,1657,1447], [1661,1448], [1662,1659,1449], [1663,1660,1450], [1666,1665,1452],
  [1669,1453], [1670,1667,1454], [1671,1668,1455], [1677,1458], [1459], [1460], [1678,1675,1466], [1679,1676,1467], [827,225], [1779,1628,1468], [1629], [1783,1782,1630],
  [1631,1469], [1632,1470], [1633], [1634], [1788,1635,1471], [1789,1636,1472], [1637], [1793,1792,1785,1638], [1639,1473], [1640,1474], [1641], [1642],
  [1796,1643,1475], [1797,1644,1476], [1645], [1802,1646], [1803,1647,1478], [1648,1479], [1649,1480], [1650,1481], [1651,1482], [1652], [1653]]

set_option maxRecDepth 12000 in
def plan15 : Rows := [
  [224,219,218,154,153], [826,821,820,578,577], [1627,1626,79,1625,1619,1618,1617,1614,1611,1610,1609,1606,1604,760,628,323], [761,629,324], [76,1484,1483,1477,763,632,580,326,156], [140,139,137], [143,142], [145], [165,164], [168,167], [170], [188,186],
  [190], [], [], [], [264,261], [262], [366,365], [372,371], [], [382], [389,387,344,228], [346,230],
  [392,347,231], [], [349,233], [350,234], [], [352,236], [], [476,475,473], [479,478], [481], [643,640], [641],
  [697,696], [701], [], [767,766], [770,769], [772], [790,788], [792], [], [], [], [717,483,280],
  [882,718,484,281], [], [720,489,283], [721,490,284], [], [723,500,286], [], [725,517,288], [727,519,290], [834,730,523,293], [1430,1429], [1435,1434,1431],
  [1440], [1443,1441,1438,1436,1432], [1444,1442,1439,1437,1433], [1490], [1530,1529], [1491], [1492], [1493], [1494], [1535,1534,1531], [1495], [1496],
  [1497], [1498], [1538], [], [1539], [1542,1540,1536,1532], [1543,1541,1537,1533], [1544,1499], [1545,1500], [1501], [1502], [1503],
  [1504], [1505], [], [1603,1602], [], [], [], [1613,1612,1605], [], [], [], [1620],
  [1623,1621,1615,1607], [1624,1622,1616,1608], [], [], [1779,1561,1468], [1562], [1783,1782,1563], [1564,1469], [1565,1470], [1566], [1567], [1788,1568,1471],
  [1789,1569,1472], [1570], [1793,1792,1785,1571], [1572,1473], [1573,1474], [1574], [1575], [1796,1576,1475], [1797,1577,1476], [1578], [1802,1579], [1803,1580,1478],
  [1581,1479], [1582,1480], [1583,1481], [1584,1482], [1585], [1586]]

set_option maxRecDepth 12000 in
def plan16 : Rows := [
  [325,309,308,291,287,285,282,279,235,232,229], [762,746,745,728,724,722,719,716,351,348,345], [61,1081,1080,1079,1078,1077,1076,1075,1074,1073,1072,1071,1070,1069,1068,1067,1066,1065,1029,1028,1027,1026,1025,1024,905,808,417,206], [65,957,907,809,727,721,519,490,419,350,290,284,234,207], [924,825,444,223], [140,137,138], [143,141], [144], [165,163], [168,166], [169], [188,185,187],
  [189,192], [264,259], [260], [294,289], [], [], [], [366,364], [372,370], [381], [389,388,386,344,228], [394,391,347,231],
  [474,476,473], [479,477], [480], [499,488,482], [521,516], [524,518], [536], [562,537], [], [], [], [],
  [575,151], [576,152], [580,156], [643,638], [639], [731,726], [], [], [], [767,765], [770,768], [771],
  [790,787,789], [791,794], [832], [835], [855], [875,858], [], [884,881,718,484,281], [933], [], [1123,1122,1121,1120,1114], [1128,1127,1126,1125,1124,1115],
  [1132,1131,1130,1129,1116], [1135,1117], [1136,1133,1118], [1137,1134,1119], [1155], [1156], [1157], [1158], [1185,1184,1183,1182,1159], [1160], [1161], [1162],
  [1187,1186,1163], [1190,1164], [1191,1188,1165], [1192,1189,1166], [1195,1167], [1196,1193,1168], [1197,1194,1169], [1170], [1171], [1237,1236,1235,1234,1233], [1241,1240,1239,1238], [1246,1245,1244,1243,1242],
  [1250,1249,1248,1247], [1253], [1254,1251], [1255,1252], [1317], [1318], [1319], [1320], [1321], [1322,1030], [1323,1031], [1324,1032],
  [1325,1033], [1355,1354,1326,1034], [1358,1327,1035], [1328,1036], [1359,1356,1329,1037], [1360,1357,1330,1038], [1363,1331,1039], [1332,1040], [1364,1361,1333,1041], [1365,1362,1334,1042], [1335,1043], [1336,1044],
  [1337,1045], [1338,1046], [1339,1047], [], [], [], [], [1765,1764,1763,1762], [], [], [], [1767,1766],
  [1770], [1771,1768], [1772,1769], [1775], [1776,1773], [1777,1774], [], [], [1746,1092], [1747,1093], [1748,1094], [1749,1095],
  [1799,1750,1270,1096], [1751,1271,1097], [1752,1272,1098], [1753,1273,1099], [1754,1274,1100], [1755,1275,1101], [1756,1276,1102], [1801,1757,1277,1103], [1758,1278,1104], [1759,1279,1105], [1760,1280,1106], [1761,1281,1107]]

set_option maxRecDepth 12000 in
def plan17 : Rows := [
  [145,143,142,6,140,139,137,6,144,141], [170,168,167,165,164,19,169,166], [382,372,371,366,365,383,381,380,379,378,377,376,375,374,373,370,369,368,367,19,328,11], [481,479,478,480,477,476,475,473,28,28], [772,770,769,767,766,771,768,11], [906,725,720,517,489,418,349,288,283,233], [63,907,809,727,721,519,490,419,350,290,284,234,207], [1745,1744,1743,1740,1739,1738,1735,1731,1232,1231,1230,1225,1221,1216,1212,60,923,834,730,723,523,500,443,352,293,286,236], [157], [158], [159], [188,186,185],
  [], [190,189], [171], [172], [173,124], [174,125], [175,126], [176], [193,177,127], [194,178,128], [195,179,129], [208,196,180,130],
  [209,197,181,131], [210,198,182,132], [222,211,199,183,133], [200,184,134], [287,282,232], [308,291,285,235], [389,387,386,344,228], [390,346,230], [392,391,347,231], [460], [462,485,237], [534,529,463,486,238],
  [530,464,487,239], [516,488], [465,491,240], [547,466,492,241], [548,467,493,242], [468,494,243], [469,495,244], [470,496,245], [471,497,246], [561,535,520,498], [536,521,499], [559,472,501,247],
  [581,564,248], [583,565,249], [585,566,250], [644], [645], [646], [], [651], [653], [655], [724,719,348], [745,728,722,351],
  [790,788,787], [], [792,791], [773], [774], [775,353], [776,354], [777,355], [778], [795,779,356], [796,780,357], [797,781,358],
  [810,798,782,359], [811,799,783,360], [812,800,784,361], [824,813,801,785,362], [802,786,363], [839,838,836,702,265], [842,840,703,266], [704,267], [848,844,705,268], [845,706,269], [], [862,860,707,270],
  [708,271], [864,709,272], [865,710,273], [711,274], [712,275], [713,276], [714,277], [874,854,831], [855,832], [872,715,278], [880,717,483,280], [882,881,718,484,281],
  [890,737,300], [1004,892,738,301], [1005,893,739,302], [894,740,303], [896,741,304], [897,742,410,305], [898,743,411,306], [1016,902,744,416,307], [1123,1122,1121,1120,1108], [1128,1127,1126,1125,1124,1109], [1132,1131,1130,1129,1110], [1135,1111],
  [1136,1133,1112], [1137,1134,1113], [1138], [1139], [1140], [1141], [1185,1184,1183,1182,1142], [1143], [1144], [1145], [1187,1186,1146], [1190,1147],
  [1191,1188,1148], [1192,1189,1149], [1195,1150], [1196,1193,1151], [1197,1194,1152], [1153], [1154], [], [1018], [1019], [1020], [1021],
  [1022], [1023], [1287], [1288], [1289], [1290], [1291], [1292,1030], [1293,1031], [1294,1032], [1295,1033], [1355,1354,1296,1034],
  [1358,1297,1035], [1298,1036], [1359,1356,1299,1037], [1360,1357,1300,1038], [1363,1301,1039], [1302,1040], [1364,1361,1303,1041], [1365,1362,1304,1042], [1305,1043], [1306,1044], [1307,1045], [1308,1046],
  [1309,1047], [909,751,314], [911,752,315], [981,912,753,429,316], [982,913,754,430,317], [991,919,759,439,322], [1210,1048], [1211,1049], [1213,1050], [1214,1051], [1730,1215,1052], [1732,1217,1053],
  [1733,1218,1054], [1055], [1219,1056], [1220,1057], [1222,1058], [1223,1059], [1734,1224,1060], [1226,1061], [1227,1062], [1741,1736,1228,1063], [1742,1737,1229,1064], [1697,1092],
  [1698,1093], [1699,1094], [1700,1095], [1799,1701,1270,1096], [1702,1271,1097], [1703,1272,1098], [1704,1273,1099], [1705,1274,1100], [1706,1275,1101], [1707,1276,1102], [1801,1708,1277,1103], [1709,1278,1104],
  [1710,1279,1105], [1711,1280,1106], [1712,1281,1107]]

set_option maxRecDepth 12000 in
def plan18 : Rows := [
  [1137,1136,1135,1134,1133,1123,1122,1121,1120,1132,1131,1130,1129,1128,1127,1126,1125,1124,1119,1118,1117,1114,1113,1112,1111,1108], [111,110,109,1685,1322,1292,1160,1143,1092,1030], [121,120,1323,1293,1093,1031], [111,110,110,108,107,1686,1670,1667,1618,1615,1553,1536,1454,1436,1324,1294,1161,1144,1094,1032], [111,111,111,108,108,1687,1671,1668,1619,1616,1554,1537,1455,1437,1325,1295,1162,1145,1095,1033], [121,120,1803,1801,106,105,102,1647,1580,1524,1501,1478,1335,1305,1277,1272,1103,1098,1043], [4,122,104,103,122,1695,1336,1306,1278,1273,1170,1153,1104,1099,1044], [5,123,104,104,123,1696,1337,1307,1279,1274,1171,1154,1105,1100,1045], [4,106,105,105,1338,1308,1280,1275,1106,1101,1046], [5,106,106,106,1339,1309,1281,1276,1107,1102,1047], [850,849], [856],
  [], [], [], [885], [886], [903], [], [], [], [1055,1018], [1064,1063,1052,1060,1057,1021], [1053,1061,1058,1022],
  [1054,1062,1059,1023], [1072,1024], [1081,1080,1069,1077,1074,1027], [1070,1078,1075,1028], [1071,1079,1076,1029], [1185,1184,1183,1182,1159,1142], [1187,1186], [1190,1164,1147], [], [1191,1188,1165,1148], [1192,1189,1166,1149], [1195,1167,1150],
  [], [1196,1193,1168,1151], [1197,1194,1169,1152], [1209,1208,1207,1204], [], [1229,1228,1215,1224,1220], [1232,1231,1230,1216,1225,1221], [1217,1226,1222], [1218,1227,1223], [], [1252,1251,1238,1247,1243], [1255,1254,1253,1239,1248,1244],
  [1240,1249,1245], [1241,1250,1246], [1269,1268,1267,1266], [1355,1354,1034], [1358,1327,1297,1035], [1328,1298,1036], [1359,1356,1329,1299,1037], [1360,1357,1330,1300,1038], [1363,1350,1331,1301,1039], [1351,1332,1302,1040], [1364,1361,1352,1333,1303,1041], [1365,1362,1353,1334,1304,1042],
  [1426,1428,1427,1425], [1440,1442,1441,1434], [1444,1443,1435], [1463,1465,1464,1457,1451], [1467,1466,1458,1452], [1476,1475,1453], [1473,1481,1479,1459], [1474,1482,1480,1460], [1498,1497,1486], [1495,1504,1502,1488], [1496,1505,1503,1489], [1516,1515],
  [1521,1520,1512,1519,1518], [1513,1527,1525], [1514,1528,1526], [1539,1541,1540,1534], [1543,1542,1535], [1559,1558,1555,1551,1487], [1577,1576,1552], [1578], [1571,1579], [1572,1583,1581,1556], [1573,1584,1582,1557], [1574,1585],
  [1575,1586], [1595], [1598,1597,1592,1596], [1593,1599], [1594,1600], [1620,1622,1621,1612], [1624,1623,1613], [1627,1626,1625,1614], [1644,1643], [1645], [1638,1646], [1639,1650,1648],
  [1640,1651,1649], [1641,1652], [1642,1653], [1672,1674,1673,1664], [1676,1675,1665], [1679,1678,1677,1666], [1311], [1729,1728,1717,1314], [1718,1315], [1719,1316], [1795,1794], [1797,1796,1669,1617],
  [1799,1790,1270,1096], [1791,1271,1097], [1802,1792], [1793]]

set_option maxRecDepth 12000 in
def plan19 : Rows := [
  [1360,1359,1358,1357,1356,1355,1354,1344,1343,1342,1341,1340,1330,1329,1328,1327,1312,1300,1299,1298,1297,1038,1037,1036,1035,1025,1019], [101,100,98,97,1788,1786,1635,1568,1510,1493,1471,1262,1258,1084], [101,100,99,101,100,1789,1787,1637,1636,1591,1570,1569,1511,1494,1472,1263,1259,1085], [4,122,4,1264,1260,1086], [5,123,5,1265,1261,1087], [121,120,1803,1801,121,120,88,1752,1703,1647,1580,1524,1501,1478,1335,1305,1277,1272,1098,1043], [4,122,4,91,89,1753,1704,1695,1336,1306,1278,1273,1170,1153,1099,1044], [5,123,5,92,90,1754,1705,1696,1337,1307,1279,1274,1171,1154,1100,1045], [4,4,91,91,1755,1706,1338,1308,1280,1275,1101,1046], [5,5,92,92,1756,1707,1339,1309,1281,1276,1102,1047], [332,335], [338],
  [403,395], [405,396], [398], [408,385], [424], [426], [454,451], [505,503,502,448], [515], [526], [542,510], [544,512],
  [598,590], [600,591], [593], [604,589], [614], [616], [660,658,657], [670], [672], [683,665], [685,667], [936],
  [939,937], [951], [953], [], [], [], [968,958], [960], [962], [974], [976], [],
  [], [997,928], [999,930], [1064,1063,1057,1049,1021], [1058,1050,1022], [1059,1051,1023], [1081,1080,1074,1066,1027], [1075,1067,1028], [1076,1068,1029], [1109,1113,1112,1111], [1115,1119,1118,1117], [1134,1133,1129,1125],
  [1137,1136,1135,1130,1126], [1131,1127], [1132,1128], [1141,1140,1139], [1149,1148,1147], [1158,1157,1156], [1166,1165,1164], [1177,1176,1175,1174,1173], [1189,1188,1186], [1192,1191,1190,1187], [], [],
  [1209,1208,1207,1205,1203], [1229,1228,1224,1220,1211], [1232,1231,1230,1225,1221,1212], [1226,1222,1213], [1227,1223,1214], [1252,1251,1247,1243,1234], [1255,1254,1253,1248,1244,1235], [1249,1245,1236], [1250,1246,1237], [], [1286], [1291,1290,1289,1288],
  [1321,1320,1319,1318,1310], [], [1363,1345,1331,1301,1039], [1346,1332,1302,1040], [1364,1361,1347,1333,1303,1041], [1365,1362,1348,1334,1304,1042], [1202,946], [1426,1424,1428,1427], [1433,1432], [1440,1429,1442,1441], [1430,1444,1443], [1450,1449,1448],
  [1463,1445,1465,1464,1457], [1446,1467,1466,1458], [1481,1479,1469,1459], [1482,1480,1470,1460], [1504,1502,1491,1488], [1505,1503,1492,1489], [1521,1520,1519,1518,1507], [1527,1525,1508], [1528,1526,1509], [1533,1532], [1539,1529,1541,1540], [1530,1543,1542],
  [1550,1549,1548,1485], [1546,1559,1558,1555,1487], [1579,1563], [1583,1581,1564,1556], [1584,1582,1565,1557], [1585,1566], [1586,1567], [1598,1597,1596,1588], [1599,1589], [1600,1590], [1608,1607], [1611,1610,1609],
  [1620,1602,1622,1621], [1603,1624,1623], [1604,1627,1626,1625], [1646,1630], [1650,1648,1631], [1651,1649,1632], [1652,1633], [1653,1634], [1660,1659], [1663,1662,1661], [1672,1654,1674,1673], [1655,1676,1675],
  [1656,1679,1678,1677], [1683,1682,1681], [1691,1690,1689], [1729,1728,1722,1714,1314], [1723,1715,1315], [1724,1716,1316], [1737,1736,1734], [1740,1739,1738,1735], [], [], [1769,1768,1766], [1772,1771,1770,1767],
  [], [], [1257,1083], [], [1799,1780,1750,1701,1270,1096], [1781,1751,1702,1271,1097], [1802,1782], [1783]]

set_option maxRecDepth 12000 in
def plan20 : Rows := [
  [1269,1268,1267,1266,1256,1198,1201,998,996,961,959,684,682,603,592,543,541,453,407,397], [1382,1381,1387,1386,1385,1384,1383,1284,1001,965], [1776,1773,1744,1741,1693,1379,1366,1364,1361,1352,1347,1333,1303,1196,1193,1180,1168,1151,1041], [1777,1774,1745,1742,1694,1380,1367,1365,1362,1353,1348,1334,1304,1197,1194,1181,1169,1152,1042], [334,333,332], [337,336], [], [], [402,399,395], [404,400,396], [423,420], [425,421],
  [], [], [], [504,503,502,448], [507,506,449], [511,509,450], [514], [525], [], [], [539,538,452], [597,594,590],
  [599,595,591], [613,610], [615,611], [], [], [], [659,658,657], [662,661], [666,664], [669], [671], [],
  [], [680,679], [929,927,588,384], [935], [938,937], [940], [942], [], [945], [950], [952], [967,963,958],
  [973], [975], [977], [], [], [], [1018], [1020], [1064,1063,1060,1052,1021], [1061,1053,1022], [1062,1054,1023], [1024],
  [1026], [1081,1080,1077,1069,1027], [1078,1070,1028], [1079,1071,1029], [], [], [1088], [1089], [1090], [1091], [1030], [1031],
  [1032], [1033], [1039], [1040], [1103,1043], [1104,1044], [1105,1045], [1106,1046], [1107,1047], [1113,1112,1111,1110,1108], [1119,1118,1117,1116,1114], [],
  [1134,1133,1129,1120], [1137,1136,1135,1130,1121], [1131,1122], [1132,1123], [1199], [1209,1208,1207,1206,1204], [], [1229,1228,1224,1215], [1232,1231,1230,1225,1216], [1226,1217], [1227,1218], [],
  [1252,1251,1247,1238], [1255,1254,1253,1248,1239], [1249,1240], [1250,1241], [], [1262], [1263], [1264], [1265], [], [], [1277],
  [1278], [1279], [1280], [1281], [1285,1282], [1395,1394], [], [], [], [], [], [],
  [1409,1408], [1368], [1369], [1370], [1422,1371], [1423,1372], [1685,1292,1143], [1293], [1686,1294,1144], [1687,1295,1145], [1692,1301,1150], [1302],
  [1708,1305], [1709,1695,1306,1153], [1710,1696,1307,1154], [1711,1308], [1712,1309], [1311], [1313], [1729,1728,1725,1717,1314], [1726,1718,1315], [1727,1719,1316], [1322,1160], [1323],
  [1324,1161], [1325,1162], [1331,1167], [1332], [1757,1335], [1758,1336,1170], [1759,1337,1171], [1760,1338], [1761,1339], [1345,1178], [1346,1179], [1349],
  [1350], [1351], [], [1775,1743,1363,1195]]

set_option maxRecDepth 12000 in
def plan21 : Rows := [
  [1418,1417,1416,1370,1369], [1406,1404,1375], [1407,1405,1376], [126,124], [129,127], [136], [147], [149], [171,175,173], [179,177], [195,193], [201,205,203],
  [215,213], [221,211,199,183,133], [246,240,237], [242,239], [257,255,227], [277,271,267], [273,269], [306,300], [302], [317], [321,311,297], [313,299],
  [355,353], [358,356], [369,367], [375,373], [411], [414,412], [], [430], [433,431], [447], [457], [],
  [471,465,462], [467,464], [497,491,485], [493,487], [], [], [558,546,528], [548,530], [550,532], [571], [573], [607],
  [], [621], [636,634,331], [], [], [688,675,341], [714,708,704], [710,706], [743,737], [739], [754], [758,748,734],
  [750,736], [773,777,775], [781,779], [797,795], [803,807,805], [817,815], [823,813,801,785,362], [839,837,836,702,265], [871,863,843], [865,845,379], [867,847], [898,890],
  [901,899,891], [893], [913], [916,914], [982], [985,983,732,295], [], [], [1015,1003], [1005], [1007], [1038,1037,1036,1035,1025,1019],
  [1064,1063,1057,1021], [1058,1022], [1059,1023], [1081,1080,1074,1027], [1075,1028], [1076,1029], [1084], [1085], [1086], [1087], [1098,1043], [1099,1044],
  [1100,1045], [1101,1046], [1102,1047], [1113,1112,1111,1109], [1119,1118,1117,1115], [1134,1133,1125], [1137,1136,1135,1126], [1127], [1128], [1149,1148,1147], [1166,1165,1164], [1177,1176,1175,1174],
  [1189,1188], [1192,1191,1190], [1209,1208,1207,1205], [1229,1228,1220], [1232,1231,1230,1221], [1222], [1223], [1252,1251,1243], [1255,1254,1253,1244], [1245], [1246], [],
  [1258], [1259], [1260], [1261], [], [], [], [], [1272], [1273], [1274], [1275],
  [1276], [1300,1299,1298,1297], [1330,1329,1328,1327,1312], [1344,1343,1342,1341], [1357,1356], [1360,1359,1358], [1386,1384], [1387,1385], [1391,1390,1389], [], [], [],
  [1415], [], [1419,1371], [1420,1372], [1401,993,921,441], [1691,1690,1689], [1703,1305], [1704,1695,1306,1153], [1705,1696,1307,1154], [1706,1308], [1707,1309], [1729,1728,1722,1314],
  [1723,1315], [1724,1316], [1737,1736], [1740,1739,1738], [1752,1335], [1753,1336,1170], [1754,1337,1171], [1755,1338], [1756,1339], [1769,1768], [1772,1771,1770], [],
  [], [], [], [], [1403,1374], []]

set_option maxRecDepth 12000 in
def plan22 : Rows := [
  [1409,1408,1402,1396,1400,1006,1004,892,866,864,812,749,738,709,687,635,549,547,492,466,312,301,272,256,241,210], [1500,1499,1505,1504,1503,1502,1501,1498,1497,1496,1495,1494,1493,1492,1491,1490,1489,1488,1487,1486,1485,1413,1011,692,554], [1483,1461,1438,1422,1419,1392,1371], [1484,1462,1439,1423,1420,1393,1372], [125,124], [128,127], [130], [132], [135], [146], [148], [],
  [], [174,172,171,173], [178,176,177], [180], [182], [194,193], [196], [198], [204,202,201,203], [208], [214,212,213], [216],
  [220], [245,243,240,237], [276,274,271,267], [305,303,300], [316,314], [320,318,311,297], [], [340,330,226], [354,353], [357,356], [359], [361],
  [368,367], [374,373], [376], [378], [410], [412,413], [429], [432,431], [434], [437], [], [440],
  [446], [456], [470,468,465,462], [496,494,491,485], [531,529,486,463,238], [557,552,546,528], [570], [572], [], [], [606], [620],
  [623], [], [674,633,254], [713,711,708,704], [742,740,737], [753,751], [757,755,748,734], [], [776,774,773,775], [780,778,779], [782], [784],
  [796,795], [798], [800], [806,804,803,805], [810], [816,814,815], [818], [822], [838,837,836,702,265], [841,840,703,266], [846,844,705,268], [861,860,707,270],
  [870,868,863,843], [897,894,890], [899,900,895,891], [912,909], [915,914,910], [917], [], [920], [981], [984,983,732,295], [986], [989,733,296],
  [], [992,735,298], [1014,1009,1003], [], [], [1377], [1378], [1366], [1367], [], [1386,1381], [1387,1382],
  [1397,747,310], [], [1406], [1407], [1414,1410], [1509,1508,1506], [1514,1513], [1523,1522], [1526,1525,1524,1515,1510], [1528,1527,1516,1511], [], [],
  [], [], [], [], [], [], [], [], [], [1545,1544], [], [],
  [], [], [], [], [1567,1566,1562], [1575,1574], [1586,1585,1578,1570], [1590,1589,1587,1424], [1594,1593,1425], [1600,1599,1595,1591,1426], [1427], [1428],
  [1429], [1604,1430], [1606,1431], [1610,1432], [1611,1433], [1434], [1614,1435], [1618,1436], [1619,1437], [1440], [1441], [1442],
  [1626,1443], [1627,1444], [1634,1633,1629], [1642,1641], [1653,1652,1645,1637], [1445], [1656,1546,1446], [1658,1547,1447], [1662,1549,1449], [1663,1550,1450], [1451], [1666,1551,1452],
  [1670,1553,1454], [1671,1554,1455], [1463], [1464], [1465], [1678,1558,1466], [1679,1559,1467], [], [], [], [], [],
  [1421], []]

set_option maxRecDepth 12000 in
def plan23 : Rows := [
  [1598,1597,1600,1599,78,1596,1595,1594,1593,1592,1591,1590,1589,1588,1587,1428,1427], [1622,1621,1620,1612,1602,1442,1441], [1674,1673,1672,1664,1654,75,1465,1464,1457,631,576,152], [1650,1648,1639,1631,1583,1581,1572,1564,1556,1479,1459], [1651,1649,1640,1632,1584,1582,1573,1565,1557,1480,1460], [219,154], [260], [262], [], [324], [629,627], [639],
  [641], [], [700,695], [697], [761], [821,578], [1370,1369], [1375], [1376], [1384], [1385], [1391,1390],
  [], [1404], [1405], [], [], [1418,1417], [1504,1502,1495,1491,1488], [1505,1503,1496,1492,1489], [1521,1520,1518,1519,1512,1507], [1527,1525,1513,1508], [1528,1526,1514,1509], [1541,1540,1539,1534,1529],
  [], [], [1603], [1605], [], [1607,1432], [1608,1433], [1613], [], [1615,1436], [1616,1437], [],
  [1623,1443], [1624,1444], [1655,1546], [1657,1547], [1548,1448], [1659,1549,1449], [1660,1550,1450], [1665,1551], [1552,1453], [1667,1553,1454], [1668,1554,1455], [1555,1458],
  [1675,1558,1466], [1676,1559,1467], [1628,1561], [1635,1568,1471], [1636,1569], [1643,1576,1475], [1644,1577], [], [1647,1580,1478]]

set_option maxRecDepth 12000 in
def plan24 : Rows := [
  [1586,1585,1579,1578,1575,1574,1571,1570,1567,1566,1563,1562,74,820,696,218], [1600,1599,1595,1594,1593,1591,1590,1589,1587,77,1598,1597,1596,1592,1588,1428,1427,1426,1425,1424], [1653,1652,1646,1645,1642,1641,1638,1637,1634,1633,1630,1629], [106,105,92,91,1783,1781,85,1656,1655,1604,1603,1546,1530,1446,1430,1346,1342,1179,1175], [96,95,96,95,1785,1784,94,1680,1658,1657,1606,1605,1547,1531,1447,1431,1349,1317,1287,1155,1138], [5,110,5,100,1682,1662,1659,1610,1607,1549,1532,1449,1432,1320,1290,1157,1140], [4,111,4,101,1683,1663,1660,1611,1608,1550,1533,1450,1433,1321,1291,1158,1141], [106,105,1793,1791,106,105,1666,1665,1614,1613,1551,1535,1452,1435,1351], [5,110,110,5,86,1748,1699,1686,1670,1667,1618,1615,1553,1536,1454,1436,1324,1294,1161,1144,1094,1032], [4,111,111,4,87,1749,1700,1687,1671,1668,1619,1616,1554,1537,1455,1437,1325,1295,1162,1145,1095,1033], [5,5,86,1678,1675,1626,1623,1558,1542,1466,1443], [4,4,87,1679,1676,1627,1624,1559,1543,1467,1444],
  [153,151], [259], [261], [323], [], [577,575], [628,627], [630], [638], [640], [699,695], [760],
  [], [1023,1022,1020,1019,1018], [1029,1028,1026,1025,1024], [1047,1046,1040,1036,1031], [1051,1050,1048], [1054,1053], [1059,1058,1056,1055], [1062,1061], [], [], [1068,1067,1065], [1071,1070],
  [1076,1075,1073,1072], [1079,1078], [], [], [1085,1087,1086,1083,1082], [1089,1091,1090], [1102,1101,1097,1093], [1107,1106], [1123,1122,1121,1114,1108], [1128,1127,1124,1126,1115,1109], [1132,1131,1130,1116,1110], [1136,1118,1112],
  [1137,1119,1113], [1185,1184,1183,1172,1159,1142], [1187,1173,1163,1146], [1191,1176,1165,1148], [1192,1177,1166,1149], [1196,1180,1168,1151], [1197,1181,1169,1152], [1214,1213,1210,1212], [1218,1217,1216], [1223,1222,1219,1221], [1227,1226,1225], [1231],
  [1232], [1237,1236,1233,1235,1203], [1241,1240,1239,1204], [1246,1245,1242,1244,1205], [1250,1249,1248,1206], [1254,1208], [1255,1209], [1259,1261,1260,1257], [1263,1265,1264], [1267,1256,1269,1268], [1276,1275,1271], [1281,1280],
  [1309,1308,1302,1298,1293,1289], [1316,1315,1313,1312,1311,1310], [1339,1338,1332,1328,1323,1319], [1355,1340,1326,1296,1034], [1359,1343,1329,1299,1037], [1360,1344,1330,1300,1038], [1364,1352,1347,1333,1303,1041], [1365,1353,1348,1334,1304,1042], [1472,1448], [1476,1468,1453], [1456], [1458],
  [1481,1473,1469,1459], [1482,1474,1470,1460], [1461,1438], [1462,1439], [1494,1485], [1498,1490,1486], [1487], [1504,1495,1491,1488,1499], [1505,1496,1492,1489,1500], [1511], [1516,1506], [1521,1520,1519,1517,1512,1507],
  [], [1527,1513,1508,1522], [1528,1514,1509,1523], [1569,1548], [1577,1561,1552], [1555], [1583,1572,1564,1556], [1584,1573,1565,1557], [1636], [1644,1628], [], [1650,1639,1631],
  [1651,1640,1632], [1707,1706,1702,1698], [1712,1711], [1716,1715,1713], [1719,1718], [1724,1723,1721,1720], [1727,1726], [], [], [1733,1732,1731], [1735], [1739],
  [1740], [1744], [1745], [1756,1755,1751,1747], [1761,1760], [1765,1764,1763,1684], [1767,1688], [1771,1690], [1772,1691], [1776,1693], [1777,1694], [1787],
  [1789,1661,1609], [1795,1778], [1797,1779,1669,1617], [], [1677,1625]]

set_option maxRecDepth 12000 in
def plan25 : Rows := [
  [1064,1063,1054,1053,1052,1051,1050,1049,1048,1062,1061,1060,1059,1058,1057,1056,1055,1023,1022,1021,1020,1019,1018], [1081,1080,1071,1070,1069,1068,1067,1066,1065,59,1079,1078,1077,1076,1075,1074,1073,1072,1029,1028,1027,1026,1025,1024,905,808,417,206], [1729,1728,1719,1718,1717,1716,1715,1714,1713,1727,1726,1725,1724,1723,1722,1721,1720,1316,1315,1314,1313,1312,1311,1310,64,883,793,393,191], [98,97,96,95,93,1785,1784,1680,1658,1657,1606,1605,1547,1531,1447,1431,1349,1317,1287,1155,1138], [104,103,1681,1318,1288,1156,1139], [98,97,5,97,1682,1662,1659,1610,1607,1549,1532,1449,1432,1320,1290,1157,1140], [98,98,4,98,1683,1663,1660,1611,1608,1550,1533,1450,1433,1321,1291,1158,1141], [90,89,84,1746,1697,1685,1322,1292,1160,1143,1092,1030], [108,107,5,107,86,1748,1699,1686,1670,1667,1618,1615,1553,1536,1454,1436,1324,1294,1161,1144,1094,1032], [108,108,4,108,87,1749,1700,1687,1671,1668,1619,1616,1554,1537,1455,1437,1325,1295,1162,1145,1095,1033], [104,103,90,89,89,1758,1753,1709,1704,1695,1336,1306,1278,1273,1170,1153,1104,1099,1044], [104,104,90,90,90,1759,1754,1710,1705,1696,1337,1307,1279,1274,1171,1154,1105,1100,1045],
  [137,139,138], [142,141], [164,163], [167,166], [187,186,185], [232,229], [233,230], [282,279], [283,280], [287], [288], [292,289],
  [], [309], [348,345], [349,346], [365,364], [371,370], [388,387,386,344,228], [442,418,390,380], [473,475,474], [478,477], [498,488,482], [489,483],
  [520,516], [517], [522,518], [535], [537,560], [719,716], [720,717], [724], [725], [729,726], [], [746],
  [766,765], [769,768], [789,788,787], [831], [], [833], [854], [858,873], [922,906,880], [932], [956], [1087,1086,1084,1083,1082],
  [1091,1090,1088], [1123,1122,1120,1114,1108], [1128,1127,1125,1124,1115,1109], [1132,1131,1129,1116,1110], [1117,1111], [1133,1118,1112], [1134,1119,1113], [1185,1184,1182,1172,1159,1142], [1186,1173,1163,1146], [1174,1164,1147], [1188,1176,1165,1148], [1189,1177,1166,1149],
  [1178,1167,1150], [1193,1180,1168,1151], [1194,1181,1169,1152], [1214,1213,1211,1210], [1218,1217,1215], [1223,1222,1220,1219], [1227,1226,1224], [], [1228], [1229], [1237,1236,1234,1233,1203], [1241,1240,1238,1204],
  [1205,1246,1245,1243,1242], [1206,1250,1249,1247], [1207], [1251,1208], [1252,1209], [1261,1260,1258,1257], [1265,1264,1262], [1256,1269,1268,1266], [1354,1340,1326,1296,1034], [1341,1327,1297,1035], [1356,1343,1329,1299,1037], [1357,1344,1330,1300,1038],
  [1350,1345,1331,1301,1039], [1361,1352,1347,1333,1303,1041], [1362,1353,1348,1334,1304,1042], [1428,1427,1425,1424], [1442,1441,1434,1429], [1465,1464,1457,1451,1445], [1471,1448], [1468,1475,1453], [1473,1469,1479,1459], [1474,1470,1480,1460], [1493,1485], [1490,1497,1486],
  [1495,1491,1502,1488], [1496,1492,1503,1489], [1510], [1506,1515], [1521,1520,1512,1507,1518], [1513,1508,1525], [1514,1509,1526], [1541,1540,1534,1529], [1568,1548], [], [1561,1576,1552], [1562],
  [1571,1563], [1572,1564,1581,1556], [1573,1565,1582,1557], [1574,1566], [1575,1567], [], [1587], [1598,1597,1592,1588], [1593,1589], [1594,1590], [1622,1621,1612,1602], [1635],
  [], [1628,1643], [1629], [1638,1630], [1639,1631,1648], [1640,1632,1649], [1641,1633], [1642,1634], [1674,1673,1664,1654], [1733,1732,1730], [1734], [],
  [1736], [1737], [], [1741], [1742], [1765,1764,1762,1684], [1766,1688], [1689], [1768,1690], [1769,1691], [1692], [1773,1693],
  [1774,1694], [1786], [1788,1661,1609], [1794,1778], [1796,1779,1669,1617], [1790,1780,1750,1701,1270,1096], [1792,1782]]

set_option maxRecDepth 12000 in
def plan26 : Rows := [
  [121,117,113,111,108,101,98,87,1777,1774,1772,1769,1749,1745,1742,1740,1737,1729,1700,1694,1691,1687,1683,1679,1676,1674,1671,1668,1663,1660,1627,1624,1622,1619,1616,1611,1608,1598,1559,1554,1550,1543,1541,1537,1533,1521,1484,1467,1465,1462,1455,1450,1444,1442,1439,1437,1433,1428,1423,1420,1418,1393,1391,1380,1372,1370,1367,1365,1362,1360,1357,1353,1348,1344,1334,1330,1325,1321,1304,1300,1295,1291,1255,1252,1232,1229,1209,1197,1194,1192,1189,1181,1177,1169,1166,1162,1158,1152,1149,1145,1141,1137,1134,1119,1113,1095,1081,1064,1042,1038,1033], [90,1782,1780,109,84,1654,1602,1529,1445,1429,1345,1341,1178,1174], [92,88,1783,1781,88,85,1656,1655,1604,1603,1546,1530,1446,1430,1346,1342,1179,1175], [96,102,1785,1784,94,93,1680,1658,1657,1606,1605,1547,1531,1447,1431,1349,1317,1287,1155,1138], [104,1792,1790,99,1664,1612,1534,1451,1434,1350], [106,102,1793,1791,102,1666,1665,1614,1613,1551,1535,1452,1435,1351], [115,1801,1800,1795,1794,1787,1786,1778,1767,1766,1735,1734,1688,1421,1355,1354,1340,1326,1296,1187,1186,1173,1163,1146,1034], [119,1803,1798,1797,1796,1789,1788,1779,1677,1669,1661,1625,1617,1609,1416,1389,1368], [123,1802,1799,109,99,109,1775,1770,1743,1738,1672,1620,1539,1463,1440,1363,1358,1253,1230,1195,1190,1135], [1023,1021,1020,1019,1018], [1029,1027,1026,1025,1024], [1045,1039,1035,1030],
  [1047,1043,1040,1036,1031], [1051,1048,1049], [1054,1052], [1059,1056,1055,1057], [1062,1060], [1068,1065,1066], [1071,1069], [1076,1073,1072,1074], [1079,1077], [1087,1083,1085,1084,1082], [1091,1089,1088], [1100,1096,1092],
  [1102,1098,1097,1093], [1105], [1107,1103], [1123,1121,1120,1114,1108], [1128,1124,1126,1125,1115,1109], [1132,1130,1129,1116,1110], [1154,1150,1147,1143,1139,1111], [1171,1167,1164,1160,1156,1117], [1185,1183,1182,1172,1159,1142], [1214,1210,1212,1211], [1218,1216,1215], [1223,1219,1221,1220],
  [1227,1225,1224], [1237,1233,1235,1234,1203], [1241,1239,1238,1204], [1246,1242,1244,1243,1205], [1250,1248,1247,1206], [1261,1257,1259,1258], [1265,1263,1262], [1269,1267,1266,1256], [1274,1270], [1276,1272,1271], [1279], [1281,1277],
  [1307,1301,1297,1292,1288], [1309,1305,1302,1298,1293,1289], [1316,1314,1313,1312,1311,1310], [1337,1331,1327,1322,1318], [1339,1335,1332,1328,1323,1319], [1376,1374,1373], [1378], [1382], [1385,1383], [1387], [1395,1388], [1405,1403],
  [1407], [1409,1402], [1460,1458,1457,1456,1453,1448], [1470,1468], [1474], [1480,1478,1475,1471,1477], [1482,1476,1472], [1489,1487,1486,1485], [1492,1490], [1496], [1500], [1503,1501,1497,1493],
  [1505,1498,1494], [1509,1506,1507], [1514,1512], [1523,1517], [1526,1524,1515,1510,1518], [1528,1516,1511,1519], [1545,1538], [1557,1555,1552,1548], [1565,1561], [1567,1563,1562], [1573], [1575,1571],
  [1582,1580,1576,1568], [1584,1577,1569], [1586,1579,1578,1570], [1590,1587,1588,1424], [1594,1592,1425], [1600,1595,1591,1596,1426], [1632,1628], [1634,1630,1629], [1640], [1642,1638], [1649,1647,1643,1635], [1651,1644,1636],
  [1653,1646,1645,1637], [1696,1692,1689,1685,1681,1207], [1705,1701,1697], [1707,1703,1702,1698], [1710], [1712,1708], [1716,1713,1714], [1719,1717], [1724,1721,1720,1722], [1727,1725], [1733,1731,1730], [1754,1750,1746],
  [1756,1752,1751,1747], [1759], [1761,1757], [1765,1763,1762,1684]]

set_option maxRecDepth 12000 in
def plan27 : Rows := [
  [120,116,112,110,107,100,97,86,1776,1773,1771,1768,1748,1744,1741,1739,1736,1728,1699,1693,1690,1686,1682,1678,1675,1673,1670,1667,1662,1659,1626,1623,1621,1618,1615,1610,1607,1597,1558,1553,1549,1542,1540,1536,1532,1520,1483,1466,1464,1461,1454,1449,1443,1441,1438,1436,1432,1427,1422,1419,1417,1392,1390,1379,1371,1369,1366,1364,1361,1359,1356,1352,1347,1343,1333,1329,1324,1320,1303,1299,1294,1290,1254,1251,1231,1228,1208,1196,1193,1191,1188,1180,1176,1168,1165,1161,1157,1151,1148,1144,1140,1136,1133,1118,1112,1094,1080,1063,1041,1037,1032], [89,1782,1780,109,84,1654,1602,1529,1445,1429,1345,1341,1178,1174], [91,88,1783,1781,88,85,1656,1655,1604,1603,1546,1530,1446,1430,1346,1342,1179,1175], [95,102,1785,1784,94,93,1680,1658,1657,1606,1605,1547,1531,1447,1431,1349,1317,1287,1155,1138], [103,1792,1790,99,1664,1612,1534,1451,1434,1350], [105,102,1793,1791,102,1666,1665,1614,1613,1551,1535,1452,1435,1351], [114,1801,1800,1795,1794,1787,1786,1778,1767,1766,1735,1734,1688,1421,1355,1354,1340,1326,1296,1187,1186,1173,1163,1146,1034], [118,1803,1798,1797,1796,1789,1788,1779,1677,1669,1661,1625,1617,1609,1416,1389,1368], [122,1802,1799,109,99,109,1775,1770,1743,1738,1672,1620,1539,1463,1440,1363,1358,1253,1230,1195,1190,1135], [1022,1021,1020,1019,1018], [1028,1027,1026,1025,1024], [1044,1039,1035,1030],
  [1046,1043,1040,1036,1031], [1050,1048,1049], [1053,1052], [1058,1056,1055,1057], [1061,1060], [1067,1065,1066], [1070,1069], [1075,1073,1072,1074], [1078,1077], [1086,1083,1085,1084,1082], [1090,1089,1088], [1099,1096,1092],
  [1101,1098,1097,1093], [1104], [1106,1103], [1122,1121,1120,1114,1108], [1127,1124,1126,1125,1115,1109], [1131,1130,1129,1116,1110], [1153,1150,1147,1143,1139,1111], [1170,1167,1164,1160,1156,1117], [1184,1183,1182,1172,1159,1142], [1213,1210,1212,1211], [1217,1216,1215], [1222,1219,1221,1220],
  [1226,1225,1224], [1236,1233,1235,1234,1203], [1240,1239,1238,1204], [1245,1242,1244,1243,1205], [1249,1248,1247,1206], [1260,1257,1259,1258], [1264,1263,1262], [1268,1267,1266,1256], [1273,1270], [1275,1272,1271], [1278], [1280,1277],
  [1306,1301,1297,1292,1288], [1308,1305,1302,1298,1293,1289], [1315,1314,1313,1312,1311,1310], [1336,1331,1327,1322,1318], [1338,1335,1332,1328,1323,1319], [1375,1374,1373], [1377], [1381], [1384,1383], [1386], [1394,1388], [1404,1403],
  [1406], [1408,1402], [1459,1458,1457,1456,1453,1448], [1469,1468], [1473], [1479,1478,1475,1471,1477], [1481,1476,1472], [1488,1487,1486,1485], [1491,1490], [1495], [1499], [1502,1501,1497,1493],
  [1504,1498,1494], [1508,1506,1507], [1513,1512], [1522,1517], [1525,1524,1515,1510,1518], [1527,1516,1511,1519], [1544,1538], [1556,1555,1552,1548], [1564,1561], [1566,1563,1562], [1572], [1574,1571],
  [1581,1580,1576,1568], [1583,1577,1569], [1585,1579,1578,1570], [1589,1587,1588,1424], [1593,1592,1425], [1599,1595,1591,1596,1426], [1631,1628], [1633,1630,1629], [1639], [1641,1638], [1648,1647,1643,1635], [1650,1644,1636],
  [1652,1646,1645,1637], [1695,1692,1689,1685,1681,1207], [1704,1701,1697], [1706,1703,1702,1698], [1709], [1711,1708], [1715,1713,1714], [1718,1717], [1723,1721,1720,1722], [1726,1725], [1732,1731,1730], [1753,1750,1746],
  [1755,1752,1751,1747], [1758], [1760,1757], [1764,1763,1762,1684]]

def negativePlan : ℕ → Rows
  | 0 => plan0
  | 1 => plan1
  | 2 => plan2
  | 3 => plan3
  | 4 => plan4
  | 5 => plan5
  | 6 => plan6
  | 7 => plan7
  | 8 => plan8
  | 9 => plan9
  | 10 => plan10
  | 11 => plan11
  | 12 => plan12
  | 13 => plan13
  | 14 => plan14
  | 15 => plan15
  | 16 => plan16
  | 17 => plan17
  | 18 => plan18
  | 19 => plan19
  | 20 => plan20
  | 21 => plan21
  | 22 => plan22
  | 23 => plan23
  | 24 => plan24
  | 25 => plan25
  | 26 => plan26
  | 27 => plan27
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

def negativeRead := negativeIndex.get
def negativeBasis : Rows := negativeIndex.rows

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeShape : basisShape negativeBasis 28 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeNodup : negativeBasis.all (fun r => decide r.Nodup) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem negativeCovered : baseHintsCheck negativeBase negativeRead negativeSeed = true := by decide +kernel

set_option maxRecDepth 18000 in
def rightTrie0 : ResidueTrie :=
  .z

set_option maxRecDepth 18000 in
def rightTrie1 : ResidueTrie :=
  (.e .z)

set_option maxRecDepth 18000 in
def rightTrie2 : ResidueTrie :=
  (.b 6 (.b 9 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 12 (.e .z) (.b 14 (.b 18 (.e .z) (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z)))) (.b 19 (.b 31 (.e .z)
  (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 31 (.b 50 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.e .z) .z))))))) (.b 7 (.b 16 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45
  (.e .z) .z))) (.b 24 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42
  (.b 45 (.e .z) .z) .z))))) (.b 8 (.b 12 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) .z))) (.b 16 (.b 35 (.e .z) .z) (.b 24 (.b 35 (.e .z) .z) (.b 26 (.b 35 (.e
  .z) .z) .z)))) (.b 9 (.b 16 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 24 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 26 (.b 45 (.e .z) .z) (.b 28 (.e .z) (.b 30 (.b 46
  (.e .z) (.b 48 (.e .z) .z)) (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) (.b 46 (.b 49 (.e .z) .z) .z)))))))) (.b 11 (.e .z) (.b 12 (.b 16 (.b
  25 (.e .z) (.b 27 (.e .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 24 (.b 27 (.e .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 26 (.b
  28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))))) (.b 13 (.b 14 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e
  .z) .z))) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 31 (.b 50 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.e .z) .z))))) (.b 15 (.b 19 (.b 31
  (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 50 (.e .z) .z) (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z)
  .z) .z))))) (.b 16 (.b 25 (.b 35 (.e .z) .z) (.b 27 (.b 35 (.e .z) .z) (.b 28 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)))) (.b 17 (.b 24 (.b
  28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))))
  (.b 18 (.b 31 (.b 50 (.e .z) .z) .z) (.b 19 (.b 31 (.b 34 (.e .z) .z) .z) (.b 24 (.b 27 (.b 35 (.e .z) .z) (.b 28 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z)
  (.b 45 (.e .z) .z)) .z))) (.b 25 (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)) (.b 26 (.b 28 (.b 35 (.e .z) .z) (.b 35
  (.b 45 (.e .z) .z) .z)) (.b 28 (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z)) (.b 29 (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) .z) (.b
  31 (.b 32 (.e .z) (.b 34 (.b 50 (.e .z) .z) .z)) (.b 32 (.b 47 (.b 48 (.e .z) .z) .z) (.b 35 (.b 42 (.b 45 (.e .z) .z) .z) .z))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie3 : ResidueTrie :=
  (.b 4 (.b 8 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 13 (.e .z) (.b 15 (.b 19 (.e .z) (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 18 (.b 30 (.e .z)
  (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 30 (.b 51 (.e .z) .z) (.b 32 (.b 51 (.e .z) .z) (.b 34 (.e .z) .z))))))) (.b 5 (.b 16 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45
  (.e .z) .z))) (.b 24 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42
  (.b 45 (.e .z) .z) .z))))) (.b 8 (.b 11 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 14 (.b 21 (.e .z) (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 16 (.e .z)
  (.b 20 (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z))) (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b
  38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z)))))))))) (.b 9 (.b 13 (.b 28 (.e .z) .z) (.b 28 (.b 34 (.e .z) .z) .z)) (.b 10 (.b 16 (.b 28 (.e .z) (.b 43 (.e
  .z) (.b 45 (.e .z) .z))) (.b 24 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z)
  .z)) (.b 42 (.b 45 (.e .z) .z) .z))))) (.b 11 (.b 13 (.e .z) (.b 15 (.b 19 (.e .z) (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 18 (.b 30 (.e .z) (.b 32
  (.e .z) (.b 50 (.e .z) .z))) (.b 30 (.b 51 (.e .z) .z) (.b 32 (.b 51 (.e .z) .z) (.b 34 (.e .z) .z)))))) (.b 13 (.b 14 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z)
  .z))) (.b 16 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 24 (.b 28 (.e .z) (.b 43 (.e .z) (.b
  45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 33 (.b 50 (.e
  .z) .z) (.b 35 (.e .z) (.b 42 (.b 45 (.e .z) .z) .z)))))))))) (.b 14 (.b 21 (.b 25 (.e .z) (.b 27 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b 23 (.b 25 (.e .z) (.b
  27 (.e .z) (.b 40 (.e .z) .z))) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z) .z))))) (.b 15 (.b 16
  (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 32 (.b
  35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z) .z) .z)))))) (.b 16 (.b 21 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 23 (.b 40 (.e .z) .z) (.b 25 (.e
  .z) (.b 27 (.e .z) (.b 28 (.b 34 (.e .z) .z) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z) (.b
  43 (.b 44 (.e .z) .z) .z))))))))) (.b 18 (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 19 (.b 31 (.b 34 (.e .z) .z) .z) (.b 20 (.b 23 (.b 25 (.e .z) (.b 27 (.e
  .z) (.b 40 (.e .z) .z))) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z))) (.b 22 (.b 27 (.b 41 (.e .z) .z) .z) (.b 24 (.b
  27 (.e .z) (.b 28 (.b 34 (.e .z) .z) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)))) (.b 25 (.b 38 (.b 41 (.e .z) .z)
  .z) (.b 26 (.b 28 (.b 34 (.e .z) .z) (.b 34 (.b 45 (.e .z) .z) .z)) (.b 27 (.b 28 (.b 42 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z)))
  (.b 28 (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z) (.b 29 (.b 42 (.b 45 (.e .z) .z) .z) (.b 31 (.b 32 (.b 34 (.e .z) (.b 51 (.e .z) .z)) (.b 34 (.b 50 (.e
  .z) .z) .z)) (.b 34 (.b 42 (.b 45 (.e .z) .z) .z) .z))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie4 : ResidueTrie :=
  (.b 4 (.b 13 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) .z))) (.b 17 (.b 34 (.e .z) .z) (.b 25 (.b 34 (.e .z) .z) (.b 27 (.b 34 (.e .z) .z) .z)))) (.b 5 (.b
  6 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 16 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 24 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 26 (.b 45 (.e .z) .z) (.b 28 (.e
  .z) (.b 30 (.b 46 (.e .z) (.b 48 (.e .z) .z)) (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) (.b 46 (.b 49 (.e .z) .z) .z))))))))) (.b 6 (.b 10
  (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 15 (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b 17 (.e .z) (.b 21 (.b 22 (.e .z) (.b 38 (.e .z)
  (.b 40 (.e .z) .z))) (.b 23 (.b 40 (.e .z) .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z) (.b 43 (.b 44
  (.e .z) .z) .z)))))))))) (.b 7 (.b 13 (.b 28 (.e .z) .z) (.b 28 (.b 34 (.e .z) .z) .z)) (.b 10 (.b 16 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 24 (.b 43 (.e .z) (.b 45
  (.e .z) .z)) (.b 26 (.b 45 (.e .z) .z) (.b 28 (.e .z) (.b 30 (.b 46 (.e .z) (.b 48 (.e .z) .z)) (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) (.b 42 (.b 45 (.e .z)
  .z) (.b 46 (.b 49 (.e .z) .z) .z)))))))) (.b 11 (.b 13 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) .z))) (.b 17 (.b 34 (.e .z) .z) (.b 25 (.b 34 (.e .z) .z) (.b 27
  (.b 34 (.e .z) .z) .z)))) (.b 12 (.b 28 (.b 34 (.e .z) .z) .z) (.b 13 (.b 17 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 25 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 27
  (.b 28 (.e .z) (.b 35 (.e .z) .z)) .z))) (.b 14 (.b 21 (.b 25 (.e .z) (.b 27 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b 23 (.b 25 (.e .z) (.b 27 (.e .z) (.b
  40 (.e .z) .z))) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z) .z))))) (.b 15 (.b 16 (.b 38 (.e .z)
  (.b 40 (.e .z) .z)) .z) (.b 16 (.b 21 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 23 (.b 40 (.e .z) .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 29 (.b 43 (.e .z) (.b 45
  (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z) (.b 43 (.b 44 (.e .z) .z) .z))))))) (.b 17 (.b 28 (.b 34 (.e .z) .z) .z) (.b 20 (.b 23 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40
  (.e .z) .z))) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z))) (.b 22 (.b 27 (.b 41 (.e .z) .z) .z) (.b 24 (.b 27 (.e .z)
  (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)) (.b 25 (.b 28 (.b 34 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z)) (.b 27 (.b 28 (.b 34 (.e .z) (.b 42 (.e .z) .z))
  (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z))) (.b 28 (.b 30 (.b 33 (.e .z) .z) (.b 33 (.b 47 (.e .z) (.b 49 (.e .z) .z)) .z)) (.b 29 (.b 42 (.b 45
  (.e .z) .z) .z) (.b 30 (.b 33 (.b 46 (.e .z) (.b 48 (.e .z) .z)) .z) (.b 33 (.b 46 (.b 49 (.e .z) .z) .z) .z)))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie5 : ResidueTrie :=
  (.b 5 (.e .z) (.b 6 (.b 17 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 25 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 27 (.b 29 (.e .z)
  (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z))))) (.b 7 (.b 8 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 13 (.e .z) (.b
  15 (.b 19 (.e .z) (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 18 (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 30 (.b 51 (.e .z) .z) (.b 32
  (.b 51 (.e .z) .z) (.b 34 (.e .z) .z))))))) (.b 8 (.b 17 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 25 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 27 (.b 44 (.e .z) .z) (.b
  29 (.e .z) (.b 31 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 33 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) (.b 47 (.b 48 (.e .z) .z) .z)))))))) (.b 9
  (.b 13 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) .z))) (.b 17 (.b 34 (.e .z) .z) (.b 25 (.b 34 (.e .z) .z) (.b 27 (.b 34 (.e .z) .z) .z)))) (.b 12 (.b 15 (.b
  30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 18 (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 30 (.b 51 (.e .z) .z) (.b 32 (.b 51 (.e .z) .z) (.b
  34 (.e .z) .z))))) (.b 13 (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))))) (.b 25 (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e
  .z) (.b 44 (.e .z) .z)))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z))))) (.b 14 (.b 18 (.b 30
  (.e .z) (.b 32 (.e .z) (.b 34 (.e .z) (.b 50 (.e .z) .z)))) (.b 30 (.b 51 (.e .z) .z) (.b 32 (.b 51 (.e .z) .z) (.b 33 (.b 34 (.e .z) .z) (.b 34 (.b 51 (.e .z)
  .z) .z))))) (.b 16 (.b 25 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b
  43 (.b 44 (.e .z) .z) .z)))) (.b 17 (.b 24 (.b 34 (.e .z) .z) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))))
  (.b 18 (.b 30 (.b 35 (.e .z) .z) .z) (.b 19 (.b 30 (.b 51 (.e .z) .z) .z) (.b 24 (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e
  .z) .z)) .z)) (.b 25 (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))) (.b 27 (.b 29 (.b 34 (.e .z) .z) (.b 34
  (.b 44 (.e .z) .z) .z)) (.b 28 (.b 33 (.b 47 (.e .z) (.b 49 (.e .z) .z)) .z) (.b 29 (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z)) (.b
  30 (.b 33 (.e .z) (.b 35 (.b 51 (.e .z) .z) .z)) (.b 33 (.b 46 (.b 49 (.e .z) .z) .z) (.b 34 (.b 43 (.b 44 (.e .z) .z) .z) .z))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie6 : ResidueTrie :=
  (.b 4 (.b 7 (.e .z) (.b 9 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) .z))) (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e
  .z) .z))))) (.b 25 (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z)))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z)
  .z)) (.b 43 (.b 44 (.e .z) .z) .z))))))) (.b 5 (.b 14 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b
  31 (.b 50 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.e .z) .z))))) (.b 7 (.b 9 (.b 28 (.e .z) .z) (.b 11 (.e .z) (.b 14 (.b 31 (.e .z) (.b 33 (.e .z) (.b
  51 (.e .z) .z))) (.b 16 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 24 (.b 28 (.e .z) (.b 43
  (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 33
  (.b 50 (.e .z) .z) (.b 35 (.e .z) (.b 42 (.b 45 (.e .z) .z) .z)))))))))))) (.b 8 (.b 29 (.b 35 (.e .z) .z) .z) (.b 9 (.b 11 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e
  .z) .z))) (.b 17 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 25 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 27 (.b 28 (.e .z) (.b 35 (.e .z) .z)) .z)))) (.b 10 (.b 14 (.b 31
  (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 31 (.b 50 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35
  (.e .z) .z))))) (.b 11 (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))))) (.b 25 (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z)
  (.b 44 (.e .z) .z)))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z))))) (.b 14 (.b 17 (.b 36 (.e
  .z) .z) (.b 18 (.e .z) (.b 20 (.b 36 (.e .z) .z) (.b 22 (.b 36 (.e .z) .z) (.b 30 (.b 33 (.e .z) (.b 51 (.e .z) .z)) (.b 32 (.b 51 (.e .z) .z) (.b 33 (.b 34
  (.e .z) .z) (.b 34 (.b 51 (.e .z) .z) .z)))))))) (.b 16 (.b 18 (.b 20 (.e .z) (.b 22 (.e .z) (.b 37 (.e .z) .z))) (.b 20 (.b 36 (.e .z) .z) (.b 22 (.b 36 (.e .z) .z)
  .z))) (.b 17 (.b 24 (.b 28 (.e .z) (.b 35 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 26 (.b 28 (.e .z) (.b 35 (.e .z) (.b 45 (.e .z) .z))) (.b 28 (.b 42 (.e
  .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z)))))) (.b 18 (.b 20 (.b 23 (.e .z) .z) (.b
  23 (.b 37 (.e .z) .z) (.b 30 (.b 35 (.e .z) .z) .z))) (.b 19 (.b 30 (.b 33 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 20 (.b 23 (.b 36 (.e .z) .z) .z) (.b 25 (.b 26
  (.b 28 (.e .z) (.b 35 (.e .z) (.b 45 (.e .z) .z))) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z))
  .z)))) (.b 27 (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z)) (.b 28 (.b 43 (.b 44 (.e .z) .z) .z) (.b 29 (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)
  (.b 30 (.b 33 (.b 35 (.e .z) (.b 50 (.e .z) .z)) (.b 35 (.b 51 (.e .z) .z) .z)) (.b 35 (.b 43 (.b 44 (.e .z) .z) .z) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie7 : ResidueTrie :=
  (.b 4 (.b 7 (.b 19 (.e .z) (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 12 (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) .z)) (.b 5 (.b 19 (.b
  31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 50 (.e .z) .z) (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e
  .z) .z) .z))))) (.b 6 (.b 9 (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b 12 (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 20 (.b
  24 (.e .z) (.b 26 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 22 (.b 24 (.e .z) (.b 26 (.e .z) (.b 41 (.e .z) .z))) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z) .z))
  (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) .z))))))) (.b 7 (.b 11 (.b 19 (.e .z) (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 16
  (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 32 (.b
  35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z) .z) .z))))))) (.b 8 (.b 20 (.b 24 (.e .z) (.b 26 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 22
  (.b 24 (.e .z) (.b 26 (.e .z) (.b 41 (.e .z) .z))) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z)
  .z))))) (.b 9 (.b 16 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z) (.b 10 (.b 19 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 50 (.e .z)
  .z) (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z) .z) .z))))) (.b 11 (.b 12 (.b 30 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) .z) (.b
  12 (.b 16 (.b 37 (.e .z) .z) (.b 19 (.e .z) (.b 21 (.b 37 (.e .z) .z) (.b 23 (.b 37 (.e .z) .z) (.b 31 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 32 (.b 35 (.e
  .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z) .z) .z)))))))) (.b 16 (.b 18 (.b 37 (.e .z) .z) (.b 20 (.e .z) (.b 22 (.e .z) (.b 24 (.b 38 (.e .z) (.b 40
  (.e .z) .z)) (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) .z)))))) (.b 18 (.b 23 (.b 37 (.e .z) .z) .z) (.b 19 (.b 30 (.b 33 (.e .z) (.b 51
  (.e .z) .z)) .z) (.b 20 (.b 23 (.e .z) (.b 24 (.b 27 (.e .z) .z) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z)))) (.b 22
  (.b 24 (.b 27 (.e .z) .z) (.b 27 (.b 41 (.e .z) .z) .z)) (.b 23 (.b 24 (.b 38 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z)) (.b 24 (.b 27 (.b 38 (.e .z) (.b 40
  (.e .z) .z)) .z) (.b 25 (.b 38 (.b 41 (.e .z) .z) .z) (.b 27 (.b 38 (.b 41 (.e .z) .z) .z) (.b 30 (.b 33 (.b 50 (.e .z) .z) .z) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie8 : ResidueTrie :=
  (.b 4 (.b 6 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 8 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 9 (.b 13 (.e .z) (.b 34 (.e .z) .z)) (.b 13 (.b
  24 (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))))) (.b 24 (.b 34 (.e .z) .z) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b
  34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)))))))) (.b 5 (.b 24 (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b
  42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z)))) (.b 6 (.b 9 (.e .z) (.b 11 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 12 (.b 29 (.e
  .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 14 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 20 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e
  .z) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) (.b
  42 (.b 45 (.e .z) .z) .z))))))))))))) (.b 8 (.b 11 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 14 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 20 (.b 39 (.e .z) (.b 41 (.e .z) .z))
  (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z))))))))) (.b
  9 (.b 11 (.b 13 (.e .z) (.b 34 (.e .z) .z)) (.b 13 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 28 (.b 34 (.e .z) .z) .z))) (.b 10 (.b 24 (.b 28 (.e .z) (.b 43 (.e
  .z) (.b 45 (.e .z) .z))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z)))) (.b 11 (.b 13 (.b 24
  (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))))) (.b 24 (.b 34 (.e .z) .z) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34
  (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))))) (.b 12 (.b 19 (.b 21 (.e .z) (.b 23 (.e .z) (.b 36 (.e .z) .z))) (.b 21 (.b 37 (.e .z) .z) (.b 23 (.b 37 (.e .z) .z) .z)))
  (.b 13 (.b 14 (.b 36 (.e .z) .z) (.b 24 (.b 28 (.e .z) (.b 35 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 26 (.b 28 (.e .z) (.b 35 (.e .z) (.b 45 (.e .z)
  .z))) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))))))) (.b 14 (.b 19
  (.b 36 (.e .z) .z) (.b 21 (.e .z) (.b 23 (.e .z) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 39 (.b 40 (.e .z) .z)
  .z)))))) (.b 18 (.b 23 (.b 37 (.e .z) .z) .z) (.b 20 (.b 23 (.e .z) (.b 25 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 27 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z))) (.b 22
  (.b 27 (.b 41 (.e .z) .z) .z) (.b 23 (.b 24 (.b 38 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z)) (.b 24 (.b 27 (.e .z) (.b 28 (.b 34 (.e .z) .z) (.b 29 (.b 43
  (.e .z) (.b 45 (.e .z) .z)) (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)))) (.b 25 (.b 38 (.b 41 (.e .z) .z) .z) (.b 26 (.b 28 (.b 34 (.e .z) .z) (.b 34 (.b 45
  (.e .z) .z) .z)) (.b 27 (.b 28 (.b 42 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z))) (.b 28 (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)
  (.b 29 (.b 42 (.b 45 (.e .z) .z) .z) (.b 34 (.b 42 (.b 45 (.e .z) .z) .z) .z)))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie9 : ResidueTrie :=
  (.b 4 (.b 7 (.b 15 (.e .z) .z) (.b 30 (.b 51 (.e .z) .z) .z)) (.b 5 (.b 6 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 13 (.b 31 (.e .z) (.b 33
  (.e .z) (.b 51 (.e .z) .z))) (.b 15 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 34 (.e .z) .z) .z)))) (.b 6 (.b 10 (.b 31 (.e .z)
  (.b 33 (.e .z) (.b 51 (.e .z) .z))) (.b 30 (.b 33 (.e .z) (.b 51 (.e .z) .z)) .z)) (.b 7 (.b 11 (.b 15 (.e .z) .z) (.b 13 (.b 31 (.e .z) (.b 33 (.e .z) (.b 51
  (.e .z) .z))) (.b 15 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 34 (.e .z) .z) .z)))) (.b 10 (.b 13 (.b 31 (.e .z) (.b 33 (.e .z)
  (.b 51 (.e .z) .z))) (.b 15 (.b 31 (.e .z) (.b 33 (.e .z) (.b 35 (.e .z) (.b 51 (.e .z) .z)))) (.b 31 (.b 34 (.e .z) .z) .z))) (.b 11 (.b 30 (.b 51 (.e .z) .z) .z)
  (.b 12 (.b 15 (.e .z) (.b 17 (.b 21 (.e .z) (.b 23 (.e .z) (.b 36 (.e .z) .z))) (.b 21 (.b 22 (.e .z) .z) (.b 22 (.b 36 (.e .z) .z) (.b 31 (.b 34 (.e .z) .z)
  .z))))) (.b 13 (.b 30 (.b 33 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 14 (.b 17 (.b 36 (.e .z) .z) (.b 22 (.b 36 (.e .z) .z) .z)) (.b 15 (.b 30 (.b 33 (.e .z) (.b 51
  (.e .z) .z)) .z) (.b 16 (.b 22 (.b 36 (.e .z) .z) .z) (.b 20 (.b 32 (.b 38 (.e .z) (.b 40 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z)
  .z)))))) (.b 34 (.b 38 (.e .z) (.b 40 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))))) (.b 36 (.e .z) (.b 38 (.b 48 (.e .z) (.b 50 (.e .z)
  (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z)
  (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))))) (.b 32 (.b
  37 (.b 38 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 38 (.b 41 (.e .z) .z) (.b 39 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 41
  (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 43 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 49 (.b 52 (.e .z) (.b 54 (.e .z)
  .z)) (.b 51 (.e .z) .z))))))) (.b 33 (.b 34 (.e .z) .z) (.b 34 (.b 37 (.b 38 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 38 (.b 41 (.e .z) .z) (.b
  39 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 43 (.b 49 (.e .z) (.b 53 (.e
  .z) (.b 55 (.e .z) .z))) (.b 49 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 51 (.e .z) .z))))))) (.b 36 (.b 38 (.b 41 (.e .z) .z) (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b
  51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 43 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z))) (.b 38 (.b 41 (.b 48 (.e .z) (.b 50
  (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z)
  .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 43 (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e
  .z) .z)) .z))) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie10 : ResidueTrie :=
  (.b 6 (.b 9 (.b 22 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z))) (.b 22 (.b 24 (.e .z) (.b 26 (.e .z) (.b 41 (.e .z) .z))) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z)
  .z)) (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z)))) (.b 7 (.b 8 (.b 14 (.e .z) .z) (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b
  16 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z))) (.b 8 (.b 22 (.b 24 (.e .z) (.b 26 (.e .z) (.b 41 (.e .z) .z))) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 26 (.b
  38 (.e .z) (.b 40 (.e .z) .z)) .z))) (.b 9 (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) .z)))) (.b 16 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z))
  (.b 12 (.b 15 (.b 37 (.e .z) .z) (.b 17 (.b 19 (.e .z) (.b 37 (.e .z) .z)) (.b 19 (.b 22 (.e .z) .z) (.b 22 (.b 37 (.e .z) .z) .z)))) (.b 14 (.b 17 (.e .z) (.b
  22 (.e .z) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 25 (.b 26 (.e .z) .z) (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z))))) (.b 16 (.b 22 (.e .z) (.b 24 (.b
  38 (.e .z) (.b 40 (.e .z) .z)) (.b 26 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z))) (.b 18 (.b 33 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52
  (.e .z) (.b 54 (.e .z) .z)))))) (.b 35 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 37 (.e .z) (.b 39 (.b 49
  (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 43 (.b 49
  (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 48 (.b 51 (.e .z) .z) (.b 49 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 51 (.b 52 (.e .z) (.b 54 (.e
  .z) .z)) .z))))))))) (.b 22 (.b 24 (.b 27 (.e .z) .z) (.b 27 (.b 41 (.e .z) .z) .z)) (.b 23 (.b 24 (.b 38 (.e .z) .z) .z) (.b 24 (.b 27 (.b 38 (.e .z) (.b 40 (.e .z)
  .z)) .z) (.b 32 (.b 37 (.b 38 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 39 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b
  55 (.e .z) .z)))) (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 43 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b
  55 (.e .z) .z)))) (.b 48 (.b 51 (.e .z) .z) (.b 49 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 51 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))))))) (.b 33 (.b 34 (.b 37 (.e .z)
  (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))))) .z) (.b 34 (.b 37 (.b 38 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 39 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 43 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 48 (.b 51 (.e .z) .z) (.b 49 (.b 52 (.e .z) (.b
  54 (.e .z) .z)) (.b 51 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))))))) (.b 36 (.b 41 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b
  43 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z)) (.b 37 (.b 38 (.b 43 (.e .z) .z) .z) (.b 38 (.b 41 (.e .z) (.b 43 (.b 49 (.e .z) (.b
  51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z)) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e
  .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 43 (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55
  (.e .z) .z)) .z))) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie11 : ResidueTrie :=
  (.b 6 (.b 9 (.b 40 (.e .z) .z) (.b 26 (.b 40 (.e .z) .z) .z)) (.b 7 (.b 8 (.b 14 (.e .z) (.b 20 (.e .z) .z)) (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40
  (.e .z) .z))) (.b 16 (.b 40 (.e .z) .z) (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) .z)))) (.b 8 (.b 26 (.b 40 (.e .z) .z) .z) (.b 9 (.b 14 (.b 25
  (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) (.b 16 (.b 40 (.e .z) .z) (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) .z))) (.b 12 (.b 15 (.b 37 (.e .z)
  .z) (.b 17 (.b 19 (.e .z) (.b 37 (.e .z) .z)) .z)) (.b 13 (.b 18 (.b 20 (.e .z) (.b 37 (.e .z) .z)) (.b 20 (.b 36 (.e .z) .z) .z)) (.b 14 (.b 17 (.e .z) (.b 25
  (.b 26 (.e .z) .z) (.b 26 (.b 40 (.e .z) .z) .z))) (.b 15 (.b 18 (.b 37 (.e .z) .z) (.b 20 (.e .z) (.b 24 (.b 38 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z)))) (.b
  16 (.b 26 (.b 40 (.e .z) .z) .z) (.b 17 (.b 18 (.b 37 (.e .z) .z) (.b 20 (.e .z) (.b 24 (.b 38 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z)))) (.b 20 (.b 25 (.b
  26 (.e .z) .z) (.b 26 (.b 40 (.e .z) .z) .z)) (.b 21 (.b 24 (.b 38 (.e .z) .z) .z) (.b 24 (.b 40 (.e .z) (.b 42 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 44 (.b
  47 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))) (.b 40 (.b 42 (.b 45 (.e .z) .z) (.b 45 (.b 46 (.e .z) (.b 53 (.e
  .z) (.b 55 (.e .z) .z))) (.b 47 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 42 (.b 45 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z) .z)))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie12 : ResidueTrie :=
  (.b 4 (.b 6 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 8 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 9 (.b 13 (.e .z) (.b 34 (.e .z) .z)) (.b 13 (.b
  26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z)))) (.b 16 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34
  (.e .z) .z) (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)))))))) (.b 5 (.b 12 (.b 16 (.e .z) .z) (.b 16 (.b 35 (.e .z) .z) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z))
  (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)))) (.b 6 (.b 9 (.e .z) (.b 11 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 12 (.b 29 (.e .z) (.b 42 (.e
  .z) (.b 44 (.e .z) .z))) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))))))) (.b 7
  (.b 14 (.b 21 (.e .z) (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 16 (.e .z) (.b 20 (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z))) (.b 38 (.b 41
  (.e .z) .z) .z)))) (.b 8 (.b 11 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))) (.b 9 (.b 11 (.b 13 (.e .z) (.b
  34 (.e .z) .z)) (.b 13 (.b 28 (.e .z) (.b 35 (.e .z) .z)) (.b 14 (.b 21 (.e .z) (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 16 (.e .z) (.b 20 (.b 23
  (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z))) (.b 28 (.b 34 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) .z))))))) (.b 10 (.b 12 (.b 16 (.e .z) .z) (.b 16 (.b 35 (.e .z) .z)
  (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)))) (.b 11 (.b 13 (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e
  .z) .z)))) (.b 16 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z))
  .z))))) (.b 12 (.b 16 (.b 29 (.e .z) (.b 34 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z)))) .z) (.b 13 (.b 26 (.b 28 (.e .z) (.b 35 (.e .z) (.b 45 (.e .z) .z))) (.b 28
  (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z)))) (.b 14 (.b 17 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b
  21 (.b 26 (.e .z) .z) (.b 22 (.b 39 (.e .z) .z) (.b 23 (.b 26 (.e .z) .z) (.b 26 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z))))) (.b 15 (.b 20 (.b 39 (.e .z) (.b 41
  (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) .z)) (.b 16 (.b 22 (.b 39 (.e .z) .z) (.b 26 (.e .z) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z)
  (.b 35 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z))))) (.b 17 (.b 20 (.b 39 (.e .z) (.b 41 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) .z)) (.b 20 (.b 22 (.b 39 (.e .z) .z)
  (.b 23 (.b 26 (.e .z) .z) (.b 26 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z))) (.b 22 (.b 41 (.e .z) (.b 43 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 47 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 26 (.b 28 (.b 34 (.e .z) .z) (.b 34 (.b 45 (.e .z) .z) (.b 38 (.b 41 (.e
  .z) .z) .z))) (.b 27 (.b 28 (.b 42 (.e .z) .z) .z) (.b 28 (.b 34 (.b 42 (.e .z) (.b 44 (.e .z) .z)) .z) (.b 40 (.b 45 (.b 46 (.e .z) (.b 53 (.e .z) (.b 55 (.e
  .z) .z))) (.b 47 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) (.b 41 (.b 42 (.b 47 (.e .z) .z) .z) (.b 42 (.b 45 (.e .z) (.b 47 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))
  .z))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie13 : ResidueTrie :=
  (.b 4 (.b 6 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 8 (.b 44 (.e .z) .z) (.b 9 (.b 13 (.e .z) (.b 34 (.e .z) .z)) (.b 13 (.b 29 (.e .z) (.b 44 (.e .z) .z))
  (.b 16 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 24 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 44 (.e .z) .z) .z)))))))) (.b 5 (.b 12 (.b
  16 (.e .z) (.b 24 (.e .z) .z)) (.b 16 (.b 35 (.e .z) .z) (.b 24 (.b 35 (.e .z) .z) .z))) (.b 6 (.b 9 (.e .z) (.b 11 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 12
  (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z))))) (.b 7 (.b 14 (.b 21 (.e .z) (.b 23 (.e .z) (.b 39 (.e .z) (.b 41
  (.e .z) .z)))) (.b 16 (.e .z) (.b 20 (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z))) (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e .z) (.b 28 (.b 42 (.e .z) .z) (.b 38
  (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z)))))))) (.b 8 (.b 11 (.b 44 (.e .z) .z) .z) (.b 9 (.b 11 (.b 13 (.e .z) (.b 34 (.e .z) .z)) (.b 13 (.b 28 (.e .z)
  (.b 35 (.e .z) .z)) (.b 14 (.b 21 (.e .z) (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z)))) (.b 16 (.e .z) (.b 20 (.b 23 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z)
  .z))) (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e .z) (.b 28 (.b 34 (.e .z) (.b 42 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z)))))))))) (.b 10 (.b 12
  (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 16 (.b 35 (.e .z) .z) (.b 24 (.b 35 (.e .z) .z) .z))) (.b 11 (.b 13 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 16 (.b 29 (.e
  .z) (.b 44 (.e .z) .z)) (.b 24 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 44 (.e .z) .z) .z))))) (.b 12 (.b 16 (.b 29 (.e .z) (.b 34
  (.e .z) (.b 44 (.e .z) .z))) (.b 24 (.b 29 (.e .z) (.b 34 (.e .z) (.b 44 (.e .z) .z))) .z)) (.b 13 (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z)) (.b 14
  (.b 17 (.b 39 (.e .z) (.b 41 (.e .z) .z)) .z) (.b 15 (.b 20 (.b 24 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) .z))) (.b 22 (.b 24 (.e .z) (.b 41 (.e .z) .z)) (.b 24
  (.b 38 (.e .z) (.b 40 (.e .z) .z)) (.b 38 (.b 41 (.e .z) .z) .z)))) (.b 16 (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z)) (.b 17 (.b 20 (.b 39 (.e .z)
  (.b 41 (.e .z) .z)) (.b 22 (.b 41 (.e .z) .z) (.b 24 (.e .z) (.b 28 (.b 42 (.e .z) .z) (.b 38 (.b 41 (.e .z) .z) (.b 42 (.b 45 (.e .z) .z) .z)))))) (.b 21 (.b 22
  (.b 24 (.e .z) (.b 41 (.e .z) .z)) (.b 24 (.b 38 (.e .z) (.b 40 (.e .z) .z)) .z)) (.b 24 (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) (.b 39 (.b 40 (.e
  .z) .z) .z))) (.b 25 (.b 28 (.b 42 (.e .z) .z) .z) (.b 28 (.b 31 (.b 37 (.e .z) (.b 39 (.e .z) (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 36 (.b 39
  (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 39 (.b 48 (.e .z) (.b 50 (.e
  .z) .z)) (.b 44 (.e .z) (.b 46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 48 (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 50 (.b 52 (.e .z) (.b 54 (.e .z)
  .z)) .z))))))))) (.b 30 (.b 36 (.b 39 (.e .z) (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38 (.b 44 (.e .z) (.b 52
  (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 44 (.b 46 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b
  46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 48 (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 50 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))))))) (.b 36 (.b 44 (.b
  49 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 37 (.b 38 (.b 44 (.e .z) .z) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) (.b 38 (.b 44 (.b 49 (.e .z) (.b 51 (.e .z)
  .z)) .z) (.b 39 (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z) (.b 44 (.b 46 (.b 49 (.e .z) .z) (.b 49 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 51
  (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 46 (.b 49 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z) .z)))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie14 : ResidueTrie :=
  (.b 4 (.b 6 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 8 (.e .z) (.b 13 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e
  .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 16 (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 17 (.b 34 (.e .z) .z) (.b 24 (.b 27 (.e .z)
  (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 25 (.b 34 (.e .z) .z) (.b 27 (.b 34 (.e .z) .z) (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))))))))))
  (.b 5 (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) .z) (.b 6 (.b 8 (.b 12 (.e .z) (.b 35 (.e .z) .z)) (.b 9 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 11 (.b 17
  (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 12 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))))
  (.b 17 (.b 35 (.e .z) .z) (.b 25 (.b 35 (.e .z) .z) (.b 26 (.b 43 (.e .z) .z) (.b 27 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z))))))))) (.b 7
  (.b 16 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 24 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))) (.b 8 (.b 11 (.e .z) (.b 12 (.b 16 (.e .z)
  (.b 24 (.e .z) (.b 26 (.e .z) .z))) (.b 13 (.b 35 (.e .z) .z) (.b 16 (.b 35 (.e .z) .z) (.b 24 (.b 35 (.e .z) .z) (.b 26 (.b 35 (.e .z) (.b 43 (.e .z) .z)) (.b
  31 (.b 32 (.e .z) .z) (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) .z)))))))) (.b 9 (.b 16 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 24 (.b 43 (.e .z) (.b 45 (.e .z) .z))
  (.b 42 (.b 45 (.e .z) .z) .z))) (.b 10 (.b 32 (.b 46 (.e .z) (.b 48 (.e .z) .z)) .z) (.b 11 (.b 13 (.b 17 (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z)
  (.b 45 (.e .z) .z))))) (.b 16 (.b 25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 17 (.b 34 (.e .z) .z) (.b 24 (.b 27 (.e .z) (.b 43 (.e .z) (.b
  45 (.e .z) .z))) (.b 25 (.b 34 (.e .z) .z) (.b 27 (.b 34 (.e .z) .z) (.b 34 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z)))))))) (.b 12 (.b 16 (.b
  25 (.e .z) (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 24 (.b 27 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))) (.b 42 (.b 45 (.e .z) .z) .z))) (.b 13 (.b
  17 (.b 35 (.e .z) .z) (.b 25 (.b 35 (.e .z) .z) (.b 27 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)))) (.b 16 (.b 25 (.b 35 (.e .z) .z) (.b
  26 (.b 43 (.e .z) .z) (.b 27 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)))) (.b 17 (.b 24 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 42 (.b 45
  (.e .z) .z) .z)) (.b 24 (.b 26 (.b 43 (.e .z) .z) (.b 27 (.b 35 (.e .z) .z) (.b 35 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z))) (.b 26 (.b 30 (.b 36 (.e .z) (.b 38
  (.e .z) (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 36 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 37 (.b 38 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b
  38 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 39 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.e .z) (.b 47 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))))) (.b 30 (.b 36 (.b 39 (.e .z) (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))
  (.b 37 (.b 50 (.e .z) .z) (.b 38 (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 50 (.e .z) .z) (.b 44 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e
  .z) .z))) (.b 46 (.e .z) (.b 48 (.e .z) (.b 50 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))))))) (.b 35 (.b 42 (.b 45 (.e .z) .z) .z) (.b 36 (.b 44 (.b 49 (.e .z) (.b 51
  (.e .z) .z)) (.b 46 (.b 51 (.e .z) .z) .z)) (.b 37 (.b 38 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z)
  (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 38 (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 46 (.b 51 (.e .z) .z) .z)) (.b 39 (.b 44 (.b 53 (.e .z) (.b
  55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 44 (.b 49 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 51
  (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) (.b 45 (.b 46 (.b 51 (.e .z) .z) .z) (.b 46 (.b 49 (.e .z) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) .z)))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie15 : ResidueTrie :=
  (.b 4 (.b 8 (.b 47 (.e .z) (.b 49 (.e .z) .z)) .z) (.b 5 (.b 6 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) (.b
  50 (.e .z) .z))) (.b 15 (.b 19 (.e .z) (.b 50 (.e .z) .z)) (.b 18 (.b 50 (.e .z) .z) (.b 19 (.b 34 (.e .z) .z) (.b 32 (.e .z) (.b 34 (.b 50 (.e .z) .z) .z))))))) (.b
  6 (.b 10 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) .z) (.b 7 (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z)))) (.b 15 (.b 19
  (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 18 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 19 (.b 34 (.e .z) .z) (.b 32 (.b 34 (.e .z) (.b 51 (.e .z) .z)) (.b 34
  (.b 50 (.e .z) .z) .z)))))) (.b 8 (.b 11 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 29 (.b 32 (.e .z) .z) (.b 32 (.b 47 (.e .z) (.b 49 (.e .z) .z)) .z))) (.b 10 (.b 13
  (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 15 (.b 19 (.e .z) (.b 50 (.e .z) .z)) (.b 18 (.b 50 (.e .z) .z) (.b 19 (.b 34 (.e .z) .z) (.b 32 (.e .z)
  (.b 34 (.b 50 (.e .z) .z) .z)))))) (.b 12 (.b 15 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 18 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 19 (.b 34 (.e .z) .z) (.b 32 (.b
  34 (.e .z) (.b 51 (.e .z) .z)) (.b 34 (.b 50 (.e .z) .z) .z))))) (.b 14 (.b 18 (.b 32 (.e .z) (.b 50 (.e .z) .z)) (.b 32 (.b 51 (.e .z) .z) .z)) (.b 26 (.b 36 (.b
  49 (.e .z) (.b 51 (.e .z) .z)) (.b 37 (.b 38 (.e .z) (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 38 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 39 (.b 45
  (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 45 (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 47 (.b 53 (.e .z) (.b 55
  (.e .z) .z)) (.b 49 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))) (.b 27 (.b 28 (.b 37 (.e .z) (.b 39 (.e .z)
  (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) .z) (.b 28 (.b 36 (.b 51 (.e .z) .z) (.b 37 (.b 38 (.e .z) (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))
  (.b 38 (.b 51 (.e .z) .z) (.b 39 (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 45 (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 47 (.e .z) (.b
  49 (.e .z) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))) (.b 36 (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 46 (.b 51 (.e .z) .z) .z)) (.b 37 (.b 38 (.b 44
  (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 38 (.b 44 (.b
  49 (.e .z) (.b 51 (.e .z) .z)) (.b 46 (.b 51 (.e .z) .z) .z)) (.b 39 (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z)
  (.b 55 (.e .z) .z)) .z))) (.b 44 (.b 49 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) (.b 45 (.b 46 (.b 51 (.e
  .z) .z) .z) (.b 46 (.b 49 (.e .z) (.b 51 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) .z))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie16 : ResidueTrie :=
  (.b 4 (.b 8 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 14 (.b 34 (.e .z) .z) (.b 28 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 30 (.e .z) (.b 46 (.b 49 (.e .z) .z)
  .z))))) (.b 5 (.b 6 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 15 (.b 19 (.e .z) (.b 50 (.e
  .z) .z)) .z))) (.b 6 (.b 10 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 12 (.b 30 (.e .z) .z) (.b 14 (.b 30 (.e .z) (.b 34 (.e .z) .z)) (.b 19 (.b 30
  (.e .z) .z) (.b 30 (.b 35 (.e .z) (.b 50 (.e .z) .z)) .z))))) (.b 7 (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 15 (.b 19 (.e .z) (.b 50 (.e .z)
  .z)) .z)) (.b 8 (.b 11 (.b 47 (.e .z) (.b 49 (.e .z) .z)) .z) (.b 9 (.b 28 (.b 30 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) .z))) (.b 30 (.b 46 (.e .z) (.b 48 (.e
  .z) .z)) (.b 46 (.b 49 (.e .z) .z) .z))) (.b 10 (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) (.b 50 (.e .z) .z))) (.b 15 (.b 19 (.e .z) (.b 50 (.e .z) .z)) .z)) (.b 11 (.b
  14 (.b 34 (.e .z) .z) (.b 28 (.b 47 (.e .z) (.b 49 (.e .z) .z)) (.b 30 (.e .z) (.b 46 (.b 49 (.e .z) .z) .z)))) (.b 12 (.b 15 (.b 50 (.e .z) .z) .z) (.b 13 (.b
  14 (.b 30 (.e .z) (.b 34 (.e .z) .z)) (.b 19 (.b 30 (.e .z) .z) (.b 30 (.b 35 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 15 (.b 19 (.b 30 (.e .z) .z) (.b 30 (.b 50
  (.e .z) .z) .z)) (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 36 (.b 39 (.e .z) (.b 48 (.e
  .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 38 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z)
  (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 50 (.e .z) .z)))))))) (.b 19
  (.b 34 (.e .z) .z) (.b 20 (.b 36 (.b 39 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 38 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52
  (.e .z) (.b 54 (.e .z) .z)))) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52
  (.e .z) (.b 54 (.e .z) .z)))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))) (.b 21 (.b 34 (.b
  37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))))) .z) (.b 34 (.b 36 (.b 39 (.e .z) (.b 48 (.e .z) (.b
  52 (.e .z) (.b 54 (.e .z) .z)))) (.b 38 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52
  (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 50 (.e .z) .z))))))) (.b 38 (.b 41
  (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z))
  (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 43 (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b
  53 (.e .z) (.b 55 (.e .z) .z)) .z))) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie17 : ResidueTrie :=
  (.b 4 (.b 18 (.b 30 (.e .z) .z) (.b 30 (.b 51 (.e .z) .z) .z)) (.b 5 (.b 6 (.e .z) (.b 8 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) .z))) (.b 13 (.e .z)
  (.b 15 (.b 19 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 16 (.b 25 (.e .z) (.b 27 (.e .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 24 (.b 27
  (.e .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 26 (.b 28 (.e .z) (.b 45 (.e .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e
  .z) .z) .z))))))))) (.b 6 (.b 8 (.b 29 (.e .z) .z) (.b 10 (.e .z) (.b 17 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 18 (.b 30 (.e .z) .z) (.b 25 (.b 29
  (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 30 (.b 33 (.e .z) (.b 51 (.e
  .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z))))))))) (.b 7 (.b 13 (.e .z) (.b 15 (.b 19 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) .z)) (.b 8 (.b 10 (.b 16 (.e .z) (.b 24
  (.e .z) (.b 26 (.e .z) .z))) (.b 13 (.b 29 (.e .z) .z) (.b 16 (.b 29 (.e .z) .z) (.b 24 (.b 29 (.e .z) .z) (.b 26 (.b 29 (.e .z) .z) .z))))) (.b 9 (.b 13 (.b 17
  (.e .z) (.b 25 (.e .z) (.b 27 (.e .z) .z))) .z) (.b 10 (.b 13 (.e .z) (.b 15 (.b 19 (.e .z) (.b 32 (.e .z) (.b 50 (.e .z) .z))) (.b 16 (.b 25 (.e .z) (.b 27 (.e
  .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z))))) (.b 24 (.b 27 (.e .z) (.b 28 (.e .z) (.b 43 (.e .z) (.b 45 (.e .z) .z)))) (.b 26 (.b 28 (.e .z) (.b 45 (.e
  .z) .z)) (.b 28 (.b 42 (.e .z) (.b 44 (.e .z) .z)) (.b 42 (.b 45 (.e .z) .z) .z))))))) (.b 11 (.b 18 (.b 30 (.e .z) .z) (.b 30 (.b 51 (.e .z) .z) .z)) (.b 12 (.b 15
  (.b 32 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 13 (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))))) (.b 18 (.b 30 (.e .z) .z)
  (.b 25 (.b 26 (.e .z) (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z)))) (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b
  30 (.b 33 (.e .z) (.b 51 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z))))))) (.b 16 (.b 25 (.b 29 (.e .z) (.b 42 (.e .z) (.b 44 (.e .z) .z))) (.b 27 (.b 29 (.e .z) (.b
  44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) (.b 43 (.b 44 (.e .z) .z) .z)))) (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e
  .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 32 (.e .z) (.b 36 (.b 39 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 38 (.b 48 (.e .z) (.b 52 (.e
  .z) (.b 54 (.e .z) .z))) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z)
  (.b 54 (.e .z) .z))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 50 (.e .z) .z))))))))) (.b 20 (.b 32 (.b 36 (.e .z) (.b 38 (.e .z) (.b 40 (.e .z) (.b 42 (.e .z) (.b
  49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))))) (.b 36 (.b 39 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 38 (.b 48 (.e .z) (.b
  50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 42 (.b 48 (.e .z) (.b
  50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))))
  (.b 24 (.b 27 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 29 (.b 43 (.e .z) (.b 45 (.e .z) .z)) .z)) (.b 29 (.b 42 (.b 45 (.e .z) .z) .z) (.b 32 (.b 37 (.b 38 (.e
  .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 38 (.b 41 (.e .z) .z) (.b 39 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 41 (.b 42 (.e .z)
  (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 43 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 49 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 51 (.e
  .z) .z))))))) (.b 38 (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e
  .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 43 (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50
  (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) .z)))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie18 : ResidueTrie :=
  (.b 12 (.b 15 (.b 16 (.e .z) (.b 21 (.e .z) (.b 23 (.e .z) .z))) (.b 17 (.b 21 (.e .z) (.b 23 (.e .z) .z)) (.b 21 (.b 22 (.e .z) .z) .z))) (.b 13 (.b 16 (.b 18
  (.e .z) .z) (.b 18 (.b 23 (.e .z) .z) .z)) (.b 15 (.b 16 (.b 18 (.e .z) .z) (.b 18 (.b 23 (.e .z) .z) .z)) (.b 17 (.b 18 (.b 23 (.e .z) .z) .z) (.b 18 (.b 21
  (.e .z) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z)
  (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z)))) (.b 19 (.b 32 (.b 38 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 34 (.b 38 (.e .z) (.b 49 (.e .z) (.b
  53 (.e .z) (.b 55 (.e .z) .z)))) .z)) (.b 20 (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 42 (.b 48 (.e .z) (.b 50
  (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z)) (.b 21 (.b 32 (.b 38 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 33 (.b 34 (.e
  .z) .z) (.b 34 (.b 38 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 38 (.b 43 (.e .z) .z) .z)))) (.b 26 (.b 29 (.b 38 (.e .z) (.b
  53 (.e .z) (.b 55 (.e .z) .z))) (.b 31 (.b 38 (.e .z) (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 45 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 27 (.b
  28 (.b 31 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) .z))) (.b 30 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38 (.b 44 (.e .z) .z) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z)
  .z)) .z)))) (.b 28 (.b 31 (.b 38 (.e .z) (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 45 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 47 (.b 50 (.e .z) .z) .z)))
  (.b 29 (.b 30 (.b 50 (.e .z) .z) (.b 38 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53
  (.e .z) (.b 55 (.e .z) .z)) .z))))) (.b 30 (.b 45 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 47 (.b 50 (.e .z) .z) .z)) (.b 31 (.b 38 (.b 44 (.e .z) (.b 46 (.e .z) .z))
  (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 32 (.b 35 (.b 38 (.e .z) (.b 49 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z) (.b 38 (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z)
  .z)))))) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 45 (.b 46 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49
  (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie19 : ResidueTrie :=
  (.b 6 (.b 9 (.b 40 (.e .z) .z) (.b 14 (.b 17 (.e .z) .z) (.b 15 (.b 20 (.e .z) .z) (.b 17 (.b 20 (.e .z) .z) (.b 24 (.b 40 (.e .z) .z) (.b 26 (.b 40 (.e
  .z) .z) .z)))))) (.b 7 (.b 8 (.b 14 (.e .z) (.b 20 (.e .z) .z)) (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) (.b 16 (.b 40 (.e .z) .z) (.b 20 (.b 25
  (.e .z) (.b 27 (.e .z) .z)) .z)))) (.b 8 (.b 14 (.b 17 (.e .z) .z) (.b 15 (.b 20 (.e .z) .z) (.b 17 (.b 20 (.e .z) .z) (.b 24 (.b 40 (.e .z) .z) (.b 26 (.b 40
  (.e .z) .z) .z))))) (.b 9 (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) (.b 16 (.b 40 (.e .z) .z) (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) .z))) (.b 14
  (.b 17 (.b 25 (.e .z) (.b 27 (.e .z) (.b 40 (.e .z) .z))) (.b 22 (.b 25 (.e .z) (.b 40 (.e .z) .z)) (.b 24 (.b 40 (.e .z) .z) (.b 25 (.b 26 (.e .z) .z) (.b 26
  (.b 40 (.e .z) .z) .z))))) (.b 15 (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) .z) (.b 16 (.b 22 (.b 25 (.e .z) (.b 40 (.e .z) .z)) (.b 24 (.b 40 (.e .z) .z) (.b 26
  (.b 40 (.e .z) .z) .z))) (.b 17 (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) .z) (.b 18 (.b 21 (.b 33 (.e .z) (.b 35 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53
  (.e .z) (.b 55 (.e .z) .z)))))) (.b 33 (.b 36 (.e .z) (.b 40 (.e .z) .z)) (.b 35 (.b 36 (.e .z) (.b 40 (.e .z) .z)) (.b 37 (.b 40 (.e .z) .z) (.b 40 (.b 49 (.e .z)
  (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z))))) (.b 19 (.b 32 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 34 (.b 49 (.e .z) (.b 53 (.e .z) (.b
  55 (.e .z) .z))) .z)) (.b 20 (.b 22 (.b 25 (.e .z) .z) (.b 25 (.b 26 (.e .z) .z) (.b 33 (.b 36 (.e .z) .z) (.b 35 (.b 36 (.e .z) .z) (.b 36 (.b 42 (.e .z) .z)
  (.b 40 (.e .z) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) .z))))))) (.b 21 (.b 32 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55
  (.e .z) .z)))) (.b 33 (.b 34 (.e .z) .z) (.b 34 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z))) (.b 24 (.b 27 (.b 40 (.e .z) .z) .z) (.b 26
  (.b 29 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 31 (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 36 (.b 45 (.e .z) .z) (.b 45 (.b 48 (.e .z) (.b 50 (.e
  .z) .z)) .z)))) (.b 27 (.b 28 (.b 31 (.e .z) (.b 36 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) .z)))) (.b 30 (.b 36 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) .z))) (.b 44 (.b
  53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 28 (.b 31 (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 36 (.b 45 (.e .z) (.b 47 (.e .z) .z)) (.b 45 (.b 48 (.e
  .z) (.b 50 (.e .z) .z)) (.b 47 (.b 50 (.e .z) .z) .z)))) (.b 29 (.b 30 (.b 36 (.e .z) (.b 50 (.e .z) .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46
  (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 30 (.b 36 (.b 45 (.e .z) (.b 47 (.e .z) .z)) (.b 45 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 47 (.b
  50 (.e .z) .z) .z))) (.b 31 (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 32 (.b 35 (.b
  49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z)) (.b 33 (.b 34 (.b 36 (.e .z) (.b 40
  (.e .z) .z)) .z) (.b 34 (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z) (.b 36 (.b 41 (.b 42 (.e .z) .z) (.b 45 (.b 46 (.e .z) .z)
  (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))))) (.b 41 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 45 (.b 46 (.b 48 (.e .z) (.b 50 (.e
  .z) .z)) .z) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie20 : ResidueTrie :=
  (.b 6 (.b 14 (.b 17 (.e .z) .z) (.b 15 (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) .z))) (.b 17 (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) .z))) (.b 21 (.b
  22 (.e .z) .z) .z)))) (.b 7 (.b 8 (.b 14 (.e .z) (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) .z)))) (.b 14 (.b 25 (.e .z) (.b 27 (.e .z) .z)) (.b 20 (.b 25 (.e
  .z) (.b 27 (.e .z) .z)) (.b 22 (.b 27 (.e .z) .z) (.b 25 (.b 38 (.e .z) .z) (.b 27 (.b 38 (.e .z) .z) .z)))))) (.b 8 (.b 14 (.b 17 (.e .z) .z) (.b 15 (.b 20 (.e
  .z) (.b 22 (.e .z) (.b 38 (.e .z) .z))) (.b 17 (.b 20 (.e .z) (.b 22 (.e .z) (.b 38 (.e .z) .z))) (.b 21 (.b 22 (.e .z) .z) .z)))) (.b 9 (.b 14 (.b 25 (.e .z) (.b
  27 (.e .z) .z)) (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) (.b 22 (.b 27 (.e .z) .z) (.b 25 (.b 38 (.e .z) .z) (.b 27 (.b 38 (.e .z) .z) .z))))) (.b 14 (.b 17 (.b
  25 (.e .z) (.b 27 (.e .z) .z)) (.b 25 (.b 26 (.e .z) .z) .z)) (.b 15 (.b 16 (.b 38 (.e .z) .z) (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) (.b 22 (.b 27 (.e .z)
  .z) (.b 23 (.b 38 (.e .z) .z) (.b 25 (.b 38 (.e .z) .z) (.b 27 (.b 38 (.e .z) .z) .z)))))) (.b 17 (.b 20 (.b 25 (.e .z) (.b 27 (.e .z) .z)) (.b 22 (.b 27 (.e .z)
  .z) (.b 23 (.b 38 (.e .z) .z) (.b 25 (.b 38 (.e .z) .z) (.b 27 (.b 38 (.e .z) .z) .z))))) (.b 18 (.b 21 (.b 33 (.e .z) (.b 35 (.e .z) (.b 42 (.e .z) (.b 49 (.e
  .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))))) .z) (.b 19 (.b 32 (.b 38 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 34
  (.b 38 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 36 (.b 38 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e
  .z) (.b 55 (.e .z) .z)))))) (.b 38 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z)
  (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))) (.b 20 (.b 25 (.b 26 (.e .z) .z) .z) (.b 21 (.b 22 (.b 27 (.e .z)
  .z) (.b 32 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 33 (.b 34 (.e .z) .z) (.b 34 (.b 42 (.e .z) (.b 49 (.e .z) (.b
  51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 36 (.b 42 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 38 (.e .z) (.b 42 (.b
  48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))))) (.b 22 (.b 25
  (.e .z) (.b 43 (.b 44 (.e .z) .z) (.b 44 (.b 47 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))) (.b 24 (.b 44 (.b 47
  (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)) (.b 25 (.b 26 (.b 38 (.e .z) .z) (.b 42 (.b 47 (.e .z) .z) .z)) (.b 32
  (.b 35 (.b 38 (.e .z) (.b 42 (.e .z) (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) .z) (.b 33 (.b 38 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54
  (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z)
  .z)) .z))))) (.b 35 (.b 38 (.b 48 (.e .z) (.b 50 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 53 (.e .z) (.b 55
  (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))) (.b 36 (.b 39 (.b 42 (.e .z) .z) .z) (.b 37 (.b 42 (.b 48 (.e .z) (.b 50
  (.e .z) .z)) .z) (.b 39 (.b 42 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 42 (.b 44 (.b 47 (.e .z) .z) (.b 48 (.b 51 (.e .z) .z) (.b 52 (.e .z) (.b 54 (.e .z)
  .z)))) .z)))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie21 : ResidueTrie :=
  (.b 4 (.b 6 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 8 (.b 44 (.e .z) .z) (.b 13 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 16 (.b 29 (.e .z) (.b 44 (.e .z) .z))
  (.b 24 (.b 29 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 44 (.e .z) .z) .z))))))) (.b 5 (.b 6 (.b 9 (.e .z) .z) (.b 7 (.b 16 (.e .z) (.b 24 (.e .z) .z))
  (.b 9 (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 12 (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 16 (.b 35 (.e .z) .z) (.b 17 (.b 24 (.e .z) .z) (.b 24 (.b 35 (.e .z)
  .z) (.b 28 (.b 44 (.e .z) .z) .z)))))))) (.b 6 (.b 9 (.b 10 (.e .z) (.b 29 (.e .z) (.b 44 (.e .z) .z))) (.b 11 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 12 (.b 29 (.e
  .z) (.b 44 (.e .z) .z)) (.b 26 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 28 (.b 44 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z))))))) (.b 7 (.b
  10 (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 13 (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 16 (.b 29 (.e .z) (.b 34 (.e .z) (.b 44 (.e .z) .z))) (.b 24 (.b 29 (.e .z)
  (.b 34 (.e .z) .z)) .z)))) (.b 8 (.b 11 (.b 44 (.e .z) .z) (.b 26 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 28 (.b 44 (.e .z) .z) .z))) (.b 9 (.b 10 (.b 16 (.e .z)
  (.b 24 (.e .z) .z)) (.b 16 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 24 (.b 29 (.e .z) .z) .z))) (.b 10 (.b 12 (.b 16 (.e .z) (.b 24 (.e .z) .z)) (.b 16 (.b 35 (.e
  .z) .z) (.b 17 (.b 24 (.e .z) .z) (.b 24 (.b 35 (.e .z) .z) (.b 28 (.b 44 (.e .z) .z) .z))))) (.b 11 (.b 13 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 16 (.b 29 (.e
  .z) (.b 44 (.e .z) .z)) (.b 24 (.b 29 (.e .z) .z) (.b 29 (.b 34 (.e .z) .z) (.b 34 (.b 44 (.e .z) .z) .z))))) (.b 12 (.b 16 (.b 29 (.e .z) (.b 34 (.e .z) (.b 44
  (.e .z) .z))) (.b 24 (.b 29 (.e .z) (.b 34 (.e .z) .z)) .z)) (.b 13 (.b 17 (.b 24 (.e .z) .z) (.b 28 (.b 44 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44
  (.e .z) .z) .z)))) (.b 16 (.b 26 (.b 29 (.e .z) (.b 44 (.e .z) .z)) (.b 28 (.b 44 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) (.b 35 (.b 44 (.e .z) .z) .z)))) (.b 17 (.b
  24 (.b 29 (.e .z) (.b 34 (.e .z) .z)) .z) (.b 18 (.b 21 (.b 33 (.e .z) (.b 35 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))))) (.b 33
  (.b 40 (.e .z) .z) (.b 35 (.b 40 (.e .z) .z) (.b 37 (.b 40 (.e .z) .z) (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z))))) (.b 19 (.b 20 (.b 40 (.e .z) .z) (.b 32
  (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 34 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 36 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z)
  (.b 55 (.e .z) .z)))) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))) (.b 20 (.b 33 (.b 40 (.e
  .z) .z) (.b 35 (.b 40 (.e .z) .z) (.b 37 (.b 40 (.e .z) .z) (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z)))) (.b 21 (.b 32 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53
  (.e .z) (.b 55 (.e .z) .z)))) (.b 33 (.b 34 (.e .z) .z) (.b 34 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 36 (.b 49 (.e .z) (.b 51 (.e
  .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 37 (.b 38 (.e .z) .z) (.b 38 (.b 49 (.e .z) (.b 51 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 48 (.b 53 (.e .z)
  (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))))))) (.b 22 (.b 25 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 41 (.b 44 (.e
  .z) .z) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 24 (.b 26 (.b 29 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) (.b 40 (.b 46 (.e .z) .z) (.b 44 (.e .z) (.b
  46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))))) (.b 28 (.b 34 (.b 44 (.e .z) .z) .z) (.b 32 (.b 35 (.b 49 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 40 (.b 49
  (.e .z) (.b 51 (.e .z) .z)) .z)) (.b 33 (.b 34 (.b 40 (.e .z) .z) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b 53 (.e .z) (.b
  55 (.e .z) .z)) .z)))) (.b 34 (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 35 (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 49 (.b 50 (.e .z) .z) (.b 50 (.b
  53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 36 (.b 40 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 37 (.b 38 (.b 40 (.e .z) .z) .z) (.b 38 (.b 40 (.b 49 (.e .z) (.b
  51 (.e .z) .z)) .z) (.b 40 (.b 45 (.b 46 (.e .z) .z) (.b 49 (.b 50 (.e .z) .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) .z)))))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie22 : ResidueTrie :=
  (.b 4 (.b 6 (.b 29 (.e .z) .z) (.b 13 (.b 29 (.e .z) .z) (.b 16 (.b 29 (.e .z) .z) (.b 24 (.b 29 (.e .z) .z) (.b 29 (.b 34 (.e .z) (.b 42 (.e .z) .z)) .z)))))
  (.b 5 (.b 6 (.b 9 (.e .z) .z) (.b 7 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z)))) (.b 9 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z)
  (.b 42 (.e .z) .z)))) (.b 12 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z)))) (.b 16 (.b 35 (.e .z) .z) (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b
  42 (.e .z) .z))) (.b 24 (.b 35 (.e .z) .z) (.b 25 (.b 26 (.e .z) .z) (.b 26 (.b 35 (.e .z) .z) (.b 35 (.b 42 (.e .z) .z) .z)))))))))) (.b 6 (.b 9 (.b 10 (.e .z) (.b
  29 (.e .z) .z)) (.b 11 (.b 29 (.e .z) .z) (.b 12 (.b 29 (.e .z) .z) (.b 17 (.b 42 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) .z))))) (.b 7 (.b 8 (.b 42 (.e .z) .z)
  (.b 10 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z)))) (.b 13 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z)))) (.b 16 (.b 29
  (.e .z) (.b 34 (.e .z) .z)) (.b 24 (.b 29 (.e .z) (.b 34 (.e .z) .z)) (.b 26 (.b 34 (.e .z) .z) (.b 27 (.b 42 (.e .z) .z) (.b 29 (.b 42 (.e .z) .z) (.b 34 (.b
  42 (.e .z) .z) .z))))))))) (.b 8 (.b 17 (.b 42 (.e .z) .z) .z) (.b 9 (.b 10 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z)))) (.b 16 (.b 29 (.e .z)
  .z) (.b 24 (.b 29 (.e .z) .z) (.b 27 (.b 42 (.e .z) .z) (.b 29 (.b 42 (.e .z) .z) .z))))) (.b 10 (.b 12 (.b 16 (.e .z) (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e
  .z) .z)))) (.b 16 (.b 35 (.e .z) .z) (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z))) (.b 24 (.b 35 (.e .z) .z) (.b 25 (.b 26 (.e .z) .z) (.b 26 (.b 35
  (.e .z) .z) (.b 35 (.b 42 (.e .z) .z) .z))))))) (.b 11 (.b 13 (.b 29 (.e .z) .z) (.b 16 (.b 29 (.e .z) .z) (.b 24 (.b 29 (.e .z) .z) (.b 29 (.b 34 (.e .z) (.b 42
  (.e .z) .z)) .z)))) (.b 12 (.b 16 (.b 29 (.e .z) (.b 34 (.e .z) .z)) (.b 24 (.b 29 (.e .z) (.b 34 (.e .z) .z)) (.b 26 (.b 34 (.e .z) .z) (.b 29 (.b 42 (.e .z) .z)
  (.b 34 (.b 42 (.e .z) .z) .z))))) (.b 13 (.b 17 (.b 24 (.e .z) (.b 26 (.e .z) (.b 42 (.e .z) .z))) (.b 25 (.b 26 (.e .z) .z) (.b 29 (.b 35 (.e .z) .z) .z))) (.b 16
  (.b 29 (.b 35 (.e .z) .z) .z) (.b 17 (.b 24 (.b 29 (.e .z) (.b 34 (.e .z) .z)) (.b 26 (.b 34 (.e .z) .z) (.b 27 (.b 42 (.e .z) .z) (.b 29 (.b 42 (.e .z) .z)
  (.b 34 (.b 42 (.e .z) .z) .z))))) (.b 22 (.b 25 (.b 46 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) .z) (.b 23 (.b 40 (.b 42 (.e .z) (.b 46 (.e .z) (.b 53 (.e .z)
  (.b 55 (.e .z) .z)))) (.b 42 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)) (.b 24 (.b 29 (.b 35 (.e .z) .z) .z) (.b 25 (.b 26 (.b 34 (.e .z) .z) (.b 40 (.b 46 (.e .z)
  (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 42 (.e .z) .z))) (.b 26 (.b 29 (.e .z) (.b 31 (.b 37 (.e .z) (.b 39 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z)
  (.b 52 (.e .z) (.b 54 (.e .z) .z))))))) (.b 36 (.b 39 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38 (.b 52 (.e .z) (.b
  54 (.e .z) .z)) (.b 39 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 47 (.b 48 (.e .z) .z) (.b 48 (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 50 (.b 52 (.e
  .z) (.b 54 (.e .z) .z)) .z))))))))) (.b 28 (.b 31 (.b 37 (.e .z) (.b 39 (.e .z) (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 36 (.b 39 (.e .z) (.b 52 (.e .z)
  (.b 54 (.e .z) .z))) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38 (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 39 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 51
  (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 50 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))))))) (.b 29 (.b 35 (.b 42 (.e .z) .z) (.b 37 (.b 46 (.e .z) .z) (.b 39 (.b
  46 (.e .z) .z) (.b 46 (.b 51 (.e .z) .z) .z)))) (.b 30 (.b 36 (.b 39 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 38
  (.b 52 (.e .z) (.b 54 (.e .z) .z)) (.b 39 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 48 (.b 51 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 50 (.b 52 (.e .z) (.b
  54 (.e .z) .z)) .z)))))) (.b 31 (.b 37 (.b 46 (.e .z) .z) (.b 39 (.b 46 (.e .z) .z) (.b 46 (.b 51 (.e .z) .z) .z))) (.b 36 (.b 39 (.b 46 (.e .z) .z) .z) (.b 37 (.b
  46 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 39 (.b 46 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z) (.b 40 (.b 43 (.b 46 (.e .z) .z) .z) (.b 46 (.b 48 (.b 51 (.e
  .z) .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) .z))))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie23 : ResidueTrie :=
  (.b 4 (.b 8 (.b 31 (.e .z) (.b 33 (.e .z) (.b 48 (.e .z) .z))) (.b 28 (.b 33 (.e .z) .z) .z)) (.b 5 (.b 32 (.b 48 (.e .z) .z) .z) (.b 8 (.b 11 (.b 31 (.e
  .z) (.b 33 (.e .z) (.b 48 (.e .z) .z))) (.b 31 (.b 32 (.e .z) .z) (.b 32 (.b 48 (.e .z) .z) .z))) (.b 9 (.b 28 (.b 33 (.e .z) .z) .z) (.b 10 (.b 32 (.b 48 (.e
  .z) .z) .z) (.b 11 (.b 28 (.b 33 (.e .z) .z) .z) (.b 22 (.b 25 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 41 (.b 44 (.e .z) .z) .z)) (.b 23 (.b 24 (.b 44 (.e .z)
  .z) (.b 40 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)) (.b 24 (.b 41 (.b 44 (.e .z) .z) .z) (.b 25 (.b 40 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 41 (.b 42 (.e .z)
  .z) (.b 42 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))) (.b 26 (.b 29 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 31 (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b
  45 (.b 48 (.e .z) .z) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))) (.b 28 (.b 31 (.e .z) (.b 36 (.b 39 (.e .z) (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z)
  .z)))) (.b 37 (.b 50 (.e .z) .z) (.b 38 (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 50 (.e .z) .z) (.b 44 (.b 50 (.e .z) .z) (.b 48 (.e .z) (.b
  50 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))))))) (.b 30 (.b 36 (.b 39 (.e .z) (.b 44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 37 (.b 50 (.e .z) .z) (.b 38 (.b
  44 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 39 (.b 50 (.e .z) .z) (.b 44 (.b 50 (.e .z) .z) (.b 48 (.e .z) (.b 50 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))))))
  (.b 36 (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 37 (.b 38 (.b 44 (.e .z) .z) .z) (.b 38 (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z) (.b 41 (.b 42
  (.b 44 (.e .z) .z) .z) (.b 44 (.b 49 (.b 50 (.e .z) .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) .z))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie24 : ResidueTrie :=
  (.b 4 (.b 8 (.b 31 (.e .z) (.b 33 (.e .z) .z)) (.b 28 (.b 33 (.e .z) .z) (.b 33 (.b 46 (.e .z) .z) .z))) (.b 5 (.b 9 (.b 46 (.e .z) .z) .z) (.b 8 (.b 11
  (.b 31 (.e .z) (.b 33 (.e .z) .z)) (.b 31 (.b 32 (.e .z) .z) .z)) (.b 9 (.b 10 (.b 46 (.e .z) .z) (.b 28 (.b 33 (.e .z) .z) (.b 33 (.b 46 (.e .z) .z) .z))) (.b
  11 (.b 28 (.b 33 (.e .z) .z) (.b 33 (.b 46 (.e .z) .z) .z)) (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b
  39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 42 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))) (.b 19 (.b 20 (.b 32 (.e .z) (.b
  34 (.e .z) (.b 50 (.e .z) .z))) (.b 32 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 34 (.b 37 (.e .z) (.b
  39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 36 (.b 41 (.e .z) (.b 43 (.e .z) .z)) (.b 41 (.b 50 (.e .z) .z) (.b 43 (.b 50
  (.e .z) .z) .z)))))) (.b 20 (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 50 (.e .z) .z) (.b 35 (.b 50 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))
  (.b 42 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))))) (.b 21 (.b 32 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b
  34 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 36 (.b 41 (.e .z) (.b 43 (.e .z) .z)) (.b 38 (.b 43 (.e
  .z) .z) (.b 41 (.b 50 (.e .z) .z) (.b 43 (.b 50 (.e .z) .z) .z)))))) (.b 26 (.b 29 (.b 36 (.e .z) (.b 38 (.e .z) (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))))
  (.b 31 (.b 36 (.e .z) (.b 38 (.e .z) (.b 45 (.e .z) (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))))) .z)) (.b 27 (.b 36 (.b 44 (.e .z) .z) (.b 38 (.b 44 (.e
  .z) .z) (.b 44 (.b 46 (.e .z) (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 46 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z)))) (.b 28 (.b 31 (.e .z) .z) (.b 29
  (.b 36 (.b 44 (.e .z) .z) (.b 38 (.b 44 (.e .z) .z) (.b 44 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 46 (.e .z) .z)))) (.b 31 (.b 36 (.b 44 (.e .z)
  .z) (.b 38 (.b 44 (.e .z) .z) (.b 44 (.b 50 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))) (.b 46 (.e .z) .z)))) (.b 32 (.b 35 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41
  (.e .z) (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) (.b 42 (.b 52 (.e
  .z) (.b 54 (.e .z) .z)) .z)))) (.b 33 (.b 41 (.b 50 (.e .z) .z) (.b 43 (.b 50 (.e .z) .z) .z)) (.b 34 (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 52 (.e
  .z) (.b 54 (.e .z) .z))) (.b 42 (.b 52 (.e .z) (.b 54 (.e .z) .z)) .z))) (.b 35 (.b 41 (.b 50 (.e .z) .z) (.b 43 (.b 50 (.e .z) .z) .z)) (.b 36 (.b 39 (.e .z) (.b
  40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 37 (.b 50 (.e .z) .z) (.b 38 (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47
  (.e .z) .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 39 (.b 50 (.e .z) .z) (.b 40 (.b 43 (.b 50 (.e .z) .z) .z) (.b 44 (.b 47 (.b 50 (.e .z) .z) .z) (.b 50 (.b
  52 (.e .z) (.b 54 (.e .z) .z)) .z)))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie25 : ResidueTrie :=
  (.b 4 (.b 7 (.b 30 (.e .z) (.b 32 (.e .z) .z)) (.b 12 (.b 30 (.e .z) (.b 32 (.e .z) .z)) (.b 14 (.b 30 (.e .z) (.b 32 (.e .z) (.b 34 (.e .z) .z))) (.b 19 (.b
  30 (.e .z) .z) (.b 30 (.b 35 (.e .z) .z) .z))))) (.b 5 (.b 6 (.b 14 (.e .z) (.b 19 (.e .z) .z)) (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) .z)) (.b 15 (.b 19 (.e .z)
  .z) .z))) (.b 6 (.b 10 (.b 14 (.e .z) (.b 19 (.e .z) .z)) (.b 12 (.b 30 (.e .z) (.b 32 (.e .z) .z)) (.b 14 (.b 30 (.e .z) (.b 32 (.e .z) (.b 34 (.e .z) .z))) (.b
  19 (.b 30 (.e .z) .z) (.b 30 (.b 35 (.e .z) .z) .z))))) (.b 7 (.b 11 (.b 30 (.e .z) (.b 32 (.e .z) .z)) (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) .z)) (.b 15 (.b 19
  (.e .z) .z) (.b 31 (.b 32 (.e .z) .z) .z)))) (.b 10 (.b 13 (.b 14 (.e .z) (.b 19 (.e .z) .z)) (.b 15 (.b 19 (.e .z) .z) .z)) (.b 11 (.b 12 (.b 30 (.e .z) (.b 32
  (.e .z) .z)) (.b 14 (.b 30 (.e .z) (.b 32 (.e .z) (.b 34 (.e .z) .z))) (.b 19 (.b 30 (.e .z) .z) (.b 30 (.b 35 (.e .z) .z) .z)))) (.b 12 (.b 31 (.b 32 (.e .z) .z)
  .z) (.b 13 (.b 14 (.b 30 (.e .z) (.b 32 (.e .z) (.b 34 (.e .z) .z))) (.b 19 (.b 30 (.e .z) .z) (.b 30 (.b 35 (.e .z) .z) .z))) (.b 14 (.b 31 (.b 32 (.e .z) .z)
  .z) (.b 15 (.b 19 (.b 30 (.e .z) .z) .z) (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 39
  (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) .z)))) (.b 19
  (.b 32 (.e .z) (.b 34 (.e .z) (.b 36 (.b 41 (.e .z) (.b 43 (.e .z) .z)) .z))) (.b 20 (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))) (.b
  42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) .z)) (.b 21 (.b 32 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e
  .z) (.b 54 (.e .z) .z))))))) (.b 34 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))))) (.b 36 (.b 41 (.e
  .z) (.b 43 (.e .z) .z)) (.b 38 (.b 43 (.e .z) .z) .z)))) (.b 26 (.b 29 (.b 36 (.e .z) (.b 38 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z)))) (.b 31 (.b 36 (.e .z) (.b
  38 (.e .z) (.b 45 (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 45 (.b 48 (.e .z) .z) .z))) (.b 27 (.b 28 (.b 31 (.e .z) (.b 48 (.e .z) .z)) (.b 30 (.b 48 (.e
  .z) .z) (.b 36 (.b 44 (.e .z) .z) (.b 38 (.b 44 (.e .z) .z) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))) (.b 28 (.b 31 (.b 36 (.e .z) (.b 38 (.e .z) (.b 45
  (.e .z) (.b 53 (.e .z) (.b 55 (.e .z) .z))))) (.b 45 (.b 48 (.e .z) .z) .z)) (.b 29 (.b 36 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 38 (.b 44 (.e .z) (.b 46 (.e .z)
  .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b 46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))) (.b 30 (.b 45 (.b 48 (.e .z) .z) .z) (.b
  31 (.b 36 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 38 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 53 (.e .z) (.b 55 (.e .z) .z)) (.b 45 (.b 46 (.e .z) .z) (.b
  46 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z))))) (.b 32 (.b 35 (.e .z) (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z)
  .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) .z)))) (.b 34 (.b 39 (.b 40 (.e .z) .z) (.b 40 (.b 43 (.e .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54
  (.e .z) .z)))) (.b 42 (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))) .z))) (.b 36 (.b 39 (.e .z) (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 48 (.e
  .z) (.b 52 (.e .z) (.b 54 (.e .z) .z)))))) (.b 38 (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 48 (.e .z) (.b 52 (.e .z) (.b 54 (.e .z) .z))))) (.b 41 (.b
  42 (.b 48 (.e .z) .z) .z) (.b 45 (.b 46 (.b 48 (.e .z) .z) .z) (.b 48 (.b 53 (.e .z) (.b 55 (.e .z) .z)) .z)))))))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie26 : ResidueTrie :=
  (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z))) (.b 33 (.b 48 (.e .z) .z) (.b 35 (.b 48 (.e .z) .z) (.b 39 (.b 40 (.e .z) .z) .z)))) (.b 19 (.b
  20 (.b 32 (.e .z) (.b 34 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) .z)))) (.b 32 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 34 (.b 37 (.e
  .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 36 (.b 41 (.e .z) (.b 43 (.e .z) .z)) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z)
  (.b 50 (.e .z) .z)) .z)))))) (.b 20 (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 35 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 21 (.b 32
  (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 34 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 36 (.b 41 (.e .z)
  (.b 43 (.e .z) .z)) (.b 38 (.b 43 (.e .z) .z) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z)))))) (.b 22 (.b 25 (.b 43 (.e
  .z) (.b 45 (.e .z) (.b 47 (.e .z) .z))) (.b 43 (.b 44 (.e .z) .z) .z)) (.b 23 (.b 40 (.b 45 (.e .z) (.b 47 (.e .z) .z)) .z) (.b 25 (.b 40 (.b 45 (.e .z) (.b 47
  (.e .z) .z)) (.b 42 (.b 47 (.e .z) .z) .z)) (.b 26 (.b 29 (.b 30 (.e .z) (.b 37 (.e .z) (.b 39 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) .z)))))) (.b 31
  (.b 37 (.e .z) (.b 39 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) .z))))) (.b 47 (.b 48 (.e .z) .z) .z))) (.b 27 (.b 30 (.b 44 (.e .z) .z) (.b 37 (.b 44
  (.e .z) .z) (.b 39 (.b 44 (.e .z) .z) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z)))) (.b 28 (.b 31 (.b 37 (.e .z) (.b 39 (.e .z) (.b 51 (.e .z) .z))) .z) (.b 29
  (.b 30 (.b 44 (.e .z) .z) (.b 37 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 39 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 46
  (.b 51 (.e .z) .z) .z))))) (.b 31 (.b 37 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 39 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b
  46 (.b 51 (.e .z) .z) .z)))) (.b 32 (.b 35 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 39 (.b 40 (.e .z) .z) .z)) (.b 33 (.b 34 (.b 48
  (.e .z) .z) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 34 (.b 39 (.b 40 (.e .z) .z) .z) (.b 35 (.b 41 (.b 48
  (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z)) (.b 36 (.b 39 (.e .z) .z) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 39 (.b 48 (.e
  .z) (.b 50 (.e .z) .z)) (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 48 (.b 51 (.e .z) .z) (.b 54 (.e .z) .z)))))))))))))))))))))))

set_option maxRecDepth 18000 in
def rightTrie27 : ResidueTrie :=
  (.b 18 (.b 21 (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z))) (.b 33 (.b 48 (.e .z) .z) (.b 35 (.b 48 (.e .z) .z) (.b 39 (.b 40 (.e .z) .z) .z)))) (.b 19 (.b
  20 (.b 32 (.e .z) (.b 34 (.e .z) (.b 48 (.e .z) (.b 50 (.e .z) .z)))) (.b 32 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 34 (.b 37 (.e
  .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 36 (.b 41 (.e .z) (.b 43 (.e .z) .z)) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z)
  (.b 50 (.e .z) .z)) .z)))))) (.b 20 (.b 32 (.b 35 (.e .z) .z) (.b 33 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 35 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 21 (.b 32
  (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 34 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 36 (.b 41 (.e .z)
  (.b 43 (.e .z) .z)) (.b 38 (.b 43 (.e .z) .z) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z)))))) (.b 22 (.b 25 (.b 43 (.e
  .z) (.b 45 (.e .z) (.b 47 (.e .z) .z))) (.b 43 (.b 44 (.e .z) .z) .z)) (.b 23 (.b 40 (.b 45 (.e .z) (.b 47 (.e .z) .z)) .z) (.b 25 (.b 40 (.b 45 (.e .z) (.b 47
  (.e .z) .z)) (.b 42 (.b 47 (.e .z) .z) .z)) (.b 26 (.b 29 (.b 30 (.e .z) (.b 37 (.e .z) (.b 39 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) .z)))))) (.b 31
  (.b 37 (.e .z) (.b 39 (.e .z) (.b 47 (.e .z) (.b 49 (.e .z) (.b 51 (.e .z) .z))))) (.b 47 (.b 48 (.e .z) .z) .z))) (.b 27 (.b 30 (.b 44 (.e .z) .z) (.b 37 (.b 44
  (.e .z) .z) (.b 39 (.b 44 (.e .z) .z) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) .z)))) (.b 28 (.b 31 (.b 37 (.e .z) (.b 39 (.e .z) (.b 51 (.e .z) .z))) .z) (.b 29
  (.b 30 (.b 44 (.e .z) .z) (.b 37 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 39 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b 46
  (.b 51 (.e .z) .z) .z))))) (.b 31 (.b 37 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 39 (.b 44 (.e .z) (.b 46 (.e .z) .z)) (.b 44 (.b 49 (.e .z) (.b 51 (.e .z) .z)) (.b
  46 (.b 51 (.e .z) .z) .z)))) (.b 32 (.b 35 (.b 37 (.e .z) (.b 39 (.e .z) (.b 41 (.e .z) (.b 43 (.e .z) .z)))) (.b 39 (.b 40 (.e .z) .z) .z)) (.b 33 (.b 34 (.b 48
  (.e .z) .z) (.b 41 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z))) (.b 34 (.b 39 (.b 40 (.e .z) .z) .z) (.b 35 (.b 41 (.b 48
  (.e .z) (.b 50 (.e .z) .z)) (.b 43 (.b 48 (.e .z) (.b 50 (.e .z) .z)) .z)) (.b 36 (.b 39 (.e .z) .z) (.b 37 (.b 48 (.e .z) (.b 50 (.e .z) .z)) (.b 39 (.b 48 (.e
  .z) (.b 50 (.e .z) .z)) (.b 40 (.b 43 (.e .z) .z) (.b 44 (.b 47 (.e .z) .z) (.b 48 (.b 51 (.e .z) .z) (.b 52 (.e .z) .z)))))))))))))))))))))))

def negativeTrie : ℕ → ResidueTrie
  | 0 => rightTrie0
  | 1 => rightTrie1
  | 2 => rightTrie2
  | 3 => rightTrie3
  | 4 => rightTrie4
  | 5 => rightTrie5
  | 6 => rightTrie6
  | 7 => rightTrie7
  | 8 => rightTrie8
  | 9 => rightTrie9
  | 10 => rightTrie10
  | 11 => rightTrie11
  | 12 => rightTrie12
  | 13 => rightTrie13
  | 14 => rightTrie14
  | 15 => rightTrie15
  | 16 => rightTrie16
  | 17 => rightTrie17
  | 18 => rightTrie18
  | 19 => rightTrie19
  | 20 => rightTrie20
  | 21 => rightTrie21
  | 22 => rightTrie22
  | 23 => rightTrie23
  | 24 => rightTrie24
  | 25 => rightTrie25
  | 26 => rightTrie26
  | 27 => rightTrie27
  | _ => .z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt0 : (negRows negativeBasis 0).all (negativeTrie 0).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt0 : trieCheck negativeRead 4 (negativeTrie 0) (posRows negativeBasis 0)
    (negativePlan 0) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt1 : (negRows negativeBasis 1).all (negativeTrie 1).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt1 : trieCheck negativeRead 4 (negativeTrie 1) (posRows negativeBasis 1)
    (negativePlan 1) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt2 : (negRows negativeBasis 2).all (negativeTrie 2).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt2 : trieCheck negativeRead 4 (negativeTrie 2) (posRows negativeBasis 2)
    (negativePlan 2) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt3 : (negRows negativeBasis 3).all (negativeTrie 3).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt3 : trieCheck negativeRead 4 (negativeTrie 3) (posRows negativeBasis 3)
    (negativePlan 3) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt4 : (negRows negativeBasis 4).all (negativeTrie 4).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt4 : trieCheck negativeRead 4 (negativeTrie 4) (posRows negativeBasis 4)
    (negativePlan 4) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt5 : (negRows negativeBasis 5).all (negativeTrie 5).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt5 : trieCheck negativeRead 4 (negativeTrie 5) (posRows negativeBasis 5)
    (negativePlan 5) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt6 : (negRows negativeBasis 6).all (negativeTrie 6).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt6 : trieCheck negativeRead 4 (negativeTrie 6) (posRows negativeBasis 6)
    (negativePlan 6) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt7 : (negRows negativeBasis 7).all (negativeTrie 7).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt7 : trieCheck negativeRead 4 (negativeTrie 7) (posRows negativeBasis 7)
    (negativePlan 7) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt8 : (negRows negativeBasis 8).all (negativeTrie 8).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt8 : trieCheck negativeRead 4 (negativeTrie 8) (posRows negativeBasis 8)
    (negativePlan 8) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt9 : (negRows negativeBasis 9).all (negativeTrie 9).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt9 : trieCheck negativeRead 4 (negativeTrie 9) (posRows negativeBasis 9)
    (negativePlan 9) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt10 : (negRows negativeBasis 10).all (negativeTrie 10).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt10 : trieCheck negativeRead 4 (negativeTrie 10) (posRows negativeBasis 10)
    (negativePlan 10) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt11 : (negRows negativeBasis 11).all (negativeTrie 11).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt11 : trieCheck negativeRead 4 (negativeTrie 11) (posRows negativeBasis 11)
    (negativePlan 11) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt12 : (negRows negativeBasis 12).all (negativeTrie 12).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt12 : trieCheck negativeRead 4 (negativeTrie 12) (posRows negativeBasis 12)
    (negativePlan 12) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt13 : (negRows negativeBasis 13).all (negativeTrie 13).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt13 : trieCheck negativeRead 4 (negativeTrie 13) (posRows negativeBasis 13)
    (negativePlan 13) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt14 : (negRows negativeBasis 14).all (negativeTrie 14).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt14 : trieCheck negativeRead 4 (negativeTrie 14) (posRows negativeBasis 14)
    (negativePlan 14) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt15 : (negRows negativeBasis 15).all (negativeTrie 15).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt15 : trieCheck negativeRead 4 (negativeTrie 15) (posRows negativeBasis 15)
    (negativePlan 15) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt16 : (negRows negativeBasis 16).all (negativeTrie 16).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt16 : trieCheck negativeRead 4 (negativeTrie 16) (posRows negativeBasis 16)
    (negativePlan 16) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt17 : (negRows negativeBasis 17).all (negativeTrie 17).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt17 : trieCheck negativeRead 4 (negativeTrie 17) (posRows negativeBasis 17)
    (negativePlan 17) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt18 : (negRows negativeBasis 18).all (negativeTrie 18).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt18 : trieCheck negativeRead 4 (negativeTrie 18) (posRows negativeBasis 18)
    (negativePlan 18) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt19 : (negRows negativeBasis 19).all (negativeTrie 19).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt19 : trieCheck negativeRead 4 (negativeTrie 19) (posRows negativeBasis 19)
    (negativePlan 19) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt20 : (negRows negativeBasis 20).all (negativeTrie 20).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt20 : trieCheck negativeRead 4 (negativeTrie 20) (posRows negativeBasis 20)
    (negativePlan 20) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt21 : (negRows negativeBasis 21).all (negativeTrie 21).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt21 : trieCheck negativeRead 4 (negativeTrie 21) (posRows negativeBasis 21)
    (negativePlan 21) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt22 : (negRows negativeBasis 22).all (negativeTrie 22).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt22 : trieCheck negativeRead 4 (negativeTrie 22) (posRows negativeBasis 22)
    (negativePlan 22) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt23 : (negRows negativeBasis 23).all (negativeTrie 23).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt23 : trieCheck negativeRead 4 (negativeTrie 23) (posRows negativeBasis 23)
    (negativePlan 23) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt24 : (negRows negativeBasis 24).all (negativeTrie 24).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt24 : trieCheck negativeRead 4 (negativeTrie 24) (posRows negativeBasis 24)
    (negativePlan 24) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt25 : (negRows negativeBasis 25).all (negativeTrie 25).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt25 : trieCheck negativeRead 4 (negativeTrie 25) (posRows negativeBasis 25)
    (negativePlan 25) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt26 : (negRows negativeBasis 26).all (negativeTrie 26).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt26 : trieCheck negativeRead 4 (negativeTrie 26) (posRows negativeBasis 26)
    (negativePlan 26) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem rightAt27 : (negRows negativeBasis 27).all (negativeTrie 27).has = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem leftAt27 : trieCheck negativeRead 4 (negativeTrie 27) (posRows negativeBasis 27)
    (negativePlan 27) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem negativeRights (i : ℕ) (h : i < 28) : (fun x => (negRows negativeBasis x).all (negativeTrie x).has) i = true := by
  have ranges : List.range 28 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide +kernel
  have all : (List.range 28).all (fun x => (negRows negativeBasis x).all (negativeTrie x).has) = true := by
    simp only [ranges, List.all_cons, List.all_nil, rightAt0, rightAt1, rightAt2, rightAt3, rightAt4, rightAt5, rightAt6, rightAt7, rightAt8, rightAt9, rightAt10, rightAt11, rightAt12, rightAt13, rightAt14, rightAt15, rightAt16, rightAt17, rightAt18, rightAt19, rightAt20, rightAt21, rightAt22, rightAt23, rightAt24, rightAt25, rightAt26, rightAt27, Bool.true_and]
  exact List.all_eq_true.mp all i (List.mem_range.mpr h)

set_option maxRecDepth 30000 in
theorem negativeChecks (i : ℕ) (h : i < 28) : (fun x => trieCheck negativeRead 4 (negativeTrie x) (posRows negativeBasis x) (negativePlan x)) i = true := by
  have ranges : List.range 28 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide +kernel
  have all : (List.range 28).all (fun x => trieCheck negativeRead 4 (negativeTrie x) (posRows negativeBasis x) (negativePlan x)) = true := by
    simp only [ranges, List.all_cons, List.all_nil, leftAt0, leftAt1, leftAt2, leftAt3, leftAt4, leftAt5, leftAt6, leftAt7, leftAt8, leftAt9, leftAt10, leftAt11, leftAt12, leftAt13, leftAt14, leftAt15, leftAt16, leftAt17, leftAt18, leftAt19, leftAt20, leftAt21, leftAt22, leftAt23, leftAt24, leftAt25, leftAt26, leftAt27, Bool.true_and]
  exact List.all_eq_true.mp all i (List.mem_range.mpr h)

theorem negative : ¬ derive (formula (ring 9 22) 0 1) 4 ∅ := by
  rw [← formulaZip_eq]
  apply project_lower _ (negativeBase.map ofCodes) negativeRename 4 (projectionHint_sound negativeProject)
  exact no_derivation_trie negativeBase 4 28 4 negativeIndex
    negativeShape negativeNodup negativeSeed negativeCovered negativeTrie negativePlan
    negativeRights negativeChecks

end
end PEqualNP.Outside.L_lib_28457_aux

theorem PEqualNP.Outside.L_lib_28457 :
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
    ¬ Der (Cls (Ring 9 22) 0 1) 4 ∅ := by
  exact PEqualNP.Outside.L_lib_28457_aux.negative
