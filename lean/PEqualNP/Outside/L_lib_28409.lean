import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
namespace PEqualNP.Outside.L_lib_28409_aux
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

inductive PageTree (α : Type) where
  | leaf : α → PageTree α
  | split : ℕ → PageTree α → PageTree α → PageTree α

def pageGet {α : Type} (i : ℕ) (tree : PageTree α) : α :=
  PageTree.rec (motive := fun _ => α) id
    (fun divider _ _ lo hi => if i < divider then lo else hi) tree

-- Force an arithmetic thunk once before using its value more than once.
def evalNat {α : Sort u} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) (fun p => f (p+1))

lemma evalNat_eq {α : Sort u} (n : ℕ) (f : ℕ → α) : evalNat n f = f n := by
  cases n <;> rfl

def onInterval (test : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i = true

lemma interval_join {test : ℕ → Bool} {lo split hi : ℕ}
    (left : onInterval test lo split) (right : onInterval test split hi) :
    onInterval test lo hi := by
  intro i low high
  by_cases before : i < split
  · exact left i low before
  · exact right i (Nat.le_of_not_gt before) high

lemma interval_chunk {test : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all test = true) :
    onInterval test lo (lo+len) := by
  intro i low high
  apply List.all_eq_true.mp h
  apply List.mem_range'.mpr
  refine ⟨i-lo,by omega,?_⟩
  simp only [Nat.mul_one,Nat.one_mul]
  omega

def digits (radix k word : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ tail value =>
    evalNat value (fun x => x % radix :: tail (x / radix))) k word

def codesFrom (radix k word : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ tail value =>
    evalNat value (fun x => evalNat (x % radix) (fun code =>
      if code == 0 then [] else (code-1) :: tail (x / radix)))) k word

def ringRead (count slots radix span : ℕ) (words : PageTree ℕ) (i : ℕ) : Option (List ℕ) :=
  if i < count then
    let w := (pageGet (i / span) words / radix ^ (slots * (i % span))) % radix^slots
    some (codesFrom radix slots w)
  else none

def collectIndexed (read : ℕ → Option (List ℕ)) (count : ℕ) : Rows :=
  (List.range count).filterMap read

def columnWord (limit : ℕ) (table : PageTree ℕ) (k : ℕ) : ℕ :=
  if k < limit then pageGet k table else 0

def setIndices (depth off word : ℕ) : List ℕ :=
  Nat.rec (fun off word => if word.testBit 0 then [off] else [])
    (fun d next off word =>
      evalNat word fun value => if value = 0 then [] else
        let half := 2^d
        next off (value % 2^half) ++ next (off+half) (value / 2^half)) depth off word

lemma indices_succ (d off word : ℕ) :
    setIndices (d+1) off word = if word = 0 then [] else
      let half := 2^d
      setIndices d off (word % 2^half) ++ setIndices d (off+half) (word / 2^half) :=
  calc
    _ = evalNat word (fun value => if value = 0 then [] else
          setIndices d off (value % 2^(2^d)) ++ setIndices d (off+2^d) (value / 2^(2^d))) := rfl
    _ = _ := evalNat_eq _ _

lemma indices_lsb (off word : ℕ) :
    setIndices 0 off word = if word.testBit 0 then [off] else [] :=
  rfl

lemma indices_zero (d off : ℕ) : setIndices d off 0 = [] := by
  cases d
  · simp [indices_lsb]
  · simp [indices_succ]

lemma indices_spec (d off word j : ℕ) :
    j ∈ setIndices d off word ↔ ∃ i < 2^d, j = off+i ∧ word.testBit i = true := by
  induction d generalizing off word j with
  | zero =>
    constructor
    · intro h
      by_cases t : word.testBit 0 = true
      · exact ⟨0,by decide,by simpa only [indices_lsb,t,ite_true,List.mem_singleton,Nat.add_zero] using h,t⟩
      · simp only [indices_lsb,if_neg t,List.not_mem_nil] at h
    · rintro ⟨i, hi, eq, t⟩
      obtain rfl : i = 0 := by omega
      simp only [indices_lsb,t,ite_true,List.mem_singleton,eq,Nat.add_zero]
  | succ d ih =>
    by_cases hz : word = 0
    · simp [hz, indices_zero]
    simp only [indices_succ, if_neg hz, List.mem_append, ih, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Bool.and_eq_true, decide_eq_true_eq, pow_succ]
    constructor
    · rintro (⟨i,hi,eq,_,bt⟩ | ⟨i,hi,eq,bt⟩)
      · exact ⟨i,by omega,eq,bt⟩
      · refine ⟨2^d+i,by omega,by omega,?_⟩
        simpa only [Nat.add_comm] using bt
    · rintro ⟨i,hi,eq,bt⟩
      by_cases done : i < 2^d
      · exact Or.inl ⟨i,done,eq,done,bt⟩
      · refine Or.inr ⟨i - 2^d, by omega, by omega, ?_⟩
        have split : 2^d+(i - 2^d) = i := by omega
        simpa only [Nat.add_comm (i - 2^d) (2^d), split] using bt

def columnIds (d limit : ℕ) (table : PageTree ℕ) (k : ℕ) : List ℕ :=
  setIndices d 0 (columnWord limit table k)

def keys (bound : ℕ) (row : List ℕ) : List ℕ :=
  row.length :: row.map (fun l => bound+1+l)

def bitAt (word i : ℕ) : Bool := ((word / 2^i) % 2) == 1

lemma bitAt_eq (word i : ℕ) : bitAt word i = word.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [bitAt, beq_iff_eq, Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]

def indexKeys (col : ℕ → ℕ) (bound j : ℕ) (row : List ℕ) : Bool :=
  evalNat (2^j) fun place => (keys bound row).all (fun k => ((col k / place) % 2) == 1)

lemma indexKeys_eq (col : ℕ → ℕ) (bound j : ℕ) (row : List ℕ) :
    indexKeys col bound j row = (keys bound row).all (fun k => bitAt (col k) j) := by
  simp only [indexKeys, evalNat_eq, bitAt]

def validBasisIndex (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (n bound j : ℕ) : Bool :=
  match read j with
  | none => false
  | some row =>
    (decide (row ≠ []) && decide (row.length ≤ bound) &&
      row.all (fun l => decide (l < 2*n)) && indexKeys col bound j row) &&
    decide row.Nodup

def validColumn (read : ℕ → Option (List ℕ)) (ids : ℕ → List ℕ)
    (bound k : ℕ) : Bool :=
  (ids k).all (fun j => match read j with
      | none => false
      | some row => (keys bound row).contains k)

lemma basisIndex_shape {read : ℕ → Option (List ℕ)} {col : ℕ → ℕ} {n bound j : ℕ}
    {row : List ℕ} (h : validBasisIndex read col n bound j = true) (hr : read j = some row) :
    (row ≠ [] ∧ row.length ≤ bound) ∧ (∀ l ∈ row, l < 2*n) ∧
      (∀ k ∈ keys bound row, (col k).testBit j = true) := by
  rw [validBasisIndex, hr] at h
  simpa only [indexKeys_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc, bitAt_eq]
    using (Bool.and_eq_true_iff.mp h).1

lemma basisIndex_nodup {read : ℕ → Option (List ℕ)} {col : ℕ → ℕ} {n bound j : ℕ}
    {row : List ℕ} (h : validBasisIndex read col n bound j = true) (hr : read j = some row) :
    row.Nodup := by
  rw [validBasisIndex, hr] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

lemma column_contains_key {read : ℕ → Option (List ℕ)} {ids : ℕ → List ℕ}
    {bound k j : ℕ} {row : List ℕ} (h : validColumn read ids bound k = true)
    (mem : j ∈ ids k) (hr : read j = some row) : k ∈ keys bound row := by
  have v := List.all_eq_true.mp h j mem
  simpa [hr] using v

def remainOcc (col : ℕ → ℕ) (bound q l : ℕ) : ℕ :=
  if l = q then 0 else col (bound+1+l)

def needBits (col : ℕ → ℕ) (w bound q : ℕ) (left : List ℕ) : ℕ :=
  let occ := remainOcc col bound q
  col (bound+1+q) &&& eligibleBits (fun k => col (k+1)) occ w bound left

def coverBits (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (w bound x : ℕ)
    (left hints : List ℕ) : Bool :=
  let q := 2*x+1
  let need := needBits col w bound q left
  if need = 0 then true else
    let haveBits := witnesses read (col (bound+1+q)) (remainOcc col bound q) left hints
    (need &&& haveBits) == need

def replayIds (check : ℕ → List ℕ → Bool) (indices : List ℕ) (plans : Rows) : Bool :=
  List.rec (fun _ => true) (fun i _ next tape =>
    match tape with
    | [] => check i [] && next []
    | h :: hs => check i h && next hs) indices plans

lemma replay_at {test : ℕ → List ℕ → Bool} {is : List ℕ} {tape : Rows}
    (h : replayIds test is tape = true) {i : ℕ} (hi : i ∈ is) :
    ∃ row, test i row = true := by
  induction is generalizing tape with
  | nil => simp at hi
  | cons j rest ih =>
    cases tape <;> rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨[], (Bool.and_eq_true_iff.mp h).1⟩
    · exact ih (Bool.and_eq_true_iff.mp h).2 hi
    · exact ⟨_, (Bool.and_eq_true_iff.mp h).1⟩
    · exact ih (Bool.and_eq_true_iff.mp h).2 hi

def replayPivot (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (ids : ℕ → List ℕ)
    (w bound x : ℕ) (tape : Rows) : Bool :=
  replayIds (fun i hint =>
    match read i with
    | none => false
    | some row => coverBits read col w bound x (remove (2*x) row) hint)
    (ids (bound+1+2*x)) tape

lemma no_flip_of_clean {x : ℕ} {A B : List ℕ} (h : clean (ofCodes (join x A B)))
    {l : ℕ} (hl : l ∈ remove (2*x) A) : codeFlip l ∉ remove (2*x+1) B := by
  intro hb
  have eq := flip_encode (decodeLit l).1 (decodeLit l).2
  rw [Prod.eta, encode_decode] at eq
  have read (i : ℕ) (hi : i ∈ join x A B) : decodeLit i ∈ ofCodes (join x A B) := by
    rw [← decode_mem, codes_of, List.mem_toFinset]
    exact hi
  have left := read l (List.mem_dedup.mpr (List.mem_append_left _ hl))
  have right := read (codeFlip l) (List.mem_dedup.mpr (List.mem_append_right _ hb))
  rw [eq, decode_encode] at right
  cases b : (decodeLit l).2
  · exact h ⟨(decodeLit l).1, by simpa [b] using right, by rw [← Prod.eta (decodeLit l), b] at left; exact left⟩
  · exact h ⟨(decodeLit l).1, by rw [← Prod.eta (decodeLit l), b] at left; exact left, by simpa [b] using right⟩

lemma indexedClose {F : Rows} {read : ℕ → Option (List ℕ)} {col : ℕ → ℕ} {ids : ℕ → List ℕ}
    {n w bound count : ℕ}
    (readIn : ∀ i row, read i = some row → row ∈ collectIndexed read count)
    (data : ∀ i < count, validBasisIndex read col n bound i = true)
    (idxSound : ∀ k j, j < count → (col k).testBit j = true → j ∈ ids k)
    (columns : ∀ k, validColumn read ids bound k = true)
    {x : ℕ} {tape : Rows} (checks : replayPivot read col ids w bound x tape = true)
    {A B : List ℕ} (ha : A ∈ collectIndexed read count) (hb : B ∈ collectIndexed read count)
    (aN : A.Nodup) (bN : B.Nodup) (_ : A.length ≤ bound) (bWidth : B.length ≤ bound)
    (pos : 2*x ∈ A) (neg : 2*x+1 ∈ B) (hc : clean (ofCodes (join x A B)))
    (hw : (ofCodes (join x A B)).card ≤ w) :
    invariant (collectIndexed read count) (ofCodes (join x A B)) := by
  obtain ⟨i, hi, rA⟩ := List.mem_filterMap.mp ha
  obtain ⟨j, hj, rB⟩ := List.mem_filterMap.mp hb
  have hA := (basisIndex_shape (data i (List.mem_range.mp hi)) rA).2.2
  have hB := (basisIndex_shape (data j (List.mem_range.mp hj)) rB).2.2
  let q := 2*x+1
  let a := remove (2*x) A
  let b := remove q B
  let occ := remainOcc col bound q
  let sizes := fun k => col (k+1)
  have posBit : (col (bound+1+2*x)).testBit i = true :=
    hA _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, pos, rfl⟩))
  have qBit : (col (bound+1+q)).testBit j = true :=
    hB _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,neg,rfl⟩))
  have idx := idxSound (bound+1+2*x) i (List.mem_range.mp hi) posBit
  obtain ⟨hs, ok⟩ := replay_at checks idx
  change (match read i with
    | none => false
    | some row => coverBits read col w bound x (remove (2*x) row) hs) = true at ok
  rw [rA] at ok
  have bWidth' : b.length ≤ bound := (List.filter_sublist (l := B)).length_le.trans bWidth
  have bLen : B.length = b.length+1 := by
    have he : b.toFinset = B.toFinset.erase q := remove_spec q B
    have hq : q ∈ B.toFinset := List.mem_toFinset.mpr neg
    have cnt := Finset.card_erase_of_mem hq
    have nb : b.Nodup := bN.filter _
    rw [← he, List.toFinset_card_of_nodup nb, List.toFinset_card_of_nodup bN] at cnt
    have bpos : 0 < B.length := List.length_pos_of_mem neg
    omega
  have sized : (sizes b.length).testBit j = true := by
    change (col (b.length+1)).testBit j = true
    rw [← bLen]
    exact hB _ List.mem_cons_self
  have readOcc (l : ℕ) : (occ l).testBit j = true ↔ l ∈ b := by
    by_cases e : l = q
    · subst l
      simp [occ, remainOcc, b, remove]
    · have found : l ∈ b ↔ l ∈ B := by simp [b, remove, e]
      rw [found]
      change ((if l = q then 0 else col (bound+1+l)).testBit j = true) ↔ l ∈ B
      rw [if_neg e]
      constructor
      · intro bit
        have n := column_contains_key (columns (bound+1+l))
          (idxSound (bound+1+l) j (List.mem_range.mp hj) bit) rB
        rcases List.mem_cons.mp n with eq|mapped
        · omega
        · obtain ⟨u, hu, eq⟩ := List.mem_map.mp mapped
          have uL : u = l := by omega
          exact uL ▸ hu
      · intro yes
        exact hB _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,yes,rfl⟩))
  have hWidth : (a.toFinset ∪ b.toFinset).card ≤ w := by
    rw [join_card] at hw
    rw [← List.toFinset_append, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact hw
  obtain ⟨u,hu,v,hv,eq⟩ := common_signature (aN.filter _) (bN.filter _) hWidth
  have fitsWidth : (narrowBits sizes occ w bound a).testBit j = true := by
    apply (anyBits_read _ _ _).mpr
    refine ⟨b.length, List.mem_range.mpr (by omega), (anyBits_read _ _ _).mpr ?_⟩
    refine ⟨u, hu, (allBits_read _ _ _ _).mpr ⟨sized, ?_⟩⟩
    intro l hl
    have hs : v.Sublist b := (List.mem_sublistsLen.mp hv).1
    have lv : l ∈ v := by
      rw [← List.mem_toFinset, ← (mask_eq_iff _ _).mp eq, List.mem_toFinset]
      exact hl
    exact (readOcc _).mpr (hs.subset lv)
  have noBad : (anyBits (fun l => occ (codeFlip l)) a).testBit j = false := by
    apply Bool.eq_false_iff.mpr
    rintro c
    obtain ⟨l, hl, hbad⟩ := (anyBits_read _ _ _).mp c
    exact no_flip_of_clean hc hl ((readOcc _).mp hbad)
  have need : (needBits col w bound q a).testBit j = true := by
    change (col (bound+1+q) &&& eligibleBits sizes occ w bound a).testBit j = true
    simp only [Nat.testBit_and, eligibleBits, Nat.testBit_xor, qBit, fitsWidth, noBad] <;> rfl
  have haveW : (witnesses read (col (bound+1+q)) occ a hs).testBit j = true := by
    have no : needBits col w bound q a ≠ 0 := by
      intro e
      simp [e] at need
    change (if needBits col w bound q a = 0 then true else
      (needBits col w bound q a &&& witnesses read (col (bound+1+q)) occ a hs) ==
        needBits col w bound q a) = true at ok
    rw [if_neg no] at ok
    have e := congrArg (fun v : ℕ => v.testBit j) (beq_iff_eq.mp ok)
    simpa only [Nat.testBit_and, need, Bool.true_and] using e
  obtain ⟨m, _, hm⟩ := (anyBits_read _ _ _).mp haveW
  cases r : read m with
  | none => simp [r] at hm
  | some c =>
    refine ⟨c, readIn _ _ r, ?_⟩
    rw [codes_of]
    intro l hl
    have sub : l ∈ a ∨ l ∈ b := by
      by_cases aL : l ∈ a
      · exact Or.inl aL
      · have h : (allBits (col (bound+1+q)) occ (c.filter (fun k => !(a.contains k)))).testBit j =
            true := by simpa only [r] using hm
        have hbit := ((allBits_read _ _ _ _).mp h).2 l
          (List.mem_filter.mpr ⟨List.mem_toFinset.mp hl, by simpa using aL⟩)
        exact Or.inr ((readOcc _).mp hbit)
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_append.mpr sub))

def basisSeeds (read : ℕ → Option (List ℕ)) : List ℕ → Rows → Bool
  | _, [] => true
  | [], _ :: _ => false
  | i :: is, row :: rs =>
    (match read i with | none => false | some v => v.all row.contains) && basisSeeds read is rs

lemma seeds_cover {read : ℕ → Option (List ℕ)} {count : ℕ} {F : Rows} {hs : List ℕ}
    (goodRead : ∀ i r, read i = some r → r ∈ collectIndexed read count)
    (h : basisSeeds read hs F = true) (C : List ℕ) (hc : C ∈ F) :
    invariant (collectIndexed read count) (ofCodes C) := by
  induction F generalizing hs with
  | nil => simp at hc
  | cons row rest ih =>
    cases hs with
    | nil => simp [basisSeeds] at h
    | cons i is =>
      obtain ⟨one, many⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl|hm
      · cases e : read i with
        | none => simp [e] at one
        | some v =>
          refine ⟨v,goodRead _ _ e,?_⟩
          rw [codes_of]
          intro l hl
          have ok : v.all C.contains = true := by simpa only [e] using one
          exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
            (List.all_eq_true.mp ok _ (List.mem_toFinset.mp hl)))
      · exact ih many hm

theorem indexedLower (F : Rows) (w n bound count radix span depth : ℕ)
    (pages table : PageTree ℕ) (tapes : ℕ → Rows) (seed : List ℕ)
    (power : count ≤ 2^depth)
    (data : ∀ j < count, validBasisIndex (ringRead count bound radix span pages)
      (columnWord (bound+1+2*n) table) n bound j = true)
    (cols : ∀ k < bound+1+2*n, validColumn (ringRead count bound radix span pages)
      (columnIds depth (bound+1+2*n) table) bound k = true)
    (proof : ∀ x < n, replayPivot (ringRead count bound radix span pages)
      (columnWord (bound+1+2*n) table) (columnIds depth (bound+1+2*n) table) w bound x (tapes x) = true)
    (ini : basisSeeds (ringRead count bound radix span pages) seed F = true) :
    ¬ derive (F.map ofCodes) w ∅ := by
  let read := ringRead count bound radix span pages
  let col := columnWord (bound+1+2*n) table
  let ids := columnIds depth (bound+1+2*n) table
  let db := collectIndexed read count
  have readIn (i : ℕ) (r : List ℕ) (h : read i = some r) : r ∈ db := by
    have hi : i < count := by
      by_contra no
      simp [read, ringRead, no] at h
    exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, h⟩
  have s : basisShape db n bound = true := by
    apply List.all_eq_true.mpr
    intro row hrow
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hrow
    obtain ⟨⟨a,b⟩, c, _⟩ := basisIndex_shape (data _ (List.mem_range.mp hi)) he
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨a,b⟩,c⟩
  have d : ∀ row ∈ db, row.Nodup := by
    intro row hrow
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hrow
    exact basisIndex_nodup (data i (List.mem_range.mp hi)) he
  have everyCol (k : ℕ) : validColumn read ids bound k = true := by
    by_cases hi : k < bound+1+2*n
    · exact cols k hi
    · simp [validColumn, ids, columnWord, columnIds, hi, indices_zero]
  have hit (k j : ℕ) (hj : j < count) (h : (col k).testBit j = true) : j ∈ ids k :=
    (indices_spec ..).mpr ⟨j, hj.trans_le power, by simp, h⟩
  apply no_derivation_of F w n bound db s d (seeds_cover readIn ini)
  intro x hx A B ha hb an bn aw bw p q cl wd
  exact indexedClose (F := F) readIn data hit everyCol (proof x hx) ha hb an bn aw bw p q cl wd

def projectHints (G : List Clause) (f : ℕ → ℕ) : List ℕ → List Clause → Bool
  | _, [] => true
  | [], _ :: _ => false
  | i :: is, C :: Cs =>
    let E := projectClause f C
    (decide (∃ l ∈ E, (l.1,!l.2) ∈ E) ||
      (decide (i < G.length) && decide (G.getD i ∅ ⊆ E))) && projectHints G f is Cs

lemma projectHints_sound {F G : List Clause} {f : ℕ → ℕ} {hints : List ℕ}
    (h : projectHints G f hints F = true) (C : Clause) (hc : C ∈ F)
    (hClean : clean (projectClause f C)) : ∃ D ∈ G, D ⊆ projectClause f C := by
  induction F generalizing hints with
  | nil => simp at hc
  | cons row rows ih =>
    cases hints with
    | nil => simp [projectHints] at h
    | cons i is =>
      obtain ⟨v, vs⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl|hmem
      · rcases Bool.or_eq_true_iff.mp v with bad|pass
        · obtain ⟨⟨j,b⟩,p,q⟩ := of_decide_eq_true bad
          cases b
          · exact (hClean ⟨j,q,p⟩).elim
          · exact (hClean ⟨j,p,q⟩).elim
        · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp pass
          have lt : i < G.length := of_decide_eq_true h1
          refine ⟨G.getD i ∅, ?_, of_decide_eq_true h2⟩
          rw [List.getD_eq_getElem _ _ lt]
          exact List.getElem_mem lt
      · exact ih vs hmem

def fourRows (sizes occ : ℕ → ℕ) : List ℕ → ℕ
  | [] => sizes 0 ||| sizes 1 ||| sizes 2 ||| sizes 3 ||| sizes 4
  | [a] => sizes 0 ||| sizes 1 ||| sizes 2 ||| sizes 3 ||| (occ a &&& sizes 4)
  | [a,b] => sizes 0 ||| sizes 1 ||| sizes 2 |||
      ((occ b ||| occ a) &&& sizes 3) ||| (occ a &&& occ b &&& sizes 4)
  | [a,b,c] => sizes 0 ||| sizes 1 |||
      ((occ c ||| occ b ||| occ a) &&& sizes 2) |||
      (((occ b &&& occ c) ||| (occ a &&& occ c) ||| (occ a &&& occ b)) &&& sizes 3) |||
      (occ a &&& occ b &&& occ c &&& sizes 4)
  | row => narrowBits sizes occ 4 4 row

lemma fourRows_eq (sizes occ : ℕ → ℕ) (row : List ℕ) :
    fourRows sizes occ row = narrowBits sizes occ 4 4 row := by
  rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals
    simp [fourRows, narrowBits, (show List.range 5 = [0,1,2,3,4] by decide),
      List.sublistsLen, List.sublistsLenAux, anyBits, allBits,
      Nat.and_assoc, Nat.or_assoc, Nat.and_or_distrib_right]

def fastNeed (col : ℕ → ℕ) (w bound q : ℕ) (left : List ℕ) : ℕ :=
  let occ := remainOcc col bound q
  if w = 4 ∧ bound = 4 then
    evalNat (fourRows (fun k => col (k+1)) occ left) fun narrowly =>
      col (bound+1+q) &&& (narrowly ^^^ (narrowly &&& anyBits (fun l => occ (codeFlip l)) left))
  else needBits col w bound q left

lemma fastNeed_eq (col : ℕ → ℕ) (w bound q : ℕ) (left : List ℕ) :
    fastNeed col w bound q left = needBits col w bound q left := by
  by_cases h : w = 4 ∧ bound = 4
  · rcases h with ⟨rfl,rfl⟩
    simp [fastNeed, needBits, eligibleBits, fourRows_eq, evalNat_eq]
  · simp [fastNeed,h]

def fastCoverBits (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (w bound x : ℕ)
    (left hints : List ℕ) : Bool :=
  let q := 2*x+1
  evalNat (fastNeed col w bound q left) fun need =>
    if need = 0 then true else
      let haveBits := witnesses read (col (bound+1+q)) (remainOcc col bound q) left hints
      (need &&& haveBits) == need

lemma fastCoverBits_eq (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (w bound x : ℕ)
    (left hints : List ℕ) : fastCoverBits read col w bound x left hints =
      coverBits read col w bound x left hints := by
  simp only [fastCoverBits, coverBits, fastNeed_eq, evalNat_eq]

def fastReplayPivot (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (ids : ℕ → List ℕ)
    (w bound x : ℕ) (tape : Rows) : Bool :=
  replayIds (fun i hint =>
    match read i with
    | none => false
    | some row => fastCoverBits read col w bound x (remove (2*x) row) hint)
    (ids (bound+1+2*x)) tape

lemma fastReplayPivot_eq (read : ℕ → Option (List ℕ)) (col : ℕ → ℕ) (ids : ℕ → List ℕ)
    (w bound x : ℕ) (tape : Rows) :
    fastReplayPivot read col ids w bound x tape = replayPivot read col ids w bound x tape := by
  unfold fastReplayPivot replayPivot
  congr 1
  funext i hint
  cases read i <;> simp [fastCoverBits_eq]

def formulaLinear (N : List (List ℕ)) (s t : ℕ) : List Clause :=
  ([{(s,true)}, {(t,false)}] : List Clause) ++
    N.zipIdx.map (fun p => insert (p.2,false) (p.1.toFinset.image fun y => (y,true))) ++
    N.zipIdx.map (fun p => insert (p.2,true) (p.1.toFinset.image fun y => (y,false)))

lemma formulaLinear_eq (N : List (List ℕ)) (s t : ℕ) : formulaLinear N s t = formula N s t := by
  have projection (g : ℕ → List ℕ → Clause) :
      N.zipIdx.map (fun p => g p.2 p.1) = (List.range N.length).map fun i => g i (N.getD i []) := by
    apply List.ext_getElem
    · simp
    · intro i hl hr
      have hi : i < N.length := by simpa using hl
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_range,
        List.getD_eq_getElem _ _ hi]
  unfold formulaLinear formula
  rw [projection (fun i r => insert (i,false) (r.toFinset.image fun y => (y,true))),
    projection (fun i r => insert (i,true) (r.toFinset.image fun y => (y,false)))]

lemma basisSeeds_self (read : ℕ → Option (List ℕ)) (ix : List ℕ)
    (present : ∀ i ∈ ix, ∃ c, read i = some c) : basisSeeds read ix (ix.filterMap read) = true := by
  induction ix with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi => present i (List.mem_cons_of_mem _ hi))
    obtain ⟨c,e⟩ := present x List.mem_cons_self
    simp only [List.filterMap_cons, e, basisSeeds, tail, Bool.and_true]
    apply List.all_eq_true.mpr
    intro i hi
    exact List.contains_iff_mem.mpr hi

lemma noBaseNeeded (w n bound count radix span depth : ℕ)
    (pages table : PageTree ℕ) (tapes : ℕ → Rows)
    (power : count ≤ 2^depth)
    (data : ∀ j < count, validBasisIndex (ringRead count bound radix span pages)
      (columnWord (bound+1+2*n) table) n bound j = true)
    (cols : ∀ k < bound+1+2*n, validColumn (ringRead count bound radix span pages)
      (columnIds depth (bound+1+2*n) table) bound k = true)
    (proof : ∀ x < n, replayPivot (ringRead count bound radix span pages)
      (columnWord (bound+1+2*n) table) (columnIds depth (bound+1+2*n) table) w bound x (tapes x) = true) :
    ¬ derive ((collectIndexed (ringRead count bound radix span pages) count).map ofCodes) w ∅ := by
  apply indexedLower _ w n bound count radix span depth pages table tapes (List.range count)
    power data cols proof
  apply basisSeeds_self
  intro j hj
  simp [ringRead, List.mem_range.mp hj]

def projectIndexed (read : ℕ → Option (List ℕ)) (f : ℕ → ℕ) : List ℕ → List Clause → Bool
  | _, [] => true
  | [], _ :: _ => false
  | i :: is, c :: cs =>
    let E := projectClause f c
    (decide (∃ l ∈ E, (l.1,!l.2) ∈ E) ||
        (match read i with | none => false | some row => decide (ofCodes row ⊆ E))) &&
      projectIndexed read f is cs

lemma projectIndexed_sound {F : List Clause} {read : ℕ → Option (List ℕ)} {count : ℕ}
    {f : ℕ → ℕ} {hint : List ℕ}
    (bound : ∀ i c, read i = some c → i < count)
    (passed : projectIndexed read f hint F = true) (C : Clause) (hC : C ∈ F)
    (no : clean (projectClause f C)) :
    ∃ D ∈ (collectIndexed read count).map ofCodes, D ⊆ projectClause f C := by
  induction F generalizing hint with
  | nil => simp at hC
  | cons first rest ih =>
    cases hint with
    | nil => simp [projectIndexed] at passed
    | cons i is =>
      obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp passed
      rcases List.mem_cons.mp hC with rfl|hC
      · rcases Bool.or_eq_true_iff.mp ok with taut|good
        · obtain ⟨⟨j,b⟩,p,q⟩ := of_decide_eq_true taut
          cases b
          · exact (no ⟨j,q,p⟩).elim
          · exact (no ⟨j,p,q⟩).elim
        · cases e : read i with
          | none => simp only [e] at good; contradiction
          | some c =>
            refine ⟨ofCodes c, List.mem_map.mpr ⟨c, ?_, rfl⟩, ?_⟩
            · exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (bound _ _ e),e⟩
            · rw [e] at good
              exact of_decide_eq_true good
      · exact ih tail hC

lemma shapeReadBound {count slots radix span : ℕ} {pages : PageTree ℕ}
    (i : ℕ) (c : List ℕ) (h : ringRead count slots radix span pages i = some c) : i < count := by
  by_contra hn
  simp [ringRead, hn] at h

def localPack (stride bound : ℕ) (rows : Rows) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun r _ next i =>
    anyBits (fun k => 2^(stride*k+i)) (keys bound r) ||| next (i+1)) rows

lemma localPack_cons (stride bound i : ℕ) (r : List ℕ) (rs : Rows) :
    localPack stride bound (r::rs) i =
      anyBits (fun k => 2^(stride*k+i)) (keys bound r) ||| localPack stride bound rs (i+1) := rfl

lemma localPack_read (stride bound start pos : ℕ) (rows : Rows) :
    (localPack stride bound rows start).testBit pos = true ↔
      ∃ i < rows.length, ∃ k ∈ keys bound (rows.getD i []), stride*k+(start+i) = pos := by
  induction rows generalizing start with
  | nil => simp [localPack]
  | cons r rs ih =>
    simp only [localPack_cons, Nat.testBit_or, Bool.or_eq_true, anyBits_read,
      Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨k,hk,e⟩ | ⟨i,hi,k,hk,e⟩)
      · exact ⟨0,by simp,k,by simpa using hk,by simpa using e⟩
      · exact ⟨i+1,by simpa using Nat.succ_lt_succ hi,k,by simpa using hk,by omega⟩
    · rintro ⟨i,hi,k,hk,e⟩
      cases i with
      | zero => exact Or.inl ⟨k,by simpa using hk,by simpa using e⟩
      | succ i => exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ hi,k,by simpa using hk,by omega⟩

def localGet (stride word k : ℕ) : ℕ := (word / 2^(stride*k)) % 2^stride

lemma localGet_spec (bound : ℕ) (rows : Rows) (k j : ℕ) (hj : j < rows.length) :
    (localGet rows.length (localPack rows.length bound rows 0) k).testBit j = true ↔
      k ∈ keys bound (rows.getD j []) := by
  simp only [localGet, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hj,
    Bool.true_and, localPack_read, Nat.zero_add]
  constructor
  · rintro ⟨i,hi,l,hl,e⟩
    have divAt (k i : ℕ) (h : i < rows.length) : (rows.length*k+i)/rows.length = k := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]
    have e' : rows.length*l+i = rows.length*k+j := by omega
    have eq := congrArg (fun n => n / rows.length) e'
    rw [divAt _ _ hi, divAt _ _ hj] at eq
    subst l
    have eq : i = j := by omega
    exact eq ▸ hl
  · intro h
    exact ⟨j,hj,k,h,by omega⟩

def localRows (read : ℕ → Option (List ℕ)) (ids : List ℕ) (q : ℕ) : Rows :=
  ids.map fun i => remove q ((read i).getD [])

def localCoverFrom (read : ℕ → Option (List ℕ)) (stride : ℕ) (S : ℕ → ℕ)
    (a hint : List ℕ) : Bool :=
  let occ := fun l => S (5+l)
  evalNat (fourRows S occ a) fun narrow =>
    evalNat (narrow ^^^ (narrow &&& anyBits (fun l => occ (codeFlip l)) a)) fun need =>
      if need = 0 then true else
        (need &&& witnesses read (2^stride-1) occ a hint) == need

def localCover (read : ℕ → Option (List ℕ)) (stride word : ℕ) (a hint : List ℕ) : Bool :=
  localCoverFrom read stride (localGet stride word) a hint

def localReplay (read : ℕ → Option (List ℕ)) (ids : ℕ → List ℕ) (x : ℕ) (tape : Rows) : Bool :=
  let rows := localRows read (ids (6+2*x)) (2*x+1)
  evalNat rows.length fun stride => evalNat (localPack stride 4 rows 0) fun word =>
    replayIds (fun i hint =>
      match read i with
      | none => false
      | some r => localCover read stride word (remove (2*x) r) hint)
      (ids (5+2*x)) tape

lemma localCover_sound {db rows : Rows} {read : ℕ → Option (List ℕ)}
    (hRead : ∀ i r, read i = some r → r ∈ db) {x : ℕ} {A B hint : List ℕ}
    (bMem : remove (2*x+1) B ∈ rows)
    (check : localCover read rows.length (localPack rows.length 4 rows 0)
      (remove (2*x) A) hint = true)
    (aN : A.Nodup) (bN : B.Nodup) (bWidth : B.length ≤ 4)
    (hc : clean (ofCodes (join x A B))) (hw : (ofCodes (join x A B)).card ≤ 4) :
    invariant db (ofCodes (join x A B)) := by
  let a := remove (2*x) A
  let b := remove (2*x+1) B
  let S := localGet rows.length (localPack rows.length 4 rows 0)
  let occ := fun l => S (5+l)
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp bMem
  have eq : rows.getD j [] = b := (List.getD_eq_getElem _ _ hj).trans hget
  have bBound : b.length ≤ 4 := (List.filter_sublist (l := B)).length_le.trans bWidth
  have sized : (S b.length).testBit j = true := by
    change (localGet rows.length (localPack rows.length 4 rows 0) b.length).testBit j = true
    rw [localGet_spec _ _ _ _ hj, eq]
    exact List.mem_cons_self
  have literal (l : ℕ) : (occ l).testBit j = true ↔ l ∈ b := by
    change (localGet rows.length (localPack rows.length 4 rows 0) (5+l)).testBit j = true ↔ l ∈ b
    rw [localGet_spec _ _ _ _ hj, eq]
    simp only [keys, List.mem_cons, List.mem_map]
    constructor
    · rintro (e|⟨k,hk,e⟩)
      · omega
      · obtain rfl : k = l := by omega
        exact hk
    · exact fun h => Or.inr ⟨l,h,rfl⟩
  have fits : (a.toFinset ∪ b.toFinset).card ≤ 4 := by
    rw [join_card] at hw
    rw [← List.toFinset_append, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact hw
  obtain ⟨u,hu,v,hv,e⟩ := common_signature (aN.filter _) (bN.filter _) fits
  have narrow : (narrowBits S occ 4 4 a).testBit j = true := by
    apply (anyBits_read _ _ _).mpr
    refine ⟨b.length,List.mem_range.mpr (by omega),(anyBits_read _ _ _).mpr ?_⟩
    refine ⟨u,hu,(allBits_read _ _ _ _).mpr ⟨sized,?_⟩⟩
    intro l h
    have lv : l ∈ v := by rw [← List.mem_toFinset, ← (mask_eq_iff _ _).mp e, List.mem_toFinset]; exact h
    exact (literal l).mpr ((List.mem_sublistsLen.mp hv).1.subset lv)
  have dontClash : (anyBits (fun l => occ (codeFlip l)) a).testBit j = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨l,hl,bit⟩ := (anyBits_read _ _ _).mp t
    exact no_flip_of_clean hc hl ((literal _).mp bit)
  let need := eligibleBits S occ 4 4 a
  have needBit : need.testBit j = true := by
    simp only [need, eligibleBits, Nat.testBit_xor, Nat.testBit_and, narrow, dontClash]
    rfl
  have notZero : need ≠ 0 := by intro z; rw [z] at needBit; simp at needBit
  simp only [localCover, localCoverFrom, evalNat_eq, fourRows_eq] at check
  change (if need = 0 then true else
    (need &&& witnesses read (2^rows.length-1) occ a hint) == need) = true at check
  rw [if_neg notZero] at check
  have t := congrArg (fun v : ℕ => v.testBit j) (beq_iff_eq.mp check)
  rw [Nat.testBit_and, needBit, Bool.true_and] at t
  obtain ⟨i,_,good⟩ := (anyBits_read _ _ _).mp t
  cases er : read i with
  | none => simp [er] at good
  | some c =>
    refine ⟨c,hRead _ _ er,?_⟩
    rw [codes_of]
    intro l h
    have member : l ∈ a ∨ l ∈ b := by
      by_cases am : l ∈ a
      · exact Or.inl am
      · apply Or.inr
        have g : (allBits (2^rows.length-1) occ (c.filter (fun f => !(a.contains f)))).testBit j =
            true := by simpa only [er] using good
        exact (literal l).mp (((allBits_read _ _ _ _).mp g).2 l
          (List.mem_filter.mpr ⟨List.mem_toFinset.mp h,by simpa using am⟩))
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_append.mpr member))

def boundedRows (count : ℕ) (rows : ℕ → List ℕ) (i : ℕ) : Option (List ℕ) :=
  if i < count then some (rows i) else none

lemma boundedRows_bound {count : ℕ} {rows : ℕ → List ℕ} (i : ℕ) (r : List ℕ)
    (h : boundedRows count rows i = some r) : i < count := by
  by_contra hn
  simp [boundedRows, hn] at h

theorem localLowerFrom (read : ℕ → Option (List ℕ)) (n count depth : ℕ) (col : ℕ → ℕ)
    (tapes : ℕ → Rows) (readBound : ∀ i r, read i = some r → i < count)
    (power : count ≤ 2^depth)
    (data : ∀ j < count, validBasisIndex read col n 4 j = true)
    (proof : ∀ x < n, localReplay read (fun k => setIndices depth 0 (col k)) x (tapes x) = true) :
    ¬ derive ((collectIndexed read count).map ofCodes) 4 ∅ := by
  let ids := fun k => setIndices depth 0 (col k)
  let db := collectIndexed read count
  have readIn (i : ℕ) (r : List ℕ) (h : read i = some r) : r ∈ db :=
    List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (readBound _ _ h),h⟩
  have shape : basisShape db n 4 = true := by
    apply List.all_eq_true.mpr
    intro r h
    obtain ⟨i,hi,e⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨a,b⟩,c,_⟩ := basisIndex_shape (data i (List.mem_range.mp hi)) e
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨a,b⟩,c⟩
  have distinct (r : List ℕ) (h : r ∈ db) : r.Nodup := by
    obtain ⟨i,hi,e⟩ := List.mem_filterMap.mp h
    exact basisIndex_nodup (data i (List.mem_range.mp hi)) e
  apply no_derivation_of db 4 n 4 db shape distinct
  · intro r h
    exact ⟨r,h,by rw [codes_of]⟩
  · intro x hx A B ha hb aN bN _ bWidth pos neg hc hw
    obtain ⟨i,hi,eA⟩ := List.mem_filterMap.mp ha
    obtain ⟨j,hj,eB⟩ := List.mem_filterMap.mp hb
    have localId {r : List ℕ} {i l : ℕ} (hi : i ∈ List.range count) (e : read i = some r)
        (mem : l ∈ r) : i ∈ ids (5+l) := by
      have bit : (col (5+l)).testBit i = true :=
        (basisIndex_shape (data i (List.mem_range.mp hi)) e).2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,mem,rfl⟩))
      exact (indices_spec _ _ _ _).mpr ⟨i,(List.mem_range.mp hi).trans_le power,by simp,bit⟩
    let rows := localRows read (ids (6+2*x)) (2*x+1)
    have picked : remove (2*x+1) B ∈ rows := by
      refine List.mem_map.mpr ⟨j, ?_, ?_⟩
      · simpa only [show 5+(2*x+1) = 6+2*x by omega] using localId hj eB neg
      · simp only [eB,Option.getD_some]
    have out := proof x hx
    simp only [localReplay, evalNat_eq] at out
    obtain ⟨hint,endProof⟩ := replay_at out (localId hi eA pos)
    change (match read i with
      | none => false
      | some r => localCover read rows.length (localPack rows.length 4 rows 0) (remove (2*x) r) hint) =
        true at endProof
    rw [eA] at endProof
    exact localCover_sound readIn picked endProof aN bN bWidth hc hw

theorem localLower (n count radix span depth : ℕ) (pages table : PageTree ℕ) (tapes : ℕ → Rows)
    (power : count ≤ 2^depth)
    (data : ∀ j < count, validBasisIndex (ringRead count 4 radix span pages)
      (columnWord (5+2*n) table) n 4 j = true)
    (proof : ∀ x < n, localReplay (ringRead count 4 radix span pages)
      (columnIds depth (5+2*n) table) x (tapes x) = true) :
    ¬ derive ((collectIndexed (ringRead count 4 radix span pages) count).map ofCodes) 4 ∅ :=
  localLowerFrom _ n count depth (columnWord (5+2*n) table) tapes shapeReadBound power data proof

def lookupTree (read : ℕ → ℕ) : ℕ → ℕ → PageTree ℕ
  | 0, off => .leaf (read off)
  | d+1, off =>
    let mid := off+2^d
    .split mid (lookupTree read d off) (lookupTree read d mid)

lemma lookupTree_get (read : ℕ → ℕ) (d off i : ℕ) (low : off ≤ i) (high : i < off+2^d) :
    pageGet i (lookupTree read d off) = read i := by
  induction d generalizing off with
  | zero =>
    have e : i = off := by simp at high; omega
    subst off
    rfl
  | succ d ih =>
    simp only [lookupTree]
    change (if i < off+2^d then pageGet i (lookupTree read d off) else
      pageGet i (lookupTree read d (off+2^d))) = read i
    by_cases h : i < off+2^d
    · rw [if_pos h]
      exact ih _ low h
    · rw [if_neg h]
      rw [pow_succ] at high
      exact ih _ (by omega) (by omega)

def evalLookupTree {α : Sort u} (read : ℕ → ℕ) (d : ℕ) :
    ℕ → (PageTree ℕ → α) → α :=
  Nat.rec (fun off next => evalNat (read off) (fun x => next (.leaf x)))
    (fun d prev off next =>
      let mid := off+2^d
      prev off fun left => prev mid fun right => next (.split mid left right)) d

lemma evalLookupTree_eq {α : Sort u} (read : ℕ → ℕ) (d off : ℕ) (f : PageTree ℕ → α) :
    evalLookupTree read d off f = f (lookupTree read d off) := by
  induction d generalizing off f with
  | zero =>
    change evalNat (read off) (fun x => f (.leaf x)) = _
    simp only [evalNat_eq, lookupTree]
  | succ d ih =>
    let mid := off+2^d
    change evalLookupTree read d off
      (fun left => evalLookupTree read d mid (fun right => f (.split mid left right))) = _
    simpa only [ih, lookupTree, mid]

-- Resolve repeated column accesses from a tree of already evaluated numerals.
def localReplayCached (read : ℕ → Option (List ℕ)) (ids : ℕ → List ℕ)
    (depth x : ℕ) (tape : Rows) : Bool :=
  let rows := localRows read (ids (6+2*x)) (2*x+1)
  evalNat rows.length fun stride => evalNat (localPack stride 4 rows 0) fun word =>
    let S := localGet stride word
    evalLookupTree S depth 0 fun ctx =>
      let get := fun k => if k < 2^depth then pageGet k ctx else S k
      replayIds (fun i hint =>
        match read i with
        | none => false
        | some r => localCoverFrom read stride get (remove (2*x) r) hint)
        (ids (5+2*x)) tape

lemma localReplayCached_eq (read : ℕ → Option (List ℕ)) (ids : ℕ → List ℕ)
    (depth x : ℕ) (tape : Rows) :
    localReplayCached read ids depth x tape = localReplay read ids x tape := by
  have same (S : ℕ → ℕ) :
      (fun k => if k < 2^depth then pageGet k (lookupTree S depth 0) else S k) = S := by
    funext k
    by_cases h : k < 2^depth
    · rw [if_pos h, lookupTree_get _ _ _ _ (by omega) (by simpa using h)]
    · rw [if_neg h]
  simp only [localReplayCached, localReplay, localCover, evalNat_eq, evalLookupTree_eq, same]

def projSeed0 : List ℕ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 268, 0, 0, 15, 592, 0, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 0, 0, 774, 0, 831, 415, 0, 0, 49, 0, 0, 0, 915, 0, 0, 0, 0, 0, 0, 763]

def projSeed1 : List ℕ := [1098, 824, 878, 0, 677, 0, 1515, 89, 911, 0, 1712, 0, 0, 0, 0, 0, 0, 0, 1750, 1292, 1780, 0, 1788, 0, 1791, 1621, 1703, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def projSeed2 : List ℕ := [91, 0, 0, 0, 0, 0, 0, 0, 189, 0, 0, 92, 528, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 737, 0, 813, 499, 0, 0, 130, 0, 0, 0, 897, 0, 0, 0, 0, 0, 0, 800, 975, 842, 887, 0, 715, 0, 1444, 178, 929, 0, 1688, 0, 0, 0, 0, 0, 0, 0, 1735, 1402]

def projSeed3 : List ℕ := [1774, 0, 1785, 0, 1790, 1679, 1727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def projSeed : List ℕ := projSeed0 ++ projSeed1 ++ projSeed2 ++ projSeed3

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
def rowValue (i : ℕ) : List ℕ := (if i < 896 then
  (if i < 448 then
  (if i < 224 then
  (if i < 112 then
  (if i < 56 then
  (if i < 28 then
  (if i < 14 then
  (if i < 7 then
  (if i < 3 then
  (if i < 1 then
  [0]
 else
  (if i < 2 then
  [3]
 else
  [4, 6]))
 else
  (if i < 5 then
  (if i < 4 then
  [4, 8, 14]
 else
  [4, 8, 16, 24])
 else
  (if i < 6 then
  [4, 8, 16, 26]
 else
  [4, 8, 16, 39])))
 else
  (if i < 10 then
  (if i < 8 then
  [4, 8, 23]
 else
  (if i < 9 then
  [4, 8, 24, 27]
 else
  [4, 8, 25, 39]))
 else
  (if i < 12 then
  (if i < 11 then
  [4, 8, 27, 39]
 else
  [4, 8, 35, 50])
 else
  (if i < 13 then
  [4, 8, 35, 52]
 else
  [4, 8, 37, 52]))))
 else
  (if i < 21 then
  (if i < 17 then
  (if i < 15 then
  [4, 8, 51, 52]
 else
  (if i < 16 then
  [4, 9, 10]
 else
  [4, 9, 12, 18]))
 else
  (if i < 19 then
  (if i < 18 then
  [4, 9, 12, 20]
 else
  [4, 9, 12, 46])
 else
  (if i < 20 then
  [4, 9, 18, 32]
 else
  [4, 9, 18, 47])))
 else
  (if i < 24 then
  (if i < 22 then
  [4, 9, 20, 32]
 else
  (if i < 23 then
  [4, 9, 20, 47]
 else
  [4, 9, 32, 46]))
 else
  (if i < 26 then
  (if i < 25 then
  [4, 10, 13, 19]
 else
  [4, 10, 14])
 else
  (if i < 27 then
  [4, 10, 16, 24]
 else
  [4, 10, 16, 26])))))
 else
  (if i < 42 then
  (if i < 35 then
  (if i < 31 then
  (if i < 29 then
  [4, 10, 16, 39]
 else
  (if i < 30 then
  [4, 10, 19, 20]
 else
  [4, 10, 19, 46]))
 else
  (if i < 33 then
  (if i < 32 then
  [4, 10, 23]
 else
  [4, 10, 24, 27])
 else
  (if i < 34 then
  [4, 10, 25, 39]
 else
  [4, 10, 27, 39])))
 else
  (if i < 38 then
  (if i < 36 then
  [4, 10, 35, 50]
 else
  (if i < 37 then
  [4, 10, 35, 52]
 else
  [4, 10, 37, 52]))
 else
  (if i < 40 then
  (if i < 39 then
  [4, 10, 51, 52]
 else
  [4, 11, 20, 32])
 else
  (if i < 41 then
  [4, 11, 32, 46]
 else
  [4, 12, 14, 18]))))
 else
  (if i < 49 then
  (if i < 45 then
  (if i < 43 then
  [4, 12, 14, 20]
 else
  (if i < 44 then
  [4, 12, 14, 46]
 else
  [4, 12, 18, 23]))
 else
  (if i < 47 then
  (if i < 46 then
  [4, 12, 19, 20]
 else
  [4, 12, 19, 46])
 else
  (if i < 48 then
  [4, 12, 20, 23]
 else
  [4, 12, 23, 46])))
 else
  (if i < 52 then
  (if i < 50 then
  [4, 13, 32]
 else
  (if i < 51 then
  [4, 13, 34, 48]
 else
  [4, 13, 36, 48]))
 else
  (if i < 54 then
  (if i < 53 then
  [4, 14, 18, 21]
 else
  [4, 14, 18, 32])
 else
  (if i < 55 then
  [4, 14, 18, 47]
 else
  [4, 14, 20, 32]))))))
 else
  (if i < 84 then
  (if i < 70 then
  (if i < 63 then
  (if i < 59 then
  (if i < 57 then
  [4, 14, 20, 47]
 else
  (if i < 58 then
  [4, 14, 32, 46]
 else
  [4, 15, 16, 39]))
 else
  (if i < 61 then
  (if i < 60 then
  [4, 15, 23]
 else
  [4, 15, 25, 39])
 else
  (if i < 62 then
  [4, 15, 27, 39]
 else
  [4, 15, 35, 50])))
 else
  (if i < 66 then
  (if i < 64 then
  [4, 15, 35, 52]
 else
  (if i < 65 then
  [4, 15, 37, 52]
 else
  [4, 15, 51, 52]))
 else
  (if i < 68 then
  (if i < 67 then
  [4, 17, 23, 25]
 else
  [4, 17, 23, 27])
 else
  (if i < 69 then
  [4, 17, 23, 38]
 else
  [4, 17, 25, 39]))))
 else
  (if i < 77 then
  (if i < 73 then
  (if i < 71 then
  [4, 17, 27, 39]
 else
  (if i < 72 then
  [4, 18, 21, 23]
 else
  [4, 18, 23, 32]))
 else
  (if i < 75 then
  (if i < 74 then
  [4, 18, 23, 47]
 else
  [4, 19, 20, 32])
 else
  (if i < 76 then
  [4, 19, 20, 47]
 else
  [4, 19, 32, 46])))
 else
  (if i < 80 then
  (if i < 78 then
  [4, 20, 23, 32]
 else
  (if i < 79 then
  [4, 20, 23, 47]
 else
  [4, 21, 32, 46]))
 else
  (if i < 82 then
  (if i < 81 then
  [4, 22, 35, 50]
 else
  [4, 22, 35, 52])
 else
  (if i < 83 then
  [4, 22, 51, 52]
 else
  [4, 23, 25, 26])))))
 else
  (if i < 98 then
  (if i < 91 then
  (if i < 87 then
  (if i < 85 then
  [4, 23, 26, 38]
 else
  (if i < 86 then
  [4, 23, 32, 46]
 else
  [4, 23, 36, 51]))
 else
  (if i < 89 then
  (if i < 88 then
  [4, 25, 26, 39]
 else
  [4, 33, 36, 48])
 else
  (if i < 90 then
  [4, 35, 36]
 else
  [4, 36, 51, 52])))
 else
  (if i < 94 then
  (if i < 92 then
  [5, 7]
 else
  (if i < 93 then
  [5, 8, 11]
 else
  [5, 8, 13, 19]))
 else
  (if i < 96 then
  (if i < 95 then
  [5, 8, 13, 21]
 else
  [5, 8, 13, 47])
 else
  (if i < 97 then
  [5, 8, 19, 33]
 else
  [5, 8, 19, 46]))))
 else
  (if i < 105 then
  (if i < 101 then
  (if i < 99 then
  [5, 8, 21, 33]
 else
  (if i < 100 then
  [5, 8, 21, 46]
 else
  [5, 8, 33, 47]))
 else
  (if i < 103 then
  (if i < 102 then
  [5, 9, 15]
 else
  [5, 9, 17, 25])
 else
  (if i < 104 then
  [5, 9, 17, 27]
 else
  [5, 9, 17, 38])))
 else
  (if i < 108 then
  (if i < 106 then
  [5, 9, 22]
 else
  (if i < 107 then
  [5, 9, 24, 38]
 else
  [5, 9, 25, 26]))
 else
  (if i < 110 then
  (if i < 109 then
  [5, 9, 26, 38]
 else
  [5, 9, 34, 51])
 else
  (if i < 111 then
  [5, 9, 34, 53]
 else
  [5, 9, 36, 53])))))))
 else
  (if i < 168 then
  (if i < 140 then
  (if i < 126 then
  (if i < 119 then
  (if i < 115 then
  (if i < 113 then
  [5, 9, 50, 53]
 else
  (if i < 114 then
  [5, 10, 21, 33]
 else
  [5, 10, 33, 47]))
 else
  (if i < 117 then
  (if i < 116 then
  [5, 11, 12, 18]
 else
  [5, 11, 15])
 else
  (if i < 118 then
  [5, 11, 17, 25]
 else
  [5, 11, 17, 27])))
 else
  (if i < 122 then
  (if i < 120 then
  [5, 11, 17, 38]
 else
  (if i < 121 then
  [5, 11, 18, 21]
 else
  [5, 11, 18, 47]))
 else
  (if i < 124 then
  (if i < 123 then
  [5, 11, 22]
 else
  [5, 11, 24, 38])
 else
  (if i < 125 then
  [5, 11, 25, 26]
 else
  [5, 11, 26, 38]))))
 else
  (if i < 133 then
  (if i < 129 then
  (if i < 127 then
  [5, 11, 34, 51]
 else
  (if i < 128 then
  [5, 11, 34, 53]
 else
  [5, 11, 36, 53]))
 else
  (if i < 131 then
  (if i < 130 then
  [5, 11, 50, 53]
 else
  [5, 12, 33])
 else
  (if i < 132 then
  [5, 12, 35, 49]
 else
  [5, 12, 37, 49])))
 else
  (if i < 136 then
  (if i < 134 then
  [5, 13, 15, 19]
 else
  (if i < 135 then
  [5, 13, 15, 21]
 else
  [5, 13, 15, 47]))
 else
  (if i < 138 then
  (if i < 137 then
  [5, 13, 18, 21]
 else
  [5, 13, 18, 47])
 else
  (if i < 139 then
  [5, 13, 19, 22]
 else
  [5, 13, 21, 22])))))
 else
  (if i < 154 then
  (if i < 147 then
  (if i < 143 then
  (if i < 141 then
  [5, 13, 22, 47]
 else
  (if i < 142 then
  [5, 14, 17, 38]
 else
  [5, 14, 22]))
 else
  (if i < 145 then
  (if i < 144 then
  [5, 14, 24, 38]
 else
  [5, 14, 26, 38])
 else
  (if i < 146 then
  [5, 14, 34, 51]
 else
  [5, 14, 34, 53])))
 else
  (if i < 150 then
  (if i < 148 then
  [5, 14, 36, 53]
 else
  (if i < 149 then
  [5, 14, 50, 53]
 else
  [5, 15, 19, 20]))
 else
  (if i < 152 then
  (if i < 151 then
  [5, 15, 19, 33]
 else
  [5, 15, 19, 46])
 else
  (if i < 153 then
  [5, 15, 21, 33]
 else
  [5, 15, 21, 46]))))
 else
  (if i < 161 then
  (if i < 157 then
  (if i < 155 then
  [5, 15, 33, 47]
 else
  (if i < 156 then
  [5, 16, 22, 24]
 else
  [5, 16, 22, 26]))
 else
  (if i < 159 then
  (if i < 158 then
  [5, 16, 22, 39]
 else
  [5, 16, 24, 38])
 else
  (if i < 160 then
  [5, 16, 26, 38]
 else
  [5, 18, 21, 33])))
 else
  (if i < 164 then
  (if i < 162 then
  [5, 18, 21, 46]
 else
  (if i < 163 then
  [5, 18, 33, 47]
 else
  [5, 19, 20, 22]))
 else
  (if i < 166 then
  (if i < 165 then
  [5, 19, 22, 33]
 else
  [5, 19, 22, 46])
 else
  (if i < 167 then
  [5, 20, 33, 47]
 else
  [5, 21, 22, 33]))))))
 else
  (if i < 196 then
  (if i < 182 then
  (if i < 175 then
  (if i < 171 then
  (if i < 169 then
  [5, 21, 22, 46]
 else
  (if i < 170 then
  [5, 22, 24, 27]
 else
  [5, 22, 27, 39]))
 else
  (if i < 173 then
  (if i < 172 then
  [5, 22, 33, 47]
 else
  [5, 22, 37, 50])
 else
  (if i < 174 then
  [5, 23, 34, 51]
 else
  [5, 23, 34, 53])))
 else
  (if i < 178 then
  (if i < 176 then
  [5, 23, 50, 53]
 else
  (if i < 177 then
  [5, 24, 27, 38]
 else
  [5, 32, 37, 49]))
 else
  (if i < 180 then
  (if i < 179 then
  [5, 34, 37]
 else
  [5, 37, 50, 53])
 else
  (if i < 181 then
  [6, 8, 11]
 else
  [6, 8, 13, 19]))))
 else
  (if i < 189 then
  (if i < 185 then
  (if i < 183 then
  [6, 8, 13, 21]
 else
  (if i < 184 then
  [6, 8, 13, 47]
 else
  [6, 8, 19, 33]))
 else
  (if i < 187 then
  (if i < 186 then
  [6, 8, 19, 46]
 else
  [6, 8, 21, 33])
 else
  (if i < 188 then
  [6, 8, 21, 46]
 else
  [6, 8, 33, 47])))
 else
  (if i < 192 then
  (if i < 190 then
  [6, 9, 15]
 else
  (if i < 191 then
  [6, 9, 17, 25]
 else
  [6, 9, 17, 27]))
 else
  (if i < 194 then
  (if i < 193 then
  [6, 9, 17, 38]
 else
  [6, 9, 22])
 else
  (if i < 195 then
  [6, 9, 24, 38]
 else
  [6, 9, 25, 26])))))
 else
  (if i < 210 then
  (if i < 203 then
  (if i < 199 then
  (if i < 197 then
  [6, 9, 26, 38]
 else
  (if i < 198 then
  [6, 9, 34, 51]
 else
  [6, 9, 34, 53]))
 else
  (if i < 201 then
  (if i < 200 then
  [6, 9, 36, 53]
 else
  [6, 9, 50, 53])
 else
  (if i < 202 then
  [6, 10, 21, 33]
 else
  [6, 10, 33, 47])))
 else
  (if i < 206 then
  (if i < 204 then
  [6, 11, 12, 18]
 else
  (if i < 205 then
  [6, 11, 15]
 else
  [6, 11, 17, 25]))
 else
  (if i < 208 then
  (if i < 207 then
  [6, 11, 17, 27]
 else
  [6, 11, 17, 38])
 else
  (if i < 209 then
  [6, 11, 18, 21]
 else
  [6, 11, 18, 47]))))
 else
  (if i < 217 then
  (if i < 213 then
  (if i < 211 then
  [6, 11, 22]
 else
  (if i < 212 then
  [6, 11, 24, 38]
 else
  [6, 11, 25, 26]))
 else
  (if i < 215 then
  (if i < 214 then
  [6, 11, 26, 38]
 else
  [6, 11, 34, 51])
 else
  (if i < 216 then
  [6, 11, 34, 53]
 else
  [6, 11, 36, 53])))
 else
  (if i < 220 then
  (if i < 218 then
  [6, 11, 50, 53]
 else
  (if i < 219 then
  [6, 12, 33]
 else
  [6, 12, 35, 49]))
 else
  (if i < 222 then
  (if i < 221 then
  [6, 12, 37, 49]
 else
  [6, 13, 15, 19])
 else
  (if i < 223 then
  [6, 13, 15, 21]
 else
  [6, 13, 15, 47]))))))))
 else
  (if i < 336 then
  (if i < 280 then
  (if i < 252 then
  (if i < 238 then
  (if i < 231 then
  (if i < 227 then
  (if i < 225 then
  [6, 13, 18, 21]
 else
  (if i < 226 then
  [6, 13, 18, 47]
 else
  [6, 13, 19, 22]))
 else
  (if i < 229 then
  (if i < 228 then
  [6, 13, 21, 22]
 else
  [6, 13, 22, 47])
 else
  (if i < 230 then
  [6, 14, 17, 38]
 else
  [6, 14, 22])))
 else
  (if i < 234 then
  (if i < 232 then
  [6, 14, 24, 38]
 else
  (if i < 233 then
  [6, 14, 26, 38]
 else
  [6, 14, 34, 51]))
 else
  (if i < 236 then
  (if i < 235 then
  [6, 14, 34, 53]
 else
  [6, 14, 36, 53])
 else
  (if i < 237 then
  [6, 14, 50, 53]
 else
  [6, 15, 19, 20]))))
 else
  (if i < 245 then
  (if i < 241 then
  (if i < 239 then
  [6, 15, 19, 33]
 else
  (if i < 240 then
  [6, 15, 19, 46]
 else
  [6, 15, 21, 33]))
 else
  (if i < 243 then
  (if i < 242 then
  [6, 15, 21, 46]
 else
  [6, 15, 33, 47])
 else
  (if i < 244 then
  [6, 16, 22, 24]
 else
  [6, 16, 22, 26])))
 else
  (if i < 248 then
  (if i < 246 then
  [6, 16, 22, 39]
 else
  (if i < 247 then
  [6, 16, 24, 38]
 else
  [6, 16, 26, 38]))
 else
  (if i < 250 then
  (if i < 249 then
  [6, 18, 21, 33]
 else
  [6, 18, 21, 46])
 else
  (if i < 251 then
  [6, 18, 33, 47]
 else
  [6, 19, 20, 22])))))
 else
  (if i < 266 then
  (if i < 259 then
  (if i < 255 then
  (if i < 253 then
  [6, 19, 22, 33]
 else
  (if i < 254 then
  [6, 19, 22, 46]
 else
  [6, 20, 33, 47]))
 else
  (if i < 257 then
  (if i < 256 then
  [6, 21, 22, 33]
 else
  [6, 21, 22, 46])
 else
  (if i < 258 then
  [6, 22, 24, 27]
 else
  [6, 22, 27, 39])))
 else
  (if i < 262 then
  (if i < 260 then
  [6, 22, 33, 47]
 else
  (if i < 261 then
  [6, 22, 37, 50]
 else
  [6, 23, 34, 51]))
 else
  (if i < 264 then
  (if i < 263 then
  [6, 23, 34, 53]
 else
  [6, 23, 50, 53])
 else
  (if i < 265 then
  [6, 24, 27, 38]
 else
  [6, 32, 37, 49]))))
 else
  (if i < 273 then
  (if i < 269 then
  (if i < 267 then
  [6, 34, 37]
 else
  (if i < 268 then
  [6, 37, 50, 53]
 else
  [7, 8, 14]))
 else
  (if i < 271 then
  (if i < 270 then
  [7, 8, 16, 24]
 else
  [7, 8, 16, 26])
 else
  (if i < 272 then
  [7, 8, 16, 39]
 else
  [7, 8, 23])))
 else
  (if i < 276 then
  (if i < 274 then
  [7, 8, 24, 27]
 else
  (if i < 275 then
  [7, 8, 25, 39]
 else
  [7, 8, 27, 39]))
 else
  (if i < 278 then
  (if i < 277 then
  [7, 8, 35, 50]
 else
  [7, 8, 35, 52])
 else
  (if i < 279 then
  [7, 8, 37, 52]
 else
  [7, 8, 51, 52]))))))
 else
  (if i < 308 then
  (if i < 294 then
  (if i < 287 then
  (if i < 283 then
  (if i < 281 then
  [7, 9, 10]
 else
  (if i < 282 then
  [7, 9, 12, 18]
 else
  [7, 9, 12, 20]))
 else
  (if i < 285 then
  (if i < 284 then
  [7, 9, 12, 46]
 else
  [7, 9, 18, 32])
 else
  (if i < 286 then
  [7, 9, 18, 47]
 else
  [7, 9, 20, 32])))
 else
  (if i < 290 then
  (if i < 288 then
  [7, 9, 20, 47]
 else
  (if i < 289 then
  [7, 9, 32, 46]
 else
  [7, 10, 13, 19]))
 else
  (if i < 292 then
  (if i < 291 then
  [7, 10, 14]
 else
  [7, 10, 16, 24])
 else
  (if i < 293 then
  [7, 10, 16, 26]
 else
  [7, 10, 16, 39]))))
 else
  (if i < 301 then
  (if i < 297 then
  (if i < 295 then
  [7, 10, 19, 20]
 else
  (if i < 296 then
  [7, 10, 19, 46]
 else
  [7, 10, 23]))
 else
  (if i < 299 then
  (if i < 298 then
  [7, 10, 24, 27]
 else
  [7, 10, 25, 39])
 else
  (if i < 300 then
  [7, 10, 27, 39]
 else
  [7, 10, 35, 50])))
 else
  (if i < 304 then
  (if i < 302 then
  [7, 10, 35, 52]
 else
  (if i < 303 then
  [7, 10, 37, 52]
 else
  [7, 10, 51, 52]))
 else
  (if i < 306 then
  (if i < 305 then
  [7, 11, 20, 32]
 else
  [7, 11, 32, 46])
 else
  (if i < 307 then
  [7, 12, 14, 18]
 else
  [7, 12, 14, 20])))))
 else
  (if i < 322 then
  (if i < 315 then
  (if i < 311 then
  (if i < 309 then
  [7, 12, 14, 46]
 else
  (if i < 310 then
  [7, 12, 18, 23]
 else
  [7, 12, 19, 20]))
 else
  (if i < 313 then
  (if i < 312 then
  [7, 12, 19, 46]
 else
  [7, 12, 20, 23])
 else
  (if i < 314 then
  [7, 12, 23, 46]
 else
  [7, 13, 32])))
 else
  (if i < 318 then
  (if i < 316 then
  [7, 13, 34, 48]
 else
  (if i < 317 then
  [7, 13, 36, 48]
 else
  [7, 14, 18, 21]))
 else
  (if i < 320 then
  (if i < 319 then
  [7, 14, 18, 32]
 else
  [7, 14, 18, 47])
 else
  (if i < 321 then
  [7, 14, 20, 32]
 else
  [7, 14, 20, 47]))))
 else
  (if i < 329 then
  (if i < 325 then
  (if i < 323 then
  [7, 14, 32, 46]
 else
  (if i < 324 then
  [7, 15, 16, 39]
 else
  [7, 15, 23]))
 else
  (if i < 327 then
  (if i < 326 then
  [7, 15, 25, 39]
 else
  [7, 15, 27, 39])
 else
  (if i < 328 then
  [7, 15, 35, 50]
 else
  [7, 15, 35, 52])))
 else
  (if i < 332 then
  (if i < 330 then
  [7, 15, 37, 52]
 else
  (if i < 331 then
  [7, 15, 51, 52]
 else
  [7, 17, 23, 25]))
 else
  (if i < 334 then
  (if i < 333 then
  [7, 17, 23, 27]
 else
  [7, 17, 23, 38])
 else
  (if i < 335 then
  [7, 17, 25, 39]
 else
  [7, 17, 27, 39])))))))
 else
  (if i < 392 then
  (if i < 364 then
  (if i < 350 then
  (if i < 343 then
  (if i < 339 then
  (if i < 337 then
  [7, 18, 21, 23]
 else
  (if i < 338 then
  [7, 18, 23, 32]
 else
  [7, 18, 23, 47]))
 else
  (if i < 341 then
  (if i < 340 then
  [7, 19, 20, 32]
 else
  [7, 19, 20, 47])
 else
  (if i < 342 then
  [7, 19, 32, 46]
 else
  [7, 20, 23, 32])))
 else
  (if i < 346 then
  (if i < 344 then
  [7, 20, 23, 47]
 else
  (if i < 345 then
  [7, 21, 32, 46]
 else
  [7, 22, 35, 50]))
 else
  (if i < 348 then
  (if i < 347 then
  [7, 22, 35, 52]
 else
  [7, 22, 51, 52])
 else
  (if i < 349 then
  [7, 23, 25, 26]
 else
  [7, 23, 26, 38]))))
 else
  (if i < 357 then
  (if i < 353 then
  (if i < 351 then
  [7, 23, 32, 46]
 else
  (if i < 352 then
  [7, 23, 36, 51]
 else
  [7, 25, 26, 39]))
 else
  (if i < 355 then
  (if i < 354 then
  [7, 33, 36, 48]
 else
  [7, 35, 36])
 else
  (if i < 356 then
  [7, 36, 51, 52]
 else
  [8, 10, 13, 19])))
 else
  (if i < 360 then
  (if i < 358 then
  [8, 10, 19, 46]
 else
  (if i < 359 then
  [8, 11, 13, 32]
 else
  [8, 11, 14]))
 else
  (if i < 362 then
  (if i < 361 then
  [8, 11, 16, 24]
 else
  [8, 11, 16, 26])
 else
  (if i < 363 then
  [8, 11, 16, 39]
 else
  [8, 11, 20, 32])))))
 else
  (if i < 378 then
  (if i < 371 then
  (if i < 367 then
  (if i < 365 then
  [8, 11, 23]
 else
  (if i < 366 then
  [8, 11, 24, 27]
 else
  [8, 11, 25, 39]))
 else
  (if i < 369 then
  (if i < 368 then
  [8, 11, 27, 39]
 else
  [8, 11, 32, 46])
 else
  (if i < 370 then
  [8, 11, 35, 36]
 else
  [8, 11, 35, 50])))
 else
  (if i < 374 then
  (if i < 372 then
  [8, 11, 35, 52]
 else
  (if i < 373 then
  [8, 11, 37, 52]
 else
  [8, 11, 51, 52]))
 else
  (if i < 376 then
  (if i < 375 then
  [8, 12, 14, 33]
 else
  [8, 12, 19, 46])
 else
  (if i < 377 then
  [8, 12, 23, 33]
 else
  [8, 13, 14, 19]))))
 else
  (if i < 385 then
  (if i < 381 then
  (if i < 379 then
  [8, 13, 14, 21]
 else
  (if i < 380 then
  [8, 13, 14, 47]
 else
  [8, 13, 19, 23]))
 else
  (if i < 383 then
  (if i < 382 then
  [8, 13, 19, 32]
 else
  [8, 13, 21, 23])
 else
  (if i < 384 then
  [8, 13, 21, 32]
 else
  [8, 13, 23, 47])))
 else
  (if i < 388 then
  (if i < 386 then
  [8, 13, 32, 47]
 else
  (if i < 387 then
  [8, 14, 17, 38]
 else
  [8, 14, 19, 33]))
 else
  (if i < 390 then
  (if i < 389 then
  [8, 14, 19, 46]
 else
  [8, 14, 21, 33])
 else
  (if i < 391 then
  [8, 14, 21, 46]
 else
  [8, 14, 22]))))))
 else
  (if i < 420 then
  (if i < 406 then
  (if i < 399 then
  (if i < 395 then
  (if i < 393 then
  [8, 14, 24, 38]
 else
  (if i < 394 then
  [8, 14, 26, 38]
 else
  [8, 14, 33, 47]))
 else
  (if i < 397 then
  (if i < 396 then
  [8, 14, 34, 37]
 else
  [8, 14, 34, 51])
 else
  (if i < 398 then
  [8, 14, 34, 53]
 else
  [8, 14, 36, 53])))
 else
  (if i < 402 then
  (if i < 400 then
  [8, 14, 50, 53]
 else
  (if i < 401 then
  [8, 16, 19, 43]
 else
  [8, 16, 19, 45]))
 else
  (if i < 404 then
  (if i < 403 then
  [8, 16, 22, 24]
 else
  [8, 16, 22, 26])
 else
  (if i < 405 then
  [8, 16, 22, 39]
 else
  [8, 16, 24, 38]))))
 else
  (if i < 413 then
  (if i < 409 then
  (if i < 407 then
  [8, 16, 26, 38]
 else
  (if i < 408 then
  [8, 17, 20, 28]
 else
  [8, 17, 20, 30]))
 else
  (if i < 411 then
  (if i < 410 then
  [8, 17, 20, 42]
 else
  [8, 17, 20, 44])
 else
  (if i < 412 then
  [8, 17, 28, 43]
 else
  [8, 17, 28, 45])))
 else
  (if i < 416 then
  (if i < 414 then
  [8, 17, 30, 45]
 else
  (if i < 415 then
  [8, 17, 42, 45]
 else
  [8, 19, 20]))
 else
  (if i < 418 then
  (if i < 417 then
  [8, 19, 23, 33]
 else
  [8, 19, 23, 46])
 else
  (if i < 419 then
  [8, 19, 28, 43]
 else
  [8, 19, 28, 45])))))
 else
  (if i < 434 then
  (if i < 427 then
  (if i < 423 then
  (if i < 421 then
  [8, 19, 30, 45]
 else
  (if i < 422 then
  [8, 19, 32, 46]
 else
  [8, 19, 42, 45]))
 else
  (if i < 425 then
  (if i < 424 then
  [8, 20, 29, 30]
 else
  [8, 20, 29, 42])
 else
  (if i < 426 then
  [8, 20, 29, 44]
 else
  [8, 20, 43, 44])))
 else
  (if i < 430 then
  (if i < 428 then
  [8, 21, 23, 33]
 else
  (if i < 429 then
  [8, 21, 23, 46]
 else
  [8, 21, 32, 46]))
 else
  (if i < 432 then
  (if i < 431 then
  [8, 22, 24, 27]
 else
  [8, 22, 27, 39])
 else
  (if i < 433 then
  [8, 23, 33, 47]
 else
  [8, 23, 34, 37]))))
 else
  (if i < 441 then
  (if i < 437 then
  (if i < 435 then
  [8, 23, 34, 51]
 else
  (if i < 436 then
  [8, 23, 34, 53]
 else
  [8, 23, 50, 53]))
 else
  (if i < 439 then
  (if i < 438 then
  [8, 24, 27, 38]
 else
  [8, 29, 30, 45])
 else
  (if i < 440 then
  [8, 34, 37, 52]
 else
  [9, 10, 12, 33])))
 else
  (if i < 444 then
  (if i < 442 then
  [9, 10, 15]
 else
  (if i < 443 then
  [9, 10, 17, 25]
 else
  [9, 10, 17, 27]))
 else
  (if i < 446 then
  (if i < 445 then
  [9, 10, 17, 38]
 else
  [9, 10, 21, 33])
 else
  (if i < 447 then
  [9, 10, 22]
 else
  [9, 10, 24, 38])))))))))
 else
  (if i < 672 then
  (if i < 560 then
  (if i < 504 then
  (if i < 476 then
  (if i < 462 then
  (if i < 455 then
  (if i < 451 then
  (if i < 449 then
  [9, 10, 25, 26]
 else
  (if i < 450 then
  [9, 10, 26, 38]
 else
  [9, 10, 33, 47]))
 else
  (if i < 453 then
  (if i < 452 then
  [9, 10, 34, 37]
 else
  [9, 10, 34, 51])
 else
  (if i < 454 then
  [9, 10, 34, 53]
 else
  [9, 10, 36, 53])))
 else
  (if i < 458 then
  (if i < 456 then
  [9, 10, 50, 53]
 else
  (if i < 457 then
  [9, 11, 12, 18]
 else
  [9, 11, 18, 47]))
 else
  (if i < 460 then
  (if i < 459 then
  [9, 12, 15, 18]
 else
  [9, 12, 15, 20])
 else
  (if i < 461 then
  [9, 12, 15, 46]
 else
  [9, 12, 18, 22]))))
 else
  (if i < 469 then
  (if i < 465 then
  (if i < 463 then
  [9, 12, 18, 33]
 else
  (if i < 464 then
  [9, 12, 20, 22]
 else
  [9, 12, 20, 33]))
 else
  (if i < 467 then
  (if i < 466 then
  [9, 12, 22, 46]
 else
  [9, 12, 33, 46])
 else
  (if i < 468 then
  [9, 13, 15, 32]
 else
  [9, 13, 18, 47])))
 else
  (if i < 472 then
  (if i < 470 then
  [9, 13, 22, 32]
 else
  (if i < 471 then
  [9, 15, 16, 39]
 else
  [9, 15, 18, 32]))
 else
  (if i < 474 then
  (if i < 473 then
  [9, 15, 18, 47]
 else
  [9, 15, 20, 32])
 else
  (if i < 475 then
  [9, 15, 20, 47]
 else
  [9, 15, 23])))))
 else
  (if i < 490 then
  (if i < 483 then
  (if i < 479 then
  (if i < 477 then
  [9, 15, 25, 39]
 else
  (if i < 478 then
  [9, 15, 27, 39]
 else
  [9, 15, 32, 46]))
 else
  (if i < 481 then
  (if i < 480 then
  [9, 15, 35, 36]
 else
  [9, 15, 35, 50])
 else
  (if i < 482 then
  [9, 15, 35, 52]
 else
  [9, 15, 37, 52])))
 else
  (if i < 486 then
  (if i < 484 then
  [9, 15, 51, 52]
 else
  (if i < 485 then
  [9, 16, 21, 29]
 else
  [9, 16, 21, 31]))
 else
  (if i < 488 then
  (if i < 487 then
  [9, 16, 21, 43]
 else
  [9, 16, 21, 45])
 else
  (if i < 489 then
  [9, 16, 29, 42]
 else
  [9, 16, 29, 44]))))
 else
  (if i < 497 then
  (if i < 493 then
  (if i < 491 then
  [9, 16, 31, 44]
 else
  (if i < 492 then
  [9, 16, 43, 44]
 else
  [9, 17, 18, 42]))
 else
  (if i < 495 then
  (if i < 494 then
  [9, 17, 18, 44]
 else
  [9, 17, 23, 25])
 else
  (if i < 496 then
  [9, 17, 23, 27]
 else
  [9, 17, 23, 38])))
 else
  (if i < 500 then
  (if i < 498 then
  [9, 17, 25, 39]
 else
  (if i < 499 then
  [9, 17, 27, 39]
 else
  [9, 18, 21]))
 else
  (if i < 502 then
  (if i < 501 then
  [9, 18, 22, 32]
 else
  [9, 18, 22, 47])
 else
  (if i < 503 then
  [9, 18, 29, 42]
 else
  [9, 18, 29, 44]))))))
 else
  (if i < 532 then
  (if i < 518 then
  (if i < 511 then
  (if i < 507 then
  (if i < 505 then
  [9, 18, 31, 44]
 else
  (if i < 506 then
  [9, 18, 33, 47]
 else
  [9, 18, 43, 44]))
 else
  (if i < 509 then
  (if i < 508 then
  [9, 20, 22, 32]
 else
  [9, 20, 22, 47])
 else
  (if i < 510 then
  [9, 20, 33, 47]
 else
  [9, 21, 28, 31])))
 else
  (if i < 514 then
  (if i < 512 then
  [9, 21, 28, 43]
 else
  (if i < 513 then
  [9, 21, 28, 45]
 else
  [9, 21, 42, 45]))
 else
  (if i < 516 then
  (if i < 515 then
  [9, 22, 32, 46]
 else
  [9, 22, 35, 36])
 else
  (if i < 517 then
  [9, 22, 35, 50]
 else
  [9, 22, 35, 52]))))
 else
  (if i < 525 then
  (if i < 521 then
  (if i < 519 then
  [9, 22, 51, 52]
 else
  (if i < 520 then
  [9, 23, 25, 26]
 else
  [9, 23, 26, 38]))
 else
  (if i < 523 then
  (if i < 522 then
  [9, 25, 26, 39]
 else
  [9, 28, 31, 44])
 else
  (if i < 524 then
  [9, 35, 36, 53]
 else
  [10, 12, 14, 33])))
 else
  (if i < 528 then
  (if i < 526 then
  [10, 12, 23, 33]
 else
  (if i < 527 then
  [10, 13, 15, 19]
 else
  [10, 13, 19, 22]))
 else
  (if i < 530 then
  (if i < 529 then
  [10, 13, 21]
 else
  [10, 13, 31, 44])
 else
  (if i < 531 then
  [10, 13, 31, 49]
 else
  [10, 13, 31, 51])))))
 else
  (if i < 546 then
  (if i < 539 then
  (if i < 535 then
  (if i < 533 then
  [10, 13, 31, 54]
 else
  (if i < 534 then
  [10, 13, 45, 49]
 else
  [10, 13, 45, 51]))
 else
  (if i < 537 then
  (if i < 536 then
  [10, 13, 45, 54]
 else
  [10, 13, 47])
 else
  (if i < 538 then
  [10, 13, 49, 50]
 else
  [10, 13, 49, 55])))
 else
  (if i < 542 then
  (if i < 540 then
  [10, 13, 51, 55]
 else
  (if i < 541 then
  [10, 14, 17, 38]
 else
  [10, 14, 21, 33]))
 else
  (if i < 544 then
  (if i < 543 then
  [10, 14, 22]
 else
  [10, 14, 24, 38])
 else
  (if i < 545 then
  [10, 14, 26, 38]
 else
  [10, 14, 33, 47]))))
 else
  (if i < 553 then
  (if i < 549 then
  (if i < 547 then
  [10, 14, 34, 37]
 else
  (if i < 548 then
  [10, 14, 34, 51]
 else
  [10, 14, 34, 53]))
 else
  (if i < 551 then
  (if i < 550 then
  [10, 14, 36, 53]
 else
  [10, 14, 50, 53])
 else
  (if i < 552 then
  [10, 15, 19, 20]
 else
  [10, 15, 19, 46])))
 else
  (if i < 556 then
  (if i < 554 then
  [10, 16, 22, 24]
 else
  (if i < 555 then
  [10, 16, 22, 26]
 else
  [10, 16, 22, 39]))
 else
  (if i < 558 then
  (if i < 557 then
  [10, 16, 24, 38]
 else
  [10, 16, 26, 38])
 else
  (if i < 559 then
  [10, 19, 20, 22]
 else
  [10, 19, 22, 46])))))))
 else
  (if i < 616 then
  (if i < 588 then
  (if i < 574 then
  (if i < 567 then
  (if i < 563 then
  (if i < 561 then
  [10, 21, 23, 33]
 else
  (if i < 562 then
  [10, 21, 30, 48]
 else
  [10, 21, 30, 50]))
 else
  (if i < 565 then
  (if i < 564 then
  [10, 21, 30, 55]
 else
  [10, 21, 44, 48])
 else
  (if i < 566 then
  [10, 21, 44, 50]
 else
  [10, 21, 44, 55])))
 else
  (if i < 570 then
  (if i < 568 then
  [10, 21, 46]
 else
  (if i < 569 then
  [10, 21, 48, 51]
 else
  [10, 21, 48, 54]))
 else
  (if i < 572 then
  (if i < 571 then
  [10, 21, 50, 54]
 else
  [10, 22, 24, 27])
 else
  (if i < 573 then
  [10, 22, 27, 39]
 else
  [10, 23, 33, 47]))))
 else
  (if i < 581 then
  (if i < 577 then
  (if i < 575 then
  [10, 23, 34, 37]
 else
  (if i < 576 then
  [10, 23, 34, 51]
 else
  [10, 23, 34, 53]))
 else
  (if i < 579 then
  (if i < 578 then
  [10, 23, 50, 53]
 else
  [10, 24, 27, 38])
 else
  (if i < 580 then
  [10, 31, 44, 46]
 else
  [10, 31, 44, 48])))
 else
  (if i < 584 then
  (if i < 582 then
  [10, 31, 44, 50]
 else
  (if i < 583 then
  [10, 31, 44, 55]
 else
  [10, 31, 46, 49]))
 else
  (if i < 586 then
  (if i < 585 then
  [10, 31, 46, 51]
 else
  [10, 31, 46, 54])
 else
  (if i < 587 then
  [10, 31, 48, 51]
 else
  [10, 31, 48, 54])))))
 else
  (if i < 602 then
  (if i < 595 then
  (if i < 591 then
  (if i < 589 then
  [10, 31, 50, 54]
 else
  (if i < 590 then
  [10, 34, 37, 52]
 else
  [11, 12, 14, 18]))
 else
  (if i < 593 then
  (if i < 592 then
  [11, 12, 18, 23]
 else
  [11, 12, 20])
 else
  (if i < 594 then
  [11, 12, 30, 45]
 else
  [11, 12, 30, 48])))
 else
  (if i < 598 then
  (if i < 596 then
  [11, 12, 30, 50]
 else
  (if i < 597 then
  [11, 12, 30, 55]
 else
  [11, 12, 44, 48]))
 else
  (if i < 600 then
  (if i < 599 then
  [11, 12, 44, 50]
 else
  [11, 12, 44, 55])
 else
  (if i < 601 then
  [11, 12, 46]
 else
  [11, 12, 48, 51]))))
 else
  (if i < 609 then
  (if i < 605 then
  (if i < 603 then
  [11, 12, 48, 54]
 else
  (if i < 604 then
  [11, 12, 50, 54]
 else
  [11, 13, 15, 32]))
 else
  (if i < 607 then
  (if i < 606 then
  [11, 13, 22, 32]
 else
  [11, 14, 18, 21])
 else
  (if i < 608 then
  [11, 14, 18, 47]
 else
  [11, 15, 16, 39])))
 else
  (if i < 612 then
  (if i < 610 then
  [11, 15, 20, 32]
 else
  (if i < 611 then
  [11, 15, 23]
 else
  [11, 15, 25, 39]))
 else
  (if i < 614 then
  (if i < 613 then
  [11, 15, 27, 39]
 else
  [11, 15, 32, 46])
 else
  (if i < 615 then
  [11, 15, 35, 36]
 else
  [11, 15, 35, 50]))))))
 else
  (if i < 644 then
  (if i < 630 then
  (if i < 623 then
  (if i < 619 then
  (if i < 617 then
  [11, 15, 35, 52]
 else
  (if i < 618 then
  [11, 15, 37, 52]
 else
  [11, 15, 51, 52]))
 else
  (if i < 621 then
  (if i < 620 then
  [11, 17, 23, 25]
 else
  [11, 17, 23, 27])
 else
  (if i < 622 then
  [11, 17, 23, 38]
 else
  [11, 17, 25, 39])))
 else
  (if i < 626 then
  (if i < 624 then
  [11, 17, 27, 39]
 else
  (if i < 625 then
  [11, 18, 21, 23]
 else
  [11, 18, 23, 47]))
 else
  (if i < 628 then
  (if i < 627 then
  [11, 20, 22, 32]
 else
  [11, 20, 31, 49])
 else
  (if i < 629 then
  [11, 20, 31, 51]
 else
  [11, 20, 31, 54]))))
 else
  (if i < 637 then
  (if i < 633 then
  (if i < 631 then
  [11, 20, 45, 49]
 else
  (if i < 632 then
  [11, 20, 45, 51]
 else
  [11, 20, 45, 54]))
 else
  (if i < 635 then
  (if i < 634 then
  [11, 20, 47]
 else
  [11, 20, 49, 50])
 else
  (if i < 636 then
  [11, 20, 49, 55]
 else
  [11, 20, 51, 55])))
 else
  (if i < 640 then
  (if i < 638 then
  [11, 22, 32, 46]
 else
  (if i < 639 then
  [11, 22, 35, 36]
 else
  [11, 22, 35, 50]))
 else
  (if i < 642 then
  (if i < 641 then
  [11, 22, 35, 52]
 else
  [11, 22, 51, 52])
 else
  (if i < 643 then
  [11, 23, 25, 26]
 else
  [11, 23, 26, 38])))))
 else
  (if i < 658 then
  (if i < 651 then
  (if i < 647 then
  (if i < 645 then
  [11, 25, 26, 39]
 else
  (if i < 646 then
  [11, 30, 45, 47]
 else
  [11, 30, 45, 49]))
 else
  (if i < 649 then
  (if i < 648 then
  [11, 30, 45, 51]
 else
  [11, 30, 45, 54])
 else
  (if i < 650 then
  [11, 30, 47, 48]
 else
  [11, 30, 47, 50])))
 else
  (if i < 654 then
  (if i < 652 then
  [11, 30, 47, 55]
 else
  (if i < 653 then
  [11, 30, 49, 50]
 else
  [11, 30, 49, 55]))
 else
  (if i < 656 then
  (if i < 655 then
  [11, 30, 51, 55]
 else
  [11, 35, 36, 53])
 else
  (if i < 657 then
  [12, 14, 18, 22]
 else
  [12, 14, 18, 33]))))
 else
  (if i < 665 then
  (if i < 661 then
  (if i < 659 then
  [12, 14, 20, 22]
 else
  (if i < 660 then
  [12, 14, 20, 33]
 else
  [12, 14, 22, 46]))
 else
  (if i < 663 then
  (if i < 662 then
  [12, 14, 33, 46]
 else
  [12, 15, 19, 20])
 else
  (if i < 664 then
  [12, 15, 19, 46]
 else
  [12, 15, 23, 33])))
 else
  (if i < 668 then
  (if i < 666 then
  [12, 18, 23, 33]
 else
  (if i < 667 then
  [12, 19, 20, 22]
 else
  [12, 19, 20, 33]))
 else
  (if i < 670 then
  (if i < 669 then
  [12, 19, 22, 46]
 else
  [12, 19, 33, 46])
 else
  (if i < 671 then
  [12, 20, 23, 33]
 else
  [12, 21, 30, 48]))))))))
 else
  (if i < 784 then
  (if i < 728 then
  (if i < 700 then
  (if i < 686 then
  (if i < 679 then
  (if i < 675 then
  (if i < 673 then
  [12, 21, 30, 50]
 else
  (if i < 674 then
  [12, 21, 30, 55]
 else
  [12, 21, 44, 48]))
 else
  (if i < 677 then
  (if i < 676 then
  [12, 21, 44, 50]
 else
  [12, 21, 44, 55])
 else
  (if i < 678 then
  [12, 21, 46]
 else
  [12, 21, 48, 51])))
 else
  (if i < 682 then
  (if i < 680 then
  [12, 21, 48, 54]
 else
  (if i < 681 then
  [12, 21, 50, 54]
 else
  [12, 23, 33, 46]))
 else
  (if i < 684 then
  (if i < 683 then
  [12, 31, 44, 46]
 else
  [12, 31, 44, 48])
 else
  (if i < 685 then
  [12, 31, 44, 50]
 else
  [12, 31, 44, 55]))))
 else
  (if i < 693 then
  (if i < 689 then
  (if i < 687 then
  [12, 31, 46, 49]
 else
  (if i < 688 then
  [12, 31, 46, 51]
 else
  [12, 31, 46, 54]))
 else
  (if i < 691 then
  (if i < 690 then
  [12, 31, 48, 51]
 else
  [12, 31, 48, 54])
 else
  (if i < 692 then
  [12, 31, 50, 54]
 else
  [12, 33, 35, 36])))
 else
  (if i < 696 then
  (if i < 694 then
  [12, 33, 36, 48]
 else
  (if i < 695 then
  [12, 35, 36, 49]
 else
  [13, 14, 18, 21]))
 else
  (if i < 698 then
  (if i < 697 then
  [13, 14, 18, 47]
 else
  [13, 14, 22, 32])
 else
  (if i < 699 then
  [13, 15, 19, 23]
 else
  [13, 15, 19, 32])))))
 else
  (if i < 714 then
  (if i < 707 then
  (if i < 703 then
  (if i < 701 then
  [13, 15, 21, 23]
 else
  (if i < 702 then
  [13, 15, 21, 32]
 else
  [13, 15, 23, 47]))
 else
  (if i < 705 then
  (if i < 704 then
  [13, 15, 32, 47]
 else
  [13, 18, 21, 23])
 else
  (if i < 706 then
  [13, 18, 21, 32]
 else
  [13, 18, 23, 47])))
 else
  (if i < 710 then
  (if i < 708 then
  [13, 18, 32, 47]
 else
  (if i < 709 then
  [13, 19, 22, 32]
 else
  [13, 20, 31, 49]))
 else
  (if i < 712 then
  (if i < 711 then
  [13, 20, 31, 51]
 else
  [13, 20, 31, 54])
 else
  (if i < 713 then
  [13, 20, 45, 49]
 else
  [13, 20, 45, 51]))))
 else
  (if i < 721 then
  (if i < 717 then
  (if i < 715 then
  [13, 20, 45, 54]
 else
  (if i < 716 then
  [13, 20, 47]
 else
  [13, 20, 49, 50]))
 else
  (if i < 719 then
  (if i < 718 then
  [13, 20, 49, 55]
 else
  [13, 20, 51, 55])
 else
  (if i < 720 then
  [13, 21, 22, 32]
 else
  [13, 22, 32, 47])))
 else
  (if i < 724 then
  (if i < 722 then
  [13, 30, 45, 47]
 else
  (if i < 723 then
  [13, 30, 45, 49]
 else
  [13, 30, 45, 51]))
 else
  (if i < 726 then
  (if i < 725 then
  [13, 30, 45, 54]
 else
  [13, 30, 47, 48])
 else
  (if i < 727 then
  [13, 30, 47, 50]
 else
  [13, 30, 47, 55]))))))
 else
  (if i < 756 then
  (if i < 742 then
  (if i < 735 then
  (if i < 731 then
  (if i < 729 then
  [13, 30, 49, 50]
 else
  (if i < 730 then
  [13, 30, 49, 55]
 else
  [13, 30, 51, 55]))
 else
  (if i < 733 then
  (if i < 732 then
  [13, 32, 34, 37]
 else
  [13, 32, 37, 49])
 else
  (if i < 734 then
  [13, 34, 37, 48]
 else
  [14, 17, 18, 41])))
 else
  (if i < 738 then
  (if i < 736 then
  [14, 17, 23, 38]
 else
  (if i < 737 then
  [14, 17, 25]
 else
  [14, 17, 27]))
 else
  (if i < 740 then
  (if i < 739 then
  [14, 17, 29, 41]
 else
  [14, 17, 31, 41])
 else
  (if i < 741 then
  [14, 18, 21, 22]
 else
  [14, 18, 21, 33]))))
 else
  (if i < 749 then
  (if i < 745 then
  (if i < 743 then
  [14, 18, 21, 46]
 else
  (if i < 744 then
  [14, 18, 22, 32]
 else
  [14, 18, 22, 47]))
 else
  (if i < 747 then
  (if i < 746 then
  [14, 18, 33, 47]
 else
  [14, 19, 25, 29])
 else
  (if i < 748 then
  [14, 19, 25, 31]
 else
  [14, 19, 25, 40])))
 else
  (if i < 752 then
  (if i < 750 then
  [14, 19, 27, 29]
 else
  (if i < 751 then
  [14, 19, 27, 31]
 else
  [14, 19, 27, 40]))
 else
  (if i < 754 then
  (if i < 753 then
  [14, 19, 29, 41]
 else
  [14, 19, 31, 41])
 else
  (if i < 755 then
  [14, 20, 22, 32]
 else
  [14, 20, 22, 47])))))
 else
  (if i < 770 then
  (if i < 763 then
  (if i < 759 then
  (if i < 757 then
  [14, 20, 33, 47]
 else
  (if i < 758 then
  [14, 22, 32, 46]
 else
  [14, 22, 35, 36]))
 else
  (if i < 761 then
  (if i < 760 then
  [14, 22, 35, 50]
 else
  [14, 22, 35, 52])
 else
  (if i < 762 then
  [14, 22, 51, 52]
 else
  [14, 23, 26, 38])))
 else
  (if i < 766 then
  (if i < 764 then
  [14, 25, 26]
 else
  (if i < 765 then
  [14, 25, 28, 40]
 else
  [14, 25, 29, 30]))
 else
  (if i < 768 then
  (if i < 767 then
  [14, 25, 30, 40]
 else
  [14, 27, 29, 30])
 else
  (if i < 769 then
  [14, 27, 30, 40]
 else
  [14, 29, 30, 41]))))
 else
  (if i < 777 then
  (if i < 773 then
  (if i < 771 then
  [14, 35, 36, 53]
 else
  (if i < 772 then
  [15, 16, 19, 40]
 else
  [15, 16, 22, 39]))
 else
  (if i < 775 then
  (if i < 774 then
  [15, 16, 24]
 else
  [15, 16, 26])
 else
  (if i < 776 then
  [15, 16, 28, 40]
 else
  [15, 16, 30, 40])))
 else
  (if i < 780 then
  (if i < 778 then
  [15, 18, 24, 28]
 else
  (if i < 779 then
  [15, 18, 24, 30]
 else
  [15, 18, 24, 41]))
 else
  (if i < 782 then
  (if i < 781 then
  [15, 18, 26, 28]
 else
  [15, 18, 26, 30])
 else
  (if i < 783 then
  [15, 18, 26, 41]
 else
  [15, 18, 28, 40])))))))
 else
  (if i < 840 then
  (if i < 812 then
  (if i < 798 then
  (if i < 791 then
  (if i < 787 then
  (if i < 785 then
  [15, 18, 30, 40]
 else
  (if i < 786 then
  [15, 19, 20, 23]
 else
  [15, 19, 20, 32]))
 else
  (if i < 789 then
  (if i < 788 then
  [15, 19, 20, 47]
 else
  [15, 19, 23, 33])
 else
  (if i < 790 then
  [15, 19, 23, 46]
 else
  [15, 19, 32, 46])))
 else
  (if i < 794 then
  (if i < 792 then
  [15, 21, 23, 33]
 else
  (if i < 793 then
  [15, 21, 23, 46]
 else
  [15, 21, 32, 46]))
 else
  (if i < 796 then
  (if i < 795 then
  [15, 22, 27, 39]
 else
  [15, 23, 33, 47])
 else
  (if i < 797 then
  [15, 23, 34, 37]
 else
  [15, 23, 34, 51]))))
 else
  (if i < 805 then
  (if i < 801 then
  (if i < 799 then
  [15, 23, 34, 53]
 else
  (if i < 800 then
  [15, 23, 50, 53]
 else
  [15, 24, 27]))
 else
  (if i < 803 then
  (if i < 802 then
  [15, 24, 28, 31]
 else
  [15, 24, 29, 41])
 else
  (if i < 804 then
  [15, 24, 31, 41]
 else
  [15, 26, 28, 31])))
 else
  (if i < 808 then
  (if i < 806 then
  [15, 26, 31, 41]
 else
  (if i < 807 then
  [15, 28, 31, 40]
 else
  [15, 34, 37, 52]))
 else
  (if i < 810 then
  (if i < 809 then
  [16, 19, 21, 43]
 else
  [16, 19, 21, 45])
 else
  (if i < 811 then
  [16, 19, 25, 40]
 else
  [16, 19, 27, 40])))))
 else
  (if i < 826 then
  (if i < 819 then
  (if i < 815 then
  (if i < 813 then
  [16, 19, 29]
 else
  (if i < 814 then
  [16, 19, 31]
 else
  [16, 19, 43, 44]))
 else
  (if i < 817 then
  (if i < 816 then
  [16, 20, 29, 42]
 else
  [16, 20, 29, 44])
 else
  (if i < 818 then
  [16, 20, 43, 44]
 else
  [16, 21, 30, 43])))
 else
  (if i < 822 then
  (if i < 820 then
  [16, 23, 26, 38]
 else
  (if i < 821 then
  [16, 25, 26]
 else
  [16, 25, 28, 40]))
 else
  (if i < 824 then
  (if i < 823 then
  [16, 25, 30, 40]
 else
  [16, 27, 30, 40])
 else
  (if i < 825 then
  [16, 29, 30]
 else
  [16, 30, 43, 44]))))
 else
  (if i < 833 then
  (if i < 829 then
  (if i < 827 then
  [17, 18, 20, 42]
 else
  (if i < 828 then
  [17, 18, 20, 44]
 else
  [17, 18, 24, 41]))
 else
  (if i < 831 then
  (if i < 830 then
  [17, 18, 26, 41]
 else
  [17, 18, 28])
 else
  (if i < 832 then
  [17, 18, 30]
 else
  [17, 18, 42, 45])))
 else
  (if i < 836 then
  (if i < 834 then
  [17, 20, 31, 42]
 else
  (if i < 835 then
  [17, 21, 28, 43]
 else
  [17, 21, 28, 45]))
 else
  (if i < 838 then
  (if i < 837 then
  [17, 21, 42, 45]
 else
  [17, 22, 27, 39])
 else
  (if i < 839 then
  [17, 24, 27]
 else
  [17, 24, 29, 41]))))))
 else
  (if i < 868 then
  (if i < 854 then
  (if i < 847 then
  (if i < 843 then
  (if i < 841 then
  [17, 24, 31, 41]
 else
  (if i < 842 then
  [17, 26, 31, 41]
 else
  [17, 28, 31]))
 else
  (if i < 845 then
  (if i < 844 then
  [17, 31, 42, 45]
 else
  [18, 20, 29, 42])
 else
  (if i < 846 then
  [18, 20, 29, 44]
 else
  [18, 20, 43, 44])))
 else
  (if i < 850 then
  (if i < 848 then
  [18, 21, 23, 33]
 else
  (if i < 849 then
  [18, 21, 23, 46]
 else
  [18, 21, 30, 43]))
 else
  (if i < 852 then
  (if i < 851 then
  [18, 21, 32, 46]
 else
  [18, 23, 33, 47])
 else
  (if i < 853 then
  [18, 25, 26, 28]
 else
  [18, 25, 26, 30]))))
 else
  (if i < 861 then
  (if i < 857 then
  (if i < 855 then
  [18, 25, 26, 41]
 else
  (if i < 856 then
  [18, 25, 28, 40]
 else
  [18, 25, 30, 40]))
 else
  (if i < 859 then
  (if i < 858 then
  [18, 27, 30, 40]
 else
  [18, 29, 30])
 else
  (if i < 860 then
  [18, 30, 43, 44]
 else
  [19, 20, 22, 32])))
 else
  (if i < 864 then
  (if i < 862 then
  [19, 20, 22, 47]
 else
  (if i < 863 then
  [19, 20, 31, 42]
 else
  [19, 20, 33, 47]))
 else
  (if i < 866 then
  (if i < 865 then
  [19, 21, 28, 43]
 else
  [19, 21, 28, 45])
 else
  (if i < 867 then
  [19, 21, 42, 45]
 else
  [19, 22, 32, 46])))))
 else
  (if i < 882 then
  (if i < 875 then
  (if i < 871 then
  (if i < 869 then
  [19, 24, 27, 29]
 else
  (if i < 870 then
  [19, 24, 27, 31]
 else
  [19, 24, 27, 40]))
 else
  (if i < 873 then
  (if i < 872 then
  [19, 24, 29, 41]
 else
  [19, 24, 31, 41])
 else
  (if i < 874 then
  [19, 26, 31, 41]
 else
  [19, 28, 31])))
 else
  (if i < 878 then
  (if i < 876 then
  [19, 31, 42, 45]
 else
  (if i < 877 then
  [20, 23, 33, 47]
 else
  [20, 29, 31, 42]))
 else
  (if i < 880 then
  (if i < 879 then
  [20, 31, 44]
 else
  [20, 31, 46, 49])
 else
  (if i < 881 then
  [20, 31, 46, 51]
 else
  [20, 31, 46, 54]))))
 else
  (if i < 889 then
  (if i < 885 then
  (if i < 883 then
  [20, 31, 48, 51]
 else
  (if i < 884 then
  [20, 31, 48, 54]
 else
  [20, 31, 50, 54]))
 else
  (if i < 887 then
  (if i < 886 then
  [21, 22, 32, 46]
 else
  [21, 28, 30, 43])
 else
  (if i < 888 then
  [21, 30, 45]
 else
  [21, 30, 47, 48])))
 else
  (if i < 892 then
  (if i < 890 then
  [21, 30, 47, 50]
 else
  (if i < 891 then
  [21, 30, 47, 55]
 else
  [21, 30, 49, 50]))
 else
  (if i < 894 then
  (if i < 893 then
  [21, 30, 49, 55]
 else
  [21, 30, 51, 55])
 else
  (if i < 895 then
  [22, 25, 37, 41]
 else
  [22, 25, 37, 43]))))))))))
 else
  (if i < 1344 then
  (if i < 1120 then
  (if i < 1008 then
  (if i < 952 then
  (if i < 924 then
  (if i < 910 then
  (if i < 903 then
  (if i < 899 then
  (if i < 897 then
  [22, 25, 37, 54]
 else
  (if i < 898 then
  [22, 25, 39]
 else
  [22, 25, 41, 42]))
 else
  (if i < 901 then
  (if i < 900 then
  [22, 25, 41, 53]
 else
  [22, 25, 41, 55])
 else
  (if i < 902 then
  [22, 25, 43, 53]
 else
  [22, 25, 43, 55])))
 else
  (if i < 906 then
  (if i < 904 then
  [22, 25, 53, 54]
 else
  (if i < 905 then
  [22, 35, 37, 50]
 else
  [22, 37, 38, 41]))
 else
  (if i < 908 then
  (if i < 907 then
  [22, 37, 38, 43]
 else
  [22, 37, 38, 54])
 else
  (if i < 909 then
  [22, 37, 40, 43]
 else
  [22, 37, 40, 54]))))
 else
  (if i < 917 then
  (if i < 913 then
  (if i < 911 then
  [22, 37, 42, 54]
 else
  (if i < 912 then
  [22, 37, 52]
 else
  [23, 24, 36, 40]))
 else
  (if i < 915 then
  (if i < 914 then
  [23, 24, 36, 42]
 else
  [23, 24, 36, 55])
 else
  (if i < 916 then
  [23, 24, 38]
 else
  [23, 24, 40, 43])))
 else
  (if i < 920 then
  (if i < 918 then
  [23, 24, 40, 52]
 else
  (if i < 919 then
  [23, 24, 40, 54]
 else
  [23, 24, 42, 52]))
 else
  (if i < 922 then
  (if i < 921 then
  [23, 24, 42, 54]
 else
  [23, 24, 52, 55])
 else
  (if i < 923 then
  [23, 34, 36, 51]
 else
  [23, 36, 39, 40])))))
 else
  (if i < 938 then
  (if i < 931 then
  (if i < 927 then
  (if i < 925 then
  [23, 36, 39, 42]
 else
  (if i < 926 then
  [23, 36, 39, 55]
 else
  [23, 36, 41, 42]))
 else
  (if i < 929 then
  (if i < 928 then
  [23, 36, 41, 55]
 else
  [23, 36, 43, 55])
 else
  (if i < 930 then
  [23, 36, 53]
 else
  [24, 27, 29, 30])))
 else
  (if i < 934 then
  (if i < 932 then
  [24, 27, 30, 40]
 else
  (if i < 933 then
  [24, 29, 30, 41]
 else
  [24, 37, 38, 41]))
 else
  (if i < 936 then
  (if i < 935 then
  [24, 37, 38, 43]
 else
  [24, 37, 38, 52])
 else
  (if i < 937 then
  [24, 37, 38, 54]
 else
  [24, 37, 40, 43]))))
 else
  (if i < 945 then
  (if i < 941 then
  (if i < 939 then
  [24, 37, 40, 52]
 else
  (if i < 940 then
  [24, 37, 40, 54]
 else
  [24, 37, 42, 52]))
 else
  (if i < 943 then
  (if i < 942 then
  [24, 37, 42, 54]
 else
  [24, 37, 52, 55])
 else
  (if i < 944 then
  [25, 26, 28, 31]
 else
  [25, 26, 31, 41])))
 else
  (if i < 948 then
  (if i < 946 then
  [25, 28, 31, 40]
 else
  (if i < 947 then
  [25, 36, 39, 40]
 else
  [25, 36, 39, 42]))
 else
  (if i < 950 then
  (if i < 949 then
  [25, 36, 39, 53]
 else
  [25, 36, 39, 55])
 else
  (if i < 951 then
  [25, 36, 41, 42]
 else
  [25, 36, 41, 53]))))))
 else
  (if i < 980 then
  (if i < 966 then
  (if i < 959 then
  (if i < 955 then
  (if i < 953 then
  [25, 36, 41, 55]
 else
  (if i < 954 then
  [25, 36, 43, 53]
 else
  [25, 36, 43, 55]))
 else
  (if i < 957 then
  (if i < 956 then
  [25, 36, 53, 54]
 else
  [26, 29, 32, 45])
 else
  (if i < 958 then
  [26, 29, 32, 47]
 else
  [26, 29, 32, 49])))
 else
  (if i < 962 then
  (if i < 960 then
  [26, 29, 33, 34]
 else
  (if i < 961 then
  [26, 29, 33, 39]
 else
  [26, 29, 33, 53]))
 else
  (if i < 964 then
  (if i < 963 then
  [26, 29, 34, 45]
 else
  [26, 29, 34, 47])
 else
  (if i < 965 then
  [26, 29, 34, 49]
 else
  [26, 29, 34, 51]))))
 else
  (if i < 973 then
  (if i < 969 then
  (if i < 967 then
  [26, 29, 35, 39]
 else
  (if i < 968 then
  [26, 29, 35, 53]
 else
  [26, 29, 39, 43]))
 else
  (if i < 971 then
  (if i < 970 then
  [26, 29, 39, 45]
 else
  [26, 29, 39, 47])
 else
  (if i < 972 then
  [26, 29, 39, 49]
 else
  [26, 29, 39, 51])))
 else
  (if i < 976 then
  (if i < 974 then
  [26, 29, 39, 52]
 else
  (if i < 975 then
  [26, 29, 39, 54]
 else
  [26, 29, 41]))
 else
  (if i < 978 then
  (if i < 977 then
  [26, 29, 43, 53]
 else
  [26, 29, 43, 55])
 else
  (if i < 979 then
  [26, 29, 45, 46]
 else
  [26, 29, 45, 48])))))
 else
  (if i < 994 then
  (if i < 987 then
  (if i < 983 then
  (if i < 981 then
  [26, 29, 45, 50]
 else
  (if i < 982 then
  [26, 29, 45, 53]
 else
  [26, 29, 45, 55]))
 else
  (if i < 985 then
  (if i < 984 then
  [26, 29, 47, 48]
 else
  [26, 29, 47, 50])
 else
  (if i < 986 then
  [26, 29, 47, 53]
 else
  [26, 29, 47, 55])))
 else
  (if i < 990 then
  (if i < 988 then
  [26, 29, 49, 50]
 else
  (if i < 989 then
  [26, 29, 49, 53]
 else
  [26, 29, 49, 55]))
 else
  (if i < 992 then
  (if i < 991 then
  [26, 29, 51, 53]
 else
  [26, 29, 51, 55])
 else
  (if i < 993 then
  [26, 29, 53, 54]
 else
  [26, 32, 35, 39]))))
 else
  (if i < 1001 then
  (if i < 997 then
  (if i < 995 then
  [26, 32, 35, 41]
 else
  (if i < 996 then
  [26, 32, 35, 53]
 else
  [26, 32, 38, 41]))
 else
  (if i < 999 then
  (if i < 998 then
  [26, 32, 39, 52]
 else
  [26, 32, 41, 52])
 else
  (if i < 1000 then
  [26, 32, 44, 47]
 else
  [26, 32, 44, 49])))
 else
  (if i < 1004 then
  (if i < 1002 then
  [26, 32, 46, 49]
 else
  (if i < 1003 then
  [26, 33, 34, 44]
 else
  [26, 33, 34, 46]))
 else
  (if i < 1006 then
  (if i < 1005 then
  [26, 33, 39, 44]
 else
  [26, 33, 39, 46])
 else
  (if i < 1007 then
  [26, 33, 39, 48]
 else
  [26, 33, 41, 44])))))))
 else
  (if i < 1064 then
  (if i < 1036 then
  (if i < 1022 then
  (if i < 1015 then
  (if i < 1011 then
  (if i < 1009 then
  [26, 33, 41, 46]
 else
  (if i < 1010 then
  [26, 33, 41, 48]
 else
  [26, 33, 44, 53]))
 else
  (if i < 1013 then
  (if i < 1012 then
  [26, 33, 46, 53]
 else
  [26, 33, 48, 53])
 else
  (if i < 1014 then
  [26, 34, 38, 41]
 else
  [26, 34, 39, 52])))
 else
  (if i < 1018 then
  (if i < 1016 then
  [26, 34, 41, 52]
 else
  (if i < 1017 then
  [26, 34, 44, 47]
 else
  [26, 34, 44, 49]))
 else
  (if i < 1020 then
  (if i < 1019 then
  [26, 34, 44, 51]
 else
  [26, 34, 46, 49])
 else
  (if i < 1021 then
  [26, 34, 46, 51]
 else
  [26, 34, 48, 51]))))
 else
  (if i < 1029 then
  (if i < 1025 then
  (if i < 1023 then
  [26, 35, 39, 44]
 else
  (if i < 1024 then
  [26, 35, 39, 46]
 else
  [26, 35, 39, 48]))
 else
  (if i < 1027 then
  (if i < 1026 then
  [26, 35, 39, 50]
 else
  [26, 35, 41, 44])
 else
  (if i < 1028 then
  [26, 35, 41, 46]
 else
  [26, 35, 41, 48])))
 else
  (if i < 1032 then
  (if i < 1030 then
  [26, 35, 41, 50]
 else
  (if i < 1031 then
  [26, 35, 44, 53]
 else
  [26, 35, 46, 53]))
 else
  (if i < 1034 then
  (if i < 1033 then
  [26, 35, 48, 53]
 else
  [26, 38, 41, 44])
 else
  (if i < 1035 then
  [26, 38, 41, 46]
 else
  [26, 38, 41, 48])))))
 else
  (if i < 1050 then
  (if i < 1043 then
  (if i < 1039 then
  (if i < 1037 then
  [26, 38, 41, 50]
 else
  (if i < 1038 then
  [26, 39, 43, 44]
 else
  [26, 39, 44, 47]))
 else
  (if i < 1041 then
  (if i < 1040 then
  [26, 39, 44, 49]
 else
  [26, 39, 44, 51])
 else
  (if i < 1042 then
  [26, 39, 44, 52]
 else
  [26, 39, 44, 54])))
 else
  (if i < 1046 then
  (if i < 1044 then
  [26, 39, 46, 49]
 else
  (if i < 1045 then
  [26, 39, 46, 51]
 else
  [26, 39, 46, 52]))
 else
  (if i < 1048 then
  (if i < 1047 then
  [26, 39, 46, 54]
 else
  [26, 39, 48, 51])
 else
  (if i < 1049 then
  [26, 39, 48, 52]
 else
  [26, 39, 48, 54]))))
 else
  (if i < 1057 then
  (if i < 1053 then
  (if i < 1051 then
  [26, 39, 50, 52]
 else
  (if i < 1052 then
  [26, 39, 50, 54]
 else
  [26, 41, 43, 44]))
 else
  (if i < 1055 then
  (if i < 1054 then
  [26, 41, 44, 47]
 else
  [26, 41, 44, 49])
 else
  (if i < 1056 then
  [26, 41, 44, 51]
 else
  [26, 41, 44, 52])))
 else
  (if i < 1060 then
  (if i < 1058 then
  [26, 41, 44, 54]
 else
  (if i < 1059 then
  [26, 41, 46, 49]
 else
  [26, 41, 46, 51]))
 else
  (if i < 1062 then
  (if i < 1061 then
  [26, 41, 46, 52]
 else
  [26, 41, 46, 54])
 else
  (if i < 1063 then
  [26, 41, 48, 51]
 else
  [26, 41, 48, 52]))))))
 else
  (if i < 1092 then
  (if i < 1078 then
  (if i < 1071 then
  (if i < 1067 then
  (if i < 1065 then
  [26, 41, 48, 54]
 else
  (if i < 1066 then
  [26, 41, 50, 52]
 else
  [26, 41, 50, 54]))
 else
  (if i < 1069 then
  (if i < 1068 then
  [26, 43, 44, 53]
 else
  [26, 43, 44, 55])
 else
  (if i < 1070 then
  [26, 44, 47, 53]
 else
  [26, 44, 49, 53])))
 else
  (if i < 1074 then
  (if i < 1072 then
  [26, 44, 51, 53]
 else
  (if i < 1073 then
  [26, 44, 53, 54]
 else
  [26, 46, 49, 53]))
 else
  (if i < 1076 then
  (if i < 1075 then
  [26, 46, 51, 53]
 else
  [26, 46, 53, 54])
 else
  (if i < 1077 then
  [26, 48, 51, 53]
 else
  [26, 48, 53, 54]))))
 else
  (if i < 1085 then
  (if i < 1081 then
  (if i < 1079 then
  [26, 50, 53, 54]
 else
  (if i < 1080 then
  [27, 28, 32, 35]
 else
  [27, 28, 32, 38]))
 else
  (if i < 1083 then
  (if i < 1082 then
  [27, 28, 32, 52]
 else
  [27, 28, 33, 44])
 else
  (if i < 1084 then
  [27, 28, 33, 46]
 else
  [27, 28, 33, 48])))
 else
  (if i < 1088 then
  (if i < 1086 then
  [27, 28, 34, 38]
 else
  (if i < 1087 then
  [27, 28, 34, 52]
 else
  [27, 28, 35, 44]))
 else
  (if i < 1090 then
  (if i < 1089 then
  [27, 28, 35, 46]
 else
  [27, 28, 35, 48])
 else
  (if i < 1091 then
  [27, 28, 35, 50]
 else
  [27, 28, 38, 42])))))
 else
  (if i < 1106 then
  (if i < 1099 then
  (if i < 1095 then
  (if i < 1093 then
  [27, 28, 38, 44]
 else
  (if i < 1094 then
  [27, 28, 38, 46]
 else
  [27, 28, 38, 48]))
 else
  (if i < 1097 then
  (if i < 1096 then
  [27, 28, 38, 50]
 else
  [27, 28, 38, 53])
 else
  (if i < 1098 then
  [27, 28, 38, 55]
 else
  [27, 28, 40])))
 else
  (if i < 1102 then
  (if i < 1100 then
  [27, 28, 42, 52]
 else
  (if i < 1101 then
  [27, 28, 42, 54]
 else
  [27, 28, 44, 47]))
 else
  (if i < 1104 then
  (if i < 1103 then
  [27, 28, 44, 49]
 else
  [27, 28, 44, 51])
 else
  (if i < 1105 then
  [27, 28, 44, 52]
 else
  [27, 28, 44, 54]))))
 else
  (if i < 1113 then
  (if i < 1109 then
  (if i < 1107 then
  [27, 28, 46, 49]
 else
  (if i < 1108 then
  [27, 28, 46, 51]
 else
  [27, 28, 46, 52]))
 else
  (if i < 1111 then
  (if i < 1110 then
  [27, 28, 46, 54]
 else
  [27, 28, 48, 51])
 else
  (if i < 1112 then
  [27, 28, 48, 52]
 else
  [27, 28, 48, 54])))
 else
  (if i < 1116 then
  (if i < 1114 then
  [27, 28, 50, 52]
 else
  (if i < 1115 then
  [27, 28, 50, 54]
 else
  [27, 28, 52, 55]))
 else
  (if i < 1118 then
  (if i < 1117 then
  [27, 32, 35, 45]
 else
  [27, 32, 35, 47])
 else
  (if i < 1119 then
  [27, 32, 38, 45]
 else
  [27, 32, 38, 47]))))))))
 else
  (if i < 1232 then
  (if i < 1176 then
  (if i < 1148 then
  (if i < 1134 then
  (if i < 1127 then
  (if i < 1123 then
  (if i < 1121 then
  [27, 32, 38, 49]
 else
  (if i < 1122 then
  [27, 32, 40, 45]
 else
  [27, 32, 40, 47]))
 else
  (if i < 1125 then
  (if i < 1124 then
  [27, 32, 40, 49]
 else
  [27, 32, 45, 52])
 else
  (if i < 1126 then
  [27, 32, 47, 52]
 else
  [27, 32, 49, 52])))
 else
  (if i < 1130 then
  (if i < 1128 then
  [27, 33, 34, 38]
 else
  (if i < 1129 then
  [27, 33, 34, 40]
 else
  [27, 33, 34, 52]))
 else
  (if i < 1132 then
  (if i < 1131 then
  [27, 33, 38, 53]
 else
  [27, 33, 39, 40])
 else
  (if i < 1133 then
  [27, 33, 40, 53]
 else
  [27, 33, 45, 46]))))
 else
  (if i < 1141 then
  (if i < 1137 then
  (if i < 1135 then
  [27, 33, 45, 48]
 else
  (if i < 1136 then
  [27, 33, 47, 48]
 else
  [27, 34, 38, 45]))
 else
  (if i < 1139 then
  (if i < 1138 then
  [27, 34, 38, 47]
 else
  [27, 34, 38, 49])
 else
  (if i < 1140 then
  [27, 34, 38, 51]
 else
  [27, 34, 40, 45])))
 else
  (if i < 1144 then
  (if i < 1142 then
  [27, 34, 40, 47]
 else
  (if i < 1143 then
  [27, 34, 40, 49]
 else
  [27, 34, 40, 51]))
 else
  (if i < 1146 then
  (if i < 1145 then
  [27, 34, 45, 52]
 else
  [27, 34, 47, 52])
 else
  (if i < 1147 then
  [27, 34, 49, 52]
 else
  [27, 35, 38, 53])))))
 else
  (if i < 1162 then
  (if i < 1155 then
  (if i < 1151 then
  (if i < 1149 then
  [27, 35, 39, 40]
 else
  (if i < 1150 then
  [27, 35, 40, 53]
 else
  [27, 35, 45, 46]))
 else
  (if i < 1153 then
  (if i < 1152 then
  [27, 35, 45, 48]
 else
  [27, 35, 45, 50])
 else
  (if i < 1154 then
  [27, 35, 47, 48]
 else
  [27, 35, 47, 50])))
 else
  (if i < 1158 then
  (if i < 1156 then
  [27, 35, 49, 50]
 else
  (if i < 1157 then
  [27, 38, 42, 45]
 else
  [27, 38, 45, 46]))
 else
  (if i < 1160 then
  (if i < 1159 then
  [27, 38, 45, 48]
 else
  [27, 38, 45, 50])
 else
  (if i < 1161 then
  [27, 38, 45, 53]
 else
  [27, 38, 45, 55]))))
 else
  (if i < 1169 then
  (if i < 1165 then
  (if i < 1163 then
  [27, 38, 47, 48]
 else
  (if i < 1164 then
  [27, 38, 47, 50]
 else
  [27, 38, 47, 53]))
 else
  (if i < 1167 then
  (if i < 1166 then
  [27, 38, 47, 55]
 else
  [27, 38, 49, 50])
 else
  (if i < 1168 then
  [27, 38, 49, 53]
 else
  [27, 38, 49, 55])))
 else
  (if i < 1172 then
  (if i < 1170 then
  [27, 38, 51, 53]
 else
  (if i < 1171 then
  [27, 38, 51, 55]
 else
  [27, 39, 40, 45]))
 else
  (if i < 1174 then
  (if i < 1173 then
  [27, 39, 40, 47]
 else
  [27, 39, 40, 49])
 else
  (if i < 1175 then
  [27, 39, 40, 51]
 else
  [27, 40, 42, 45]))))))
 else
  (if i < 1204 then
  (if i < 1190 then
  (if i < 1183 then
  (if i < 1179 then
  (if i < 1177 then
  [27, 40, 45, 46]
 else
  (if i < 1178 then
  [27, 40, 45, 48]
 else
  [27, 40, 45, 50]))
 else
  (if i < 1181 then
  (if i < 1180 then
  [27, 40, 45, 53]
 else
  [27, 40, 45, 55])
 else
  (if i < 1182 then
  [27, 40, 47, 48]
 else
  [27, 40, 47, 50])))
 else
  (if i < 1186 then
  (if i < 1184 then
  [27, 40, 47, 53]
 else
  (if i < 1185 then
  [27, 40, 47, 55]
 else
  [27, 40, 49, 50]))
 else
  (if i < 1188 then
  (if i < 1187 then
  [27, 40, 49, 53]
 else
  [27, 40, 49, 55])
 else
  (if i < 1189 then
  [27, 40, 51, 53]
 else
  [27, 40, 51, 55]))))
 else
  (if i < 1197 then
  (if i < 1193 then
  (if i < 1191 then
  [27, 42, 45, 52]
 else
  (if i < 1192 then
  [27, 42, 45, 54]
 else
  [27, 45, 46, 52]))
 else
  (if i < 1195 then
  (if i < 1194 then
  [27, 45, 48, 52]
 else
  [27, 45, 50, 52])
 else
  (if i < 1196 then
  [27, 45, 52, 55]
 else
  [27, 47, 48, 52])))
 else
  (if i < 1200 then
  (if i < 1198 then
  [27, 47, 50, 52]
 else
  (if i < 1199 then
  [27, 47, 52, 55]
 else
  [27, 49, 50, 52]))
 else
  (if i < 1202 then
  (if i < 1201 then
  [27, 49, 52, 55]
 else
  [27, 51, 52, 55])
 else
  (if i < 1203 then
  [28, 32, 35, 39]
 else
  [28, 32, 35, 41])))))
 else
  (if i < 1218 then
  (if i < 1211 then
  (if i < 1207 then
  (if i < 1205 then
  [28, 32, 35, 43]
 else
  (if i < 1206 then
  [28, 32, 35, 53]
 else
  [28, 32, 38, 41]))
 else
  (if i < 1209 then
  (if i < 1208 then
  [28, 32, 38, 43]
 else
  [28, 32, 39, 52])
 else
  (if i < 1210 then
  [28, 32, 40, 43]
 else
  [28, 32, 41, 52])))
 else
  (if i < 1214 then
  (if i < 1212 then
  [28, 32, 43, 52]
 else
  (if i < 1213 then
  [28, 32, 44, 47]
 else
  [28, 32, 44, 49]))
 else
  (if i < 1216 then
  (if i < 1215 then
  [28, 32, 46, 49]
 else
  [28, 33, 34, 44])
 else
  (if i < 1217 then
  [28, 33, 34, 46]
 else
  [28, 33, 39, 44]))))
 else
  (if i < 1225 then
  (if i < 1221 then
  (if i < 1219 then
  [28, 33, 39, 46]
 else
  (if i < 1220 then
  [28, 33, 39, 48]
 else
  [28, 33, 41, 44]))
 else
  (if i < 1223 then
  (if i < 1222 then
  [28, 33, 41, 46]
 else
  [28, 33, 41, 48])
 else
  (if i < 1224 then
  [28, 33, 43, 46]
 else
  [28, 33, 43, 48])))
 else
  (if i < 1228 then
  (if i < 1226 then
  [28, 33, 44, 53]
 else
  (if i < 1227 then
  [28, 33, 46, 53]
 else
  [28, 33, 48, 53]))
 else
  (if i < 1230 then
  (if i < 1229 then
  [28, 34, 38, 41]
 else
  [28, 34, 38, 43])
 else
  (if i < 1231 then
  [28, 34, 39, 52]
 else
  [28, 34, 40, 43])))))))
 else
  (if i < 1288 then
  (if i < 1260 then
  (if i < 1246 then
  (if i < 1239 then
  (if i < 1235 then
  (if i < 1233 then
  [28, 34, 41, 52]
 else
  (if i < 1234 then
  [28, 34, 43, 52]
 else
  [28, 34, 44, 47]))
 else
  (if i < 1237 then
  (if i < 1236 then
  [28, 34, 44, 49]
 else
  [28, 34, 44, 51])
 else
  (if i < 1238 then
  [28, 34, 46, 49]
 else
  [28, 34, 46, 51])))
 else
  (if i < 1242 then
  (if i < 1240 then
  [28, 34, 48, 51]
 else
  (if i < 1241 then
  [28, 35, 39, 44]
 else
  [28, 35, 39, 46]))
 else
  (if i < 1244 then
  (if i < 1243 then
  [28, 35, 39, 48]
 else
  [28, 35, 39, 50])
 else
  (if i < 1245 then
  [28, 35, 41, 44]
 else
  [28, 35, 41, 46]))))
 else
  (if i < 1253 then
  (if i < 1249 then
  (if i < 1247 then
  [28, 35, 41, 48]
 else
  (if i < 1248 then
  [28, 35, 41, 50]
 else
  [28, 35, 43, 46]))
 else
  (if i < 1251 then
  (if i < 1250 then
  [28, 35, 43, 48]
 else
  [28, 35, 43, 50])
 else
  (if i < 1252 then
  [28, 35, 44, 53]
 else
  [28, 35, 46, 53])))
 else
  (if i < 1256 then
  (if i < 1254 then
  [28, 35, 48, 53]
 else
  (if i < 1255 then
  [28, 38, 41, 44]
 else
  [28, 38, 41, 46]))
 else
  (if i < 1258 then
  (if i < 1257 then
  [28, 38, 41, 48]
 else
  [28, 38, 41, 50])
 else
  (if i < 1259 then
  [28, 38, 43, 46]
 else
  [28, 38, 43, 48])))))
 else
  (if i < 1274 then
  (if i < 1267 then
  (if i < 1263 then
  (if i < 1261 then
  [28, 38, 43, 50]
 else
  (if i < 1262 then
  [28, 39, 44, 47]
 else
  [28, 39, 44, 49]))
 else
  (if i < 1265 then
  (if i < 1264 then
  [28, 39, 44, 51]
 else
  [28, 39, 44, 52])
 else
  (if i < 1266 then
  [28, 39, 44, 54]
 else
  [28, 39, 46, 49])))
 else
  (if i < 1270 then
  (if i < 1268 then
  [28, 39, 46, 51]
 else
  (if i < 1269 then
  [28, 39, 46, 52]
 else
  [28, 39, 46, 54]))
 else
  (if i < 1272 then
  (if i < 1271 then
  [28, 39, 48, 51]
 else
  [28, 39, 48, 52])
 else
  (if i < 1273 then
  [28, 39, 48, 54]
 else
  [28, 39, 50, 52]))))
 else
  (if i < 1281 then
  (if i < 1277 then
  (if i < 1275 then
  [28, 39, 50, 54]
 else
  (if i < 1276 then
  [28, 40, 43, 46]
 else
  [28, 40, 43, 48]))
 else
  (if i < 1279 then
  (if i < 1278 then
  [28, 40, 43, 50]
 else
  [28, 41, 44, 47])
 else
  (if i < 1280 then
  [28, 41, 44, 49]
 else
  [28, 41, 44, 51])))
 else
  (if i < 1284 then
  (if i < 1282 then
  [28, 41, 44, 52]
 else
  (if i < 1283 then
  [28, 41, 44, 54]
 else
  [28, 41, 46, 49]))
 else
  (if i < 1286 then
  (if i < 1285 then
  [28, 41, 46, 51]
 else
  [28, 41, 46, 52])
 else
  (if i < 1287 then
  [28, 41, 46, 54]
 else
  [28, 41, 48, 51]))))))
 else
  (if i < 1316 then
  (if i < 1302 then
  (if i < 1295 then
  (if i < 1291 then
  (if i < 1289 then
  [28, 41, 48, 52]
 else
  (if i < 1290 then
  [28, 41, 48, 54]
 else
  [28, 41, 50, 52]))
 else
  (if i < 1293 then
  (if i < 1292 then
  [28, 41, 50, 54]
 else
  [28, 43, 44])
 else
  (if i < 1294 then
  [28, 43, 46, 49]
 else
  [28, 43, 46, 51])))
 else
  (if i < 1298 then
  (if i < 1296 then
  [28, 43, 46, 52]
 else
  (if i < 1297 then
  [28, 43, 46, 54]
 else
  [28, 43, 48, 51]))
 else
  (if i < 1300 then
  (if i < 1299 then
  [28, 43, 48, 52]
 else
  [28, 43, 48, 54])
 else
  (if i < 1301 then
  [28, 43, 50, 52]
 else
  [28, 43, 50, 54]))))
 else
  (if i < 1309 then
  (if i < 1305 then
  (if i < 1303 then
  [28, 44, 47, 53]
 else
  (if i < 1304 then
  [28, 44, 49, 53]
 else
  [28, 44, 51, 53]))
 else
  (if i < 1307 then
  (if i < 1306 then
  [28, 44, 53, 54]
 else
  [28, 46, 49, 53])
 else
  (if i < 1308 then
  [28, 46, 51, 53]
 else
  [28, 46, 53, 54])))
 else
  (if i < 1312 then
  (if i < 1310 then
  [28, 48, 51, 53]
 else
  (if i < 1311 then
  [28, 48, 53, 54]
 else
  [28, 50, 53, 54]))
 else
  (if i < 1314 then
  (if i < 1313 then
  [29, 32, 35, 45]
 else
  [29, 32, 35, 47])
 else
  (if i < 1315 then
  [29, 32, 38, 45]
 else
  [29, 32, 38, 47])))))
 else
  (if i < 1330 then
  (if i < 1323 then
  (if i < 1319 then
  (if i < 1317 then
  [29, 32, 38, 49]
 else
  (if i < 1318 then
  [29, 32, 40, 45]
 else
  [29, 32, 40, 47]))
 else
  (if i < 1321 then
  (if i < 1320 then
  [29, 32, 40, 49]
 else
  [29, 32, 42, 47])
 else
  (if i < 1322 then
  [29, 32, 42, 49]
 else
  [29, 32, 45, 52])))
 else
  (if i < 1326 then
  (if i < 1324 then
  [29, 32, 47, 52]
 else
  (if i < 1325 then
  [29, 32, 49, 52]
 else
  [29, 33, 34, 38]))
 else
  (if i < 1328 then
  (if i < 1327 then
  [29, 33, 34, 40]
 else
  [29, 33, 34, 42])
 else
  (if i < 1329 then
  [29, 33, 34, 52]
 else
  [29, 33, 38, 53]))))
 else
  (if i < 1337 then
  (if i < 1333 then
  (if i < 1331 then
  [29, 33, 39, 40]
 else
  (if i < 1332 then
  [29, 33, 39, 42]
 else
  [29, 33, 40, 53]))
 else
  (if i < 1335 then
  (if i < 1334 then
  [29, 33, 41, 42]
 else
  [29, 33, 42, 53])
 else
  (if i < 1336 then
  [29, 33, 45, 46]
 else
  [29, 33, 45, 48])))
 else
  (if i < 1340 then
  (if i < 1338 then
  [29, 33, 47, 48]
 else
  (if i < 1339 then
  [29, 34, 38, 45]
 else
  [29, 34, 38, 47]))
 else
  (if i < 1342 then
  (if i < 1341 then
  [29, 34, 38, 49]
 else
  [29, 34, 38, 51])
 else
  (if i < 1343 then
  [29, 34, 40, 45]
 else
  [29, 34, 40, 47])))))))))
 else
  (if i < 1568 then
  (if i < 1456 then
  (if i < 1400 then
  (if i < 1372 then
  (if i < 1358 then
  (if i < 1351 then
  (if i < 1347 then
  (if i < 1345 then
  [29, 34, 40, 49]
 else
  (if i < 1346 then
  [29, 34, 40, 51]
 else
  [29, 34, 42, 47]))
 else
  (if i < 1349 then
  (if i < 1348 then
  [29, 34, 42, 49]
 else
  [29, 34, 42, 51])
 else
  (if i < 1350 then
  [29, 34, 45, 52]
 else
  [29, 34, 47, 52])))
 else
  (if i < 1354 then
  (if i < 1352 then
  [29, 34, 49, 52]
 else
  (if i < 1353 then
  [29, 35, 38, 53]
 else
  [29, 35, 39, 40]))
 else
  (if i < 1356 then
  (if i < 1355 then
  [29, 35, 39, 42]
 else
  [29, 35, 40, 53])
 else
  (if i < 1357 then
  [29, 35, 41, 42]
 else
  [29, 35, 42, 53]))))
 else
  (if i < 1365 then
  (if i < 1361 then
  (if i < 1359 then
  [29, 35, 45, 46]
 else
  (if i < 1360 then
  [29, 35, 45, 48]
 else
  [29, 35, 45, 50]))
 else
  (if i < 1363 then
  (if i < 1362 then
  [29, 35, 47, 48]
 else
  [29, 35, 47, 50])
 else
  (if i < 1364 then
  [29, 35, 49, 50]
 else
  [29, 38, 45, 46])))
 else
  (if i < 1368 then
  (if i < 1366 then
  [29, 38, 45, 48]
 else
  (if i < 1367 then
  [29, 38, 45, 50]
 else
  [29, 38, 45, 53]))
 else
  (if i < 1370 then
  (if i < 1369 then
  [29, 38, 45, 55]
 else
  [29, 38, 47, 48])
 else
  (if i < 1371 then
  [29, 38, 47, 50]
 else
  [29, 38, 47, 53])))))
 else
  (if i < 1386 then
  (if i < 1379 then
  (if i < 1375 then
  (if i < 1373 then
  [29, 38, 47, 55]
 else
  (if i < 1374 then
  [29, 38, 49, 50]
 else
  [29, 38, 49, 53]))
 else
  (if i < 1377 then
  (if i < 1376 then
  [29, 38, 49, 55]
 else
  [29, 38, 51, 53])
 else
  (if i < 1378 then
  [29, 38, 51, 55]
 else
  [29, 39, 40, 45])))
 else
  (if i < 1382 then
  (if i < 1380 then
  [29, 39, 40, 47]
 else
  (if i < 1381 then
  [29, 39, 40, 49]
 else
  [29, 39, 40, 51]))
 else
  (if i < 1384 then
  (if i < 1383 then
  [29, 39, 42, 47]
 else
  [29, 39, 42, 49])
 else
  (if i < 1385 then
  [29, 39, 42, 51]
 else
  [29, 40, 45, 46]))))
 else
  (if i < 1393 then
  (if i < 1389 then
  (if i < 1387 then
  [29, 40, 45, 48]
 else
  (if i < 1388 then
  [29, 40, 45, 50]
 else
  [29, 40, 45, 53]))
 else
  (if i < 1391 then
  (if i < 1390 then
  [29, 40, 45, 55]
 else
  [29, 40, 47, 48])
 else
  (if i < 1392 then
  [29, 40, 47, 50]
 else
  [29, 40, 47, 53])))
 else
  (if i < 1396 then
  (if i < 1394 then
  [29, 40, 47, 55]
 else
  (if i < 1395 then
  [29, 40, 49, 50]
 else
  [29, 40, 49, 53]))
 else
  (if i < 1398 then
  (if i < 1397 then
  [29, 40, 49, 55]
 else
  [29, 40, 51, 53])
 else
  (if i < 1399 then
  [29, 40, 51, 55]
 else
  [29, 41, 42, 47]))))))
 else
  (if i < 1428 then
  (if i < 1414 then
  (if i < 1407 then
  (if i < 1403 then
  (if i < 1401 then
  [29, 41, 42, 49]
 else
  (if i < 1402 then
  [29, 41, 42, 51]
 else
  [29, 42, 45]))
 else
  (if i < 1405 then
  (if i < 1404 then
  [29, 42, 47, 48]
 else
  [29, 42, 47, 50])
 else
  (if i < 1406 then
  [29, 42, 47, 53]
 else
  [29, 42, 47, 55])))
 else
  (if i < 1410 then
  (if i < 1408 then
  [29, 42, 49, 50]
 else
  (if i < 1409 then
  [29, 42, 49, 53]
 else
  [29, 42, 49, 55]))
 else
  (if i < 1412 then
  (if i < 1411 then
  [29, 42, 51, 53]
 else
  [29, 42, 51, 55])
 else
  (if i < 1413 then
  [29, 45, 46, 52]
 else
  [29, 45, 48, 52]))))
 else
  (if i < 1421 then
  (if i < 1417 then
  (if i < 1415 then
  [29, 45, 50, 52]
 else
  (if i < 1416 then
  [29, 45, 52, 55]
 else
  [29, 47, 48, 52]))
 else
  (if i < 1419 then
  (if i < 1418 then
  [29, 47, 50, 52]
 else
  [29, 47, 52, 55])
 else
  (if i < 1420 then
  [29, 49, 50, 52]
 else
  [29, 49, 52, 55])))
 else
  (if i < 1424 then
  (if i < 1422 then
  [29, 51, 52, 55]
 else
  (if i < 1423 then
  [32, 35, 38, 53]
 else
  [32, 35, 39, 40]))
 else
  (if i < 1426 then
  (if i < 1425 then
  [32, 35, 39, 42]
 else
  [32, 35, 39, 45])
 else
  (if i < 1427 then
  [32, 35, 39, 47]
 else
  [32, 35, 39, 55])))))
 else
  (if i < 1442 then
  (if i < 1435 then
  (if i < 1431 then
  (if i < 1429 then
  [32, 35, 40, 53]
 else
  (if i < 1430 then
  [32, 35, 41, 42]
 else
  [32, 35, 41, 45]))
 else
  (if i < 1433 then
  (if i < 1432 then
  [32, 35, 41, 47]
 else
  [32, 35, 41, 55])
 else
  (if i < 1434 then
  [32, 35, 42, 53]
 else
  [32, 35, 43, 45])))
 else
  (if i < 1438 then
  (if i < 1436 then
  [32, 35, 43, 47]
 else
  (if i < 1437 then
  [32, 35, 43, 55]
 else
  [32, 35, 44, 47]))
 else
  (if i < 1440 then
  (if i < 1439 then
  [32, 35, 45, 51]
 else
  [32, 35, 45, 53])
 else
  (if i < 1441 then
  [32, 35, 45, 54]
 else
  [32, 35, 47, 51]))))
 else
  (if i < 1449 then
  (if i < 1445 then
  (if i < 1443 then
  [32, 35, 47, 53]
 else
  (if i < 1444 then
  [32, 35, 47, 54]
 else
  [32, 35, 49]))
 else
  (if i < 1447 then
  (if i < 1446 then
  [32, 35, 51, 55]
 else
  [32, 35, 53, 55])
 else
  (if i < 1448 then
  [32, 38, 41, 45]
 else
  [32, 38, 41, 47])))
 else
  (if i < 1452 then
  (if i < 1450 then
  [32, 38, 41, 49]
 else
  (if i < 1451 then
  [32, 38, 43, 45]
 else
  [32, 38, 43, 47]))
 else
  (if i < 1454 then
  (if i < 1453 then
  [32, 38, 43, 49]
 else
  [32, 38, 44, 47])
 else
  (if i < 1455 then
  [32, 38, 44, 49]
 else
  [32, 38, 45, 54])))))))
 else
  (if i < 1512 then
  (if i < 1484 then
  (if i < 1470 then
  (if i < 1463 then
  (if i < 1459 then
  (if i < 1457 then
  [32, 38, 46, 49]
 else
  (if i < 1458 then
  [32, 38, 47, 54]
 else
  [32, 38, 49, 54]))
 else
  (if i < 1461 then
  (if i < 1460 then
  [32, 39, 45, 52]
 else
  [32, 39, 47, 52])
 else
  (if i < 1462 then
  [32, 39, 49, 52]
 else
  [32, 40, 43, 45])))
 else
  (if i < 1466 then
  (if i < 1464 then
  [32, 40, 43, 47]
 else
  (if i < 1465 then
  [32, 40, 43, 49]
 else
  [32, 40, 44, 47]))
 else
  (if i < 1468 then
  (if i < 1467 then
  [32, 40, 44, 49]
 else
  [32, 40, 45, 54])
 else
  (if i < 1469 then
  [32, 40, 46, 49]
 else
  [32, 40, 47, 54]))))
 else
  (if i < 1477 then
  (if i < 1473 then
  (if i < 1471 then
  [32, 40, 49, 54]
 else
  (if i < 1472 then
  [32, 41, 45, 52]
 else
  [32, 41, 47, 52]))
 else
  (if i < 1475 then
  (if i < 1474 then
  [32, 41, 49, 52]
 else
  [32, 42, 44, 47])
 else
  (if i < 1476 then
  [32, 42, 44, 49]
 else
  [32, 42, 45, 54])))
 else
  (if i < 1480 then
  (if i < 1478 then
  [32, 42, 46, 49]
 else
  (if i < 1479 then
  [32, 42, 47, 54]
 else
  [32, 42, 49, 54]))
 else
  (if i < 1482 then
  (if i < 1481 then
  [32, 43, 45, 52]
 else
  [32, 43, 47, 52])
 else
  (if i < 1483 then
  [32, 43, 49, 52]
 else
  [32, 44, 47, 52])))))
 else
  (if i < 1498 then
  (if i < 1491 then
  (if i < 1487 then
  (if i < 1485 then
  [32, 44, 49, 52]
 else
  (if i < 1486 then
  [32, 45, 51, 52]
 else
  [32, 45, 52, 54]))
 else
  (if i < 1489 then
  (if i < 1488 then
  [32, 46, 49, 52]
 else
  [32, 47, 51, 52])
 else
  (if i < 1490 then
  [32, 47, 52, 54]
 else
  [32, 49, 51, 52])))
 else
  (if i < 1494 then
  (if i < 1492 then
  [32, 49, 52, 54]
 else
  (if i < 1493 then
  [32, 51, 52, 55]
 else
  [33, 34, 38, 41]))
 else
  (if i < 1496 then
  (if i < 1495 then
  [33, 34, 38, 43]
 else
  [33, 34, 38, 44])
 else
  (if i < 1497 then
  [33, 34, 38, 46]
 else
  [33, 34, 38, 54]))))
 else
  (if i < 1505 then
  (if i < 1501 then
  (if i < 1499 then
  [33, 34, 39, 52]
 else
  (if i < 1500 then
  [33, 34, 40, 43]
 else
  [33, 34, 40, 44]))
 else
  (if i < 1503 then
  (if i < 1502 then
  [33, 34, 40, 46]
 else
  [33, 34, 40, 54])
 else
  (if i < 1504 then
  [33, 34, 41, 52]
 else
  [33, 34, 42, 44])))
 else
  (if i < 1508 then
  (if i < 1506 then
  [33, 34, 42, 46]
 else
  (if i < 1507 then
  [33, 34, 42, 54]
 else
  [33, 34, 43, 52]))
 else
  (if i < 1510 then
  (if i < 1509 then
  [33, 34, 44, 50]
 else
  [33, 34, 44, 52])
 else
  (if i < 1511 then
  [33, 34, 44, 55]
 else
  [33, 34, 45, 46]))))))
 else
  (if i < 1540 then
  (if i < 1526 then
  (if i < 1519 then
  (if i < 1515 then
  (if i < 1513 then
  [33, 34, 46, 50]
 else
  (if i < 1514 then
  [33, 34, 46, 52]
 else
  [33, 34, 46, 55]))
 else
  (if i < 1517 then
  (if i < 1516 then
  [33, 34, 48]
 else
  [33, 34, 50, 54])
 else
  (if i < 1518 then
  [33, 34, 52, 54]
 else
  [33, 38, 44, 53])))
 else
  (if i < 1522 then
  (if i < 1520 then
  [33, 38, 46, 53]
 else
  (if i < 1521 then
  [33, 38, 48, 53]
 else
  [33, 39, 40, 44]))
 else
  (if i < 1524 then
  (if i < 1523 then
  [33, 39, 40, 46]
 else
  [33, 39, 40, 48])
 else
  (if i < 1525 then
  [33, 39, 42, 44]
 else
  [33, 39, 42, 46]))))
 else
  (if i < 1533 then
  (if i < 1529 then
  (if i < 1527 then
  [33, 39, 42, 48]
 else
  (if i < 1528 then
  [33, 39, 44, 55]
 else
  [33, 39, 45, 46]))
 else
  (if i < 1531 then
  (if i < 1530 then
  [33, 39, 45, 48]
 else
  [33, 39, 46, 55])
 else
  (if i < 1532 then
  [33, 39, 47, 48]
 else
  [33, 39, 48, 55])))
 else
  (if i < 1536 then
  (if i < 1534 then
  [33, 40, 44, 53]
 else
  (if i < 1535 then
  [33, 40, 46, 53]
 else
  [33, 40, 48, 53]))
 else
  (if i < 1538 then
  (if i < 1537 then
  [33, 41, 42, 44]
 else
  [33, 41, 42, 46])
 else
  (if i < 1539 then
  [33, 41, 42, 48]
 else
  [33, 41, 44, 55])))))
 else
  (if i < 1554 then
  (if i < 1547 then
  (if i < 1543 then
  (if i < 1541 then
  [33, 41, 45, 46]
 else
  (if i < 1542 then
  [33, 41, 45, 48]
 else
  [33, 41, 46, 55]))
 else
  (if i < 1545 then
  (if i < 1544 then
  [33, 41, 47, 48]
 else
  [33, 41, 48, 55])
 else
  (if i < 1546 then
  [33, 42, 44, 53]
 else
  [33, 42, 46, 53])))
 else
  (if i < 1550 then
  (if i < 1548 then
  [33, 42, 48, 53]
 else
  (if i < 1549 then
  [33, 43, 44, 55]
 else
  [33, 43, 45, 46]))
 else
  (if i < 1552 then
  (if i < 1551 then
  [33, 43, 45, 48]
 else
  [33, 43, 46, 55])
 else
  (if i < 1553 then
  [33, 43, 47, 48]
 else
  [33, 43, 48, 55]))))
 else
  (if i < 1561 then
  (if i < 1557 then
  (if i < 1555 then
  [33, 44, 50, 53]
 else
  (if i < 1556 then
  [33, 44, 53, 55]
 else
  [33, 45, 46, 53]))
 else
  (if i < 1559 then
  (if i < 1558 then
  [33, 45, 48, 53]
 else
  [33, 46, 50, 53])
 else
  (if i < 1560 then
  [33, 46, 53, 55]
 else
  [33, 47, 48, 53])))
 else
  (if i < 1564 then
  (if i < 1562 then
  [33, 48, 50, 53]
 else
  (if i < 1563 then
  [33, 48, 53, 55]
 else
  [33, 50, 53, 54]))
 else
  (if i < 1566 then
  (if i < 1565 then
  [34, 38, 41, 45]
 else
  [34, 38, 41, 47])
 else
  (if i < 1567 then
  [34, 38, 41, 49]
 else
  [34, 38, 41, 51]))))))))
 else
  (if i < 1680 then
  (if i < 1624 then
  (if i < 1596 then
  (if i < 1582 then
  (if i < 1575 then
  (if i < 1571 then
  (if i < 1569 then
  [34, 38, 43, 45]
 else
  (if i < 1570 then
  [34, 38, 43, 47]
 else
  [34, 38, 43, 49]))
 else
  (if i < 1573 then
  (if i < 1572 then
  [34, 38, 43, 51]
 else
  [34, 38, 44, 47])
 else
  (if i < 1574 then
  [34, 38, 44, 49]
 else
  [34, 38, 44, 51])))
 else
  (if i < 1578 then
  (if i < 1576 then
  [34, 38, 45, 54]
 else
  (if i < 1577 then
  [34, 38, 46, 49]
 else
  [34, 38, 46, 51]))
 else
  (if i < 1580 then
  (if i < 1579 then
  [34, 38, 47, 54]
 else
  [34, 38, 48, 51])
 else
  (if i < 1581 then
  [34, 38, 49, 54]
 else
  [34, 38, 51, 54]))))
 else
  (if i < 1589 then
  (if i < 1585 then
  (if i < 1583 then
  [34, 39, 45, 52]
 else
  (if i < 1584 then
  [34, 39, 47, 52]
 else
  [34, 39, 49, 52]))
 else
  (if i < 1587 then
  (if i < 1586 then
  [34, 40, 43, 45]
 else
  [34, 40, 43, 47])
 else
  (if i < 1588 then
  [34, 40, 43, 49]
 else
  [34, 40, 43, 51])))
 else
  (if i < 1592 then
  (if i < 1590 then
  [34, 40, 44, 47]
 else
  (if i < 1591 then
  [34, 40, 44, 49]
 else
  [34, 40, 44, 51]))
 else
  (if i < 1594 then
  (if i < 1593 then
  [34, 40, 45, 54]
 else
  [34, 40, 46, 49])
 else
  (if i < 1595 then
  [34, 40, 46, 51]
 else
  [34, 40, 47, 54])))))
 else
  (if i < 1610 then
  (if i < 1603 then
  (if i < 1599 then
  (if i < 1597 then
  [34, 40, 48, 51]
 else
  (if i < 1598 then
  [34, 40, 49, 54]
 else
  [34, 40, 51, 54]))
 else
  (if i < 1601 then
  (if i < 1600 then
  [34, 41, 45, 52]
 else
  [34, 41, 47, 52])
 else
  (if i < 1602 then
  [34, 41, 49, 52]
 else
  [34, 42, 44, 47])))
 else
  (if i < 1606 then
  (if i < 1604 then
  [34, 42, 44, 49]
 else
  (if i < 1605 then
  [34, 42, 44, 51]
 else
  [34, 42, 45, 54]))
 else
  (if i < 1608 then
  (if i < 1607 then
  [34, 42, 46, 49]
 else
  [34, 42, 46, 51])
 else
  (if i < 1609 then
  [34, 42, 47, 54]
 else
  [34, 42, 48, 51]))))
 else
  (if i < 1617 then
  (if i < 1613 then
  (if i < 1611 then
  [34, 42, 49, 54]
 else
  (if i < 1612 then
  [34, 42, 51, 54]
 else
  [34, 43, 45, 52]))
 else
  (if i < 1615 then
  (if i < 1614 then
  [34, 43, 47, 52]
 else
  [34, 43, 49, 52])
 else
  (if i < 1616 then
  [34, 44, 47, 52]
 else
  [34, 44, 49, 52])))
 else
  (if i < 1620 then
  (if i < 1618 then
  [34, 45, 52, 54]
 else
  (if i < 1619 then
  [34, 46, 49, 52]
 else
  [34, 47, 52, 54]))
 else
  (if i < 1622 then
  (if i < 1621 then
  [34, 49, 52, 54]
 else
  [34, 51, 52])
 else
  (if i < 1623 then
  [35, 38, 44, 53]
 else
  [35, 38, 46, 53]))))))
 else
  (if i < 1652 then
  (if i < 1638 then
  (if i < 1631 then
  (if i < 1627 then
  (if i < 1625 then
  [35, 38, 48, 53]
 else
  (if i < 1626 then
  [35, 39, 40, 44]
 else
  [35, 39, 40, 46]))
 else
  (if i < 1629 then
  (if i < 1628 then
  [35, 39, 40, 48]
 else
  [35, 39, 40, 50])
 else
  (if i < 1630 then
  [35, 39, 42, 44]
 else
  [35, 39, 42, 46])))
 else
  (if i < 1634 then
  (if i < 1632 then
  [35, 39, 42, 48]
 else
  (if i < 1633 then
  [35, 39, 42, 50]
 else
  [35, 39, 44, 55]))
 else
  (if i < 1636 then
  (if i < 1635 then
  [35, 39, 45, 46]
 else
  [35, 39, 45, 48])
 else
  (if i < 1637 then
  [35, 39, 45, 50]
 else
  [35, 39, 46, 55]))))
 else
  (if i < 1645 then
  (if i < 1641 then
  (if i < 1639 then
  [35, 39, 47, 48]
 else
  (if i < 1640 then
  [35, 39, 47, 50]
 else
  [35, 39, 48, 55]))
 else
  (if i < 1643 then
  (if i < 1642 then
  [35, 39, 49, 50]
 else
  [35, 39, 50, 55])
 else
  (if i < 1644 then
  [35, 40, 44, 53]
 else
  [35, 40, 46, 53])))
 else
  (if i < 1648 then
  (if i < 1646 then
  [35, 40, 48, 53]
 else
  (if i < 1647 then
  [35, 41, 42, 44]
 else
  [35, 41, 42, 46]))
 else
  (if i < 1650 then
  (if i < 1649 then
  [35, 41, 42, 48]
 else
  [35, 41, 42, 50])
 else
  (if i < 1651 then
  [35, 41, 44, 55]
 else
  [35, 41, 45, 46])))))
 else
  (if i < 1666 then
  (if i < 1659 then
  (if i < 1655 then
  (if i < 1653 then
  [35, 41, 45, 48]
 else
  (if i < 1654 then
  [35, 41, 45, 50]
 else
  [35, 41, 46, 55]))
 else
  (if i < 1657 then
  (if i < 1656 then
  [35, 41, 47, 48]
 else
  [35, 41, 47, 50])
 else
  (if i < 1658 then
  [35, 41, 48, 55]
 else
  [35, 41, 49, 50])))
 else
  (if i < 1662 then
  (if i < 1660 then
  [35, 41, 50, 55]
 else
  (if i < 1661 then
  [35, 42, 44, 53]
 else
  [35, 42, 46, 53]))
 else
  (if i < 1664 then
  (if i < 1663 then
  [35, 42, 48, 53]
 else
  [35, 43, 44, 55])
 else
  (if i < 1665 then
  [35, 43, 45, 46]
 else
  [35, 43, 45, 48]))))
 else
  (if i < 1673 then
  (if i < 1669 then
  (if i < 1667 then
  [35, 43, 45, 50]
 else
  (if i < 1668 then
  [35, 43, 46, 55]
 else
  [35, 43, 47, 48]))
 else
  (if i < 1671 then
  (if i < 1670 then
  [35, 43, 47, 50]
 else
  [35, 43, 48, 55])
 else
  (if i < 1672 then
  [35, 43, 49, 50]
 else
  [35, 43, 50, 55])))
 else
  (if i < 1676 then
  (if i < 1674 then
  [35, 44, 53, 55]
 else
  (if i < 1675 then
  [35, 45, 46, 53]
 else
  [35, 45, 48, 53]))
 else
  (if i < 1678 then
  (if i < 1677 then
  [35, 46, 53, 55]
 else
  [35, 47, 48, 53])
 else
  (if i < 1679 then
  [35, 48, 53, 55]
 else
  [35, 50, 53])))))))
 else
  (if i < 1736 then
  (if i < 1708 then
  (if i < 1694 then
  (if i < 1687 then
  (if i < 1683 then
  (if i < 1681 then
  [38, 41, 42]
 else
  (if i < 1682 then
  [38, 41, 45, 46]
 else
  [38, 41, 45, 48]))
 else
  (if i < 1685 then
  (if i < 1684 then
  [38, 41, 45, 50]
 else
  [38, 41, 47, 48])
 else
  (if i < 1686 then
  [38, 41, 47, 50]
 else
  [38, 41, 49, 50])))
 else
  (if i < 1690 then
  (if i < 1688 then
  [38, 41, 53]
 else
  (if i < 1689 then
  [38, 41, 55]
 else
  [38, 43, 45, 46]))
 else
  (if i < 1692 then
  (if i < 1691 then
  [38, 43, 45, 48]
 else
  [38, 43, 45, 50])
 else
  (if i < 1693 then
  [38, 43, 47, 48]
 else
  [38, 43, 47, 50]))))
 else
  (if i < 1701 then
  (if i < 1697 then
  (if i < 1695 then
  [38, 43, 49, 50]
 else
  (if i < 1696 then
  [38, 43, 53]
 else
  [38, 43, 55]))
 else
  (if i < 1699 then
  (if i < 1698 then
  [38, 44, 47, 53]
 else
  [38, 44, 49, 53])
 else
  (if i < 1700 then
  [38, 44, 51, 53]
 else
  [38, 46, 49, 53])))
 else
  (if i < 1704 then
  (if i < 1702 then
  [38, 46, 51, 53]
 else
  (if i < 1703 then
  [38, 48, 51, 53]
 else
  [38, 53, 54]))
 else
  (if i < 1706 then
  (if i < 1705 then
  [39, 40, 43]
 else
  [39, 40, 44, 47])
 else
  (if i < 1707 then
  [39, 40, 44, 49]
 else
  [39, 40, 44, 51])))))
 else
  (if i < 1722 then
  (if i < 1715 then
  (if i < 1711 then
  (if i < 1709 then
  [39, 40, 46, 49]
 else
  (if i < 1710 then
  [39, 40, 46, 51]
 else
  [39, 40, 48, 51]))
 else
  (if i < 1713 then
  (if i < 1712 then
  [39, 40, 52]
 else
  [39, 40, 54])
 else
  (if i < 1714 then
  [39, 42, 44, 47]
 else
  [39, 42, 44, 49])))
 else
  (if i < 1718 then
  (if i < 1716 then
  [39, 42, 44, 51]
 else
  (if i < 1717 then
  [39, 42, 46, 49]
 else
  [39, 42, 46, 51]))
 else
  (if i < 1720 then
  (if i < 1719 then
  [39, 42, 48, 51]
 else
  [39, 42, 52])
 else
  (if i < 1721 then
  [39, 42, 54]
 else
  [39, 45, 46, 52]))))
 else
  (if i < 1729 then
  (if i < 1725 then
  (if i < 1723 then
  [39, 45, 48, 52]
 else
  (if i < 1724 then
  [39, 45, 50, 52]
 else
  [39, 47, 48, 52]))
 else
  (if i < 1727 then
  (if i < 1726 then
  [39, 47, 50, 52]
 else
  [39, 49, 50, 52])
 else
  (if i < 1728 then
  [39, 52, 55]
 else
  [40, 43, 45, 46])))
 else
  (if i < 1732 then
  (if i < 1730 then
  [40, 43, 45, 48]
 else
  (if i < 1731 then
  [40, 43, 45, 50]
 else
  [40, 43, 47, 48]))
 else
  (if i < 1734 then
  (if i < 1733 then
  [40, 43, 47, 50]
 else
  [40, 43, 49, 50])
 else
  (if i < 1735 then
  [40, 43, 53]
 else
  [40, 43, 55]))))))
 else
  (if i < 1764 then
  (if i < 1750 then
  (if i < 1743 then
  (if i < 1739 then
  (if i < 1737 then
  [40, 44, 47, 53]
 else
  (if i < 1738 then
  [40, 44, 49, 53]
 else
  [40, 44, 51, 53]))
 else
  (if i < 1741 then
  (if i < 1740 then
  [40, 46, 49, 53]
 else
  [40, 46, 51, 53])
 else
  (if i < 1742 then
  [40, 48, 51, 53]
 else
  [40, 53, 54])))
 else
  (if i < 1746 then
  (if i < 1744 then
  [41, 42, 44, 47]
 else
  (if i < 1745 then
  [41, 42, 44, 49]
 else
  [41, 42, 44, 51]))
 else
  (if i < 1748 then
  (if i < 1747 then
  [41, 42, 46, 49]
 else
  [41, 42, 46, 51])
 else
  (if i < 1749 then
  [41, 42, 48, 51]
 else
  [41, 42, 52]))))
 else
  (if i < 1757 then
  (if i < 1753 then
  (if i < 1751 then
  [41, 42, 54]
 else
  (if i < 1752 then
  [41, 45, 46, 52]
 else
  [41, 45, 48, 52]))
 else
  (if i < 1755 then
  (if i < 1754 then
  [41, 45, 50, 52]
 else
  [41, 47, 48, 52])
 else
  (if i < 1756 then
  [41, 47, 50, 52]
 else
  [41, 49, 50, 52])))
 else
  (if i < 1760 then
  (if i < 1758 then
  [41, 52, 55]
 else
  (if i < 1759 then
  [42, 44, 47, 53]
 else
  [42, 44, 49, 53]))
 else
  (if i < 1762 then
  (if i < 1761 then
  [42, 44, 51, 53]
 else
  [42, 46, 49, 53])
 else
  (if i < 1763 then
  [42, 46, 51, 53]
 else
  [42, 48, 51, 53])))))
 else
  (if i < 1778 then
  (if i < 1771 then
  (if i < 1767 then
  (if i < 1765 then
  [42, 53, 54]
 else
  (if i < 1766 then
  [43, 45, 46, 52]
 else
  [43, 45, 48, 52]))
 else
  (if i < 1769 then
  (if i < 1768 then
  [43, 45, 50, 52]
 else
  [43, 47, 48, 52])
 else
  (if i < 1770 then
  [43, 47, 50, 52]
 else
  [43, 49, 50, 52])))
 else
  (if i < 1774 then
  (if i < 1772 then
  [43, 52, 55]
 else
  (if i < 1773 then
  [44, 47, 48]
 else
  [44, 47, 50]))
 else
  (if i < 1776 then
  (if i < 1775 then
  [44, 47, 55]
 else
  [44, 49, 50])
 else
  (if i < 1777 then
  [44, 49, 55]
 else
  [44, 51, 55]))))
 else
  (if i < 1785 then
  (if i < 1781 then
  (if i < 1779 then
  [45, 46, 49]
 else
  (if i < 1780 then
  [45, 46, 51]
 else
  [45, 46, 54]))
 else
  (if i < 1783 then
  (if i < 1782 then
  [45, 48, 51]
 else
  [45, 48, 54])
 else
  (if i < 1784 then
  [45, 50, 54]
 else
  [46, 49, 50])))
 else
  (if i < 1788 then
  (if i < 1786 then
  [46, 49, 55]
 else
  (if i < 1787 then
  [46, 51, 55]
 else
  [47, 48, 51]))
 else
  (if i < 1790 then
  (if i < 1789 then
  [47, 48, 54]
 else
  [47, 50, 54])
 else
  (if i < 1791 then
  [48, 51, 55]
 else
  [49, 50, 54])))))))))))

set_option maxRecDepth 14000 in
def col (i : ℕ) : ℕ := (if i < 30 then
  (if i < 15 then
  (if i < 7 then
  (if i < 3 then
  (if i < 1 then
  0x0
 else
  (if i < 2 then
  0x3
 else
  0x80000000000000000000004))
 else
  (if i < 5 then
  (if i < 4 then
  0xfffff810206040c081818181818180000000000000200000000000000000000000000800000000000000001000000000040000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000800000000002000880020080440004000440c110300100000060080000030000080000000020000000000200000401010000008000004101000000080000080000004200000080000080000010840000001004000104010114000000004004041002201400000000400404100220120000000802000082008088
 else
  0x7efdf9fbf3f7e7e7e7e7e7e7fffffffffffffdffffffffffffffffffffffffff7ffffffffffffffffeffffffffffbffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffffdfff77ffdff7fbbfffbfffbbf3eefcffeffffff9ff7fffffcfffff7ffffffffdffffffffffdfffffbfefeffffff7fffffbefefffffff7fffff7ffffffbdffffff7fffff7fffffef7bffffffeffbfffefbfefeebffffffffbffbfbeffddfebffffffffbffbfbeffddfe5fffffff7fdffff7dff7f70)
 else
  (if i < 6 then
  0x1
 else
  0x0)))
 else
  (if i < 11 then
  (if i < 9 then
  (if i < 8 then
  0x0
 else
  0x2)
 else
  (if i < 10 then
  0x7fffffffffffffffffffffc
 else
  0xffffffffffffffffffffff80000000000000000000000))
 else
  (if i < 13 then
  (if i < 12 then
  0xffffffffffffffffffffff000000000000000000000000000000000000000000004
 else
  0xffffffffffffffffffffff0000000000000000000000000000000000000000000080000000000000000000000)
 else
  (if i < 14 then
  0xfffffffffffffffffffff0000000000000000000fff00000000000000000001ff00000000000000000001ff00000000000000000007ff8
 else
  0xfffffffffffffffffffff00000000000000000000000000000000000001ff00000000000000000001ffe0000000000000000001ffe0000000000000000000ff8000))))
 else
  (if i < 22 then
  (if i < 18 then
  (if i < 16 then
  0x3ffffffffffffffff00000000000000000ffff0000000000000000000030000000000000fffe010000000000000000000600000000000000000000060000000000000000007fff008000
 else
  (if i < 17 then
  0xffffffffffffffffc000000000000000000000000000000003000000000000000000003fffc00000000000030000000000000000000003fff8000010000000000003fff80000100000000000018000000000
 else
  0x7fffffffff0000000000000fffc0000000000000003000000000000007fd00010000000000000001c000000000000003fc00000e000000000000001c000800000000000000001c00080000000000000001fe0000070000))
 else
  (if i < 20 then
  (if i < 19 then
  0x3fffffffff800000000000000000000030000000000000000fffc00000000000003800000000000000000003fe000050000000001c000002000000000000001fe000000000e0000000001fe000000000e0000000000e000001000000
 else
  0x7ffffffffc000000003800000003f000000000000c00040000000007ff00010000000000000000000000000000000fffc0e40008000000007e01c00040000100000001fe00000000000000000001fe000000000000000000003f00e0002000008)
 else
  (if i < 21 then
  0xfffffffff80000000000000000fc00000001c00000000007ff1000000000000180000040000000000fffc81c00020000000000000000000000000007f800000000000000000007e000e00010002000000007e000e00010002000000003fc00000000000000
 else
  0x3ffff00000001f800000000000000000000000000000000000000010000000000003e000000000000000ff00040000000000000007f00000000070000000008000000380000e00000f800000000000000000000f80000000000000000000000040000001c000070)))
 else
  (if i < 26 then
  (if i < 24 then
  (if i < 23 then
  0xffffc000000000000000000000fc000000000000000000000000000f8000000000000000000100000000007f000000000001c0000007f800004000000000000f8000000000000000000000000200000e001c00000000000200000e001c00000007c0000000000000000
 else
  0xffff001fc0000000001fe00000003f04000000f018000000203000000030000c000c000000000000000000007f830000190670000000000000000000000000000070000e0240000320000000700000300030800000000070000030003080000000003800070120000190000)
 else
  (if i < 25 then
  0xffff000000000007f00007e00080003fc00000000100c0000003cc0000000000000000000000000c1800000c00000000000000000000000007f80030018328000300038000000c000c2000000003800e004200000000320003800e004200000000320001c000000600061000000
 else
  0x1ff000f00070020c038000000e0000001c000000007fe0000000004c4c00001ffc0002000100000000408000000000380000000601880000000780878000000000080000d8000301490040c4000000480020000000000000000048002000000000000000006c000180a48020620000))
 else
  (if i < 28 then
  (if i < 27 then
  0x3fe000070007801c00040300038000000000007000008003308001ff80000000000100004000000007ff000020010003c00800f0000000002000380000000060c400000001010000200000000000000183030009400102000c400183030009400102000c400080800010000000000000
 else
  0xffffc020000830000020000000000400001003ec0190000180100200000014150003e0040000200000001800ce004000807c183000000022a0004000c000001c0080000000000e000000000000000000001fb838005c0004000200001fb838005c0004000200000700000000000000000000)
 else
  (if i < 29 then
  0x3ffff0000000010000009800000080000f9b200000400000080000005540002004300000c0003380400008003e0010000000021800001c00008000000001f18030000000151001000f0c7381003200100000100e000000000000000000000e00000000000000000000078639c0801900080000080
 else
  0x7ffc03ff0000000001f0000001c01000000f00000e20000000000000000000000000000000000000000000000004080012008000000000000000000000008020400000240100000021000000000000000208000221020048008000080004000102004800800008000400000000000000000104000110)))))
 else
  (if i < 45 then
  (if i < 37 then
  (if i < 33 then
  (if i < 31 then
  0xfff8000000000ffc000000001f00000007004000000000078001c010000000000000000000000140000480800000000000000000000028000024000100000010400000000000000000040011000482000000400000400000000000000102008400000000000000010200840008800241000000200000200
 else
  (if i < 32 then
  0x7ffffffffffffffffffffffffffffff001800000000000000002000070020020180030000070400c00000000000000000000000000001c0000000000000000000024010000038000000000000000030000000000480200000002013000000000000010000040000090010000300018000000009001000030001800009800000000000008000020
 else
  0x3ffffffffffffffffffffffffffffff8000000000000000000000000000000000000c00000000000000700200006000800801040000018000e0020000000000000000000000000000901000000004180000000000000000048000200000000820c000000000000000a0000000904000000a00000a01060000000000004000800106000000000000400080000000482000000500000500))
 else
  (if i < 35 then
  (if i < 34 then
  0xfffffffffffffffffffffffffffc000000000000000000000fffffffff8000000000000000000000000000000002800000000000004004030090040c40200052000092801000000000000000000000000000000000000000000000000000000000000401c0000000000000000000000c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0x3fffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffff00000140000000000002090040030800101900400000002a00124040000000000000000000000000000000000000000000000000000000000c00310000000000040038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
 else
  (if i < 36 then
  0x1c000000003fc000000f22000083c4000000012503e000000007fe00000000000380007fe000000000001e0000000e00000000000000000000000000000040009021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0x3800000000000001fef2040000f020000207a0000000000024808000000e0000ffc00000000000038000000001ff800000000001e040041000420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
 else
  (if i < 41 then
  (if i < 39 then
  (if i < 38 then
  0x1fffffffffffffffffc000000000000000000000001fff0000000000000000000000007ffc0000000000000000007ff00000000380000000000000000003fe00000000700000000000000000200008100400000000000002440000002400801801801aaa00000000000000200400223000000000000000000000040810000042a800000000202000000002a0010840416a0005440300015000020000000000000000000002000000000000000000000020b50002a2018000a80000
 else
  0xfffffffffffffffffe000000000000000000000000000000000000003ffe000000000000000000000000fff80000000000000000000ff80000000001c00000000000000001ffc00000000038000000000000000000010008008800000000000089000000010022000000000003002006b2a0000000000000000000020010002200030002200000000054004210108010000042801400002000000000000000000000008d505400004000600150008d50540000400060015010000000000000000000000)
 else
  (if i < 40 then
  0x3ffffffffffffff000000000003fffffe00000000000000000000000000000000000fffc01e000000000000000000000fff001800000000000000007ff03800000000060000000000000003fe00c000000003c800000000400000000000000000000000000008070000000000000002800000000000000000000000000000000002001c000001c000000000000000000000038008e000000003800000000000000000008000000000004600000060000c000600004600000060000c0006000000000000004000000000000
 else
  0xffffffffffffffc00000000000000000000000000000000000000000007fffffc00000000000000fff0000000003000000000000003fff000000003c00000000000ff80000003000000780800000000001ffc000000e000000c000000000000001000000000000000000000000000000000401c00000000000000050000000008001c00001c000000000000000000000083800000003800000000000000000000000000e0004060001800000300000300000000000000800000000000000000000080000000002030000c000001800001800))
 else
  (if i < 43 then
  (if i < 42 then
  0xffc0003fc070000000000000000000000000000000000040040000000000000007000000000800040000040000000000000002000000808000000008000004000000000000040000002000e8000000010000000000000000000080001000080000000000008000100008000074000000008000000000000
 else
  0x7fe00000ff01c000000000000000000000801000000000000000380000000000000000000000000002000000200040000004000000000000000400000008008200000000080000100000000002000000400000400e100000000010000000000e10000000001000000000000000010000002000002000)
 else
  (if i < 44 then
  0xffffff00000000000001c0000000003ffff00000000001c00003e000000007ff800000400000000003fff001003c02201c0000000000001fc00000300000c000000007fff0080f0481c00003f82100000000001e000020001000000000000001e000080e00000000000000000000080000000000000400000080000000000000000000000800002000000000040000300190000100000100000000000290200000006003040000000020002000000000000000010000c001a00028801500010000c001a00028801500001000100000000000000000
 else
  0xffffff0000000000000007fffe0000000001c000000000001ffe00000400000000380000000f8000000001fc00000600000c00000000000007ffe0000f00400e01040000007800001000080000000000000000000fffe003c040702200007f41003c00003800000200000000000000200000000004000010000000000000000000000000000000100000c019000000001000080000000200000600003040000000008000001000000000c4010000c06800000c20000c80040020000000000000000004002000000000000000008000603400000610000640))))
 else
  (if i < 53 then
  (if i < 49 then
  (if i < 47 then
  (if i < 46 then
  0x7fff0001ff0000000000000038001e0000007ffe000000000000e00e0000780000007fc0000000108000007ffe3c00000a03c01440e00000000038000000000080000200003ffff8000030f0190e000004000000000000000000000000000000000000060e0808713000000000400380000000e00c4000018189500090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0x3fff80000000000001ff00000fffc0000000000380000000f00001ff00000000802000038000038001e0000003800000000010000020000000000fffc00003c0f001107004480000000000000000000000000000000007fff0001e3c00a380540000800001c10030c000021c40000380004003803000002c000048020003000c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
 else
  (if i < 48 then
  0x1fc07f800001fe0000000100007003c001e0000ffc0000000000000e0700700007000000fc000000000221000fff8001c00000341c00688300000000000000000000000000000000c000800010000000000000180800000000000000000000000000000000004830005182400400002804400018130400800000000000000000000000000000000000000000000000000000000000000000000000000200401100000000000000014042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0xfe0000000ff00000101fe0001ff8000000000007000001e000f0003f000000000080840070001c01c001c000000000000000000000000000000003ff00038001c070002a1800a90000000000000000000000000000000001800100020000000000000030100060002410010146080400001080240040206410000000000000000000000000000000000000000000000000000000000000000000000000084000840000000000000040408010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
 else
  (if i < 51 then
  (if i < 50 then
  0x3f001c0038700000e0e0e00000200900448022241801c00e00070000c1209209240711080180c060060002000000000000000000000000000000003c01007c003e048111c0212b000000000000000000000000003e0108401f803f007e2444704958000000000000000000000000000004000080060000a03400000000000000000000000000000003c1c000000000000000000e00078007000000002040005802e00000000000000060004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0xfc00e0038000070e0000000e0e0c070038001c000210208102408110306030030000800000611088488481c44200f004003e0401f1c0204580042500000000000000000000000000000fc01f8803f1c111601250000000000000000000000000000000007c020410000000000000000080080600000819000002000000000000000000001e070000000000000001e001c00000000200000000000000e0000300000080000000000040005870020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
 else
  (if i < 52 then
  0x71c0026008c1801023030300202140920489024448400c00600030000d0a452452487822100802010010000000000100000020000104000008000001c01e078083c0491226004a5400001000100002040002000003c0021080e003c0078048898092a000004000000000000000000000023800800050000000000000360000000200040000000000001c62030b0000020000020010003880080810000000004000000004006100000003022000000500081002041200004029200810800000122028000000000000a000122028000000000000a002090000201490040840000
 else
  0x380073004c0081183002020230302030018000c00008a10508248412210100800800000000030a452292290e288407007883c0481e0600448a00094a00400000400020000004000010007001e0103c0602228024a000200000002000200040000100008007800408200000000000000007001000a008000000000000080800000018030000e3080cc100000000000e200202000080000000200000020100000032200000051002040001000000000403080000000094000280000000a0000008440400128002040010800844040012800204001080004a000140000000500000)))
 else
  (if i < 57 then
  (if i < 55 then
  (if i < 54 then
  0x586011480510200a1440404014146852429121488900020010000800072349a49a490800000000000000000000000120080044000222800003000000600e038011c009224480094800001200220004428000c00001c00042103001c00380091120124000008800000000000000000000010c00000000000000000000000000000000000020200000002608c4800002000000000006240c1003120000000000000000000000000000000000000000000000000002000000001800000000000000000000000000000000000000000000000000000001000000000c000000000000
 else
  0x8305840290050a204014141440400080040002000015444a224911244000000000000000000c94aa5525521000001803811c0090e0080089100012900480200880044000002800006001800e0021c008044400490004400000024004400880000a00030038000810400000000000000018008000000000000000000000000000000000001304312000404000000030400c48000000000080000000000624000000000000000000000000000000000000000000000000000000000000000002000000000018000000000200000000001800000000000000000000000000000000)
 else
  (if i < 56 then
  0xa180a6801a00003468000000686881a40d22069110000000000000000a44000000001110000000000000000000000a4090048800244d00000000000080300c0026001204880000000000a4024400488d0000000006000084004006000c001022000000000910000000000000000001000a100000000000000000000080000000008000000140100000081109000014008400008008481022042400400200001000000001000000800010000000008000000400000200008000001000001008900000100002000100000890000010000200010000000100004000000800000800
 else
  0x4c2a000d001a340000686868000000000000000000200a9054902a48800000000000000000152000000000224000200c026001230000001220000000290240910048800000d0000000020030004600000088000000488000001480488091000034000000c0001020000000000400000020050000000000000000000020000000020000000408424000028040000040821090040002000500810000080848004000000008000000100004000000001000002000088800040000008000008000200000020000400020000020000002000040002000044400020000004000004000))
 else
  (if i < 59 then
  (if i < 58 then
  0xfe03fa00000fe8080000000000000000000003ff0038001c0000000000000002228841fff038038000000003ff000000000000000e000011c000014852202910000000340000d03ff4000000000070002700a910800420002910522000000c00060000020000000548002a080000000000000000000000000800000000003000000000000000000000000000003000007000000200000000000000000600000000e000000000080000000000000003800080c0007000000e00000e000000000000000000000000000000000000000000000040600038000007000007000
 else
  0x1fc0007f40000000fe8080fe007000380001c00000000000000ffc0e00e001c000000000000000004482104005202910014880290000520000ffc000000000003800000e0000200014880291002800140000000100007fe800000001c0001c0009522100820a900002000000a8000000000000000000000000c0000004000000000000000000000000000080000000000000000003000000700000080000000000000000e0001800000000e000000000000000000000000000000008c000001c00038001c00008c000001c00038001c000000000000000000000000000)
 else
  (if i < 60 then
  0xb0d0001000404000010100800000000000000000001a0d20690034800800000000003004420a40d06806800900000000000000000000000000000000d2290a44052200000000000000000080000000000000000005221000006905220a44000000000001000040000800290001406881001a00000000000000000000000000000000000000100480000d018000000100012000000c001a00060000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 else
  0x460348002000008080000001010053488a4405220000000000000000048a91481480044000100000000000601108348a40522002910000000000000000000000000000000000000000034829100522000000000008000200000010000000000000000000a442000005204001a204005034000000000000000000000000000000000000000680600000002012000068001800000000900040004800000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
def inputRow : ℕ → Option (List ℕ) := boundedRows 1792 rowValue
def colIds (i : ℕ) : List ℕ := setIndices 11 0 (col i)
def rename (v : ℕ) : ℕ := (0xdef7bdef7bdef7bdef7bdee7ace317bdab4a5294a52935ca303294f7358c6318c62c42118ca4a10739ce739ce2008463148420c6318c631800210842108410842108420 / 2^(5*v)) % 2^5

def ReadTape (wide ids count word : ℕ) : Rows :=
  let tag := 2^wide
  let radix := 2^ids
  Nat.rec (fun _ => []) (fun _ next bits =>
    evalNat bits fun word => evalNat (word % tag) fun len => evalNat (word / tag) fun rest =>
      digits radix len rest :: next (rest / radix^len)) count word


def Tape0 : Rows := ReadTape 7 11 1 0x0

def Tape2 : Rows := ReadTape 7 11 47 0x15493904a789c02538a5d4e97726e154d2965364d8229949e4d41a9452a4d01a925264cc1a9052293899044fa994b8131089c93096b26010978149a4b8112d024b00a3c2560895014848ec948347c9052023f41a8f5181b92502517a282ca49c222e44e4981a2b24a0916a2a2480d162292460d1122644a89111a2043e8710622143a4890f0d41e838b212108808ef120067f4fe1da23e10fd9d923c0cfc9d43927d4ec11d0c7d0eb91c06748e89cc23610e81cf39646821ce390734e51190a70cdc1c237a71ce31c5388704e01bf3786ecdd1b92306f8897522e08db97422c0cb9915045c88a0235e5bc89832dc44811b535c5b488843626d0d99b22f06c0d61ab342680c017e2f8440b60f3285a8878332c64cb490e08654c916821a10c598f31c634c6189310608bb187314618c29843065ecbd17921859ca10b2144248410720c41482103204404800ff1fc3f47e0fb1f43e47c0f71ec3d47a0f31e43c4780ef1dc3b4760eb1d43a4740e71cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a4344680cf19c334660cb194324640c718c314620c3184304600bf17c2f45e0bb1742e45c0b716c2d45a58 ++
  ReadTape 7 11 42 0xb181604bd95b2b451e9f93320b40677cb896218ad4b082508824b00373457c115e02ccd7d2834105742a8240e5701af9502818ad845f0a010295a08e217ba7f4085642b756a4c64d69580adb0ab822ac05b1b1634a554235f6bac4caa046b8c48a9836a6b0938952085440b5069eb01381500ad15379f229e11371f129c0d6fa6d3e0534226c3de5301a6b3dc52c1a6a3c65281b274d2788a4844d0784a4034ce780a383634990ee9460898cee14506c718fb1e63ac6d8c31762ac5188abe578ae94c1db2889888b044c0758a1845ea50812f45e65041af22800974ae857097c9f855ce4f812e65cab915ba5e27a189e015ba4ec12db5b8ae5682cf588b0d60abf57aaed2ea5c3aa74cc097f2fa5989d14

def Tape3 : Rows := ReadTape 7 11 43 0xae95da0e10a10420156c20c12b456aa6154a9e53aa6d4ca95526a4506a0c3a4740e71b82f05d841141020547880041fc087e02a0c3e82508a083e030f6053f2815009fd2ea7d4e459c3d094e297ce4879089c12f078069b43b824de9b03b034dc9ac3a834cc9a934a684ce99131a604b8995308744c43527a4e3901cc223d4427083904460874de8710871c3802416718378338a1b811c40da09041c10d80d04a073801ac21bf0d40901a0640a810eaa023f87ecfa9f43a273ce686937c3cf81bc0d00cf91ef37619c21f13dc6e833043be78cf11e13c0774ee1d63a676cef1da3b2760eb9cc396728329b9286c0c5064066b4d61860c610d59850c40cd29772ca684c20610c680c186006604c017b0be10bf97e2f4178217d2c85f0bc85d0a5c4b31702d65d4ba1732e45bcb716d2d45a4b41670b85b0885a0b21602b8560aa150298520a21402784e09a1302584a0921202384608a110218420821001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001d8 ++
  ReadTape 7 11 46 0xb302c9d8e2dd5b69351f2223866dcd898b164316e0b104908da8b006c7d209b415e118f2403662b8239a63a8fcd90ad0ae20560215605a2b1a4786bc55054766b854836ea2a010a702db1afaf43fa2982b635388bc528414805aeb5c5348b851856a6ba4fc8a208d49a82e614211a7ae51400d99a2d32c27c222c32a2781b044566504e8445464c4e034526484d8363626813196302641b17130098b31552e8a04b856282581313624c454b22712a191318f1280d8122531c24c222431a2481a233182441afa440624480443e62047835ecbe57c2f75eabcd792e85ceb915ca94524a40c388e43c456fa1c30423422d0118096788b04b110788a06b095c2c33a82242ac056eb04440457cafc4383578af44303

def Tape4 : Rows := ReadTape 7 11 77 0xb980ae543a080005be8707288d08b4161abf06af96102582b3d5e83580af012c4576095d01570055b8100a6154a9e5328342a9d538a5c9b82e0aa5549a914181140a6a049a40a804d0093fa6704a3d3f266069f5329310501137a6404a1137263060141a824e09b53626b4e293d31094e49849802708980080009792fa4e1a41e82a5d4b80917a2824e078220f41c4840c042b652897832924b8115a2904b4195928e4b0194f28c4ac196029c514950425204ae95c2a0534a614b2bc55cab1522a24e49c1352884a0814324a089201246049e9422825009f93e2684cc9908e2442c7f0fa19440c79051f240078831f03247f8f0083f477821f83b810e11c837c18e01c637818e21ba08680d11963646c0d71ac3546a0d319e338668d21983c530a20e42ac4d051422a04c831401c453898082944b82148258108911821c1888116218188a10a083c0790e62044007f0fc1f43e07b0ee1d83a87a0e83c2904104c0c20025041441f824061401f023061181e8220615c2283c0421010010a814c238440861082a84e09a1242403005e0b01d81f200e80e02036040d010683981c83806e0d81a82b0540a40c8b ++
  ReadTape 7 11 49 0xc9d268200908840b006c7d2090715e118f24020c2b8231d47e41456846388f8136c6a6c6d1e8468ac691e102154151d9011520dbab5263256027856a0c60134f62e8c01b4e66209a6b3004d31978200d880b6362c554260400d840b6002c540b1402d7daeb5c622c4d8929b534a59172272a854c9b1261f63b4518950961281681d2ed11a00200d0c0b4202cec0b3a0200033345a3dc4f844583d84f036088ac7a89d088a87a09c068a47989b06ca40b2e65009130ec1280d812251d624c22241d42481a231d22441a2202bd174a2106be9100e8120110f8e711e0d7caf85eebd97aaf35e4ba173ae4572a51492901cc2390f11

def Tape5 : Rows := ReadTape 7 11 66 0xb5165025a6b2412d259009638158c05628100b015e2b759eaf4bf17a2fe38c700de16c22c440860bc41620e21140d5d2bb1ba2142298552a794c9780aa5549a912ec10640700482c6386f06318370218a1b41003fa7e412081881b01a0940e30c35841841a8120640a81101a023f87ecea9d139e7d4e68c10d23801f01801a019f23de2fc33843e27b85f06608768f19e23c2780ef9de3ba770ed9d93ac74ce61cb3b07285e86526748e81ce065dcd29a13082e430862f85e4be8b50ba14ad94a22e0ca491604568a411506564a39140653ca311306580a71452241088812ba570ab9522a0534a614b2724e09a95e2ac510880f26e554115426c54c194321e08870121a04a093f27a4d0999322845002d90c14008f9442364688e9192404782d891fc40c7d0f2178147f8f81e02e820a61562884d0640a29c500980c4102904101c0c2000d041441f80c061401f00b061181e80a0615c2283c0121004010a814c2704908e110218420600bc1605509a0ec038f05c130104b05a128183a00c080281008041c0360680ac150290040e41b80314000b03b0240440a01002e0540109 ++
  ReadTape 7 11 54 0x32736e09ba2b304dcd59026e4ac4137156009b82af04dbd570255a05560155605550136a420580363e6d0838af08c78d990615c118e9b220a2b4231c36209b63536366c023456346bc810aa0a6b8808a906aa00aa702a980b756a0c658c2e654a6b4d61862b04007c8f11762a0508990c613c9aa402a8c0aa202df5be37a54211bdb795400dbc29f04d3d8b9ab06d8d4e0fd14a11aeb5c5343ec51856666587b89f086547b09e06c10ca0f513a10c98f41380cc90f31360d8b31552e3bc4b85626c45892961da254318f1d82501b0231c3ac498431a3a849033183a44883316057a2e93140d7d1891d024021881ce23c1af95f0bdd7b2f55e6bc9742e4572a51492901cc238c3905ca61412df30439446845b4b3812d959a096c2cc04b5d6b2d55a2b2d612be570b415f9d43005ecc08e41c237c5b88c11221c2f96

def Tape6 : Rows := ReadTape 7 11 99 0xb08580401ba24c04dcd25826e4928137149209b824804dbd238248c052281488052181008e80a39028e00b756a4d418cb185cc8dcd69ac30c560800f91e22ec540a113218c279446c051a8146805beb7c6f48cc237b6f28c81b7846209b60100d8d178fd14a11af816bad71170fb14615a9b4f04c6d8bb1406c598aa281de25c2b13624c45138ed12a1802f502bd00af35e40974ae504b9d742e406000004fa994b81310501400000a3946a8b06a314502512054428750ca14227c4f69e93ca784ee9d93aa744e69c93096b26009c7a714e0092fa5e048f5180244287410040404fe813f87ec11f9027d0fa823bc04ed1d904760eb8239204e11bd046c0d59a006694d09842ca2e43086314614c1832bc04ab9560455493822a854c93032a4540a88328404a0940044fc9e93e06480091f23c088e91c044240801fc328649031fe3f07d0f81e43c0770bc1742e070d11a0085881002983907115629c520a21402684c0960c8188300e0f21e01055021382682098078104b094074184908e1201839020e01b8206c0d01a8302e040b015040500982

def Tape7 : Rows := ReadTape 7 11 68 0xe301480714123f3880926a3e3860d1e9c21941c8222d382092122c37e0d1da3c4548a515a2f45c83cdf094606f464871086f00a0d37008da01006cc09b2026dcd8823602f0320332c04da995046b8d79933246505a05c0e6b4d60bb0c610d58ba0c40cd29a12ee5945c8610c6805c0600600c098016e17c217f2fc2d82f042fa5f0b20b50ba14bc012da5a4b41752e85ccb91712e05bcb716b2d45985a05c2d844ac155262480af052a847cab832a64c08f15608474a9022385441150024dc8d939064d88d138064649a822524909192724c4849792e25a4b09592a24a460940f2224388691722c4548a11322443c2e1101841c6c8c806360638220c35c630320a35862831ee35462032103d8698c208404810f41e63d4819001fe3f47e0fb1c838c710d218240678c0042bc4087006200378215c1fc370315a1f8368313e1f436031602783d86a082a45509c136274558a814e294520a311822c4507a0d2403b8680413c2602802e154284b02c138184a04e0542684028124101309008238105c048180305a04417830200b010200360680f01d030098128240460881081c01e07c780800a0105a00e01a0300580a012018038c ++
  ReadTape 7 11 50 0x51e82c13a402e8dacb3706e880b5866c0803b16aecd41bb075ed59aab54668a114120940e700b015c1a830c3e06b0ae14c9b33506820ae8540aa050315b0a411402052b4144227f40856428044fc80c13756c69f501046d8d7cfe8fe14c15ae9fc04d71391fb06da5b4026ce05b332b04d940b6402ca808000d4cfc8fa14410fa813e805a93501f2284234f1f0280180692d20134702d19a2a6f4d87c8f79bb29e530670bf0ec19c230431e9b9359f13dc6e8a714b19a2f83a86608a1086a6d3e0534220467acf012d059eb112e9d50ab0d611d41c22242ac15803804404552a74e903538744129e5367401a9a39e094c9ce047340a713923443c844e03403c0349e7206587308904e382

def Tape8 : Rows := ReadTape 7 11 73 0x35b02e91d135a602bfd7e9b634e21d1b596000dac2fe04ec5abafc06ebdd83556a8d597da84504825039c02c05706a0c30f81ac2b85326be941a082ba1502b766a209a71aa04d34d4826dad30d40300dadb53696d0d95af2f15dcbac4b676c8bc176aea0ad9977825d805b136104d800b1002c998782648c9586b0c61c1590b23644c81853096161d8d01009913182440704124243e6fc1a3c02011d813f405051f8047dc09f60280500023fe04ff0100774ee0231204da988046bc08035c04d31a43460cd1012de5b81002da04a3145044ac9502004a40913224080111023a06a8c406420738d31841081010040408900fa1b018b011e1ec35041540400a9020f41e02044084100040040500904000401

def Tape9 : Rows := ReadTape 7 11 109 0xce40ba4744ce180aff5fa6d8d388746cdd800366cbf813b166abf01bb00201d7816d8c6cd8036eac64d695809e15bb33204c60d60262e6ac133135409981a904db5979a806d2da219e06674cc02694d0da119c33665c334902d21a38233405a099904c200b2660e09928100c900b2364408032102bd0c5025e6057aaf25720cc30130a0402e35c409682bf3020d5f18004b3d5e97f06af0bf022f604bd01530aa54f17808a554997606a51490200000000000f5813fa05051ea047a409e8027f00a023f675419fe402800ff9e53c879cf3080000ed013bc764e98300748e8023a273c11cc396080002ae04af1560400a0812845001002724e01134266088f81240478111b234087f1031e42f021001e22ec18ff1e02e818e41be2dc18e31bc2d81800000530ab13419020a813218c18a7130188188c10e17c188b10c178180000027010aa134100070041c83704001802f040ac150202c040b815040480882

def Tape10 : Rows := ReadTape 7 11 107 0xabd240255c91c12aa55aab155a4348c915222114147e0f50c00d4d8da3d36010036b0201b1ac404d6cfd023ee04fb0169604f6816807b0133965c7ac19e9027a008062caec1315628ae81ae94426281ae802bd573ab906b690d825b286812d8432096bad65aab45682c3584afd5f2b8430750c09802f6390708df16e230448870be5d6a21704b4d0b025a485412140284c0a1202a654c2a941a5e02a9d02a700a9702a454aa0c2ec114829404a380a8d02a300a8b514a2542a714be7246887912a200a8702a1808000013ea5d049952e024a296d2d2594b095d2b2554a894d2924f49c72065873208bd078245083811f938408fa81404754fa033b004ef1d33ae0ce91ce3700ce89cd04730e502000001b602690d31a3344644c81772ca590d29a1340610c197d2f85e45c8b816a1843005d2e00cf0133a04ce19b045c0b3022a404af1510400aa8127e04a113e044e49a8226e049a132044c40927242088e81238480111b23208818fa1e43285e051fa3f071031de3b86e831562884d0720c814528a41140c4b89610a0c24810aa120100098041b010720d410300580817010560a41028020780c020280409817040480802 ++
  ReadTape 7 11 4 0x56693012b24960958a4a04ac12482

def Tape11 : Rows := ReadTape 7 11 68 0x89c9301d064940e0245a4900d8345848c0d0344a87d1021c44c89111a2244287506122032350716424206021e30278409e00282cef823bc4800b833fa7688f816087648f015067e4ea1c93b04740a063ae47009833a604e91cc23604821d0396468088439c720e511902014e31bf38e714e21c33846f4dc1c13806f0dd9ba23003cdc912de44c050336a5b488808085a88780606658b490e00a10ca96821a010218e310624c118f31a630c598a30c614c21832f65e8bc9762ce43001942c65289791708520969150651c961140642c08fe1f43c8650bc0a0084011f23c45d831f03c0648ba083bc5c821dc2e010ed02007b811ec04758e71d03945a0ec1d43a401091c237c5b831c03785b031ba2d410d81a63546a0d11a033c670cd1963646b8d616833078c7184310618c017e2f8640c618a03c5e8c16604530a21341c83205002c008a113218c18a01301c4310412e18410960c0084a810027c089e0224c4789011a1704a09212216c488910e17c188810c17818850ba084007b0fa1f03c8780ee1d83a8731021fc3f05c0e83c3786a0d81ac340670cc4603806e0da194605a082098070407e090060307c08c0583 ++
  ReadTape 7 11 54 0xeb9d63aa74ec9d34a4d3c46dcba14925c4582002501a41d68175605d48175005d30174a0403bb02ee80bb902ee00bb702ed80bb476aecdd92844dc98d049f13b85b8b014e28a4a88905708a0f0108092a000006a4c64d695809e158b1a52aa130235f626550258462454c25034de7c8a784608990ee94607a11301d62860e8200000181012840e412f42820e0194006e0974ab84be4fc1b0527c0d412e65caadd2f13d0681961abf3020d60abd2fe0d5d97d04014ba9d2ee4dc170552ca6c9b02d08a549a02b06a4c9982a06a45271320521135175049a0b9824ce5c8128f4cc5c41a652e04c414044c25ac9802708970b30225608812422520801a282ca49c0f04

def Tape12 : Rows := ReadTape 7 11 75 0x71c04038d0201c60171604038a02e240b0102d659bb0006bfc080000000000ccd7d2df5069b5041f02ba5342a04416e81cfb9d06e79ce0273605b4af104bc00b2b5de0977015da05a4ae304b880b455c29bd361f23de6eca794c19c2fc3b06708c10c7b3d5bc09928100c999202634990ee94607a158701620c34130f618098230860ec1981a603ac50c1d09008f00a2d028ad150244087011c13780801af02658099432608c4982045bc09692d408958124849411130243887820040808f7023d47a021d039410d519e08620c00400550113e044e89c0424046820fa1dc106c0d0081101036070100a020140302

def Tape13 : Rows := ReadTape 7 11 109 0x4c4037eefcdf398612fc5f29840ef8cc10579ef4dddbb13002de5bb975e5f84b9f6f2d84be09732dd5ae97a12e5db9b5b6765e05b83702dfcba096d6da5b397012d4da8b4f2d82594b1d68acfcb50b65ecb4b30763ec959196410058daed5841d75ac00ac6574abe0eb9d5e0562eb955daa612c5571ab80eb855b05626b7d5aaa412c456eab35469c85b0f5b6ac03ad955c1586ad755aa804b0b5aaaad4fa7016c2569aa953a9b850001d236768ec8980af05c41c000aca06b201ac606b1010152ea402a9206a0d3d0551ea053c0751a9fd3b075169f53a074d29882a64069852ea5a0e96527a480e95d26a47484252aa4b48a900400ec40b685e208035802d5c0b485c6099e2de04cd59b32a0601918164cc84130b02c41850261ec241307610c0d82b044c0758a183a12bf17f2fd5d8bad752e00eb7c0a6e4c65b81a6d029ac0a2c028ad148243887c11f13b808f8013dc04df9bc046e8099502650c902304620116a2d008a7145254448214d0252c0925246088790d043d808f51e608728e70434c678219a04610c0042f8089e022744d8211a23c107b0ee083a810d41a01066021141e021012102201084040e01a040180202 ++
  ReadTape 7 11 71 0x147c0d1e03b375351d074700eccd4b46c1ecbd494681d1903b2b51d1807b275151707b2350d160600050b03b736ded9a14128481db5b628403a0e068301daf41415040340c0d02034040d00033fc0cfe02027d01d7daf75dcf9093e00ebcd753dc1eae9ec0a7a81d733d016ad9e60b564f2053c40cf003aae7782d553b816a99da080696d2ba4e7484d29a4a7403d2339c14e603a3745e6dcb13942e8acd995e7204cd795a7183cf59e33acdf099df3a4de079ce6e829b80734e67cc99726d85ccd98f2dcda0998b2d4d9079666c02c798ae6b83c758a66b03ca58e7144d5098df134d4079431b6259a61327e35c493482641c818feefcd00b8c317e2ebb53382e1fc3d8770e5d59981b0c615bff7c26585c297faf7cca097f6f74c90781f02cc6078126282

def Tape14 : Rows := ReadTape 7 11 93 0x18630ae0bbff7c1fa06c2982aff5ef7e61704dfdbdcfc82610c1c0b0681c0f817013f10981300bf007801f782bf77e6fb5f37dc16fc5f5be4fb425f4be2fb01de7bd3786eedd87d61af2de0bb975df505b9f716de5b07d216e65c3b756b9f405b9770adcdadb3af9c35cab937201dc1b816fdf304b716dedb03b6b6d2d9be5096b2d5daa076a6d45a77c812ccd94b1d68acfbe30d66ecd02b2b65ecb3e209642c7d92b22f842cb19612ba5584012be56caa0602564a9040004a80200000000000094e06530192f296524a39452865049f93d2764e49b9352664c49692b25249c7d8f91de3b4758e91b235c688c718a30ba36ccd659bb2b600bbd3492921236448492323e464888f71a8348e91721c1c8a90c0a4281012100c839052001c818fe0a3f01011ea3cc788d21239c728e31c233858df1b8146d0202334658c80e3045f8bc0e2ec5c0401d8016a2cc8136b6d2d79b436565abc5772eb12d89948265005ac016acd54134b692d05a42e30ad10080680cf59fb3b674cf16f1ed3d8259b32a0401928164605880161cc34130a616098430304bf976023f07a812013ce08f3013ca04d31913480cc80133c674100334664cc03 ++
  ReadTape 7 11 84 0x86c061a81dc7b3753434090cc0ee2d99a961904dc3b2f52431090c00ee0d95a8e1784dbfb275142e09b7b646a185a1006eadd3b9c180dd1b9810001b94080010b215c1c81ad6da7339662cb8fd1eb354321501db9b6f6cc29090a00edadb109c1ed484c0a1281daf09016d38460b69422050840c2003b460f82da107816cf83a0b62ec4d840f61ec105b000c1b03afb5eebb834120c81d79aea0c03d6daba0b8382c075cc1505ad756c1407ad356413070480c1103acf55c1007acb5540f07ac754c0e07a7b4ee9b07a734d02d32074b695d270302694d2502c1e918140a0481d1ba2f3f66dcb1020368acfb9b32bc070b9f335e5680c1343e85d040f4268105a000e7acf19d738c050b9df3a6708081339e6f8060f37402059a733e64cc19720086ccd98f2fe5b800173165ecb4ffc265dcb2ff81e49c798adfe84c8f8eb14bfc0994b23639c50fec2e44c6f899fd04ca190f1b6257f21727e42c6b891fc05c9d937265e3099072063fbbefdc2e34c678cb18ddb0b8c317e2ebb4fd82e23c45887105d60b87f0f61dc39755fa86

def Tape15 : Rows := ReadTape 7 11 67 0xd9da3b2206d980b640200000000003626c2d11a1b2940079c3b606847fc1b4e3f409a6b4c3ee0c035702d59aa0200ceda033e67acf19d2de3da2198b2e3d60d9832f6587a4f205656059ab2a04ca0f30261e058730c04c2d8482606c1c12f05c40977815da057e2ec04ba80ace4360966a1a04b310c82000002ca42e0964a1604b210a8200a900aa85460953aa65440d3e014f6053d0100000278029dc0a7602012b814b6958125a4b295418046c051d235048e51c2340600d49a804698d199106678ce0233465ccc83

def Tape16 : Rows := ReadTape 7 11 109 0x4cf9f93ec1cce9ef3d2780499b3ae75039993a273ce609396724e30738670029bd3766e039b53666c038f40656479052a6544780728a4ac76072764fc948ea124cc9893724e3a0591f1c8148a9191c41c8690b2223804902063fc7e050fa2bc548a0122443d88d11622058831021f8386308a09bfb090ba0f40f7f21216c1d81cfe023f784f09210047ed0620ac1179a15fac0b815024240880f019e38480900e0103800ffdff3c608f71e5bc406f5decbca78611e9bd27aaf25e1052002a0129c1fa2941b5d5343ec51846a0b987c8a108c607889906c554b8ef12e1189b1152c3b44a855280579a9204ba17229006016e811c823010e3116087108a04b095c1d41c22242ac056e380440457c37c4383578378430357437442830000000000001d1027f0e7823ea73411cc02768e5823b0728100006b0c30bb0c610bb9a13082e430853005ec5b85f085f8bd0b60bc10be17916a17420000009c810055c9c0226e04aa13604548a8135064d00941266089f93d2640c9d93c0400011b0247c8d0223a46410dc02210083002002702f040b8084b05a08248470580c15810700a810360680a4183206608000024040b011040500802 ++
  ReadTape 7 11 89 0x32a010194c080ca4072881019400e4f039380ee8c9a0b736e5c980f2501c900770ed2d69918264503b7f686b2c86136f6cfd63908264103b6b2002db1b5f1f83c7a071d81d97ab31c83c700764eaac6c0f646a9c6a0f1981d878c816c1d818c41e3003af31782d75ae71703c58071501d498a0162703a8b1282d43890162203a731082d35a671003c3c074a61d05a4b48e1c07a3b4668906015b0db1060c068d0200068bd1408000d0da0f3f83d080740e80059fb3ee7ca9a133ce76ce40f3b81ce99cc1670cdf9baa604cdb9b335d4b8fa1734665cc20f3301cc7988165fcbd976a504cb796b2cd498f8172c657cad5223d85a8e06c454605616c254507602bc567a8612bdd7daef59aa105ae7592a003add5c2b1d3f095aab4d6cac54f82d5ea780aacd5ba760eaad54aaf4e825510353ea702a3543681cf29ab14835179ff3ba69c4e0b45a7f4ed9a51342cd1a2543c1cd0a114168084

def Tape17 : Rows := ReadTape 7 11 99 0x2b5d6aad35b2b15250d5800d24abb5781d5aab356e9184aad556aa557a44140536a6b4cc1d34a640a9881a3b44683cf68ac168dd0ea093ce298597d46a86d039e51483518a013be278497b45e7fcee89c165e5169fd3b62685a2944a87cbb0942a84505a032e82cfd9f93ee5c849f33de7a4f097016764eb9d52dc24e99d139e734b60b32a63cc59850ec2cc99893061d048cd2bc14ad9591941caa9532a23204949258146394328a4a8493d2764fc948c4164d49993126e49c610d2440c6091d23c1c8b9152322f8490f21a42c888bc14046c8d60a35018b315e2a450872162444788d116224380d0d213417070ca11c1406fa618c228261217c1f8200df442e83d03c23e785b076070485309e124207cc160d41882b045f2bcd0d03205c0a812f902bf37e0fb41bf27defb01bde79809df3db7b8f2c23d87aeef5ecbca0af51e9bd2778f55e486782f00115f0ac09349e2292100231f02000005b80497025049040800089912820000e39c60400017422c03419b40200018f31c08000278048590920837021070200760eb04006c8d80400640c70400598b115821020af02004a09304004088004003806f04001981 ++
  ReadTape 7 11 92 0x1752e95d0b9abe540a6a40c78cba9632b6528979170b41482082601c52e981ba206e781b9c06e601b9607755ca05ba7745c907b9f736e5b901005c703b8f6a6b6077180ee2da7ad41ee1da5ad2e284b8807706d1d660f6fed0d6570c26ded9fac6e104db970416dbdb57001ed9db1b5edf84016f80ecdd5c0ade81d99ab416cbd596f01dbb03b2b5582d93aaadd03d91aa6dc8301b16dc02d89b0edb83d85b07605b609afada82d7baf2da03d77aeb5cdb30802d901d4c06d881d4a07525b0056bc0ea303a8ad702d436b4100d3d6b0169dd396ac1e9bd35a66d50401a5ad482d2ba52d403d27a4b48da708030d81c3386b0c615c238430760bc1181f02e02bff7f2fddf9bed7cef8539a7132e644c69871be3743c7e8fc5f72b52c21611617c1f81afd04018580e14c1b812fc5378da1b09e0cc077dc200c2404000c15806fa83c13802fa030002ff5f2057f6f882000005ef037b8080014b2c582b136229583b0d616c252a0960abcd68074a6bfd80af159c2d7caf75f6bbd66a501abad650549eb9573ac812b7d6eae158e9305

def Tape18 : Rows := ReadTape 7 11 52 0x1c38170c05c28170805c1817040400000018f24036641c830af15c1c000000000063a8fcd910515a15cc81730e5c139672ae501805f0bdc10db1060800000a013f824d00512010081502023c204e28131a04b9812b65289791708568ac94825a454280004ec08ec1d4086c8d704320630212824810810fe083806e041482082601c102885007e090060500001901

def Tape19 : Rows := ReadTape 7 11 113 0x29852fa5cefc252ca5349ddf04a574869452677a1695520a4aef024fda2b45271049f944e895119c332034fba2143e8750d9c131c3d0ba1537c1d09a1141e6f4c60b41a82d04a073766286a05406804ff9fd372620799f34414d0032e65dcb4072ea598296329414a4032c251829440657c839420e574a00527c0cad9052781cac9031be4e84957270149b032aa4049a072a63fc6e932125447e8db26024a794d25c1c7d031dc0c7a8ec0a3cc75051e23a028d80634c680519a31828cb17631038c917230838b604045a8b31081c588af15a20c3c0b1562a4538a51021d868a314227c4e89b0fe1d0789912c143e030e61b828550a6028385109e134047e21612c2484708a01bf00d0861041f83d0760e4027de21fb817ccf8813ad75609d73ac7540dd48100e65cc39772ce55ca392722e404b8e71ae001b8c6fe09bf0100000282029b135824764a410034544900d8345248c0d0300000207027bcf7023800401bb37408d716d22202021932d243802843245a08680408000002b804a614b0440408f4023cc08000006a010033866821860400bf17c085481138044d810000007c02003b075041ac0800ce19810530210c2102 ++
  ReadTape 7 11 70 0x36b3b77060f6e67a05b6f3c02db59df0383db39d416d8ce98141ed7ce78101ed6da9b4f696d1da1b3f38e70cdf9bb01601c01656bcd78aef5329abb673ce0b6a98d1da3745e7ecdb3960407d19a2b3ee6c9c901c3689cf99ae71c060b92f1f02c958f72a03c938f26bbfd099231de530791f1d4d67f81323639ca5355fd85c8b8e32883c898de6a3fa0990f1b6509a6fe42e42c6b93e693f80b8d00e33c9c0b1964d058c72602019040e40038fc0e1ac3185705dff996fd03e17c2982aff4ca7e61b09e09bfb325f905bc577af683bd579ef0dddbd3301f587bcd782ee5e597efa835dbbc60aef81b8f6fae983b8d6f6e8da309716de5cf97cfa42dc4b7773ad004b876eae64bd7d016e15b9b976765e3e70d6e2e502b6f726cd83b6d722cd03b8206e0597056fecb02b4d68acfd99b292d5f187b1b60ebb3df0960ababde07632c0d747ba12c05737b80ec5d53aff5c9ed85b155fab8bda095f6b83d907626a957cadef602d88aa34e6bdd6e7ae1ac3d6d7ac0eb63d50561aa856b7a812c2d4fa715a9e985b0953a9bd697a416a6d4b78e0ea254178a0ea3d43a80f102546a854fde184a8b4f9e103a6d4d1e083 ++
  ReadTape 7 11 16 0x37251fa3d4728cc3686b0ce183e0776e1f670ddc7b368ec3409b8b6651b8641370ecba350c426e0d954621784dbfb268bc2e09b7b6451685a1375e88d0da0f3fe11c1f832ce42c7a2ee9d0386d8e3e15bd0772e176305dd5b174383dd3b134283dd1b0f4261009b9f6168207b9b60e81c1c1372ec0d01834267bcf39db39608c0d80ecc3b873ee136e8c

def Tape20 : Rows := ReadTape 7 11 99 0x1582c13de07632afd817ba12af5807b80ec5d5daa75fded85b15572bf3da0956ebebd907626ad552af8f602d88ab35469cd7b7ae1ac3d587ac0eabbd50561aab5507a812c2d55a9f4e1e985b09552a75377a416b43cc0559de582accf2813c903522a6bc707529e302a7b511e283a8f4f2a1bc40951a9dd4278612a2d3a7840e98d367820e99bc0054c296d2f77e1296524a52ef8252ba47486943bd0b4aa91520778128ad149d93882513a2544675ce19901a8850fa1d436754e098e1e68ccd052ee5bcb4072c6490292206584900523c0caf91d20c1cae91a0a460195b22e410395922a40c6f092ae448291006554879000e54c868ff1b824a890b1fa368494f29a420300000008f6040473031ea39028f31c414788e00a3501011a633828cd18014658bf1741c648bd1701c5b89912e24c4888716a2cc588af15a2ac548a714a28c5089f13a26c4788d116224428831021fc3e87b0f21dc3a8730e21ba476aed1d98375e05d6ba804eb9d63a706e980ba202e75ce0273005ccb970401c939104e39c5b8006e29bf826cad901006aa05aa01000000000c91908261ac28130c6120800000bfc0afd0201772ed04bad7502 ++
  ReadTape 7 11 59 0x856f41dcb85d3e177569ed0e0f74e9dd0a0f7469cd0984026e7d37a081ee6d35a070704dcba674060d093ea7c4f59e306e0cc16824f3b5c0ad7fafb5eebcd77aeb5ce30c5f8baed5b5b696ce7ccf79e93c2674b88350620ac117ecf95e6eb739ada7b41707ad679c1407ad27941307ace77c1007aca7740f07ac676c0e07afe06bc8079634768dd179fa72c080f95f4668acfb3920386cada273e4e380c1735669ccf993304db8021f34666cc797e6d4000d9973165e9b2ffc2e61cbb361ff04c978b4164aca98b01e49c5735dfe84c9194f1503c8f8a66b3fc0991b296289aafec2e45ca389c1e44c4d351fd04c8794312cd37f2172164fc49349fc05c460727622059371082c9988015f0c358630ae0b996fd03defc2f853054ca7e61af7613c13325f905bf97eefcdf6986fb835fabf17d6613ed0b7defa4c17d812f15edbb20ef55e7bc37a6ec4c07d61ef35e0bcb75e5fbea0d78eeb02b8f74ed903b8d746d8da309716e7db097cfa42dc4b9d6bed004b87732d74bd7d016e15cbb5b6765e3e70d72ad602b936aecd83b916aacd03b1d69ad159fb332d5f187b2764ac8d90964f84358dac360def84 ++
  ReadTape 7 11 8 0xd4f47e8f51ca330da1ac33860f81ddb87dc83771ea6a3b0d026e2d4b46e1904dc3a928d43109b8351d1885e136fea2a2f0b826ded4345a1684dd7a2343683cff84707e0cb390b1e8bba740e1b500f

def Tape21 : Rows := ReadTape 7 11 84 0x5fdbdd84e64bf20b82303e0598c130360498a0f01cc47de0ef9dfcbf77e66185be57eafc4c2097c6fbcc17d812f6ddebb20ef55e7bd3776ec4c00d79af2ddcbaf2fc2dd3b7d6c81dd1b7b6c6d184b9f6f2d84be0973adddafb4012e65bab5d2f425cbb736b6cecbc0b652c75a6b4567e5a86b3165ecb4b30963ec9d92b232c82d8daed585ef84aeb581ef03b195d2afbdd095ceaf3dc0762eb955daa612c5571ab8f682570ab6f641d89adf56aa904b115baacd51a7216c3d86b0b612b6d6cad75aab4d62ab155eab555aa9542a7d4ea8b4fa9d538a6f4aa92d22a40f59eabc93c00000acaf3015647960ab1bca0552ea43c70602a4bc6055069e82a8f5029e03a8d4fe9d83a694c5e083014c9e002a614ba9683a5949e9203a5749a91d21080255caa9532a23c4640d2724dc9a93326249c748c22244c8890f21a42c708bc1e2d4588ab144245b8b315e2a45087d0e43c4989111223c4688b0f61c08770edc13b276aed01bab75009d73aa74e0dcf81736e74139602e65ca82724e40138d716e001b84706df818000d85948200d340806860400067605980140079c11f7027b409e93c808d481346644119c02668cb82 ++
  ReadTape 7 11 47 0x6a7a3f47a8e519860f81ddb87d9c2b66ea6a3a0f666a5a360f65ea4a340f656a3a310bc26c9d4545e1704d91a868b42d09a5e85d09a0d40a1086db9b6f6d6d9db1b5f20e40c7f77ee0dc0b7f42a84505a033425d420dba568381a08068181a0107c14ff83c0a7f41d053ea7c4f59e3049e76b00fafb5eebcd77aeb5cebfc618bf175dab6b6d2d9cf99ef3d2784ce971045e6eaf2faba7b02d5b3cc16ac9e40b55cef8200f554ee81e0f54ced81c0f4be96d2ba5349e92d2387f0f61dc39756d4da8b4f39a74ce89cf3325b40974ae274c19cdb9634768dd17394366ccafa33454e40b9af2b6899c70182e7bcf59e33acdf0b9e73be749bc133b6739ba0f394dc8040f2e66acd399f324db0d96f34666cc73682e5accb98a6c84cb39866c3fe098fb1682ca98f71603c798ae6b83ca78ef1503c758a66b03ca58e7144d5099471c627078df134d4079431b6259a61327e35c4934825ffbe186b0c6159961aff5efc2f8526505

def Tape22 : Rows := ReadTape 7 11 100 0x50ba134181d0aa11416684ba0b41e8202a060404fa9f13d41cf99ef3d2674b80b3da79829e40404e99d139e664b60b396724b50737e6f4dd966126dcda9b32c824d79ac0a6a810132e650298d31414c39840a600197c04045a8b115626048b71662bc548970fa1c878ad14c1452020224c4888f11a22c4387b0e044428831021b848790ec143686b0cdf0048690c9ef03862f7013d902f440bd0030aa14425070a613c247eef982c268460a110100020dc1982cf38241a831055fb3e579a1a0bc147980e09bcb04f280bc80303205c0a7eaf902c0880ef8de38480b01201be209006003ff7c2f182bfd7f8f141bfb78809e1817e8fcde0837e2fc013ee7daf001beb77e09f4bbe04ef40b746e6dc9b8b706dedb5af34158eb1962a754e89cc7b510201a60167405990100cbc0b283200802b302ac95882560abd570354205542a004a9d5329f069500a5b4a6092d2594a40c024c0292d25024929212383466051d232048e51c2310685109a12067f8080007d809ec0279809e5027a0f202006a0d382332660cb83 ++
  ReadTape 7 11 64 0xd9bb32baca409b2eb9ca2075c24f82d6dad6b403d6959c156603abb56d6592c135656492a0eb1c9405a9b52d60922135255e91e0eadc8c05a3b465a607a2343683b38133f67db33534267bcf39dacc04ce39c337d95a981736e6cb2952e3e85cd59a332d93099832fe5eb215282e5ccb796ac7d498f81b2c657b1d5223d85ca595327641c6151e3d07ca79372062fa8d1e43649c8f92ea204c8d92aa183c91508163cc758fb1a5418ee1b1ce3dc675023b05c778ca9fc75098af14e2dc4787e9ec730f8a316622c3d4f23906c558870ed3b8e2170d6170586f0ce16078470782c1782a9b03c118181602c034d41dffbfd4d23604bf97e815f6beb4cc1df3be54ca3584be17be98c6a097a80dedbc777eed5e9a611a43decbd00af15e1a5e0eef5dbbbb4ba3405bb375aeadd8a5b19c35cfba774ae55c1b6b4b23308ba3742e4dc0b694ae3287b8b71e9483b8d4a015bcb7d6e293c630b6f6dbd268c412d85b2b596a6924600d6c6d5da8a4717c2da3b45686cdd97b254862e88a3f47a8e03a3b46c151a02028ad13a234428750da2944a87cfd9f93ee764eb9d538a70ce09a333e66cc898f2ee5ccb7968dd9b03423fe688cda1 ++
  ReadTape 7 11 12 0x37f5d4b4b636c1d76ac32c652c927bedf56d2ce51c9f10defa25632c0d74abf2c251c907badf16cacd51a9ed0d6f91fbff756dcd8bafb4f696d0f9eb34d8baff5caaed5395f286474837b6ded6c2cc5189e90cef837beec557eae3572574a091af69bd2d75163374edbd89af74ee95d0b9e333d89af95bead55295b27a45c827b0de56b28adfa5f7dee8db5b0f5e69cd29a3742677ccd86308607bf7622bdd6eab35469ccac93b22a40c6f7aede16aa89df87f71ee2b040f70d80055f40ed4da75e41ed2af00abb81

def Tape23 : Rows := ReadTape 7 11 98 0x82f041e60381ef2c140c816fd5f24090b021f1c0678e1202c047c50082401800f85ff3c60aff5fd3c506fe5e2027e8fc9e0837e2fbc13ee7d8f001bea77e09f43be04f59eabd47a6f25e13bc0eb3c0b746e6b1d3a846e4b193a0358a9cc135c58809608169eb013815008e155e8162eaf01312576098a3115740d792e75720d72ae456e9789e8340cacd59025620402ad558aac1a9e532a61069780aaa153aa6548a8d512a1540a7c4a9b02a680a9602a4d48a0c2ec11492900497539024b8984125b4b49652ba564aa95129a524a294127a4e39032c399049892d0a0349484c12120291922a44422111d2394708d91aa344668c918a3043a840de8c90e23d1720f0489d07023aa7ecfa033a6764eb833a0738dc0339e73411cb39408bf813565f8117d02680be0230a5e811832f208016b2cc08b2012ac5441002a604a013e044e09a8226c0499932044c0092124c088f11c044688c821fe38c10fb1f838818f81c034018f01bc08768ee1ba0c5d0b6042e05a8214e22c10a314822818a01101e0189810c084a89610a0c3105e041802e8209a120100094041b835040bc160205a04150290409c081803a080a813040440802 ++
  ReadTape 7 11 83 0xc598971161ea791c83613c340b0de12c320f0a81c19844160e0382705d360780f0402c0a0700602a6a0efedffa691b025f7bf80afc81be97da9983be37ce9946b097baf85318d412f301bdb796f1ddfbb54c23487bd9790100bc57829783bbd772edd2e8d016ecdd7bad75696c670d74ee95ccb95706dad2c8cc22e3dc3a520edf5bab7149e3185b656bad65a9a491803587b0d616a2d2a0b5b6b656bad558a9f5250f562abd56aab4ea9106aa153e9003a70068fd1ea320e8ed180545c0d15a260a8a5129a32ec2511020285d09a040e855089a12ea8085a0f40014ff033f67e4cf972127d4f89e20e7ccf799d2e278059ed3bc14ee033b275ccd96e1274ce89992da73059cb2d671839c53865a039bf37a59cdc0936e6d4b29b0126bcd40534c0ccb9920a640198d31014c39820a5f8197a0655caa9531e2320593926e4d4999271d2308791322243c868e117834808ff1701c6e0316a2c4510716e2cc5787d0e628068ad13c144e031262444788d0f61c4440f10a20c3787e121e43a050da1ac307c0121a42f7bc0e173dc050aa14421070a613bf77cd0802c2683e0a0f01837066093ce0906a0c3f67cb045e686 ++
  ReadTape 7 11 44 0x378dd4b4b636c1d76ac32c652c927bedf56d2ce51c9f10defe25632c0d74abf2c251c907badf16cacd51a9ed0d6f01fbff756dcd8bafb4f696d0f9eb34d8baff5caaed5395f286474837b6ded6c2cc5189e90ceef37bdf28e45c7189ee75c4b776bed02d4594a213c217dec42e6d9e5a6b2543a7742dbd446f75a4b214327642a1b73ee6c9972026e3dc16081edfb000b6ced8c7f6fc26d4da35e41ed0af00b66ecaaeb29026c9ae72881ec2d838c6db04d77aeb175b309adb59d6807acab382d5daaeb2c9609aaab249507a9b51d60922135155e91e0f4de9ac416a82693d25872d384d13a3ad303d1767c167fd11a1ace04d05a06cd03cf99faccd4d099cb3de79b30133ae74b2c0f37671ce1656a605cd79b6ca54b8fa1730e6acd164c2664cc76441e5dcc197ec854a0b9672e65bb1f5263e06cad962c75488f6172a650c9d907185478f41f24e4bc89510264ac8750c1e3cc7d8df1a5418ee1b1ee36c675023b05c578b713623c3f4f63987

def Tape24 : Rows := ReadTape 7 11 92 0x521aa40aa7520aa00c05370347e8e5190746e8c02a2b44015149a32ee8784a1c0685d06a040e854d09754168085a0940014fd99f2e67d849f53d678839f333a5c4f49e01679cef053b266cb79d41274ccc96d39e730596b39271839c52d270039bf2ce6ecdc0936e594d99b0126b4d40532a648298e0662cc40530a608295d2b63cc65092a255caa8f11902ca093f27a4a4758c41a4c49c93726a49c748c21e46c8c9171c62f8590b226444878e1178345d9040a3f45c9000c046d0316a2ac510716e2cc3e87315228068a713c144989111e1ec3888b1103c378851021f848770e814368670c1f0048650bdef038550961083852fddf34248401611c1f0506e0b41279c120d3f67cb05608bcd0d052083cc07031fabe48150242be380f019e38480af8a01c0209005f0bff7fcf182bfc7f4f141bf37e4f041bf07de09f6bec7800ded3d97b0f29e1bbd0cf49eb3d57a8f25e13bc0ede9bc826e8dc563a7508dc16327406b6c0ad75acb441ab402acd580255e0556aac5540d540100a915182542a80128b514a141a5b02012ba560495129a510693124a1406921098248c91521a11088e808046c8d41233464080000000000 ++
  ReadTape 7 11 66 0x6e9c9b7241ee5dcf932e404dc5b82c103db7902e003dafb671fdbf09b4f68d7907b33655759481362632b6e0f606c2c636d826bdc5f6d01eb9d778bad984d6baceb403d5baaeb2c9609a9751d60922134ee21b560f4ce9bc416a82695c3b6a01e91d27872d384d19a26d303b44074559f05a0f3fe88b381342d9b05a034159a079f73e599a9a133b672cf76602678b2e0b39e75b2c0f37e6ece3656a605cd99aeca54b8fa1732e61cd564c2667b240b31664b220f2f65dcc1642a505cb59672e58fa931f03657cad63aa447b0b92f23e44a88131f63ac6f8d2a0c770d8b714e26c4787e9ec730f85f0982c3785b0903018500e0fc1808060d0382b04d360781b0182018100e01c014d41dfebfb4d23604bf57dc100bf006fadf4a660ef95f1a651ac25efbdd4c63504bd97aaf45e7bcd792f6de9bcb78ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5a614be9752d9812fe34c688cefadf53bf4962ac4d46a5612c2587b0d5169505afd5f6be577acd50a9407ae35c2b7d63a7f4983569adb5b2b5d62a7d4943d5cab756a9dd230b552ac557aad4ea9106 ++
  ReadTape 7 11 6 0x6f1ba9696c6d83aed58658ca5924f7dbeada59ca393e21bdf44b29e48c778aae8dc6b7b6c6d1efd15bbae85a107bdf28e45c7189ee75c4b776bed02d4594a213c217de842e6d9e5a6b2543a7742dbcc46eedbdb3f646b1d53a8727e42c6b892e5dc2b736b6ced169fd3b6694bc89b0b60ec0e7f0f9f769c

def Tape25 : Rows := ReadTape 7 11 103 0x15aab4d6dad958a9f06abf57a9e03ab3572add3b09556aa558aaf4e8280aa3484154fa9d4801d1ea394641d13a200a68d12a1e0e84d06a040e68508a0b40424cf9f93ec1cf89eb3c41cce9ef3d2780499b3ae75039993a273ce60938670029bd3766e039b53666c038f519a58039591e632cae092a6544788c92ac2ca39452563b0493b2824fc948ea164cc9893926e49c740d24247c720722a46c8c8e212434859132223805012062e828ff1fa2e038b1156288387d16e2bc548a01624c4887b11a22c440d1062043f070d619c307c012144258420dfbc27849080241982d049e7047ed0620ac1179a15fac0b81502424048070081c007feff9e3047baf71e5bc408f5ded3d9794f0c2bd37a4f59eabc978418037c02de1bd026e6dc563a7508c780af802b6569025aab5d688359ab216283564ac012ad556aa81aa702a915102542a7c128d50c0944a8b50a0d40014f69d939834d0052d014ae95412544a29481a4b4928501a4648890d0884480051c8146c8d01233462091201434855090340a04f08138a04d98131a04b9812b404a40125a048a81004180801d4046b8118c0400ae020049010fe0437010a2041f81048040601 ++
  ReadTape 7 11 54 0x6f2ca992b1ee2cba61b29e48c778aae8da3df81f796e1da5b2f5a6acd4994b23639c5173e8d50da073ca6ac5286308a09bfb6deab923ef935bd328e45c7189ee75a05a8b294427842fbd86edfda1b27596aad4594321e36c4b7328bcff9dd34e2742e83d03dfcef02bbb36f6cfd91ac754ea1c9f90b1ae24b976768b4fe9db34a26c2d83b039fc6ee2f93ae502dd1936e483dcdb97265c809906e082db5902e003db1b5f1fdbf098cc0ec3c640b60ec0c620f185b505af317db407aeb5ce2eb66131101d39884169ad338801e1e03a530e82d25a470e03d1da374668bd15a273f67dcf99b73666bcb195f2b5a6b4567ea6d4ba91396724e38fb1ee0440780cf1cf686d079fece0401a12cd82d03a02cd03cf39db3959808033bd97059d339d96079c337e6ea981334665cc364c200ccd6481663cc56441e5fcbd976a504cb796b2cd498f814061ac3185705dffbe132dfa08c2f853055febdf329f987c27826fedee992fc835edbc577aec84bd579ef4de1bbb762603eb1179af2de0bb975e5fbea0f51e9658c07622a352bb1412c2d84a8b4aac385b03602bc567a8616bdd7eafb5deb35420d5d2b9d64a8012b7571ae158e9f85

def Tape26 : Rows := ReadTape 7 11 107 0x290525a44ef024fd9d938a8a849f93ae89d119c332034fb9d54428750d9c131c3ce99bf42c1ce8a1341e6f4c60b39e83504a0737662869cd40a804ff9fd37262079b73e814f89ed36a61849eb3ce794d99841678cef9dd3b66c4c10d33e66829980404b996f2d01cb69660a590194b24814a39200a41ca191c0e5048d0520a4f48b0720637c9d914124e489052024d487071fe3749990c123f46d93121424a792f2101c768e40a3ac71051d238028d119c14638c00a2ec628be0e2e4618bc0e248188516a23838b115a20c3c88c162ac538a51021dc450d14627c4e89b0fe1d4440f132218287a061bc380503202c2a0702e14426808fc42c0a84b08e114037e01a04c2183f07a0ec1c804fbc44018360a0cc17800fb8241682904dffbed0b04a0840f81d035ff3ec0efd40807c8f8813e102f39e63cb794f25e43c67802003ad02eadd482750e99d28372405cc39104e59ca39006e39c6b8c716e29c4b88700dfdbf104158318e0100bdd7b02009fd3f02000133a66048f9111c3060102203040001e03be08d898b040001722e208af81005640800051c080004b00800045008560200280100001f010000118100000581 ++
  ReadTape 7 11 65 0x6690399c0e66bf60b3201cc77e41662bf00b5b6b5d69acf596b1cc197f2f65dbed7d6fa590ad159eb354aa66ecdce6b82dabb56eacd57aab54ea8cb996f2d659be77caf8d8facb592b1d62a934ca4b49592924e3e46b764e6f581ec9792723e44c7d8f31d637c698b715e29c4d88f0fd44a834f66bcd69a91de39bfd7f8fe9e2b9a63a8fd119c4364630828e91ac314568910fc1b5564ac7b8b01e48c778a81e46c738a26abfb0b9171c6270790f1b6259a6fe42e42c6b892693f80b8cf1102c658841631c400b0f01c3a070e01000005e2bbd766f604bd57a2f3de1bbb762603eb1179af25e0bb975e5fbea0f76eeb02baa0405a50371edf5b20602e35bdb6368c25a103716de5b097cfa42dc4b776bed004b3c06e1dbab5d2f5f405b856e6d6d9d978f9c35b8b580adbdabb360edb5aab340ed481b5165c15a7b2c080592036440d83aed585ef84b035d2afbdd0954ebfd72abaf6c2d7eae3571ed04aa55f2b7d5a7b016a8d39af75baacbd70d5b6ac3d607542b5d567a812a7d38ad5555e985a9d4deb4d547a416a1d40a78f102542a7f4ede184a7d4e9e103a5f4ba96bbf094a693d2477c1290d28a4d48dde85 ++
  ReadTape 7 11 16 0x363e88d0da0f3fe11c1f832ce42c7a2ee9d0386d403f62e9ed0e0f6269dd0a0f61e9cd0984026c2d37a081ec1d35a070704d81a674060d099ef3ce76ce582303603b30ee1cfb84d30334b67a05a573c02d299df0383d279d41692ce98141e91ce78101ed4da7b4b68ed0d9fb5b38e70cdf9bb01601c01656bcd78aef5329abb673ce0b4818d519ab34665cc37f2fd5f7b26ed5ce8b

def Tape27 : Rows := ReadTape 7 11 80 0xb8b70e9483b854a0100b796eadc5278c616dcdb7a4d18825b6a4b1841db0b5d6b2d4d248c01ad6dabb5148e2f85b5569e9145e09676d15a1b3765ec906b3f67acd596b2214051d9cb32c1d1ba353926504a3145e8b4e3992168a4fd9d93882511a253f275ce19901a8750da1f3ee754e098e1e854e99be0e83d089d137a6305a0940e82ce79bb31435009ff3fa80ce69b93103cf99b60a7b4f79b530c24f39e53d26ccc20b3be774ed9e1362608694d25e42038b311c14568af1181c538a5152228489f13a26c508881625c4304021a4087e80e1943180efcc242f85d0b6033f28561a14c0c80a0e13427817011f88584708a1240a806fc0341f83d07610409804fbe0e088350041417831001f70482904e0abff7da160840f81d045ff3ec81a1def3dc7b2f55e80579af31e5bca792f2033b976eed01bac02ea5d50274ce95d38372ee44139472ae4018071805c538904e15c1826fedf81006e405b836f04b4d692d106b25640258cb1412ac02ac5558255eab95503546a8012a6544a7c1a8750ca1528844ee9d812744e6092b253049652aa52069140a4a48809242474860d1aa32048e11a231068590a8242284d0903 ++
  ReadTape 7 11 32 0xdcdb6360ebad35a4b45e81ce998f0ae0ec0b7e6c2d6aaab2a64cc867a7bd4b6f2dcbb5f606b9d33a4745680ce798b0a60dc097e2f3d84ad35525449890af4b7998dc7b8b70ee0dbfb7b4867ecfb9f305e0ac13666c1580afa476a6d3da5b47686cfd219c73866fcdd80b00e00b2b5e6bc57776ce79c16d52db37666cbd95b276466dcd99aeffdfebfb652bad73ae15b2524a293f26f6316d6dad75a6b3d65ac73065fcbd976fb5f5be9642b4567accecdce6b729abb56eacd57aab54ea8cb996f2d659be77caf8d8facb592b1d6292d2564a493764e6f579ad4da97526a3d45a874be58caf95af85efbdd63ab055eab755e48c8f9192222469f3194b2864ec838c2a3c7a0f93f26e40c5f51a3c86c998ff175458f01724e47c895102646c8750c1e42a8408063cc758df1a5418ee1b1ce36c675023b05c6b8ca9fc75098c69f474078af14e26c4787e9ec730f8a312e22c3d4f23906c498870ed3b8e2171061ca751c02619c2d8481de3bbf76af4de50b7a2f202bc378015dbbbb7701dd6bab762eb84b9f732e55c1b6b74a964661172ee4dc0b6974295c650f722dfdb3b9b4aa3206 ++
  ReadTape 7 11 4 0x37c6eadb9b175f69ed2da1f3d669b175feb955d95f286473db6f6b616628c4f48677799dd3b6f626bdd3ba5742e78ccf626be56fab52b64f48b7b0de56b28adda577dee8db5b0f5e69cd29a3742677ccd86308607bf7622bdd6eab32b24ec8a7aede16aa89dd86f796e7db3b0b5de9bd27a0b3ae64b0d5aeab4aa93521dea11

def tapes : ℕ → Rows
  | 0 => Tape0
  | 2 => Tape2
  | 3 => Tape3
  | 4 => Tape4
  | 5 => Tape5
  | 6 => Tape6
  | 7 => Tape7
  | 8 => Tape8
  | 9 => Tape9
  | 10 => Tape10
  | 11 => Tape11
  | 12 => Tape12
  | 13 => Tape13
  | 14 => Tape14
  | 15 => Tape15
  | 16 => Tape16
  | 17 => Tape17
  | 18 => Tape18
  | 19 => Tape19
  | 20 => Tape20
  | 21 => Tape21
  | 22 => Tape22
  | 23 => Tape23
  | 24 => Tape24
  | 25 => Tape25
  | 26 => Tape26
  | 27 => Tape27
  | _ => []

def dataTest (i : ℕ) : Bool := validBasisIndex inputRow col 28 4 i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk0 : (List.range' 0 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk1 : (List.range' 128 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk2 : (List.range' 256 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk3 : (List.range' 384 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk4 : (List.range' 512 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk5 : (List.range' 640 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk6 : (List.range' 768 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk7 : (List.range' 896 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk8 : (List.range' 1024 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk9 : (List.range' 1152 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk10 : (List.range' 1280 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk11 : (List.range' 1408 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk12 : (List.range' 1536 128).all dataTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem dataChunk13 : (List.range' 1664 128).all dataTest = true := by decide +kernel

theorem dataOK (i : ℕ) (hi : i < 1792) : dataTest i = true := by
  exact (interval_join (lo := 0) (split := 896) (hi := 1792)
    (interval_join (lo := 0) (split := 384) (hi := 896)
    (interval_join (lo := 0) (split := 128) (hi := 384)
    (interval_chunk (lo := 0) (len := 128) dataChunk0)
    (interval_join (lo := 128) (split := 256) (hi := 384)
    (interval_chunk (lo := 128) (len := 128) dataChunk1)
    (interval_chunk (lo := 256) (len := 128) dataChunk2)))
    (interval_join (lo := 384) (split := 640) (hi := 896)
    (interval_join (lo := 384) (split := 512) (hi := 640)
    (interval_chunk (lo := 384) (len := 128) dataChunk3)
    (interval_chunk (lo := 512) (len := 128) dataChunk4))
    (interval_join (lo := 640) (split := 768) (hi := 896)
    (interval_chunk (lo := 640) (len := 128) dataChunk5)
    (interval_chunk (lo := 768) (len := 128) dataChunk6))))
    (interval_join (lo := 896) (split := 1280) (hi := 1792)
    (interval_join (lo := 896) (split := 1024) (hi := 1280)
    (interval_chunk (lo := 896) (len := 128) dataChunk7)
    (interval_join (lo := 1024) (split := 1152) (hi := 1280)
    (interval_chunk (lo := 1024) (len := 128) dataChunk8)
    (interval_chunk (lo := 1152) (len := 128) dataChunk9)))
    (interval_join (lo := 1280) (split := 1536) (hi := 1792)
    (interval_join (lo := 1280) (split := 1408) (hi := 1536)
    (interval_chunk (lo := 1280) (len := 128) dataChunk10)
    (interval_chunk (lo := 1408) (len := 128) dataChunk11))
    (interval_join (lo := 1536) (split := 1664) (hi := 1792)
    (interval_chunk (lo := 1536) (len := 128) dataChunk12)
    (interval_chunk (lo := 1664) (len := 128) dataChunk13))))) i (Nat.zero_le _) hi



def closeTest (i : ℕ) : Bool := localReplayCached inputRow (fun k => setIndices 11 0 (col k)) 6 i (tapes i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk0 : (List.range' 0 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk1 : (List.range' 1 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk2 : (List.range' 2 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk3 : (List.range' 3 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk4 : (List.range' 4 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk5 : (List.range' 5 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk6 : (List.range' 6 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk7 : (List.range' 7 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk8 : (List.range' 8 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk9 : (List.range' 9 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk10 : (List.range' 10 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk11 : (List.range' 11 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk12 : (List.range' 12 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk13 : (List.range' 13 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk14 : (List.range' 14 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk15 : (List.range' 15 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk16 : (List.range' 16 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk17 : (List.range' 17 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk18 : (List.range' 18 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk19 : (List.range' 19 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk20 : (List.range' 20 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk21 : (List.range' 21 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk22 : (List.range' 22 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk23 : (List.range' 23 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk24 : (List.range' 24 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk25 : (List.range' 25 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk26 : (List.range' 26 1).all closeTest = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem closeChunk27 : (List.range' 27 1).all closeTest = true := by decide +kernel

theorem closeOK (i : ℕ) (hi : i < 28) : closeTest i = true := by
  exact (interval_join (lo := 0) (split := 14) (hi := 28)
    (interval_join (lo := 0) (split := 7) (hi := 14)
    (interval_join (lo := 0) (split := 3) (hi := 7)
    (interval_join (lo := 0) (split := 1) (hi := 3)
    (interval_chunk (lo := 0) (len := 1) closeChunk0)
    (interval_join (lo := 1) (split := 2) (hi := 3)
    (interval_chunk (lo := 1) (len := 1) closeChunk1)
    (interval_chunk (lo := 2) (len := 1) closeChunk2)))
    (interval_join (lo := 3) (split := 5) (hi := 7)
    (interval_join (lo := 3) (split := 4) (hi := 5)
    (interval_chunk (lo := 3) (len := 1) closeChunk3)
    (interval_chunk (lo := 4) (len := 1) closeChunk4))
    (interval_join (lo := 5) (split := 6) (hi := 7)
    (interval_chunk (lo := 5) (len := 1) closeChunk5)
    (interval_chunk (lo := 6) (len := 1) closeChunk6))))
    (interval_join (lo := 7) (split := 10) (hi := 14)
    (interval_join (lo := 7) (split := 8) (hi := 10)
    (interval_chunk (lo := 7) (len := 1) closeChunk7)
    (interval_join (lo := 8) (split := 9) (hi := 10)
    (interval_chunk (lo := 8) (len := 1) closeChunk8)
    (interval_chunk (lo := 9) (len := 1) closeChunk9)))
    (interval_join (lo := 10) (split := 12) (hi := 14)
    (interval_join (lo := 10) (split := 11) (hi := 12)
    (interval_chunk (lo := 10) (len := 1) closeChunk10)
    (interval_chunk (lo := 11) (len := 1) closeChunk11))
    (interval_join (lo := 12) (split := 13) (hi := 14)
    (interval_chunk (lo := 12) (len := 1) closeChunk12)
    (interval_chunk (lo := 13) (len := 1) closeChunk13)))))
    (interval_join (lo := 14) (split := 21) (hi := 28)
    (interval_join (lo := 14) (split := 17) (hi := 21)
    (interval_join (lo := 14) (split := 15) (hi := 17)
    (interval_chunk (lo := 14) (len := 1) closeChunk14)
    (interval_join (lo := 15) (split := 16) (hi := 17)
    (interval_chunk (lo := 15) (len := 1) closeChunk15)
    (interval_chunk (lo := 16) (len := 1) closeChunk16)))
    (interval_join (lo := 17) (split := 19) (hi := 21)
    (interval_join (lo := 17) (split := 18) (hi := 19)
    (interval_chunk (lo := 17) (len := 1) closeChunk17)
    (interval_chunk (lo := 18) (len := 1) closeChunk18))
    (interval_join (lo := 19) (split := 20) (hi := 21)
    (interval_chunk (lo := 19) (len := 1) closeChunk19)
    (interval_chunk (lo := 20) (len := 1) closeChunk20))))
    (interval_join (lo := 21) (split := 24) (hi := 28)
    (interval_join (lo := 21) (split := 22) (hi := 24)
    (interval_chunk (lo := 21) (len := 1) closeChunk21)
    (interval_join (lo := 22) (split := 23) (hi := 24)
    (interval_chunk (lo := 22) (len := 1) closeChunk22)
    (interval_chunk (lo := 23) (len := 1) closeChunk23)))
    (interval_join (lo := 24) (split := 26) (hi := 28)
    (interval_join (lo := 24) (split := 25) (hi := 26)
    (interval_chunk (lo := 24) (len := 1) closeChunk24)
    (interval_chunk (lo := 25) (len := 1) closeChunk25))
    (interval_join (lo := 26) (split := 27) (hi := 28)
    (interval_chunk (lo := 26) (len := 1) closeChunk26)
    (interval_chunk (lo := 27) (len := 1) closeChunk27)))))) i (Nat.zero_le _) hi

set_option maxRecDepth 14000 in
set_option maxHeartbeats 18000000 in
theorem projOK : projectIndexed inputRow rename projSeed (formulaLinear (ring 6 18) 0 1) = true :=
  by decide +kernel

theorem lower : ¬ derive (formula (ring 6 18) 0 1) 4 ∅ := by
  rw [← formulaLinear_eq]
  apply project_lower _ ((collectIndexed inputRow 1792).map ofCodes) rename 4
    (projectIndexed_sound boundedRows_bound projOK)
  exact localLowerFrom inputRow 28 1792 11 col tapes boundedRows_bound
    (by decide) dataOK (fun i hi => by simpa only [closeTest, localReplayCached_eq] using closeOK i hi)

end
end PEqualNP.Outside.L_lib_28409_aux

theorem PEqualNP.Outside.L_lib_28409 :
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
    ¬ Der (Cls (Ring 6 18) 0 1) 4 ∅ := by
  exact PEqualNP.Outside.L_lib_28409_aux.lower
