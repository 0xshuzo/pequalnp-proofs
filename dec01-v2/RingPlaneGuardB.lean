import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingEscapeCost

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def sat (assignment : ℕ) (c : Clause) : Prop :=
  ∃ l ∈ c, assignment.testBit l.1 = l.2

instance (assignment : ℕ) (c : Clause) : Decidable (sat assignment c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, assignment.testBit l.1 = l.2))

theorem resolution_sound (F : List Clause) (w : ℕ) (c : Clause) (m : ℕ)
    (ok : ∀ a ∈ F, sat m a) (der : Der F w c) : sat m c := by
  apply der (sat m) ok
  intro p n x hp hn _ _ _ _
  cases hx : m.testBit x
  · obtain ⟨l,hl,he⟩ := hp
    have ne : l ≠ (x,true) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩
  · obtain ⟨l,hl,he⟩ := hn
    have ne : l ≠ (x,false) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩



abbrev Lit := ℕ × Bool

theorem sat_mono {m : ℕ} {u v : Clause} (sub : u ⊆ v) (hu : sat m u) : sat m v := by
  obtain ⟨l,hl,hv⟩ := hu
  exact ⟨l,sub hl,hv⟩

theorem res_sat {m x : ℕ} {P N : Clause} (hp : sat m P) (hn : sat m N) :
    sat m (P.erase (x,true) ∪ N.erase (x,false)) := by
  cases hx : m.testBit x
  · obtain ⟨l,hl,he⟩ := hp
    have ne : l ≠ (x,true) := by
      rintro rfl
      simp [hx] at he
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩
  · obtain ⟨l,hl,he⟩ := hn
    have ne : l ≠ (x,false) := by
      rintro rfl
      simp [hx] at he
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩

theorem evades {V H M : ℕ} (w : ℕ) (F : List Clause) (vertex : Fin V → ℕ)
    (hard : Fin H → Clause) (model : Fin M → ℕ) (sign : Fin H → Fin V → Bool)
    (small : ∀ c ∈ F, c.card ≤ w)
    (valid : ∀ c ∈ F, ∀ l ∈ c, ∃ j, vertex j = l.1)
    (satF : ∀ m, ∀ c ∈ F, sat (model m) c)
    (noF : ∀ i, ∀ c ∈ F, ¬ c ⊆ hard i)
    (width : ∀ i, (hard i).card = w)
    (step : ∀ i j, (vertex j,true) ∈ hard i ∨ (vertex j,false) ∈ hard i ∨
       ∀ l ∈ hard i, (∃ k, hard k = insert (vertex j,sign i j) ((hard i).erase l)) ∨
          ∃ m, ¬ sat (model m) (insert (vertex j,sign i j) ((hard i).erase l)))
    {c : Clause} (der : Der F w c) : ∀ i, ¬ c ⊆ hard i := by
  let R : Clause → Prop := fun a => a.card ≤ w ∧ (∀ l ∈ a, ∃ j, vertex j = l.1) ∧
    (∀ m, sat (model m) a) ∧ ∀ i, ¬ a ⊆ hard i
  have inv : R c := by
    apply der R
    · intro a ha
      exact ⟨small a ha, valid a ha, fun m => satF m a ha, fun i => noF i a ha⟩
    · intro P N x hP hN hp hn _ bound
      rcases hP with ⟨pwidth,pval,psat,pout⟩
      rcases hN with ⟨nwidth,nval,nsat,nout⟩
      refine ⟨bound, ?_, fun m => res_sat (psat m) (nsat m), ?_⟩
      · intro l hl
        rcases Finset.mem_union.mp hl with a|a
        · exact pval l (Finset.mem_of_mem_erase a)
        · exact nval l (Finset.mem_of_mem_erase a)
      · intro i sub
        obtain ⟨j,hx⟩ := pval (x,true) hp
        change vertex j = x at hx
        subst x
        have incl : ∀ (A : Clause) (b : Bool), (A.erase (vertex j,b) ⊆ hard i) →
            A ⊆ insert (vertex j,b) (hard i) := by
          intro A b h l hl
          by_cases eq : l = (vertex j,b)
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · exact Finset.mem_insert.mpr (Or.inr (h (Finset.mem_erase.mpr ⟨eq, hl⟩)))
        have psub := incl P true (fun _ ht => sub (Finset.mem_union_left _ ht))
        have nsub := incl N false (fun _ ht => sub (Finset.mem_union_right _ ht))
        by_cases p : (vertex j,true) ∈ hard i
        · exact pout i (by simpa [Finset.insert_eq_of_mem p] using psub)
        by_cases n : (vertex j,false) ∈ hard i
        · exact nout i (by simpa [Finset.insert_eq_of_mem n] using nsub)
        have cert := ((step i j).resolve_left p).resolve_left n
        have finish (A : Clause) (hw : A.card ≤ w) (ht : (vertex j,sign i j) ∈ A)
            (ha : A ⊆ insert (vertex j, sign i j) (hard i)) (hs : ∀ m, sat (model m) A)
            (ho : ∀ k, ¬ A ⊆ hard k) : False := by
          have outside : (vertex j,sign i j) ∉ hard i := by
            cases e : sign i j
            · exact n
            · exact p
          have miss : ∃ l ∈ hard i, l ∉ A := by
            by_contra! all
            have inc : insert (vertex j,sign i j) (hard i) ⊆ A := Finset.insert_subset ht all
            have card := Finset.card_le_card inc
            rw [Finset.card_insert_of_notMem outside,width i] at card
            omega
          obtain ⟨l,hl,hm⟩ := miss
          have fits : A ⊆ insert (vertex j,sign i j) ((hard i).erase l) := by
            intro v hv
            rcases Finset.mem_insert.mp (ha hv) with h|h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun eq => hm (eq ▸ hv),h⟩))
          rcases cert l hl with ⟨k,hk⟩|⟨m,hm'⟩
          · exact ho k (hk ▸ fits)
          · exact hm' (sat_mono fits (hs m))
        cases eq : sign i j
        · exact finish N nwidth (by simpa [eq] using hn) (by simpa [eq] using nsub) nsat nout
        · exact finish P pwidth (by simpa [eq] using hp) (by simpa [eq] using psub) psat pout
  exact inv.2.2.2

def fullMask : ℕ := 2^180-1
def joins {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => f a ||| joins f as

private theorem joined {α : Type} (f : α → ℕ) (xs : List α) (j : ℕ)
    (h : (joins f xs).testBit j = true) : ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [joins] at h
  | cons x xs ih =>
    have split : (f x).testBit j = true ∨ (joins f xs).testBit j = true := by
      simpa only [joins,Nat.testBit_or,Bool.or_eq_true] using h
    rcases split with hx|ht
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨v,hv,good⟩ := ih ht
      exact ⟨v,by simp [hv],good⟩

abbrev Record (M K : ℕ) := List (Fin M) × List (Fin 180 × Fin K)

def combine {M K} (model : Fin M → ℕ) (raw : List Lit) (direction : ℕ)
    (r : Record M K) : ℕ :=
    joins (fun l : Lit => 2^l.1) raw ||| joins (fun e : Fin 180 × Fin K => 2^e.1.val) r.2 |||
    (direction &&& joins (fun m => fullMask ^^^ model m) r.1) |||
    ((fullMask ^^^ direction) &&& joins model r.1)

private theorem joined_pow {α : Type} (f : α → ℕ) (xs : List α) (j : ℕ)
    (h : (joins (fun a => 2^f a) xs).testBit j = true) : ∃ a ∈ xs, f a = j := by
  obtain ⟨a,ha,he⟩ := joined _ _ _ h
  exact ⟨a,ha, by simpa [Nat.testBit_two_pow,eq_comm] using he⟩

private theorem insert_bad {m x : ℕ} {s : Bool} {c : Clause}
    (different : m.testBit x ≠ s) (falsifies : ¬ sat m c) : ¬ sat m (insert (x,s) c) := by
  rintro ⟨l,hl,hb⟩
  rcases Finset.mem_insert.mp hl with h|h
  · subst l
    exact different hb
  · exact falsifies ⟨l,h,hb⟩

theorem compressed_guard {M K} (model : Fin M → ℕ) (hard : Fin K → Clause)
    (raw : List Lit) (dir : ℕ) (r : Record M K) (l : Lit) (x : Fin 180)
    (hp : (x.val,true) ∉ raw.toFinset) (hn : (x.val,false) ∉ raw.toFinset)
    (models : ∀ m ∈ r.1, ¬ sat (model m) (raw.toFinset.erase l))
    (neighbors : ∀ p ∈ r.2, hard p.2 = insert (p.1.val,dir.testBit p.1.val) (raw.toFinset.erase l))
    (covered : combine model raw dir r = fullMask) :
    (∃ k, hard k = insert (x.val,dir.testBit x.val) (raw.toFinset.erase l)) ∨
       ∃ m, ¬ sat (model m) (insert (x.val,dir.testBit x.val) (raw.toFinset.erase l)) := by
  have allbits : fullMask.testBit x.val = true := by
    change (2^180-1).testBit x.val = true
    rw [Nat.testBit_two_pow_sub_one] <;> simp [x.isLt]
  have h := congrArg (fun n : ℕ => n.testBit x.val) covered
  have outside : (joins (fun a : Lit => 2^a.1) raw).testBit x.val = false := by
    cases e : (joins (fun a : Lit => 2^a.1) raw).testBit x.val
    · rfl
    · obtain ⟨a,ha,eq⟩ := joined_pow Prod.fst raw x.val e
      obtain ⟨j,s⟩ := a
      change j = x.val at eq
      subst j
      cases s
      · exact (hn (List.mem_toFinset.mpr ha)).elim
      · exact (hp (List.mem_toFinset.mpr ha)).elim
  by_cases hinted : (joins (fun e : Fin 180 × Fin K => 2^e.1.val) r.2).testBit x.val = true
  · obtain ⟨p,hp',eq⟩ := joined_pow (fun e : Fin 180 × Fin K => e.1.val) r.2 x.val hinted
    exact Or.inl ⟨p.2,by simpa only [eq] using neighbors p hp'⟩
  · have hfalse := Bool.eq_false_iff.mpr hinted
    cases dirBit : dir.testBit x.val
    · have good : (joins model r.1).testBit x.val = true := by
        simpa [combine,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,outside,hfalse,dirBit,allbits] using h
      obtain ⟨m,hm,hv⟩ := joined _ _ _ good
      exact Or.inr ⟨m,insert_bad (by simp [hv]) (models m hm)⟩
    · have good : (joins (fun m => fullMask ^^^ model m) r.1).testBit x.val = true := by
        simpa [combine,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,outside,hfalse,dirBit,allbits] using h
      obtain ⟨m,hm,hv⟩ := joined _ _ _ good
      have ne : (model m).testBit x.val ≠ true := by
        simpa [Nat.testBit_xor,allbits] using hv
      exact Or.inr ⟨m,insert_bad ne (models m hm)⟩

end RingEscapeCost
