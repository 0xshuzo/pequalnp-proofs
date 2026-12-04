import PEqualNP.Defs

namespace PEqualNP.Outside.Draft17094
variable {R : ℕ → ℕ}
def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75b77bb7) 64) 0x0)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88524 64) 0x912222428a488448) 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25294a495554a 64) 0x4891249224400000) 64) 0x0) 64) 0x0)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x318c618a 64) 0x28c01c386d80600c) 64) 0xe8618303360410c1) 64) 0xca98000000000000) 64) 0x12c6318628a31) 64) 0x270e1b6458977a18) 64) 0x60c1dd8104307bb7) 64) 0xaaaaaaaaaaaaaaaa)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6340001a2 64) 0x80061d8061870e1c) 64) 0x2492a5702215600) 64) 0x4cc0000000000000) 64) 0x18d015268a2a5) 64) 0x85249821d38702db) 64) 0x6eddc001758003b0) 64) 0xcccccccccccccccc)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6800d01a8 64) 0xa06c03b6c076015) 64) 0x6b01b8057045c048) 64) 0x8e08000000000000) 64) 0x1a843406a0281) 64) 0xa40c9a01d0077ac0) 64) 0x6e01dc0170000380) 64) 0xf0f0f0f0f0f0f0f0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b5a001aa 64) 0xa006dd806db0001d) 64) 0xa249224756f11401) 64) 0xe880000000000000) 64) 0x1286a00420801) 64) 0x3648134c00077800) 64) 0x1ddbc00007800) 64) 0xff00ff00ff00ff00)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b5ad6c00 64) 0x6ddbb00000019) 64) 0xcb6c000666e594d8) 64) 0x0) 64) 0x1ad6b5b420001) 64) 0xb76ed20881277adb) 64) 0x1ddbd75b70000) 64) 0xffff0000ffff0000)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b5ad6daa 64) 0xaad000000000001d) 64) 0xeb6db36004800091) 64) 0x10000000000000) 64) 0x1ad43526aa2a4) 64) 0x102077adb) 64) 0x6edc000000000000) 64) 0xffffffff00000000)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75b77bb7) 64) 0xa0cc00cca3cf028a)
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol m T q (insert (a ^^^ m) S) → Sol m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S →
      Sol m T q (insert (op d a b) S) → Sol m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (Finset.mem_coe.2 (Finset.mem_singleton_self T))
  | @un k t a U _ ih =>
    refine .un (a := a) (Finset.mem_coe.2 (Finset.mem_insert_self a U)) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (Finset.mem_coe.2 (Finset.mem_insert_self a _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b U))) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, Nat.zero_le q, 0, {T}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, Nat.succ_le_succ hk, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol m T q (C m S')) :
    Sol m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol m T q (C m S')) :
    Sol m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;>
    simp only [phi, Finset.mem_insert, Finset.mem_erase, ne_eq]
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h1, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h2, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;>
    simp only [phi, Finset.mem_insert, Finset.mem_erase, ne_eq]
  · constructor
    · rintro (rfl | ⟨hne, rfl | rfl | hx⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨hne, hx⟩))
    · rintro (rfl | rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h1, Or.inl rfl⟩
      · exact Or.inr ⟨h2, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr (Or.inr hx)⟩
  · constructor
    · rintro (rfl | ⟨hne, rfl | hx⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hne, hx⟩)
    · rintro (rfl | rfl | ⟨hne, hx⟩)
      · exact Or.inr ⟨h3, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, Or.inr hx⟩
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [Nat.testBit_and, op_bit, Bool.cond_true, Bool.cond_false] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases n.testBit i <;> rfl
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hn
  simp only [Nat.testBit_and] at h ⊢
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hm : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol n (T &&& n) q (C n (Im n S'))) :
    Sol n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol n (T &&& n) q (C n (Im n S'))) : Sol n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp only [sepb, Bool.cond_true, Bool.cond_false] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, Finset.mem_insert_self a U, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp only [sepb, Bool.cond_true, Bool.cond_false] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · exact Finset.mem_insert_self g U
  · simp only [Finset.mem_insert] at hc ⊢
    rcases hc with rfl | rfl | hc
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr rfl) h
    · exact Or.inr hc
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; rcases hb with h' | h' | h'; exact q (Or.inl h'); exact q (Or.inr h'); exact hg h'
  · rintro rfl; rcases ha with h' | h' | h'; exact p (Or.inl h'); exact p (Or.inr h'); exact hg h'
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp only [Finset.mem_singleton] at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h))
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 ha).resolve_left h)
    · split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hb).resolve_left h)
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, ite_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, ite_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, ite_true, ite_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, ite_true, ite_false]; omega
          · simp only [q1, q2, ite_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem ((Finset.mem_insert.1 hcS).resolve_left h)
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q2, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q3, q4, ite_true, ite_false]; rw [ite_eq_right (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, ite_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, ite_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, ite_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, ite_true, ite_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, ite_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 h1).resolve_left q1)
              have h2' : c2 = b ∨ c2 ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 h2).resolve_left q2)
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, ite_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, ite_true, ite_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, ite_true, ite_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, ite_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := Finset.mem_insert.1 (by rwa [Finset.insert_comm, Finset.mem_insert, or_iff_right q1] at h1)
              have h2' : c2 = a ∨ c2 ∈ U := Finset.mem_insert.1 (by rwa [Finset.insert_comm, Finset.mem_insert, or_iff_right q2] at h2)
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 242
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def stA {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def childC (f : Nat → List W → Bool) (d : Bool) (l g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st z (fun z => mk (fun r => Bool.rec (motive := fun _ => Bool) (f z r)
      (Bool.rec (motive := fun _ => Bool) false (f z r) (Nat.beq (cov true l r) l)) d)))
    (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def hasDup (pj s : Nat) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land (Nat.xor w.s s) pj) 0)) v
def dedLoop (ud : Bool) (P : List Nat) (skip xy s : Nat) (v : List W) (bt : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (List.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
      (fun pj _ ih sk x b =>
        stA (ih (Nat.shiftRight sk 5) (Nat.shiftRight x 5) (Nat.shiftLeft b 5)) fun rest =>
          Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat) rest (Nat.add b rest)
              (Bool.rec (motive := fun _ => Bool) (hasDup pj s v) true (Nat.beq (Nat.land x 1) 1)))
            rest (Nat.beq (Nat.land sk 1) 1))
      P skip xy bt)
    ud
def mid (ud : Bool) (P : List Nat) (f : Nat → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (a c : W) (da dc s x y : Nat) : Bool :=
  st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) fun z1 =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub z1 (dedLoop ud P (Nat.lor a.c c.c) (Nat.lor x y) s v 1)) fun z2 =>
        Bool.rec (motive := fun _ => Bool) false
          (kids (childC (fun z' r' => f z' r' ((s, a.s, c.s) :: hist)) d l g) e n z2 a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v))
          (Nat.beq (Nat.land z2 g) g))
      (Nat.beq (Nat.land z1 g) g)
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (ud : Bool) (P : List Nat) (f : Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (m g e n z q : Nat) (v r : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true)
    ((Bool.rec (motive := fun _ => Bool)
      ((st (Nat.xor a.s m) (fun s =>
        (st (Nat.sub (Nat.sub z a.c) (dedLoop ud P a.c 0 s v 1)) (fun z1 =>
          Bool.rec (motive := fun _ => Bool) false
            (ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v' =>
              (Bool.rec (motive := fun _ => Bool)
                ((Bool.rec (motive := fun _ => Bool) (false) (childC (fun zz rr => f s zz rr ((s, a.s, 0) :: hist)) false 0 g (fun h => h v') (Nat.sub z1 a.c)) (Nat.ble (Nat.succ n) e)))
                (true)
                ((Bool.rec (motive := fun _ => Bool) (false) (childC (fun zz rr => f s zz rr ((s, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') z1) (Nat.ble n e))))))
            (Nat.beq (Nat.land z1 g) g))))))
      (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (ud : Bool) (P : List Nat) (f : Nat → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid ud P f d l m g e (Nat.pred n) z v hist)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def canonC (cut x : Nat) : Nat :=
  stA (Nat.land x cut) (fun xc => Bool.rec (motive := fun _ => Nat) xc 0 (Nat.beq xc cut))
def memN (x : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq x y)) l
def availC (stock : List Nat) (x : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (memN x stock) true (Nat.beq x 0)
def flatCount (cut : Nat) (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ cnt => Bool.rec (motive := fun _ => Nat) cnt (Nat.add cnt 1) (Nat.beq (canonC cut w.s) 0)) ws
def addUniqC (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (motive := fun _ => List Nat) (w :: l) l (memN w l)
def recipeStartC (cut : Nat) (stock : List Nat) (ws : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ acc => stA (canonC cut w.s) fun v => Bool.rec (motive := fun _ => List Nat) (addUniqC v acc) acc (availC stock v)) ws
def recipeCloseC (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun rec _ next acc =>
      stA (canonC cut rec.1) fun v =>
        Bool.rec (motive := fun _ => List Nat) (next acc)
          (stA (canonC cut rec.2.1) fun va =>
            stA (canonC cut rec.2.2) fun vb =>
              let acc1 := Bool.rec (motive := fun _ => List Nat) (addUniqC va acc) acc (availC stock va)
              let acc2 := Bool.rec (motive := fun _ => List Nat) (addUniqC vb acc1) acc1 (availC stock vb)
              next acc2)
          (memN v acc)) hist needed
def recipeGateC (cut : Nat) (bank : List Nat) (vc a b : Nat) : Bool :=
  stA (canonC cut a) fun ac =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool)
        (stA (canonC cut b) fun bc =>
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) (Nat.beq vc (Nat.lor ac bc)) true (Nat.beq vc (Nat.land ac bc)))
            (availC bank bc))
        (Nat.beq vc (Nat.xor ac cut))
        (Nat.beq b 0))
      (availC bank ac)
def revHist (h : List (Nat × Nat × Nat)) (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat × Nat) → List (Nat × Nat × Nat)) (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) h acc
def replayRecC (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun rec _ next bank =>
      stA (canonC cut rec.1) fun v =>
        Bool.rec (motive := fun _ => List Nat) (next bank)
          (Bool.rec (motive := fun _ => List Nat)
            (Bool.rec (motive := fun _ => List Nat) (next bank) (v :: next (v :: bank))
              (recipeGateC cut bank v rec.2.1 rec.2.2))
            (next bank) (availC bank v))
          (memN v needed)) hist bank
def lenN {α : Type} (l : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l
def allW (p : W → Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun w _ ih => Bool.rec (motive := fun _ => Bool) false ih (p w)) ws
def forceLs (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => st x fun v => ih fun r => k (v :: r)) l k
def boundClosesC (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (bound : Nat × Nat × List Nat) : Bool :=
  let (cut, lower, stock) := bound
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub k (flatCount cut v)) fun rem =>
      Bool.rec (motive := fun _ => Bool) false
        (forceLs (recipeStartC cut stock v) fun start =>
          Bool.rec (motive := fun _ => Bool) false
            (forceLs (recipeCloseC cut stock hist start) fun needed =>
              Bool.rec (motive := fun _ => Bool) false
                (forceLs (replayRecC cut needed (revHist hist []) stock) fun replay =>
                  Bool.rec (motive := fun _ => Bool) false
                    (allW (fun w => availC (app replay stock) (canonC cut w.s)) v)
                    (Nat.blt (Nat.add (lenN replay) rem) lower))
                (Nat.blt (Nat.add (lenN needed) rem) lower))
            (Nat.blt (Nat.add (lenN start) rem) lower))
        (Nat.blt rem lower))
    (Nat.blt k (Nat.add lower (lenN v)))
def knownClosesLoop (bc : List (Nat × Nat × List Nat)) (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ rest => Bool.rec (motive := fun _ => Bool) rest true (boundClosesC k v hist b)) bc
def knownClosesC (bc : List (Nat × Nat × List Nat)) (k : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (knownClosesLoop bc k v hist) (Nat.ble k 8)
def mv (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (F : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (l m g k t z : Nat) (v : List W) (hist : List (Nat × Nat × Nat)) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots ud P (fun q z v hist1 =>
      Bool.rec (motive := fun _ => Bool)
        (cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
          Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots ud P (fun q' z v hist2 =>
            Bool.rec (motive := fun _ => Bool)
              (cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
                node ud P (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v hist2 (pairsQ q q'))))
              false (knownClosesC bc (Nat.sub k 2) v hist2))
            m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v hist1)) true
            (node ud P (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v hist1 (pairsP q)))))
        false (knownClosesC bc (Nat.sub k 1) v hist1))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v hist)) true
    (node ud P (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v hist pairsN)) v.length
def look (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t z v hist => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ud bc P ih l m g k t z v hist y))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1)) fuel
def look1 (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → List (Nat × Nat × Nat) → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t z v hist => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
          Bool.rec (motive := fun _ => Bool) (mv ud bc P (look ud bc P l m g K) l m g k t z v hist y) true
            (node ud P (fun z' r' h' => ih (Nat.sub k 1) t z' r' h') (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v hist pairsS)))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma stA_eq {α : Type} (n : ℕ) (f : ℕ → α) : stA n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  have : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 67), (67, 70), (70, 74), (74, 79), (79, 83), (83, 86), (86, 89), (89, 91), (91, 95), (95, 97), (97, 102), (102, 105), (105, 109), (109, 113), (113, 117), (117, 120), (120, 124), (124, 127), (127, 130), (130, 133), (133, 136), (136, 138), (138, 143), (143, 147)]
def segsY : List (ℕ × ℕ) := [(147, 150), (150, 154), (154, 157), (157, 161), (161, 164), (164, 167), (167, 170), (170, 173), (173, 176), (176, 180), (180, 183), (183, 187), (187, 190), (190, 193), (193, 195), (195, 198), (198, 200), (200, 202), (202, 204), (204, 206), (206, 208), (208, 210), (210, 212), (212, 215), (215, 218), (218, 221), (221, 223), (223, 226), (226, 228), (228, 231), (231, 233), (233, 236), (236, 238), (238, 241)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [Bool.cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma cov_all_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hl : Live R m T k' t S) :
    Nat.beq (cov (pos' t) l v) l = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
    rw [sp_bit, hli] at hw; simp at hw
  | true =>
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
lemma childC_sound {f : ℕ → List W → Bool} {d : Bool} {l' z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hd : d = false ∨ (d = pos' t ∧ l' = l))
    (h : childC f d l' g mk z = false) : f z r = false := by
  simp only [childC, st_eq, guard_ok X hr hm hk, hmk, bR] at h
  rcases hd with rfl | ⟨rfl, rfl⟩
  · simpa using h
  · cases hp : pos' t with
    | false => rw [hp] at h; simpa using h
    | true =>
      have hc := cov_all_ok X hr hm.1
      rw [hp] at hc
      rw [hp, hc] at h
      simpa using h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, ite_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (_hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2, List.mem_toFinset]; exact hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2, List.mem_toFinset]
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') Bool.false_ne_true
        · exact absurd (f2 e') Bool.false_ne_true
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f2 e')
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f1 e')
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma pk_guard_rev : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ j < n, f j < 32) →
    Nat.beq (Nat.land (pk n f) (pk n (fun _ => 16))) (pk n (fun _ => 16)) = true → ∀ j < n, 16 ≤ f j := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hj; omega
  | succ n ih =>
    intro f hf h j hj
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun i hi => hf i (by omega)
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have he := Nat.eq_of_beq_eq_true h
    change pk (n + 1) f &&& pk (n + 1) (fun _ => 16) = pk (n + 1) (fun _ => 16) at he
    have hn16 : 16 ≤ f n := by
      have e4 := congrArg (fun x => x.testBit (5 * n + 4)) he
      rw [Nat.testBit_and, pk_succ, pk_succ, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2] at e4
      have hge : ¬ 5 * n + 4 < 5 * n := by omega
      simp only [hge, ite_false, show 5 * n + 4 - 5 * n = 4 by omega] at e4
      have h16 : (16 : ℕ).testBit 4 = true := by decide
      rw [h16, Bool.and_true] at e4
      have hlt := hf n (by omega)
      by_contra hc
      have hno : (f n).testBit 4 = false := Nat.testBit_lt_two_pow (by omega)
      rw [hno] at e4; exact Bool.noConfusion e4
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjn | rfl
    · refine ih (fun i hi => hf i (by omega)) (Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun i => ?_)) j hjn
      change ((pk n f) &&& (pk n (fun _ => 16))).testBit i = (pk n (fun _ => 16)).testBit i
      by_cases hi : i < 5 * n
      · have ei := congrArg (fun x => x.testBit i) he
        rw [Nat.testBit_and, pk_succ, pk_succ, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2] at ei
        simpa [hi, Nat.testBit_and] using ei
      · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp [show 5 * n ≤ i by omega]
    · exact hn16
def dupFlag (sk x s : ℕ) (v : List W) (pj : ℕ) : ℕ :=
  if sk.testBit 0 then 0 else if (x.testBit 0 || hasDup pj s v) then 1 else 0
lemma dupFlag_le (sk x s : ℕ) (v : List W) (pj : ℕ) : dupFlag sk x s v pj ≤ 1 := by
  unfold dupFlag; split_ifs <;> omega
lemma dedLoop_eq (ud : Bool) (P : List ℕ) : ∀ (k skip xy s : ℕ) (v : List W),
    dedLoop ud P skip xy s v (2 ^ (5 * k)) =
      2 ^ (5 * k) * pk P.length (fun j => bif ud then dupFlag (skip >>> (5 * j)) (xy >>> (5 * j)) s v (P.getD j 0) else 0) := by
  cases ud
  · intro k skip xy s v; simp [dedLoop, pk]
  induction P with
  | nil => intro k skip xy s v; simp [dedLoop, pk]
  | cons pj Ps ih =>
    intro k skip xy s v
    have e1 : Nat.shiftLeft (2 ^ (5 * k)) 5 = 2 ^ (5 * (k + 1)) := by
      change (2 ^ (5 * k)) <<< 5 = _
      rw [Nat.shiftLeft_eq, show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]
    have land1 : ∀ n : ℕ, Nat.beq (Nat.land n 1) 1 = n.testBit 0 := fun n => by
      have hm : Nat.land n 1 = n % 2 := by
        change n &&& 1 = n % 2
        apply Nat.eq_of_testBit_eq; intro i; cases i <;> simp [Nat.testBit_mod_two_pow]
      rw [hm, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> decide
    have e2 := land1 skip
    have e3 := land1 xy
    have es : ∀ (m j : ℕ), Nat.shiftRight m 5 >>> (5 * j) = m >>> (5 * (j + 1)) := by
      intro m j; change (m >>> 5) >>> (5 * j) = _; rw [← Nat.shiftRight_add]; congr 1; ring
    change stA (dedLoop true Ps (Nat.shiftRight skip 5) (Nat.shiftRight xy 5) s v (Nat.shiftLeft (2 ^ (5 * k)) 5))
      (fun rest => Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) rest (Nat.add (2 ^ (5 * k)) rest)
          (Bool.rec (motive := fun _ => Bool) (hasDup pj s v) true (Nat.beq (Nat.land xy 1) 1)))
        rest (Nat.beq (Nat.land skip 1) 1)) = _
    rw [stA_eq, e1, ih (k + 1), e2, e3]
    conv_rhs => rw [List.length_cons]; unfold pk; rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Nat.shiftRight_zero, Bool.cond_true]
    have hpk : pk Ps.length (fun j => dupFlag (Nat.shiftRight skip 5 >>> (5 * j)) (Nat.shiftRight xy 5 >>> (5 * j)) s v (Ps.getD j 0)) =
        pk Ps.length (fun j => dupFlag (skip >>> (5 * (j + 1))) (xy >>> (5 * (j + 1))) s v (Ps.getD j 0)) := by
      exact pk_congr fun j _ => by rw [es, es]
    rw [hpk]
    have hpow : 2 ^ (5 * (k + 1)) = 2 ^ (5 * k) * 2 ^ 5 := by rw [show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]
    have hsum : (∑ x ∈ Finset.range Ps.length, dupFlag (skip >>> (5 * (x + 1))) (xy >>> (5 * (x + 1))) s v (Ps.getD x 0) * 2 ^ (5 * (x + 1))) =
        2 ^ 5 * pk Ps.length (fun j => dupFlag (skip >>> (5 * (j + 1))) (xy >>> (5 * (j + 1))) s v (Ps.getD j 0)) := by
      unfold pk; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
    rw [hsum]
    cases hsk : skip.testBit 0 <;> cases hxy : xy.testBit 0 <;> cases hd : hasDup pj s v <;>
      simp [dupFlag, hsk, hxy, hd, hpow] <;> ring
lemma dedLoop_pk (ud : Bool) (P : List ℕ) (skip xy s : ℕ) (v : List W) :
    dedLoop ud P skip xy s v 1 = pk P.length (fun j => bif ud then dupFlag (skip >>> (5 * j)) (xy >>> (5 * j)) s v (P.getD j 0) else 0) := by
  simpa [Nat.mul_zero, pow_zero, one_mul] using dedLoop_eq ud P 0 skip xy s v
lemma hasDup_mem {n s : ℕ} {v : List W} (h : hasDup n s v = true) :
    ∃ w ∈ v, s &&& n = w.s &&& n := by
  induction v with
  | nil => simp [hasDup] at h
  | cons w v ih =>
    change Bool.rec (hasDup n s v) true (Nat.beq (Nat.land (Nat.xor w.s s) n) 0) = true at h
    rw [bR] at h
    cases h1 : Nat.beq (Nat.land (Nat.xor w.s s) n) 0 with
    | true =>
      have e : (w.s ^^^ s) &&& n = 0 := Nat.eq_of_beq_eq_true h1
      refine ⟨w, by simp, ?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have ei := congrArg (fun x => x.testBit i) e
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ei ⊢
      cases hn : n.testBit i <;> cases hw : w.s.testBit i <;> cases hs : s.testBit i <;> simp_all
    | false =>
      rw [h1, Bool.cond_false] at h
      obtain ⟨w', hw', he⟩ := ih h
      exact ⟨w', by simp [hw'], he⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {ud : Bool} {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let dj : ℕ → ℕ := fun j => bif ud then dupFlag ((Nat.lor a.c c.c) >>> (5 * j)) ((opW d' a c).c >>> (5 * j)) (opW d' a c).s v (P.getD j 0) else 0
  have hdj_le : ∀ j, dj j ≤ 1 := fun j => by cases ud <;> simp [dj, dupFlag_le]
  have hdj_spec : ∀ j < P.length, dj j = 1 → fl a j = 0 ∧ fl c j = 0 ∧ (opW d' a c).s &&& P.getD j 0 ∈ C (P.getD j 0) (Im (P.getD j 0) S) := by
    intro j hj h1
    cases ud
    · simp [dj] at h1
    dsimp only [dj] at h1
    unfold dupFlag at h1
    rw [no, Nat.testBit_shiftRight, Nat.testBit_or, Nat.add_zero] at h1
    cases hsk : a.c.testBit (5 * j) || c.c.testBit (5 * j)
    · rw [hsk] at h1; simp only [Bool.false_eq_true, ite_false] at h1
      have hfac : fl a j = 0 ∧ fl c j = 0 := by
        simp only [Bool.or_eq_false_iff] at hsk; simp [fl, hsk.1, hsk.2]
      refine ⟨hfac.1, hfac.2, ?_⟩
      cases hxy : (((opW d' a c).c >>> (5 * j)).testBit 0 || hasDup (P.getD j 0) (opW d' a c).s v)
      · rw [hxy] at h1; simp at h1
      · rw [Nat.testBit_shiftRight, Nat.add_zero, Bool.or_eq_true] at hxy
        rcases hxy with ho1 | hdup
        · exact Cst_mem (wo.cst hj ho1)
        · obtain ⟨w, hw, he⟩ := hasDup_mem hdup
          rw [he]; exact Im_mem (hs.rep.mem.2 ⟨w, hw, rfl⟩)
    · rw [hsk] at h1; simp at h1
  let b' : ℕ → ℕ := fun j => b j - max (max (fl a j) (fl c j)) (dj j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; have := hdj_le j; omega
    · push Not at hkill
      have e1a : fl a j = 0 := by simp [fl, hkill.1]
      have e2c : fl c j = 0 := by simp [fl, hkill.2]
      by_cases hd1 : dj j = 1
      · obtain ⟨_, _, hmem⟩ := hdj_spec j hj hd1
        have hsol' : Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) :=
          hsol.mono le_rfl (C_Im_sub hb.sub.2.2 (by rw [← opW_s]; exact hmem) subset_rfl)
        refine hcl j hj q ?_ hsol'
        rw [hd1] at hq; omega
      · have hd0 : dj j = 0 := by have := hdj_le j; omega
        refine hcl j hj (q + 1) ?_ (hb.im hsol)
        rw [e1a, e2c, hd0] at hq; simp only [Nat.max_self, Nat.sub_zero] at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have hm00 : max 0 0 = 0 := rfl
  have hm01 : max 0 1 = 1 := rfl
  have hm10 : max 1 0 = 1 := rfl
  have hm11 : max 1 1 = 1 := rfl
  have h_bounds : ∀ j < P.length,
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      fl (opW d' a c) j ≤ 16 + b j - cnt v j + fl a j * fl c j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 ∧ fl c j = 0 := fun h =>
      let ⟨x1, x2, _⟩ := hdj_spec j hj h; ⟨x1, x2⟩
    simp only [b'] at q2
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q2 ⊢
      generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
      interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      obtain ⟨e1a, e2c⟩ := hd_fa hd_eq
      have hb_pos : 1 ≤ b j := by
        by_contra hb0
        have hbz : b j = 0 := by omega
        obtain ⟨q, hqk, hsol⟩ := hmin.const (n := P.getD j 0) (X.hP j hj).1 (X.hP j hj).2.1 (X.hP j hj).2.2
        have hmem := (hdj_spec j hj hd_eq).2.2
        have hsol' := hsol.mono le_rfl (C_Im_sub hb.sub.2.2 (by rw [← opW_s]; exact hmem) subset_rfl)
        exact hcl j hj q (by omega) hsol'
      rw [hd_eq] at q2 ⊢
      rw [e1a, e2c] at q2 q5 ⊢
      generalize fl (opW d' a c) j = fo at *
      cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at q2 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; exact (h_bounds j hj).2.2
  have e2 : z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 =
      pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j) := by
    rw [e1, dedLoop_pk, pk_sub]
    intro j hj
    have h1 := (h_bounds j hj).1; have h2 := hdj_le j
    have : (bif ud then dupFlag ((Nat.lor a.c c.c) >>> (5 * j)) ((opW d' a c).c >>> (5 * j)) (opW d' a c).s v (P.getD j 0) else 0) = dj j := rfl
    rw [this]; omega
  have hg1 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  have hg2 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
    rw [e2, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  have num : ∀ j < P.length, 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - dj j -
      (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    have q9 := (h_bounds j hj).1; have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 ∧ fl c j = 0 := fun h =>
      let ⟨x1, x2, _⟩ := hdj_spec j hj h; ⟨x1, x2⟩
    simp only [b'] at q2 ⊢
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q9 q2 ⊢
      generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
      interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 q9 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      obtain ⟨e1a, e2c⟩ := hd_fa hd_eq
      rw [hd_eq] at q2 q9 ⊢
      rw [e1a, e2c] at q2 q5 q9 ⊢
      generalize fl (opW d' a c) j = fo at *
      cases ka <;> cases kc <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at q2 q5 q9 ⊢ <;> omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, hg1, hg2⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e2]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => num j hj
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; have := le2 j; omega
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (ud : Bool) (Q : List ℕ) (f : ℕ → List W → List (Nat × Nat × Nat) → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (go : (X → X → Bool) → List X → Bool) :
    node ud Q f d l m g e n z v hist go = go (pair (modeF n e (mid ud Q f d l m g e (Nat.pred n) z v hist))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {ud : Bool} {Q : List ℕ} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {l m g e n z : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {a c : W} {da dc : ℕ} {d' : Bool}
    (hg1 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true)
    (hg2 : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true)
    (h : mid ud Q f d l m g e n z v hist a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    kids (childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) d l g) e n
      (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1)
      a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec, bR] at h
  change (bif Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g then
    bif Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g then
      kids (childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) d l g) e n
        (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud Q (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1)
        a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
        (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)
    else false
    else false) = false at h
  rw [hg1, hg2] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · exact Bool.false_ne_true hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, Bool.cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => Bool.eq_false_iff.2 (hc e he)] at h; exact Bool.false_ne_true h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [Bool.cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [Bool.cond_false]; exact ih hn.2 bt
      | true =>
        rw [Bool.cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; exact Bool.noConfusion hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 hp).resolve_left hpa)
      have h2' : q = b ∨ q ∈ U := Finset.mem_insert.1 ((Finset.mem_insert.1 hq).resolve_left hqa)
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, ite_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov := cov_all_ok X hs hl
  simp only [cv, bR, hcov] at h
  simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {ud : Bool} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid ud P f d l m g e (Nat.pred n) z v hist)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r (((opW d' a c).s, a.s, c.s) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1 - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) ∧
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true ∧
      Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c - dedLoop ud P (Nat.lor a.c c.c) (opW d' a c).c (opW d' a c).s v 1) g) g = true := by
    intro ka kc r h1 h2 h3
    obtain ⟨hst, hg1, hg2⟩ := bi_st X hs hm hk hb hl ha hc h1 h2 h3
    exact ⟨hst.rep.card.symm, hst, (fun w hw => h3.mem hw), hg1, hg2⟩
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      childC (fun z' r' => f z' r' (((opW d' a c).s, a.s, c.s) :: hist)) (pos' t) l g mk z' = false →
      ∃ z' r, f z' r (((opW d' a c).s, a.s, c.s) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, childC_sound X h1 h2 hmin hk (Or.inr ⟨rfl, rfl⟩) h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_true]) (by simp only [q2, decide_true]) s4
    have hlen := s4.len; simp only [Bool.cond_true] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => by omega))
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_true]) (by simp only [q2, decide_false]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_false]) (by simp only [q2, decide_true]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4, hg1, hg2⟩ := main (by simp only [q1, decide_false]) (by simp only [q2, decide_false]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false hg1 hg2 (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1)))
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {ud : Bool} {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - (bif ka then a.c else 0)) r S' ∧
    Nat.beq (Nat.land (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => Bool.false_ne_true (f1 e')
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let dj : ℕ → ℕ := fun j => bif ud then dupFlag (a.c >>> (5 * j)) ((0 : ℕ) >>> (5 * j)) (a.s ^^^ m) v (P.getD j 0) else 0
  have hdj_le : ∀ j, dj j ≤ 1 := fun j => by cases ud <;> simp [dj, dupFlag_le]
  have hdj_spec : ∀ j < P.length, dj j = 1 → fl a j = 0 ∧ (a.s ^^^ m) &&& P.getD j 0 ∈ C (P.getD j 0) (Im (P.getD j 0) S) := by
    intro j hj h1
    cases ud
    · simp [dj] at h1
    dsimp only [dj] at h1
    unfold dupFlag at h1
    rw [Nat.testBit_shiftRight, Nat.add_zero] at h1
    cases hsk : a.c.testBit (5 * j)
    · rw [hsk] at h1; simp only [Bool.false_eq_true, ite_false, Nat.zero_shiftRight, Nat.zero_testBit, Bool.false_or] at h1
      cases hd : hasDup (P.getD j 0) (a.s ^^^ m) v
      · rw [hd] at h1; simp at h1
      · obtain ⟨w, hw, he⟩ := hasDup_mem hd
        refine ⟨by simp [fl, hsk], ?_⟩
        rw [he]; exact Im_mem (hs.rep.mem.2 ⟨w, hw, rfl⟩)
    · rw [hsk] at h1; simp at h1
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (dj j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      have := hdj_le j; omega
    · have e1a : fl a j = 0 := by simp [fl, hkill]
      by_cases hd1 : dj j = 1
      · obtain ⟨_, hmem⟩ := hdj_spec j hj hd1
        have hsol' : Sol (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S)) :=
          hsol.mono le_rfl (C_Im_sub hb.sub.2 hmem subset_rfl)
        refine hcl j hj q ?_ hsol'
        rw [hd1] at hq; omega
      · have hd0 : dj j = 0 := by have := hdj_le j; omega
        refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
        rw [e1a, hd0] at hq; simp only [Nat.max_self, Nat.sub_zero] at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have hm00 : max 0 0 = 0 := rfl
  have hm01 : max 0 1 = 1 := rfl
  have hm10 : max 1 0 = 1 := rfl
  have hm11 : max 1 1 = 1 := rfl
  have h_bounds : ∀ j < P.length,
      16 ≤ 16 + b j - cnt v j - fl a j - dj j ∧
      16 + b j - cnt v j - fl a j < 32 ∧
      fl a j ≤ 16 + b j - cnt v j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
    have q5 := hcnt j; have q6 := fl_le a j; have q10 := hdj_le j
    have hd_fa : dj j = 1 → fl a j = 0 := fun h => (hdj_spec j hj h).1
    simp only [b'] at q2
    rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
    · rw [hd0] at q2 ⊢
      generalize fl a j = fa at *
      interval_cases fa <;> cases ka <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q3 q5 ⊢ <;> omega
    · have hd_eq : dj j = 1 := by omega
      have hb_pos : 1 ≤ b j := by
        by_contra hb0
        have hbz : b j = 0 := by omega
        obtain ⟨q, hqk, hsol⟩ := hmin.const (n := P.getD j 0) (X.hP j hj).1 (X.hP j hj).2.1 (X.hP j hj).2.2
        have hmem := (hdj_spec j hj hd_eq).2
        have hsol' := hsol.mono le_rfl (C_Im_sub hb.sub.2 hmem subset_rfl)
        exact hcl j hj q (by omega) hsol'
      rw [hd_eq] at q2 ⊢
      rw [hd_fa hd_eq] at q2 q5 ⊢
      cases ka <;>
        simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 ⊢ <;> omega
  have e1 : z - a.c = pk P.length (fun j => 16 + b j - cnt v j - fl a j) := by
    rw [hz, fl_pk wa, pk_sub]
    intro j hj; exact (h_bounds j hj).2.2
  have e2 : z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 = pk P.length (fun j => 16 + b j - cnt v j - fl a j - dj j) := by
    rw [e1, dedLoop_pk, pk_sub]
    intro j hj
    have h1 := (h_bounds j hj).1; have h2 := hdj_le j
    have : (bif ud then dupFlag (a.c >>> (5 * j)) ((0 : ℕ) >>> (5 * j)) (a.s ^^^ m) v (P.getD j 0) else 0) = dj j := rfl
    rw [this]; omega
  have hg1 : Nat.beq (Nat.land (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) g) g = true := by
    rw [e2, nl, X.hg, pk_guard]; · simp
    intro j hj; have := (h_bounds j hj).1; have := (h_bounds j hj).2.1; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, hg1⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [e2, ea, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j; have q9 := (h_bounds j hj).1; have q10 := hdj_le j
      have : fl a j = 1 → dj j = 0 := fun h => by
        by_contra hc
        have : dj j = 1 := by omega
        have := (hdj_spec j hj this).1; omega
      simp only [b'] at q2 ⊢
      rcases Nat.eq_zero_or_pos (fl a j) with ha0 | ha1
      · rw [ha0] at q2 q5 ⊢
        rcases Nat.eq_zero_or_pos (dj j) with hd0 | hd1
        · rw [hd0] at q9 ⊢; cases ka <;>
            simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
        · have hd_eq : dj j = 1 := by omega
          rw [hd_eq] at q2 q9 ⊢; cases ka <;>
            simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
      · have ha_eq : fl a j = 1 := by omega
        rw [this ha_eq] at q2 q9 ⊢
        rw [ha_eq] at q2 q5 q9 ⊢
        cases ka <;>
          simp only [hm00, hm01, hm10, hm11, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.sub_zero] at q2 q5 q9 ⊢ <;> omega
    · intro j hj; have := (h_bounds j hj).1; have := le1 j; omega
end sound
lemma nots_false {ud : Bool} {Q : List ℕ} {f : ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool} {m g e n z q : ℕ} {v r : List W} {hist : List (Nat × Nat × Nat)}
    (h : nots ud Q f m g e n z q v r hist = false) {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q)
    (hg1 : Nat.beq (Nat.land (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) g) g = true) :
    ins (notW m a) v (fun v' =>
      (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
      (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots ud Q f m g e n z q v r hist) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub (Nat.sub z w.c) (dedLoop ud Q w.c 0 s v 1)) (fun z1 =>
        Bool.rec false (ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v' =>
          Bool.rec (Bool.rec false (childC (fun zz rr => f s zz rr ((s, w.s, 0) :: hist)) false 0 g (fun h => h v') (Nat.sub z1 w.c)) (Nat.ble (Nat.succ n) e)) true
            (Bool.rec false (childC (fun zz rr => f s zz rr ((s, w.s, 0) :: hist)) false 0 g (rm w.s w.s v') z1) (Nat.ble n e))))
          (Nat.beq (Nat.land z1 g) g)))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      have hh1 : Nat.beq (Nat.land (Nat.sub (Nat.sub z a.c) (dedLoop ud Q a.c 0 (Nat.xor a.s m) v 1)) g) g = true := hg1
      rw [hh1, Bool.cond_true] at h
      cases hh : ins (notW m a) v (fun v' =>
        (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
        (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) with
      | false => rfl
      | true =>
        have h' : (bif ins (notW m a) v (fun v' =>
          (bif (bif Nat.ble n e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1) else false) then true else
          (bif Nat.ble (n + 1) e then childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h v') (z - a.c - dedLoop ud Q a.c 0 (a.s ^^^ m) v 1 - a.c) else false))) then true
          else nots ud Q f m g e n z q v r hist) = false := h
        rw [hh] at h'; simp at h'
    · refine ih ?_ ha
      revert h
      cases nots ud Q f m g e n z q v r hist <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {ud : Bool} {f : ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool} {e n z q t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots ud P f m g e n z q v rr hist = false) :
    ∃ z' r, f (a.s ^^^ m) z' r ((a.s ^^^ m, a.s, 0) :: hist) = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · obtain ⟨hst, hg1⟩ := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have h := nots_false hp har' hq hg1
    rw [hins] at h
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (fun h => h r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1 - a.c) <;> simp
    exact ⟨_, _, childC_sound X (fun h => rfl) hst hmin hk (Or.inl rfl) h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    obtain ⟨hst, hg1⟩ := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    have h := nots_false hp har' hq hg1
    rw [hins] at h
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) = false := by
      revert h; simp only [Bool.cond_true]
      cases childC (fun zz rr => f (a.s ^^^ m) zz rr ((a.s ^^^ m, a.s, 0) :: hist)) false 0 g (rm a.s a.s r0) (z - a.c - dedLoop ud P a.c 0 (a.s ^^^ m) v 1) <;> simp
    exact ⟨_, _, childC_sound X (rm_eq _ _ _) hst hmin hk (Or.inl rfl) h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : Draft17094.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; exact Bool.noConfusion hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma canonC_eq_zero (cut x : ℕ) : canonC cut x = 0 ↔ Cst cut x := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · rw [nl] at h; unfold Cst
    have hne : x &&& cut ≠ cut := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    simp [hne]
  · have he : x &&& cut = cut := Nat.eq_of_beq_eq_true h
    simp [Cst, he]
lemma canonC_ne_cut (cut x : ℕ) (hcut : cut ≠ 0) : canonC cut x ≠ cut := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · intro e; rw [e, Nat.beq_refl] at h; simp at h
  · exact fun e => hcut e.symm
lemma canonC_mem (cut x : ℕ) : canonC cut x = 0 ∨ (canonC cut x = x &&& cut ∧ x &&& cut ≠ 0 ∧ x &&& cut ≠ cut) := by
  unfold canonC; rw [stA_eq]
  cases h : Nat.beq (Nat.land x cut) cut <;> dsimp only
  · rw [nl] at h
    have hne : x &&& cut ≠ cut := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    by_cases h0 : x &&& cut = 0
    · exact Or.inl h0
    · exact Or.inr ⟨rfl, h0, hne⟩
  · exact Or.inl rfl
lemma memN_eq (x : ℕ) (l : List Nat) : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y ys ih =>
    change Bool.rec (memN x ys) true (Nat.beq x y) = true ↔ _
    rw [bR]
    cases h : Nat.beq x y
    · have hne : x ≠ y := fun e => by rw [e, Nat.beq_refl] at h; simp at h
      simp [ih, hne]
    · simp [Nat.eq_of_beq_eq_true h]
lemma availC_eq (stock : List ℕ) (x : ℕ) : availC stock x = true ↔ x = 0 ∨ x ∈ stock := by
  unfold availC; rw [bR]
  cases h : Nat.beq x 0
  · have hne : x ≠ 0 := fun e => by rw [e, Nat.beq_refl] at h; simp at h
    simp [memN_eq, hne]
  · simp [Nat.eq_of_beq_eq_true h]
lemma allW_eq {p : W → Bool} {ws : List W} : allW p ws = true ↔ ∀ w ∈ ws, p w = true := by
  induction ws with
  | nil => simp [allW]
  | cons w ws ih =>
    change Bool.rec false (allW p ws) (p w) = true ↔ _
    rw [bR]; cases hp : p w <;> simp [ih, hp]
lemma lenN_eq {α : Type} (l : List α) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => change lenN _ + 1 = _; rw [ih]; rfl
lemma forceLs_eq (l : List ℕ) (k : List ℕ → Bool) : forceLs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => change st x (fun v => forceLs l (fun r => k (v :: r))) = _; rw [st_eq, ih]
lemma flatCount_le {cut : ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) :
    flatCount cut v ≤ (S.filter (Cst cut)).card := by
  have ef : flatCount cut v = (v.filter (fun w => Nat.beq (canonC cut w.s) 0)).length := by
    clear hr
    induction v with
    | nil => rfl
    | cons w v ih =>
      change Bool.rec (motive := fun _ => Nat) (flatCount cut v) (flatCount cut v + 1) (Nat.beq (canonC cut w.s) 0) = _
      rw [List.filter_cons, ih]
      cases Nat.beq (canonC cut w.s) 0 <;> simp
  rw [ef, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (canonC_eq_zero cut w.s).1 (Nat.eq_of_beq_eq_true h2)⟩
def GateStep (cut : ℕ) (bank : List ℕ) (v : ℕ) : Prop :=
  (∃ a ∈ bank, v = a ^^^ cut) ∨ (∃ d : Bool, ∃ a ∈ bank, ∃ b ∈ bank, v = op d a b)
def Builds (cut : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | bank, v :: vs => GateStep cut bank v ∧ Builds cut (v :: bank) vs
lemma recipeGateC_sound {cut : ℕ} {bank : List ℕ} {vc a b : ℕ}
    (hv0 : availC bank vc = false) (hvc : vc ≠ cut) (h : recipeGateC cut bank vc a b = true) :
    GateStep cut bank vc := by
  have hv_ne0 : vc ≠ 0 := fun e => by rw [e] at hv0; simp [availC] at hv0
  have hv_nb : vc ∉ bank := fun hm => by
    have : availC bank vc = true := (availC_eq bank vc).2 (Or.inr hm)
    rw [this] at hv0; exact Bool.noConfusion hv0
  unfold recipeGateC at h
  rw [stA_eq, bR] at h
  cases ha : availC bank (canonC cut a) with
  | false => rw [ha] at h; exact Bool.noConfusion h
  | true =>
    rw [ha, Bool.cond_true, bR] at h
    have ha' := (availC_eq bank _).1 ha
    cases hb0 : Nat.beq b 0 with
    | true =>
      rw [hb0, Bool.cond_true] at h
      have he : vc = canonC cut a ^^^ cut := Nat.eq_of_beq_eq_true h
      rcases ha' with ha0 | ham
      · rw [ha0] at he; simp at he; exact absurd he hvc
      · exact Or.inl ⟨canonC cut a, ham, he⟩
    | false =>
      rw [hb0, Bool.cond_false, stA_eq, bR] at h
      cases hbc : availC bank (canonC cut b) with
      | false => rw [hbc] at h; exact Bool.noConfusion h
      | true =>
        rw [hbc, Bool.cond_true, bR] at h
        have hbc' := (availC_eq bank _).1 hbc
        cases hand : Nat.beq vc (Nat.land (canonC cut a) (canonC cut b)) with
        | true =>
          have he : vc = canonC cut a &&& canonC cut b := Nat.eq_of_beq_eq_true hand
          rcases ha' with ha0 | ham
          · rw [ha0] at he; simp at he; exact absurd he hv_ne0
          · rcases hbc' with hbz | hbm
            · rw [hbz] at he; simp at he; exact absurd he hv_ne0
            · exact Or.inr ⟨false, canonC cut a, ham, canonC cut b, hbm, he⟩
        | false =>
          rw [hand, Bool.cond_false] at h
          have he : vc = canonC cut a ||| canonC cut b := Nat.eq_of_beq_eq_true h
          rcases ha' with ha0 | ham
          · rw [ha0] at he; simp only [Nat.zero_or] at he
            rcases hbc' with hbz | hbm
            · rw [hbz] at he; exact absurd he hv_ne0
            · rw [he] at hv_nb; exact absurd hbm hv_nb
          · rcases hbc' with hbz | hbm
            · rw [hbz] at he; simp only [Nat.or_zero] at he
              rw [he] at hv_nb; exact absurd ham hv_nb
            · exact Or.inr ⟨true, canonC cut a, ham, canonC cut b, hbm, he⟩
lemma replayRecC_builds (cut : ℕ) (hcut : cut ≠ 0) (needed : List ℕ) (hist : List (ℕ × Nat × Nat)) :
    ∀ bank, Builds cut bank (replayRecC cut needed hist bank) := by
  induction hist with
  | nil => intro bank; trivial
  | cons rec hist ih =>
    intro bank
    change Builds cut bank (stA (canonC cut rec.1) fun v =>
      Bool.rec (motive := fun _ => List ℕ) (replayRecC cut needed hist bank)
        (Bool.rec (motive := fun _ => List ℕ)
          (Bool.rec (motive := fun _ => List ℕ) (replayRecC cut needed hist bank) (v :: replayRecC cut needed hist (v :: bank))
            (recipeGateC cut bank v rec.2.1 rec.2.2)) (replayRecC cut needed hist bank) (availC bank v))
        (memN v needed))
    rw [stA_eq]
    cases hm : memN (canonC cut rec.1) needed <;> dsimp only
    · exact ih bank
    · cases hav : availC bank (canonC cut rec.1) <;> dsimp only
      · cases hg : recipeGateC cut bank (canonC cut rec.1) rec.2.1 rec.2.2 <;> dsimp only
        · exact ih bank
        · exact ⟨recipeGateC_sound hav (canonC_ne_cut cut rec.1 hcut) hg, ih _⟩
      · exact ih bank
lemma Builds_sol {cut goal : ℕ} : ∀ {bank vs : List ℕ} {q : ℕ},
    Builds cut bank vs → Sol cut goal q (C cut ((vs ++ bank).toFinset)) →
    Sol cut goal (vs.length + q) (C cut (bank.toFinset)) := by
  intro bank vs
  induction vs generalizing bank with
  | nil => intro q _ h; simpa using h
  | cons v vs ih =>
    intro q ⟨hg, hb⟩ h
    have h1 := ih hb (by
      refine h.mono le_rfl ?_
      intro x hx
      rcases hx with hx | hx
      · refine Or.inl ?_
        simp only [List.mem_toFinset, Finset.mem_coe, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      · exact Or.inr hx)
    have hsub : ∀ {u : ℕ}, u ∈ bank → u ∈ C cut (bank.toFinset) := fun hu =>
      sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hu))
    have hins : C cut ((v :: bank).toFinset) ⊆ insert v (C cut (bank.toFinset)) := by
      intro x hx
      rcases hx with hx | hx
      · simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset] at hx
        rcases hx with rfl | hx
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hx)))
      · exact Set.mem_insert_of_mem _ (Or.inr hx)
    have hsol' : Sol cut goal (vs.length + q + 1) (C cut (bank.toFinset)) := by
      rcases hg with ⟨a, ha, rfl⟩ | ⟨d, a, ha, b, hb', rfl⟩
      · exact .un (hsub ha) (h1.mono le_rfl hins)
      · exact .bi (hsub ha) (hsub hb') (h1.mono le_rfl hins)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 q] using hsol'
def BcOk (m T : ℕ) (b : ℕ × ℕ × List ℕ) : Prop :=
  b.1 &&& m = b.1 ∧ (T &&& b.1) ≠ 0 ∧ (T &&& b.1) ≠ b.1 ∧
    ∀ q < b.2.1, ¬ Sol b.1 (T &&& b.1) q (C b.1 (b.2.2.toFinset : Set ℕ))
lemma boundClosesC_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {b : ℕ × ℕ × List ℕ} (hb : BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    boundClosesC k v hist b = false := by
  obtain ⟨hsub, hT0, hT1, hImp⟩ := hb
  obtain ⟨cut, lower, stock⟩ := b
  dsimp only at hsub hT0 hT1 hImp
  apply Bool.eq_false_iff.2
  intro hc
  unfold boundClosesC at hc
  have na : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have ns : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  simp only [na, ns, bR, st_eq, forceLs_eq, lenN_eq, allW_eq] at hc
  cases hklt : Nat.blt k (lower + v.length) with
  | false => rw [hklt, Bool.cond_false] at hc; exact Bool.noConfusion hc
  | true =>
    rw [hklt, Bool.cond_true] at hc
    cases hrem : Nat.blt (k - flatCount cut v) lower with
    | false => rw [hrem, Bool.cond_false] at hc; exact Bool.noConfusion hc
    | true =>
      rw [hrem, Bool.cond_true] at hc
      cases hs1 : Nat.blt ((recipeStartC cut stock v).length + (k - flatCount cut v)) lower with
      | false => rw [hs1, Bool.cond_false] at hc; exact Bool.noConfusion hc
      | true =>
        rw [hs1, Bool.cond_true] at hc
        cases hs2 : Nat.blt ((recipeCloseC cut stock hist (recipeStartC cut stock v)).length + (k - flatCount cut v)) lower with
        | false => rw [hs2, Bool.cond_false] at hc; exact Bool.noConfusion hc
        | true =>
          rw [hs2, Bool.cond_true] at hc
          set replay := replayRecC cut (recipeCloseC cut stock hist (recipeStartC cut stock v)) (revHist hist []) stock
          cases hs3 : Nat.blt (replay.length + (k - flatCount cut v)) lower with
          | false => rw [hs3, Bool.cond_false] at hc; exact Bool.noConfusion hc
          | true =>
            rw [hs3, Bool.cond_true] at hc
            have hlt : replay.length + (k - flatCount cut v) < lower := by simpa [Nat.blt_eq] using hs3
            have hAll : ∀ w ∈ v, availC (app replay stock) (canonC cut w.s) = true := allW_eq.1 hc
            obtain ⟨q, hq, hsol⟩ := hm.const (n := cut) hsub hT0 hT1
            have hfc := flatCount_le (cut := cut) hr
            have hqle : q ≤ k - flatCount cut v := by omega
            have hApp : app replay stock = replay ++ stock := by
              clear hAll hc hs3 hlt; induction replay with | nil => rfl | cons x xs ih => change x :: app xs stock = _; rw [ih]; rfl
            have him : C cut (Im cut S) ⊆ C cut ((replay ++ stock).toFinset) := by
              rintro x (⟨y, hy, rfl⟩ | hx)
              · dsimp only
                obtain ⟨w, hw, rfl⟩ := hr.mem.1 (by simpa using hy)
                have haw := (availC_eq _ _).1 (hAll w hw)
                rw [hApp] at haw
                rcases canonC_mem cut w.s with h0 | ⟨heq, _, _⟩
                · rcases (canonC_eq_zero cut w.s).1 h0 with hc0 | hcm
                  · rw [hc0]; exact Or.inr (Set.mem_insert _ _)
                  · rw [hcm]; exact Or.inr (Or.inr rfl)
                · rcases haw with h0 | hm'
                  · rw [h0] at heq; rw [← heq]; exact Or.inr (Set.mem_insert _ _)
                  · rw [← heq]; exact sub_C _ _ (Finset.mem_coe.2 (List.mem_toFinset.2 hm'))
              · exact Or.inr hx
            have hsol1 : Sol cut (T &&& cut) q (C cut ((replay ++ stock).toFinset)) := hsol.mono le_rfl him
            have hcut0 : cut ≠ 0 := fun e => by rw [e, Nat.and_zero] at hT0; exact hT0 rfl
            have hsol2 := Builds_sol (replayRecC_builds cut hcut0 _ (revHist hist []) stock) hsol1
            exact hImp (replay.length + q) (by omega) hsol2
lemma knownClosesLoop_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    knownClosesLoop bc k v hist = false := by
  induction bc with
  | nil => rfl
  | cons b bc ih =>
    change Bool.rec (knownClosesLoop bc k v hist) true (boundClosesC k v hist b) = false
    rw [bR, boundClosesC_sound (hbc b (by simp)) hr hm hk, Bool.cond_false]
    exact ih (fun x hx => hbc x (by simp [hx]))
lemma knownClosesC_sound {R' : ℕ → ℕ} {m T k k' t : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ}
    {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) (hr : Rep v S) (hm : Min R' m T k' t S) (hk : k' ≤ k) :
    knownClosesC bc k v hist = false := by
  change (Bool.rec (motive := fun _ => Bool) false (knownClosesLoop bc k v hist) (Nat.ble k 8) : Bool) = false
  rw [bR, knownClosesLoop_sound hbc hr hm hk]; cases Nat.ble k 8 <;> rfl
lemma mv_false (ud : Bool) (bc : List (ℕ × ℕ × List ℕ)) (Q : List ℕ) (F : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool) (l m g k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (y : ℕ)
    (h : mv ud bc Q F l m g k t z v hist y = false) :
    node ud Q (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v hist pairsN = false ∧
    ∀ s, t = s + 1 → nots ud Q (fun q z v hist1 =>
      bif knownClosesC bc (k - 1) v hist1 then false
      else cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
        bif node ud Q (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v hist1 (pairsP q) then true
        else prd s (fun s => nots ud Q (fun q' z v hist2 =>
          bif knownClosesC bc (k - 2) v hist2 then false
          else cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
            node ud Q (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v hist2 (pairsQ q q'))))
          m g (k - 1 - s - y) v.length z (q + 1) v v hist1))))
      m g (k - s - y) v.length z 0 v v hist = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots ud Q (fun q z v hist1 =>
      Bool.rec (motive := fun _ => Bool) (cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
        (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots ud Q (fun q' z v hist2 =>
          Bool.rec (motive := fun _ => Bool) (cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
            node ud Q (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v hist2 (pairsQ q q'))))
            false (knownClosesC bc (k - 2) v hist2))
          m g (k - 1 - s - y) v.length z (q + 1) v v hist1)) true
          (node ud Q (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v hist1 (pairsP q)) : Bool))))
        false (knownClosesC bc (k - 1) v hist1))
      m g (k - s - y) v.length z 0 v v hist)) true
      (node ud Q (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v hist pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node ud Q (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v hist pairsN with
  | true => rw [h1] at h; exact Bool.noConfusion h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {ud : Bool} {f : ℕ → List W → List (Nat × Nat × Nat) → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Draft17094.X → Draft17094.X → Bool) → List Draft17094.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node ud P f d l m g e n z v hist go = false) :
    ∃ z' r nh, f z' r nh = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, _, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, _, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {F : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ), F k t z v hist = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv ud bc P F l m g k t z v hist y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false ud bc P F l m g k t z v hist y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg Draft17094.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    rw [knownClosesC_sound hbc hst1.rep hm1 (by omega), Bool.cond_false] at hf1
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    rw [knownClosesC_sound hbc hst1.rep hm1 (by omega), Bool.cond_false] at hf1
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    dsimp only [prd] at hf1
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    rw [knownClosesC_sound hbc hst2.rep hm2 (by omega), Bool.cond_false] at hf3
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) :
    ∀ (fuel k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ),
      look ud bc P l m g fuel k t z v hist = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v hist S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v hist S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv ud bc P (look ud bc P l m g fuel) l m g k t z v hist y))
        false (knownClosesC bc k v hist)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false, knownClosesC_sound hbc hs.rep hm hk, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR hbc ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert] at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        exact ⟨by rintro (rfl | rfl | rfl | h); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr h)),
               by rintro (rfl | rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr h))⟩
      · rw [Finset.insert_comm]
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert] at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → List (Nat × Nat × Nat) → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ), f k t z v hist = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {hist : List (Nat × Nat × Nat)} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv ud bc P (look ud bc P l m g K) l m g k t z v hist y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (Draft17094.X → Draft17094.X → Bool) → List Draft17094.X → Bool,
      node ud P (fun z' r' nh => f (k - 1) t z' r' nh) (pos' t) l m g (k - t - y) v.length z v hist go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR hbc (look_sound X hR hbc K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, nh, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
omit X in
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b) {K : ℕ} :
    ∀ (fuel k t z : ℕ) (v : List W) (hist : List (Nat × Nat × Nat)) (S : Finset ℕ),
      look1 ud bc P l m g K fuel k t z v hist = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v hist S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v hist S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv ud bc P (look ud bc P l m g K) l m g k t z v hist y) true
          (node ud P (fun z' r' h' => look1 ud bc P l m g K fuel (k - 1) t z' r' h') (pos t) l m g (k - t - y) v.length z v hist pairsS)))
        false (knownClosesC bc k v hist))
      true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, bR, pos_eq] at h
    have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false, knownClosesC_sound hbc hs.rep hmin hk, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' hy
      refine one_sound X hR hR2 hbc ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Draft17094.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]

def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_9
def kz (Z : ℕ) := Z
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawP.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawP) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 53
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq ph 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (Nat.sub k 1) t z' r' h') (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v [] (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (ud : Bool) (bc : List (Nat × Nat × List Nat)) (P : List Nat) (l m g B K t H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (childC (fun z r => topC ud bc P l m g K H ph K t z r) false 0 g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => List.mem_cons.1 hw, ⟨o, List.mem_cons_self, rfl⟩, fun w hw => List.mem_cons_of_mem o hw⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {ud : Bool} {bc : List (ℕ × ℕ × List ℕ)} (hbc : ∀ b ∈ bc, BcOk m T b)
    {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC ud bc P l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq p.2 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (k - 1) t z' r' h') (pos' t) l m g (k - t - y) v.length z v [] (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv ud bc P (look ud bc P l m g K) l m g k t z v [] y) (Nat.beq p.2 1)) true
      (node ud P (fun z' r' h' => look1 ud bc P l m g K K (k - 1) t z' r' h') (pos t) l m g (k - t - y) v.length z v [] (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; exact Bool.noConfusion h
    | false =>
      rw [h0, Bool.cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; exact Bool.noConfusion h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (ud := ud) hbc (K := K) (f := look1 ud bc P l m g K K) (look1_sound X hR hR2 hbc (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk (hist := []) ?_ ?_
  · have := (or_false' (un2 p0 hp0)).2
    rw [bR, hp1, Bool.cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : Draft17094.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Draft17094.X.s e)) hpb
end sound
def WZ (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawP, x = w &&& mz Z}
def Imp (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def forceBcs (bcs : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => (List (ℕ × ℕ × List ℕ) → Bool) → Bool) (fun k => k [])
    (fun b _ ih k => st b.1 fun c => forceLs b.2.2 fun s => ih fun r => k ((c, b.2.1, s) :: r)) bcs k
lemma forceBcs_eq (bcs : List (ℕ × ℕ × List ℕ)) (k : List (ℕ × ℕ × List ℕ) → Bool) : forceBcs bcs k = k bcs := by
  induction bcs generalizing k with
  | nil => rfl
  | cons b bcs ih =>
    change st b.1 (fun c => forceLs b.2.2 (fun s => forceBcs bcs (fun r => k ((c, b.2.1, s) :: r)))) = _
    rw [st_eq, forceLs_eq, ih]
def mkBcs (bc : List (ℕ × ℕ)) : List (ℕ × ℕ × List ℕ) :=
  bc.map (fun e => (mz e.1, e.2, rawP.map (fun w => canonC (mz e.1) w)))
noncomputable def chkD (ud : Bool) (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B =>
    frc (avl P m rawP) (fun v => st l fun l => st m fun m => st g fun g => st B fun B =>
      forceLs P fun P => forceBcs (mkBcs bc) fun bcs =>
        anySub (pos t) l v 0 (fun r => startv ud bcs P l m g B K t H ph r)))
    (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
noncomputable def chk (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool := chkD false bc Q Z K t H ph
noncomputable def chk2 (bc Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool := chkD true bc Q Z K t H ph
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ Z) : Im (mz Z') S ⊆ WZ Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (List.mem_cons_of_mem w hx), fl_pk (hw w List.mem_cons_self), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ Z then 3 else 0
lemma RZ_set (Z : ℕ) : {x | RZ Z x ≠ 0} = WZ Z := by
  ext x; simp only [RZ, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (Z : ℕ) : RR (RZ Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ Z x ≠ 0 → RZ Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (Z : ℕ) : ∀ d a b, (RZ Z a = 0 ∨ RZ Z b = 0) → Al (RZ Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
theorem imp_of_live {ud : Bool} {bc Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hbcOk : pOk Z bc = true) (hbcI : ∀ b ∈ bc, Imp b.1 b.2)
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD ud bc Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) rawP
  set v := (avl (PZ Q) (mz Z) rawP).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) rawP) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa only [decide_eq_true_eq] using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa only [e, decide_eq_true_eq] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ Z := ⟨x, hx, rfl⟩
    change 3 = RZ Z (x &&& mz Z)
    rw [RZ, ite_eq_left this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good hx Z
  have hPlen : (PZ Q).length = Q.length := by simp only [PZ, List.length_map]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp only [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, List.getElem_mem, and_self]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hbcValid : ∀ b ∈ mkBcs bc, BcOk (mz Z) (tz Z) b := by
    intro b hb'
    simp only [mkBcs, List.mem_map] at hb'
    obtain ⟨e, he, rfl⟩ := hb'
    simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hbcOk
    obtain ⟨⟨_, _⟩, hbcP⟩ := hbcOk
    obtain ⟨⟨ba, bb⟩, bcc⟩ := hbcP e he
    have he1 := Nat.eq_of_beq_eq_true ba
    refine ⟨he1, by rw [tz_sub he1]; exact nb bb, by rw [tz_sub he1]; exact nb bcc, fun q hq hs => ?_⟩
    rw [tz_sub he1] at hs
    refine hbcI e he q hq (hs.mono le_rfl ?_)
    intro x hx
    rcases hx with hx | hx
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rcases canonC_mem (mz e.1) w with h0 | ⟨heq, _, _⟩
      · rcases (canonC_eq_zero (mz e.1) w).1 h0 with hc0 | hcm
        · rw [h0]; exact Or.inr (Set.mem_insert _ _)
        · rw [h0]; exact Or.inr (Set.mem_insert _ _)
      · rw [heq]; exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr hx
  have all : ∀ p ∈ M, topC ud (mkBcs bc) (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chkD, frc_eq, st_eq, forceLs_eq, forceBcs_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, hble] at h3
    exact childC_sound X (f := fun z r => topC ud (mkBcs bc) (PZ Q) (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) (Or.inl rfl) h3
  refine topC_sound X (RZ_R Z) (RZ_R2 Z) hbcValid hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {ud : Bool} {bc Q : List (ℕ × ℕ)} {Z L : ℕ}
    (hbcOk : pOk Z bc = true) (hbcI : ∀ b ∈ bc, Imp b.1 b.2)
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkD ud bc Q Z (L - 1) t p.1 p.2 = false) : Imp Z L := by
  intro q hq hsol
  classical
  have hex : ∃ q, Sol (mz Z) (tz Z) q (C (mz Z) (WZ Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hm : ∀ q' < k, ¬ Sol (mz Z) (tz Z) q' (C (mz Z) (WZ Z)) := fun q' hq' hs => Nat.find_min hex (by omega) hs
  have htk : t < L := by
    have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ Z) := by
      rintro x (hx | hx); exact hS hx; exact Or.inr hx
    have hmin : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hm q' hq' (hs.mono le_rfl hCS)⟩
    have := hmin.size.2; omega
  exact imp_of_live hbcOk hbcI hp hL hI (lt_of_le_of_lt hk hqL) hS hl hm (hb.imp id (fun h => h t htk))
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk [] Q Z (L - 1) t FF 1)
noncomputable def okE (Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT Q e.1 e.2 (List.range e.2))
lemma imp_okE {Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : okE Q e = true) (hI : ∀ e' ∈ Q, Imp e'.1 e'.2) : Imp e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hbc0 : pOk e.1 [] = true := by
    have hQ := h.1.1
    simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hQ ⊢
    exact hQ.1
  refine imp_of (ud := false) hbc0 (fun _ h => absurd h List.not_mem_nil) h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI
    (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
      ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (Nat.le_succ _) subset_rfl
    have go : Sol m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def board (a : Fin 64) (i : Fin 6) : Bool := a.val.testBit i.val
def twoRow (a : Fin 64) : List Bool := List.ofFn (board a)
def actualGoal (x : Fin 6 → Bool) : Bool :=
 (11586636820239024778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def twoGoal (a : Fin 64) : Bool := actualGoal (board a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mz_lt : mz 0 < 2 ^ (2 * NN) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_match :
    (List.range (2 * NN)).all (fun k => !(mz 0).testBit k ||
      (List.finRange 64).any fun i =>
        (rawP.map (fun x => x.testBit k) == twoRow i) &&
        (TG.testBit k == twoGoal i)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma ex_getD_eq (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩)
    (hf : ∀ i : Fin 64, Circuit.eval ⟨gates, o⟩ (twoRow i) = twoGoal i) :
    (ex (mz 0) gates (rawP.map (· &&& mz 0))).getD o 0 = tz 0 := by
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
  have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp only [Set.mem_ofPred_eq, Nat.zero_and]) o
  apply Nat.eq_of_testBit_eq; intro k
  have e1 := congrArg (fun x => x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1]
  change (((ex (mz 0) gates init).getD o 0).testBit k && (mz 0).testBit k) = (TG &&& mz 0).testBit k
  rw [Nat.testBit_and]
  cases hk : (mz 0).testBit k with
  | false => simp only [Bool.and_false]
  | true =>
    simp only [Bool.and_true]
    have hk_lt : k < 2 * NN := by
      by_contra hge
      have hle : 2 * NN ≤ k := Nat.le_of_not_lt hge
      have hf0 : (mz 0).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le mz_lt (Nat.pow_le_pow_right (by omega) hle))
      rw [hf0] at hk
      exact Bool.noConfusion hk
    have hm := List.all_eq_true.1 rows_match k (List.mem_range.2 hk_lt)
    simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨i, _, hrow, htg⟩ := hm
    have hinit_bits : init.map (fun x => x.testBit k) = twoRow i := by
      rw [← hrow]
      simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits]
    have h := hf i
    change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (twoRow i)).getD o false = twoGoal i at h
    rw [h, ← htg]
lemma init_mem_WZ : ∀ x ∈ rawP.map (· &&& mz 0), x ∈ C (mz 0) (WZ 0) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact Or.inl ⟨w, hw, rfl⟩
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = actualGoal x) :
    Sol (mz 0) (tz 0) D.size (C (mz 0) (WZ 0)) := by
  obtain ⟨gates, o⟩ := D
  exact ex_sol (mz 0) gates _ (C (mz 0) (WZ 0))
    init_mem_WZ (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨o, ex_getD_eq gates o hD (fun i => hf (board i))⟩

theorem refutation_of_root (h : Imp 0 13) : ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586636820239024778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  rintro ⟨D, fan, cap, represents⟩
  exact h _ (by omega) (bridge D fan represents)

def restrictPrices (Q : List (ℕ × ℕ)) (Z : ℕ) :=
  Q.filter (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (mz Z) (mz e.1))
def Valid (Q : List (ℕ × ℕ)) := ∀ e ∈ Q, Imp e.1 e.2
noncomputable def priceTests (Q xs : List (ℕ × ℕ)) := xs.all (fun e => okE (restrictPrices Q e.1) e)
lemma stage {Q xs : List (ℕ × ℕ)} (good : Valid Q) (checks : priceTests Q xs = true) : Valid (xs ++ Q) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact imp_okE (List.all_eq_true.mp checks e h) (fun d hd => good d (List.mem_of_mem_filter hd))
  · exact good e h
def grid0_0 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d83277adb) 64) 0x6eddddbd75b77a24) 64) 0xffffffffffffff00),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb09db277adb) 64) 0x6eddddbd75b76386) 64) 0xfffffffffffff0f0),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb298bb77adb) 64) 0x6eddddbd75b76237) 64) 0xfffffffffffff00f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda69d3a77adb) 64) 0x6eddddbd75b753b4) 64) 0xffffffffffffcccc),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda699b377adb) 64) 0x6eddddbd75b752a7) 64) 0xffffffffffffcc33),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb4ddb377adb) 64) 0x6eddddbd75b77b87) 64) 0xffffffffffffc3c3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dc3b77adb) 64) 0x6eddddbd75b77b35) 64) 0xffffffffffffaa55),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb0ddbb77adb) 64) 0x6eddddbd75b76b97) 64) 0xffffffffffffa5a5),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda6dd3b77adb) 64) 0x6eddddbd75b75bb5) 64) 0xffffffffffff9999),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed34ddbb77adb) 64) 0x6eddddbd75b77997) 64) 0xffffffffffff6666),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed36dcbb77adb) 64) 0x6eddddbd75b77937) 64) 0xffffffffffff5a5a),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda2ddbb77adb) 64) 0x6eddddbd75b74bb7) 64) 0xffffffffffff55aa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed20dc3b77adb) 64) 0x6eddddbd75b74915) 64) 0xffffffffffff5555),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed3699ba77adb) 64) 0x6eddddbd75b770b6) 64) 0xffffffffffff3c3c),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb4) 64) 0xffffffffffff33cc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed34d9b377adb) 64) 0x6eddddbd75b77887) 64) 0xffffffffffff3333),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb277adb) 64) 0x6eddddbd75b77ba6) 64) 0xffffffffffff0ff0),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed36d8bb77adb) 64) 0x6eddddbd75b77837) 64) 0xffffffffffff0f0f),3)]
def grid0_1 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda29dbb77adb) 64) 0x6eddddbd75b743b7) 64) 0xffffffffffff00ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda077adb) 64) 0x6eddddbd75367ba6) 64) 0xfffffffffff0fff0),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb29dbb77adb) 64) 0x6eddddbd75b763b7) 64) 0xfffffffffff0f0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9b6dd3877adb) 64) 0x6eddddbd75a47bb4) 64) 0xffffffffffccffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9b6d9b377adb) 64) 0x6eddddbd75a57aa7) 64) 0xffffffffffccff33),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9a69dbb77adb) 64) 0x6eddddbd75a553b7) 64) 0xffffffffffccccff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda377adb) 64) 0x6eddddbd75377ba7) 64) 0xffffffffffc3ffc3),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e1b6d5a977adb) 64) 0x6eddddbd45347bb7) 64) 0xffffffffffaaffaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e1b6ddbb77adb) 64) 0x6eddddbd55b57bb7) 64) 0xffffffffffaaaaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76cdb6d52b77adb) 64) 0x6eddddbd65277bb5) 64) 0xffffffffff99ff99),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b47bb7) 64) 0xffffffffff66ff66),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76adb6dca977adb) 64) 0x6eddddbc75367b37) 64) 0xffffffffff5aff5a),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb768db6ddbb77adb) 64) 0x6eddddbc75a77bb7) 64) 0xffffffffff55ffaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb768db6dc3b77adb) 64) 0x6eddddbc75a77b35) 64) 0xffffffffff55ff55),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb768da2ddbb77adb) 64) 0x6eddddbc75a74bb7) 64) 0xffffffffff5555ff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d1b877adb) 64) 0x6eddddbd65b67ab6) 64) 0xffffffffff3cff3c),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb4) 64) 0xffffffffff33ffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d1a377adb) 64) 0x6eddddbd65377aa7) 64) 0xffffffffff33ff33),1)]
def grid0_2 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76a5b6ddb277adb) 64) 0x6eddddbc55b77ba6) 64) 0xffffffffff0ffff0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76a5b6d0bb77adb) 64) 0x6eddddbc45b77a37) 64) 0xffffffffff0fff0f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb7681b6ddbb77adb) 64) 0x6eddddbc55a57bb7) 64) 0xffffffffff00ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb61db877adb) 64) 0x6eddddb975b673b6) 64) 0xfffffffffcfcfcfc),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb4ddb377adb) 64) 0x6eddddbd75b77b87) 64) 0xfffffffffcfcf3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb61da377adb) 64) 0x6eddddb9753773a7) 64) 0xfffffffffcf3fcf3),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb70edb65da977adb) 64) 0x6eddddb174367bb7) 64) 0xfffffffffafafafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb70edb6ddbb77adb) 64) 0x6eddddb574b77bb7) 64) 0xfffffffffafaafaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb72edb65dbb77adb) 64) 0x6eddddb175b77bb7) 64) 0xfffffffffaf5faf5),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb72e5b655bb77adb) 64) 0x6eddddb145b77bb7) 64) 0xfffffffffaaffaaf),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb74edb6ddab77adb) 64) 0x6eddddbd74377bb7) 64) 0xfffffffff9f9f9f9),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb66edb45db977adb) 64) 0x6eddddb971b67b97) 64) 0xfffffffff6f6f6f6),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb56edb2dda977adb) 64) 0x6edddd3d75366bb7) 64) 0xfffffffff5faf5fa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb46edb6ddbb77adb) 64) 0x6edddd3d71b77bb7) 64) 0xfffffffff5f5fafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb46edb0ddbb77adb) 64) 0x6edddd3d71b76b97) 64) 0xfffffffff5f5f5f5),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb46ed36dcbb77adb) 64) 0x6edddd3d71b77937) 64) 0xfffffffff5f55f5f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75b67bb6) 64) 0xfffffffff3fcf3fc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb64edb69dba77adb) 64) 0x6eddddbd70b773b6) 64) 0xfffffffff3f3fcfc),4)]
def grid0_3 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb64edb4dda377adb) 64) 0x6eddddbd70377b87) 64) 0xfffffffff3f3f3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb52edb6ddb277adb) 64) 0x6edddd3575b77ba6) 64) 0xfffffffff0fffff0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb52edb21dbb77adb) 64) 0x6edddd3175b763b7) 64) 0xfffffffff0fff0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb40edb6ddbb77adb) 64) 0x6edddd3570b77bb7) 64) 0xfffffffff0f0ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb52a5b6ddbb77adb) 64) 0x6edddd3455b77bb7) 64) 0xfffffffff00fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76e9b65db977adb) 64) 0x6edddda975b47bb7) 64) 0xffffffffeeeeeeee),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76e9b6ddbb77adb) 64) 0x6eddddad75b57bb7) 64) 0xffffffffeeeebbbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76cdb65d3b77adb) 64) 0x6edddda975a77bb5) 64) 0xffffffffeeddeedd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76edb655ab77adb) 64) 0x6edddda965377bb7) 64) 0xffffffffeebbeebb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb74edb6ddab77adb) 64) 0x6eddddbd74377bb7) 64) 0xffffffffebebebeb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb766d965db977adb) 64) 0x6eddd1b975b67bb7) 64) 0xffffffffdededede),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e986ddb977adb) 64) 0x6eddd9bd75b45bb7) 64) 0xffffffffddeeddee),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764db6ddbb77adb) 64) 0x6eddd5bd75a77bb7) 64) 0xffffffffddddeeee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764d86dd3b77adb) 64) 0x6eddd1bd75a75bb5) 64) 0xffffffffdddddddd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764d34ddbb77adb) 64) 0x6eddd5bd75a77997) 64) 0xffffffffdddd7777),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed86ddbb77adb) 64) 0x6eddd9bd75b75bb7) 64) 0xffffffffdd77dd77),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb666d94ddbb77adb) 64) 0x6eddd1bd71b77b97) 64) 0xffffffffd7d7d7d7),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x976ed96ddb877adb) 64) 0x6eddc9bd75b67bb6) 64) 0xffffffffcffccffc),5)]
def grid0_4 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766db69dba77adb) 64) 0x6eddc5bd75b773b6) 64) 0xffffffffcfcffcfc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766d96ddbb77adb) 64) 0x6eddc1bd75b77bb7) 64) 0xffffffffcfcfcfcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766d36d9bb77adb) 64) 0x6eddc5bd75b778b7) 64) 0xffffffffcfcf3f3f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x976ed96d1bb77adb) 64) 0x6eddc9bd65b77ab7) 64) 0xffffffffcf3fcf3f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876edb6dd3a77adb) 64) 0x6eddcdad75b77bb4) 64) 0xffffffffccffffcc),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876ed861dbb77adb) 64) 0x6eddc9a975b753b7) 64) 0xffffffffccffccff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876edb6ddbb77adb) 64) 0x6eddcdad75b77bb7) 64) 0xffffffffccff33ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x87649b6ddbb77adb) 64) 0x6eddc5ad75a57bb7) 64) 0xffffffffccccffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876edb6ddbb77adb) 64) 0x6eddcdad75b77bb7) 64) 0xffffffffcc33ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x976ed96ddbb77adb) 64) 0x6eddc9bd75b77bb7) 64) 0xffffffffc3ffc3ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9646db6ddbb77adb) 64) 0x6eddc5bd70b77bb7) 64) 0xffffffffc3c3ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x376edb655b977adb) 64) 0x6eddddb925b67bb7) 64) 0xffffffffbebebebe),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b47bb7) 64) 0xffffffffbbeebbee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x374edb6ddbb77adb) 64) 0x6eddddbd34b77bb7) 64) 0xffffffffbbbbeeee),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x374edb6d5ab77adb) 64) 0x6eddddbd24377bb7) 64) 0xffffffffbbbbbbbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda977adb) 64) 0x6eddddbd75367bb7) 64) 0xffffffffaffaaffa),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x376e5b6ddbb77adb) 64) 0x6eddddbd15b77bb7) 64) 0xffffffffafaffafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x376e5b6d5bb77adb) 64) 0x6eddddbd05b77bb7) 64) 0xffffffffafafafaf),3)]
def grid0_5 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa72edb6ddbb77adb) 64) 0x6edddda575b77bb7) 64) 0xffffffffaaffffaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa72edb65dbb77adb) 64) 0x6edddda175b77bb7) 64) 0xffffffffaaffaaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x270e1b6ddbb77adb) 64) 0x6edddda514b57bb7) 64) 0xffffffffaaaaffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa728db6ddbb77adb) 64) 0x6edddda475a77bb7) 64) 0xffffffffaa55ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x3766d96d5bb77adb) 64) 0x6eddd1bd25b77bb7) 64) 0xffffffff9f9f9f9f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed86ddbb77adb) 64) 0x6eddd9bd75b75bb7) 64) 0xffffffff99ff99ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x3744db6ddbb77adb) 64) 0x6eddd5bd34a77bb7) 64) 0xffffffff9999ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ec36ddbb77adb) 64) 0x6edd9dbd75b779b7) 64) 0xffffffff7d7d7d7d),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb74ec36ddab77adb) 64) 0x6edd9dbd743779b7) 64) 0xffffffff7b7b7b7b),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb36ccb6dd3b77adb) 64) 0x6edd1dbd75a77bb5) 64) 0xffffffff77dd77dd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb36ecb6d5ab77adb) 64) 0x6edd1dbd65377bb7) 64) 0xffffffff77bb77bb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb26eda6dd3b77adb) 64) 0x6edd5dbd71b75bb5) 64) 0xffffffff7777dddd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb26edb6ddbb77adb) 64) 0x6edd5dbd71b77bb7) 64) 0xffffffff7777bbbb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb26ec34ddbb77adb) 64) 0x6edd1dbd71b77997) 64) 0xffffffff77777777),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ec36ddbb77adb) 64) 0x6edd9dbd75b779b7) 64) 0xffffffff6f6f6f6f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa36ecb65dbb77adb) 64) 0x6edd1da975b77bb7) 64) 0xffffffff66ff66ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa26e9b6ddbb77adb) 64) 0x6edd5dad71b57bb7) 64) 0xffffffff6666ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ec96ddbb77adb) 64) 0x6edd99bd75b77bb7) 64) 0xffffffff5ff55ff5),2)]
def grid0_6 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e496d5bb77adb) 64) 0x6edd99bd45b77bb7) 64) 0xffffffff5faf5faf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb762db0ddbb77adb) 64) 0x6eddd5bc75b76b97) 64) 0xffffffff5f5ff5f5),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb762db6ddbb77adb) 64) 0x6eddd5bc75b77bb7) 64) 0xffffffff5f5fafaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb762c16dcbb77adb) 64) 0x6edd91bc75b77937) 64) 0xffffffff5f5f5f5f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb72ec965dbb77adb) 64) 0x6edd99b175b77bb7) 64) 0xffffffff5aff5aff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb702db6ddbb77adb) 64) 0x6eddd5b474b77bb7) 64) 0xffffffff5a5affff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16edb6dc3b77adb) 64) 0x6edd5d3d75b77b35) 64) 0xffffffff55ffff55),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16edb6ddbb77adb) 64) 0x6edd5d3d75b77bb7) 64) 0xffffffff55ffaaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16ec82ddbb77adb) 64) 0x6edd193d75b74bb7) 64) 0xffffffff55ff55ff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16e1b6ddbb77adb) 64) 0x6edd5d3d55b57bb7) 64) 0xffffffff55aaffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb060db6ddbb77adb) 64) 0x6edd553c71a77bb7) 64) 0xffffffff5555ffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb76ecb6dda377adb) 64) 0x6edc9dbd75377ba7) 64) 0xffffffff3ff33ff3),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb76ecb6ddbb77adb) 64) 0x6edc9dbd75b77bb7) 64) 0xffffffff3fcf3fcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x376edb4ddb377adb) 64) 0x6edcddbd35b77b87) 64) 0xffffffff3f3ff3f3),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x376edb6ddbb77adb) 64) 0x6edcddbd35b77bb7) 64) 0xffffffff3f3fcfcf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x376ec36d1bb77adb) 64) 0x6edc9dbd25b778b7) 64) 0xffffffff3f3f3f3f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb76ecb61dbb77adb) 64) 0x6edc9db975b773b7) 64) 0xffffffff3cff3cff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x376edb6ddbb77adb) 64) 0x6edcddbd35b77bb7) 64) 0xffffffff3c3cffff),3)]
def grid0_7 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36edb6d9b377adb) 64) 0x6edc5dbd75b77aa7) 64) 0xffffffff33ffff33),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36eda69dbb77adb) 64) 0x6edc5dbd75b753b7) 64) 0xffffffff33ffccff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36ecb6ddbb77adb) 64) 0x6edc1dbd75b77bb7) 64) 0xffffffff33ff33ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36c9b6ddbb77adb) 64) 0x6edc5dbd75a57bb7) 64) 0xffffffff33ccffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x324edb6ddbb77adb) 64) 0x6edc5dbd30b77bb7) 64) 0xffffffff3333ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976edb6d8bb77adb) 64) 0x6edccdbd75b77a37) 64) 0xffffffff0fffff0f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976edb29dbb77adb) 64) 0x6edccdbd75b763b7) 64) 0xffffffff0ffff0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976ec96ddbb77adb) 64) 0x6edc89bd75b77bb7) 64) 0xffffffff0fff0fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976edb6ddbb77adb) 64) 0x6edccdbd75b77bb7) 64) 0xffffffff0ff0ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x17625b6ddbb77adb) 64) 0x6edcc5bc15b77bb7) 64) 0xffffffff0f0fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x812edb6ddbb77adb) 64) 0x6edc4d2575b77bb7) 64) 0xffffffff00ffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa81 64) 0xb76edb6dd9277adb) 64) 0x6e91ddbd75b77ba2) 64) 0xfffffff0fffffff0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa91 64) 0xb76edb6d8bb77adb) 64) 0x6e95ddbd75b77a37) 64) 0xfffffff0ffffff0f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa91 64) 0xb76edb29dbb77adb) 64) 0x6e95ddbd75b763b7) 64) 0xfffffff0fffff0ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa91 64) 0xb76edb6ddbb77adb) 64) 0x6e95ddbd75b77bb7) 64) 0xfffffff0fff0ffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb0) 64) 0xffffffccffffffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda69dbb77adb) 64) 0x6eddddbd75b753b7) 64) 0xffffffccffffccff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9b6ddbb77adb) 64) 0x6eddddbd75a57bb7) 64) 0xffffffccffccffff),2)]
def grid0_8 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd9377adb) 64) 0x6ed9ddbd75b77ba7) 64) 0xffffffc3ffffffc3),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76edb6cd9b77adb) 64) 0x68d1ddbd75b77bb7) 64) 0xffffffaaffffffaa),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76edb6dc3b77adb) 64) 0x6ad5ddbd75b77b35) 64) 0xffffffaaffffff55),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76edb6ddbb77adb) 64) 0x6ad5ddbd75b77bb7) 64) 0xffffffaaffffaaff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76e1b6ddbb77adb) 64) 0x6ad5ddbd55b57bb7) 64) 0xffffffaaffaaffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa05 64) 0xb76edb6cdbb77adb) 64) 0x689dddbd75b77bb3) 64) 0xffffffa5ffffffa5),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6cd1b77adb) 64) 0x6cd9ddbd75b77bb1) 64) 0xffffff99ffffff99),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa8b1 64) 0xb76edb6dc9b77adb) 64) 0x4ed1ddbd75b77b37) 64) 0xffffff5affffff5a),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa895 64) 0xb76edb6ddbb77adb) 64) 0x4e9dddbd75b77bb7) 64) 0xffffff55ffffffaa),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa885 64) 0xb76edb6dc3b77adb) 64) 0x4e9dddbd75b77b31) 64) 0xffffff55ffffff55),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa895 64) 0xb76eda2ddbb77adb) 64) 0x4e9dddbd75b74bb7) 64) 0xffffff55ffff55ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa895 64) 0xb768db6ddbb77adb) 64) 0x4e9dddbc75a77bb7) 64) 0xffffff55ff55ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6c9ba77adb) 64) 0x6cddddbd75b77ab2) 64) 0xffffff3cffffff3c),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb4) 64) 0xffffff33ffffffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c99377adb) 64) 0x6cd9ddbd75b77aa7) 64) 0xffffff33ffffff33),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa835 64) 0xb76edb6ddb277adb) 64) 0x4addddbd75b77ba6) 64) 0xffffff0ffffffff0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa835 64) 0xb76edb6c8bb77adb) 64) 0x48ddddbd75b77a37) 64) 0xffffff0fffffff0f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa835 64) 0xb76edb6ddbb77adb) 64) 0x4addddbd75b77bb7) 64) 0xffffff0fffff0fff),1)]
def grid0_9 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2a5 64) 0xb76edb69dba77adb) 64) 0x6eddddbd75b733b2) 64) 0xfffffcfcfffffcfc),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb4ddb377adb) 64) 0x6eddddbd75b77b87) 64) 0xfffffcfcfffff3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb69d9377adb) 64) 0x6ed9ddbd75b733a7) 64) 0xfffffcf3fffffcf3),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb69dbb77adb) 64) 0x6eddddbd75b733b7) 64) 0xfffffccffffffccf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a8ab1 64) 0xb76edb6dd9b77adb) 64) 0x6ec1ddbd75b77bb7) 64) 0xfffffafafffffafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a8ab1 64) 0xb76edb0ddbb77adb) 64) 0x6ec5ddbd75b76b97) 64) 0xfffffafafffff5f5),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a8ab1 64) 0xb76edb6ddbb77adb) 64) 0x6ec5ddbd75b77bb7) 64) 0xfffffafaffffafaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a8ab1 64) 0xb70edb6ddbb77adb) 64) 0x6ec5ddb574b77bb7) 64) 0xfffffafafafaffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa35 64) 0xb76edb6cdbb77adb) 64) 0x68ddddbd75b77bb7) 64) 0xfffffaaffffffaaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a82a5 64) 0xb76edb6dd9b77adb) 64) 0x6ec9ddbd75b73bb3) 64) 0xfffff9f9fffff9f9),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2ab5 64) 0xb76edb4ddbb77adb) 64) 0x6e5dddbd75b77b97) 64) 0xfffff6f6fffff6f6),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b1 64) 0xb76edb2dd9b77adb) 64) 0x6ed1ddbd75b72bb7) 64) 0xfffff5fafffff5fa),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2a95 64) 0xb76edb6ddbb77adb) 64) 0x6e1dddbd75b77bb7) 64) 0xfffff5f5fffffafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2285 64) 0xb76edb0ddbb77adb) 64) 0x6e1dddbd75b72b93) 64) 0xfffff5f5fffff5f5),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2a95 64) 0xb76ed36dcbb77adb) 64) 0x6e1dddbd75b77937) 64) 0xfffff5f5ffff5f5f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2a95 64) 0xb46edb6ddbb77adb) 64) 0x6e1ddd3d71b77bb7) 64) 0xfffff5f5f5f5ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6ddba77adb) 64) 0x6eddddbd75b77bb2) 64) 0xfffff3fcfffff3fc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76edb69dba77adb) 64) 0x6e4dddbd75b773b6) 64) 0xfffff3f3fffffcfc),4)]
def grid0_10 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76edb4dd9377adb) 64) 0x6e49ddbd75b77b87) 64) 0xfffff3f3fffff3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76ed36d9bb77adb) 64) 0x6e4dddbd75b778b7) 64) 0xfffff3f3ffff3f3f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb64edb6ddbb77adb) 64) 0x6e4dddbd70b77bb7) 64) 0xfffff3f3f3f3ffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c9bb77adb) 64) 0x6cddddbd75b77ab7) 64) 0xfffff33ffffff33f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb277adb) 64) 0x6eddddbd75b77ba6) 64) 0xfffff0fffffffff0),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb29dbb77adb) 64) 0x6eddddbd75b723b7) 64) 0xfffff0fffffff0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb52edb6ddbb77adb) 64) 0x6edddd3575b77bb7) 64) 0xfffff0fff0ffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0a91 64) 0xb76edb6ddbb77adb) 64) 0x6e05ddbd75b77bb7) 64) 0xfffff0f0ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda6dd3b77adb) 64) 0x6eddddbd75b75bb5) 64) 0xffffeeeeffffdddd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76e9b6ddbb77adb) 64) 0x6eddddad75b57bb7) 64) 0xffffeeeeeeeeffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3b77adb) 64) 0x6eddddbd75b77bb1) 64) 0xffffeeddffffeedd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6cd9b77adb) 64) 0x6cd9ddbd75b77bb7) 64) 0xffffeebbffffeebb),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a8ab5 64) 0xb76edb6dd9b77adb) 64) 0x6ec9ddbd75b77bb7) 64) 0xffffebebffffebeb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda6ddbb77adb) 64) 0x6eddddbd75b71bb7) 64) 0xffffddeeffffddee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2a5 64) 0xb76eda6dd3b77adb) 64) 0x6eddddbd75b71bb1) 64) 0xffffddddffffdddd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764db6ddbb77adb) 64) 0x6eddd5bd75a77bb7) 64) 0xffffddddddddffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda6ddbb77adb) 64) 0x6eddddbd75b71bb7) 64) 0xffffdd77ffffdd77),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2ab5 64) 0xb76edb4ddbb77adb) 64) 0x6e5dddbd75b77b97) 64) 0xffffd7d7ffffd7d7),2)]
def grid0_11 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6ddba77adb) 64) 0x6eddddbd75b77bb2) 64) 0xffffcffcffffcffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb69dba77adb) 64) 0x6eddddbd75b773b6) 64) 0xffffcfcffffffcfc),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766db6ddbb77adb) 64) 0x6eddc5bd75b77bb7) 64) 0xffffcfcfcfcfffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c9bb77adb) 64) 0x6cddddbd75b77ab7) 64) 0xffffcf3fffffcf3f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb4) 64) 0xffffccffffffffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda69dbb77adb) 64) 0x6eddddbd75b713b7) 64) 0xffffccffffffccff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876edb6ddbb77adb) 64) 0x6eddcdad75b77bb7) 64) 0xffffccffccffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76edb6ddbb77adb) 64) 0x6e4dddbd75b77bb7) 64) 0xffffc3c3ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aab5 64) 0xb76edb6cdbb77adb) 64) 0x64ddddbd75b77bb7) 64) 0xffffbebeffffbebe),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0xb76edb6ddbb77adb) 64) 0x66cdddbd75b77bb7) 64) 0xffffbbbbffffeeee),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0xb76edb6cd9b77adb) 64) 0x64c9ddbd75b77bb7) 64) 0xffffbbbbffffbbbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0xb76ed34ddbb77adb) 64) 0x66cdddbd75b77997) 64) 0xffffbbbbffff7777),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0x374edb6ddbb77adb) 64) 0x66cdddbd34b77bb7) 64) 0xffffbbbbbbbbffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b622ab5 64) 0xb76edb4cdbb77adb) 64) 0x645dddbd75b77b97) 64) 0xffffb7b7ffffb7b7),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab1 64) 0xb76edb6dd9b77adb) 64) 0x6ed1ddbd75b77bb7) 64) 0xffffaffaffffaffa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aa35 64) 0xb76edb6ddbb77adb) 64) 0x62ddddbd75b77bb7) 64) 0xffffafaffffffafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aa35 64) 0xb76edb6cdbb77adb) 64) 0x60ddddbd75b77bb7) 64) 0xffffafafffffafaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aa35 64) 0xb76ed36dcbb77adb) 64) 0x62ddddbd75b77937) 64) 0xffffafafffff5f5f),2)]
def grid0_12 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aa35 64) 0x376e5b6ddbb77adb) 64) 0x62ddddbd15b77bb7) 64) 0xffffafafafafffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda2ddbb77adb) 64) 0x6eddddbd75b74bb7) 64) 0xffffaaffffff55ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa72edb6ddbb77adb) 64) 0x6edddda575b77bb7) 64) 0xffffaaffaaffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628a31 64) 0xb76edb6ddbb77adb) 64) 0x62c5ddbd75b77bb7) 64) 0xffffaaaaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b622a15 64) 0xb76edb6ddbb77adb) 64) 0x621dddbd75b77bb7) 64) 0xffffa5a5ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aab5 64) 0xb76edb6cdbb77adb) 64) 0x64ddddbd75b77bb7) 64) 0xffff9f9fffff9f9f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda6ddbb77adb) 64) 0x6eddddbd75b71bb7) 64) 0xffff99ffffff99ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0xb76edb6ddbb77adb) 64) 0x66cdddbd75b77bb7) 64) 0xffff9999ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aa2a5 64) 0xb76ed36ddbb77adb) 64) 0x2eddddbd75b739b3) 64) 0xffff7d7dffff7d7d),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a8ab5 64) 0xb76ed36dd9b77adb) 64) 0x2ec9ddbd75b779b7) 64) 0xffff7b7bffff7b7b),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3b77adb) 64) 0x6eddddbd75b77bb1) 64) 0xffff77ddffff77dd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6cd9b77adb) 64) 0x6cd9ddbd75b77bb7) 64) 0xffff77bbffff77bb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb76eda6dd3b77adb) 64) 0x2e5dddbd75b75bb5) 64) 0xffff7777ffffdddd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb76edb6ddbb77adb) 64) 0x2e5dddbd75b77bb7) 64) 0xffff7777ffffbbbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb76ed34ddbb77adb) 64) 0x2e5dddbd75b77997) 64) 0xffff7777ffff7777),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb26edb6ddbb77adb) 64) 0x2e5d5dbd71b77bb7) 64) 0xffff77777777ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aaab5 64) 0xb76ed36ddbb77adb) 64) 0x2eddddbd75b779b7) 64) 0xffff6f6fffff6f6f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb76edb6ddbb77adb) 64) 0x2e5dddbd75b77bb7) 64) 0xffff6666ffffffff),2)]
def grid0_13 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa85 64) 0xb76edb6ddbb77adb) 64) 0x6e9dddbd75b77bb3) 64) 0xffff5ff5ffff5ff5),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa35 64) 0xb76edb6cdbb77adb) 64) 0x68ddddbd75b77bb7) 64) 0xffff5fafffff5faf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aa8b5 64) 0xb76edb0ddbb77adb) 64) 0xeddddbd75b76b97) 64) 0xffff5f5ffffff5f5),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aa8b5 64) 0xb76edb6ddbb77adb) 64) 0xeddddbd75b77bb7) 64) 0xffff5f5fffffafaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aa8b5 64) 0xb76ed36dcbb77adb) 64) 0xeddddbd75b77937) 64) 0xffff5f5fffff5f5f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4aa8b5 64) 0xb762db6ddbb77adb) 64) 0xeddd5bc75b77bb7) 64) 0xffff5f5f5f5fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a88b1 64) 0xb76edb6ddbb77adb) 64) 0xec5ddbd75b77bb7) 64) 0xffff5a5affffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dc3b77adb) 64) 0x6eddddbd75b77b35) 64) 0xffff55ffffffff55),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda2ddbb77adb) 64) 0x6eddddbd75b70bb7) 64) 0xffff55ffffff55ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16edb6ddbb77adb) 64) 0x6edd5d3d75b77bb7) 64) 0xffff55ff55ffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76edb6ddbb77adb) 64) 0x6ad5ddbd75b77bb7) 64) 0xffff55aaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2895 64) 0xb76edb6ddbb77adb) 64) 0xe1dddbd75b77bb7) 64) 0xffff5555ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd9377adb) 64) 0x6ed9ddbd75b77ba7) 64) 0xffff3ff3ffff3ff3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42aab5 64) 0xb76edb4ddb377adb) 64) 0x26ddddbd75b77b87) 64) 0xffff3f3ffffff3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42aab5 64) 0xb76edb6ddbb77adb) 64) 0x26ddddbd75b77bb7) 64) 0xffff3f3fffffcfcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42aab5 64) 0xb76ed36c9bb77adb) 64) 0x24ddddbd75b778b7) 64) 0xffff3f3fffff3f3f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42aab4 64) 0x376edb6ddbb77adb) 64) 0x26dcddbd35b77bb7) 64) 0xffff3f3f3f3fffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb69dbb77adb) 64) 0x6eddddbd75b733b7) 64) 0xffff3cffffff3cff),3)]
def grid0_14 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42aab5 64) 0xb76edb6ddbb77adb) 64) 0x26ddddbd75b77bb7) 64) 0xffff3c3cffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d9b377adb) 64) 0x6eddddbd75b77aa7) 64) 0xffff33ffffffff33),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76eda69dbb77adb) 64) 0x6eddddbd75b753b7) 64) 0xffff33ffffffccff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36edb6ddbb77adb) 64) 0x6edc5dbd75b77bb7) 64) 0xffff33ff33ffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420ab5 64) 0xb76edb6ddbb77adb) 64) 0x264dddbd75b77bb7) 64) 0xffff3333ffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d8bb77adb) 64) 0x6eddddbd75b77a37) 64) 0xffff0fffffffff0f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb29dbb77adb) 64) 0x6eddddbd75b763b7) 64) 0xffff0ffffffff0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976edb6ddbb77adb) 64) 0x6edccdbd75b77bb7) 64) 0xffff0fff0fffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa91 64) 0xb76edb6ddbb77adb) 64) 0x6e95ddbd75b77bb7) 64) 0xffff0ff0ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42a835 64) 0xb76edb6ddbb77adb) 64) 0x2ddddbd75b77bb7) 64) 0xffff0f0fffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaaa5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75927bb2) 64) 0xfffcfffcfffcfffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb61dbb77adb) 64) 0x6eddddb975b773b7) 64) 0xfffcfffcfcfffcff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaab5 64) 0xb76edb6dd9377adb) 64) 0x6ed9ddbd75937ba7) 64) 0xfffcfff3fffcfff3),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aa2b5 64) 0xb76edb69dbb77adb) 64) 0x6eddddbd759333b7) 64) 0xfffcfcfffffcfcff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b586aaab1 64) 0xb76edb6dd8977ada) 64) 0x6ed1ddbd75327bb7) 64) 0xfffafffafffafffa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b596aaab1 64) 0xb76edb6ddbb77ada) 64) 0x6ed5ddbd75b77bb7) 64) 0xfffafffafff5fff5),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b596aaab1 64) 0xb76e5b6d5bb77ada) 64) 0x6ed5ddbd45b77bb7) 64) 0xfffafffaffafffaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b596aaab1 64) 0xb72edb65dbb77ada) 64) 0x6ed5ddb175b77bb7) 64) 0xfffafffafafffaff),5)]
def grid0_15 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b586aaa35 64) 0xb76edb6cdbb77ada) 64) 0x68ddddbd75b37bb7) 64) 0xfffaffaffffaffaf),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaaa5 64) 0xb76edb6dd8b77adb) 64) 0x6ed9ddbd75177bb3) 64) 0xfff9fff9fff9fff9),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76edb6ddb977adb) 64) 0x6eddddbd75b27bb7) 64) 0xfff6fff6fff6fff6),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b436aaab1 64) 0xb76edb6dd9b77ad3) 64) 0x6ed1ddbd75977bb7) 64) 0xfff5fffafff5fffa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b4b6aaa95 64) 0xb76edb6dda977ad3) 64) 0x6e9dddbd75367bb7) 64) 0xfff5fff5fffafffa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b436aaa85 64) 0xb76edb6ddbb77ad3) 64) 0x6e9dddbd75977bb3) 64) 0xfff5fff5fff5fff5),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b4b6aaa95 64) 0xb56edb2ddbb77ad3) 64) 0x6e9ddd3d75b76bb7) 64) 0xfff5fff5f5fff5ff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6ddba77adb) 64) 0x6eddddbd75b77bb2) 64) 0xfff3fffcfff3fffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75b67bb6) 64) 0xfff3fff3fffcfffc),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8377adb) 64) 0x6ed9ddbd75377ba7) 64) 0xfff3fff3fff3fff3),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d1bb77adb) 64) 0x6eddddbd65b77ab7) 64) 0xfff3fff3ff3fff3f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c9bb77adb) 64) 0x6cddddbd75b77ab7) 64) 0xfff3ff3ffff3ff3f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b496aaab5 64) 0xb76edb6ddb277ad2) 64) 0x6eddddbd75b77ba6) 64) 0xfff0fffffffffff0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b406aaab5 64) 0xb76edb6ddbb77ad2) 64) 0x6eddddbd75937bb7) 64) 0xfff0fffffff0ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b496aaab5 64) 0xb52edb6ddbb77ad2) 64) 0x6edddd3575b77bb7) 64) 0xfff0fffff0ffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b07bb7) 64) 0xffeeffeeffeeffee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76cdb6dd3b77adb) 64) 0x6eddddbd75a77bb5) 64) 0xffeeffeeffddffdd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76edb65dbb77adb) 64) 0x6edddda975b77bb7) 64) 0xffeeffeeeeffeeff),3)]
def grid0_16 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6cd9b77adb) 64) 0x6cd9ddbd75b17bb7) 64) 0xffeeffbbffeeffbb),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddbb77adb) 64) 0x6eddddbd75b17bb7) 64) 0xffeeeeffffeeeeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8b77adb) 64) 0x6ed9ddbd75377bb7) 64) 0xffebffebffebffeb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76edb6ddb977adb) 64) 0x6eddddbd75b27bb7) 64) 0xffdeffdeffdeffde),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaab5 64) 0xb76cdb6ddbb77adb) 64) 0x6eddddbd75877bb7) 64) 0xffddffeeffddffee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b47bb7) 64) 0xffddffddffeeffee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaaa5 64) 0xb76cdb6dd3b77adb) 64) 0x6eddddbd75877bb1) 64) 0xffddffddffddffdd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed86ddbb77adb) 64) 0x6eddd9bd75b75bb7) 64) 0xffddffddddffddff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaab5 64) 0xb76cdb6ddbb77adb) 64) 0x6eddddbd75877bb7) 64) 0xffddff77ffddff77),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6ddba77adb) 64) 0x6eddddbd75b77bb2) 64) 0xffcffffcffcffffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75b67bb6) 64) 0xffcfffcffffcfffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x976ed96ddbb77adb) 64) 0x6eddc9bd75b77bb7) 64) 0xffcfffcfcfffcfff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c9bb77adb) 64) 0x6cddddbd75b77ab7) 64) 0xffcfff3fffcfff3f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb4) 64) 0xffccffffffffffcc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaab5 64) 0xb76c9b6ddbb77adb) 64) 0x6eddddbd75817bb7) 64) 0xffccffffffccffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876edb6ddbb77adb) 64) 0x6eddcdad75b77bb7) 64) 0xffccffffccffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76edb6c5b977adb) 64) 0x6cddddbd65b27bb7) 64) 0xffbeffbeffbeffbe),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b47bb7) 64) 0xffbbffbbffeeffee),3)]
def grid0_17 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c58b77adb) 64) 0x6cd9ddbd65377bb7) 64) 0xffbbffbbffbbffbb),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c5bb77adb) 64) 0x6cddddbd65b77bb7) 64) 0xffb7ffb7ffb7ffb7),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b6aaab1 64) 0xb76e5b6dd9b77a9b) 64) 0x6ed1ddbd55b77bb7) 64) 0xffaffffaffaffffa),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b6aaa35 64) 0xb76edb6dda977a9b) 64) 0x6addddbd75367bb7) 64) 0xffafffaffffafffa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b6aaa35 64) 0xb76e5b6c5bb77a9b) 64) 0x68ddddbd45b77bb7) 64) 0xffafffafffafffaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b6aaa35 64) 0xb76edb6ddbb77a9b) 64) 0x6addddbd75b77bb7) 64) 0xffafffafafffafff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b196aaab5 64) 0xb76edb6ddbb77a9a) 64) 0x6eddddbd75b77bb7) 64) 0xffaaffffffffffaa),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b186aaab5 64) 0xb76e1b6ddbb77a9a) 64) 0x6eddddbd55b17bb7) 64) 0xffaaffffffaaffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b196aaab5 64) 0xb768db6ddbb77a9a) 64) 0x6eddddbc75a77bb7) 64) 0xffaaffffff55ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b196aaab5 64) 0xa72edb6ddbb77a9a) 64) 0x6edddda575b77bb7) 64) 0xffaaffffaaffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c5bb77adb) 64) 0x6cddddbd65b77bb7) 64) 0xff9fff9fff9fff9f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaab5 64) 0xb76cdb6ddbb77adb) 64) 0x6eddddbd75877bb7) 64) 0xff99ffffff99ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaaa5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75977bb3) 64) 0xff7dff7dff7dff7d),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8b77adb) 64) 0x6ed9ddbd75377bb7) 64) 0xff7bff7bff7bff7b),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3b77adb) 64) 0x6eddddbd75b77bb1) 64) 0xff77ffddff77ffdd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6cd9b77adb) 64) 0x6cd9ddbd75b77bb7) 64) 0xff77ffbbff77ffbb),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76cdb6dd3b77adb) 64) 0x6eddddbd75a77bb5) 64) 0xff77ff77ffddffdd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d5ab77adb) 64) 0x6eddddbd65377bb7) 64) 0xff77ff77ffbbffbb),1)]
def grid0_18 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb36ecb6ddbb77adb) 64) 0x6edd1dbd75b77bb7) 64) 0xff77ff7777ff77ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddbb77adb) 64) 0x6eddddbd75b17bb7) 64) 0xff66ffffff66ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a5b6aaa85 64) 0xb76adb6ddbb778db) 64) 0x6e9dddbc75b77bb3) 64) 0xff5ffff5ff5ffff5),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a5b6aaa35 64) 0xb76adb6cdbb778db) 64) 0x68ddddbc75b77bb7) 64) 0xff5fffafff5fffaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a5b6aa8b5 64) 0xb76edb6ddbb778db) 64) 0x4eddddbd75b77bb7) 64) 0xff5fff5ffff5fff5),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a5b6aa8b5 64) 0xb76e5b6d5bb778db) 64) 0x4eddddbd45b77bb7) 64) 0xff5fff5fffafffaf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a5b6aa8b5 64) 0xb76ec96ddbb778db) 64) 0x4edd99bd75b77bb7) 64) 0xff5fff5f5fff5fff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a586aaab5 64) 0xb76adb6ddbb778da) 64) 0x6eddddbc75b37bb7) 64) 0xff5affffff5affff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a4b6aaab5 64) 0xb76edb6dc3b778d3) 64) 0x6eddddbd75b77b35) 64) 0xff55ffffffffff55),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a4b6aaab5 64) 0xb76e1b6ddbb778d3) 64) 0x6eddddbd55b57bb7) 64) 0xff55ffffffaaffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a436aaab5 64) 0xb768db6ddbb778d3) 64) 0x6eddddbc75877bb7) 64) 0xff55ffffff55ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a4b6aaab5 64) 0xb16edb6ddbb778d3) 64) 0x6edd5d3d75b77bb7) 64) 0xff55ffff55ffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd9377adb) 64) 0x6ed9ddbd75b77ba7) 64) 0xff3ffff3ff3ffff3),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda377adb) 64) 0x6eddddbd75377ba7) 64) 0xff3fff3ffff3fff3),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c1bb77adb) 64) 0x6cddddbd65b77ab7) 64) 0xff3fff3fff3fff3f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb76ecb6ddbb77adb) 64) 0x6edc9dbd75b77bb7) 64) 0xff3fff3f3fff3fff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75937bb7) 64) 0xff3cffffff3cffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d9b377adb) 64) 0x6eddddbd75b77aa7) 64) 0xff33ffffffffff33),1)]
def grid0_19 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9b6ddbb77adb) 64) 0x6eddddbd75a57bb7) 64) 0xff33ffffffccffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36edb6ddbb77adb) 64) 0x6edc5dbd75b77bb7) 64) 0xff33ffff33ffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aaab5 64) 0xb76edb6d8bb7789b) 64) 0x6eddddbd75b77a37) 64) 0xff0fffffffffff0f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aaab5 64) 0xb76edb6ddbb7789b) 64) 0x6eddddbd75b77bb7) 64) 0xff0ffffffff0ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aaab4 64) 0x976edb6ddbb7789b) 64) 0x6edccdbd75b77bb7) 64) 0xff0fffff0fffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635a6aaab5 64) 0xb76edb65db977adb) 64) 0x6edddd9975b27bb7) 64) 0xfefefefefefefefe),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635a6a8ab5 64) 0xb76edb6dd9b77adb) 64) 0x6ec9dd9d75b37bb7) 64) 0xfefefbfbfefefbfb),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad63536aaaa5 64) 0xb76edb65dbb77adb) 64) 0x6edddd9975977bb3) 64) 0xfefdfefdfefdfefd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb76edb65d8b77adb) 64) 0x6ed9dd9975377bb7) 64) 0xfefbfefbfefbfefb),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb76edb65dbb77adb) 64) 0x6edddd9975b77bb7) 64) 0xfeeffeeffeeffeef),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5a6aa2b5 64) 0xb76edb6ddb977adb) 64) 0x6edddcbd75b23bb7) 64) 0xfdfefdfefdfefdfe),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b536aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6edddcbd75977bb7) 64) 0xfdfdfefefdfdfefe),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb65db977adb) 64) 0x6eddddb975b67bb7) 64) 0xfdfdfdfdfefefefe),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b536aa2a5 64) 0xb76edb6ddbb77adb) 64) 0x6edddcbd75973bb3) 64) 0xfdfdfdfdfdfdfdfd),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb766d96ddbb77adb) 64) 0x6eddd1bd75b77bb7) 64) 0xfdfdfdfddfdfdfdf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b536a2ab5 64) 0xb76edb4ddbb77adb) 64) 0x6e5ddcbd75977b97) 64) 0xfdfdf7f7fdfdf7f7),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aa2b5 64) 0xb76edb6ddbb77adb) 64) 0x6edddcbd75b73bb7) 64) 0xfdf7fdf7fdf7fdf7),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aaaa5 64) 0xb76edb6ddba77adb) 64) 0x6edddc9d75b77bb2) 64) 0xfcfffffcfcfffffc),3)]
def grid0_20 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75b67bb6) 64) 0xfcfffcfffffcfffc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aa2b5 64) 0xb76edb61dbb77adb) 64) 0x6edddc9975b733b7) 64) 0xfcfffcfffcfffcff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x976ed96ddbb77adb) 64) 0x6eddc9bd75b77bb7) 64) 0xfcfffcffcfffcfff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6edddc9d75b77bb7) 64) 0xfcfff3fffcfff3ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb69dba77adb) 64) 0x6eddddbd75b773b6) 64) 0xfcfcfffffffffcfc),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad43526aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6edddc9d75937bb7) 64) 0xfcfcfffffcfcffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766db6ddbb77adb) 64) 0x6eddc5bd75b77bb7) 64) 0xfcfcffffcfcfffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76edb6ddbb77adb) 64) 0x6e4dddbd75b77bb7) 64) 0xfcfcf3f3ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6edddc9d75b77bb7) 64) 0xfcf3fffffcf3ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76edb6ddb977adb) 64) 0x6eddddbd75b27bb7) 64) 0xfbfefbfefbfefbfe),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6aaab5 64) 0xb74edb6ddbb77ad9) 64) 0x6eddddbd74b77bb7) 64) 0xfbfbfefefbfbfefe),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb76edb65db977ad9) 64) 0x6ecdddb975b67bb7) 64) 0xfbfbfbfbfefefefe),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb74edb6dd8b77ad9) 64) 0x6ec9ddbd74377bb7) 64) 0xfbfbfbfbfbfbfbfb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb66edb4ddbb77ad9) 64) 0x6ecdddbd71b77b97) 64) 0xfbfbfbfbf7f7f7f7),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0x376edb6d5bb77ad9) 64) 0x6ecdddbd25b77bb7) 64) 0xfbfbfbfbbfbfbfbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b62aab5 64) 0xb74edb6cdbb77ad9) 64) 0x64ddddbd74b77bb7) 64) 0xfbfbbfbffbfbbfbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c5bb77adb) 64) 0x6cddddbd65b77bb7) 64) 0xfbbffbbffbbffbbf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab1 64) 0xb72edb6dd9b77adb) 64) 0x6ed1dd9575b77bb7) 64) 0xfafffffafafffffa),6)]
def grid0_21 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda977adb) 64) 0x6eddddbd75367bb7) 64) 0xfafffafffffafffa),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb72edb65dbb77adb) 64) 0x6edddd9175b77bb7) 64) 0xfafffafffafffaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb56edb2ddbb77adb) 64) 0x6edddd3d75b76bb7) 64) 0xfafffafff5fff5ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596aaab5 64) 0xb76edb6ddbb77ad8) 64) 0x6eddddbd75b77bb7) 64) 0xfafafffffffffafa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac63586aaab5 64) 0xb70edb6ddbb77ad8) 64) 0x6edddd9574b37bb7) 64) 0xfafafffffafaffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596aaab5 64) 0xb46edb6ddbb77ad8) 64) 0x6edddd3d71b77bb7) 64) 0xfafafffff5f5ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596aaab5 64) 0x376e5b6ddbb77ad8) 64) 0x6eddddbd15b77bb7) 64) 0xfafaffffafafffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596a8ab1 64) 0xb76edb6ddbb77ad8) 64) 0x6ec5ddbd75b77bb7) 64) 0xfafafafaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596a2a95 64) 0xb76edb6ddbb77ad8) 64) 0x6e1dddbd75b77bb7) 64) 0xfafaf5f5ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5962aa35 64) 0xb76edb6ddbb77ad8) 64) 0x62ddddbd75b77bb7) 64) 0xfafaafafffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aa2b5 64) 0xb76edb6ddbb77adb) 64) 0x6edddcbd75b73bb7) 64) 0xf9fff9fff9fff9ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac4b536aaab5 64) 0xb74edb6ddbb77ad9) 64) 0x6edddcbd74977bb7) 64) 0xf9f9fffff9f9ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb76edb6ddbb77ad9) 64) 0x6ecdddbd75b77bb7) 64) 0xf9f9f9f9ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaaa5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75977bb3) 64) 0xf7fdf7fdf7fdf7fd),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8b77adb) 64) 0x6ed9ddbd75377bb7) 64) 0xf7fbf7fbf7fbf7fb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6aa2a5 64) 0xb66edb6ddbb77acb) 64) 0x6eddddbd71b73bb3) 64) 0xf7f7fdfdf7f7fdfd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a8ab5 64) 0xb66edb6dd9b77acb) 64) 0x6ec9ddbd71b77bb7) 64) 0xf7f7fbfbf7f7fbfb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a2ab5 64) 0xb76edb6ddbb77acb) 64) 0x6e5dddbd75b77bb7) 64) 0xf7f7f7f7fdfdfdfd),2)]
def grid0_22 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a2ab5 64) 0xb74edb6ddab77acb) 64) 0x6e5dddbd74377bb7) 64) 0xf7f7f7f7fbfbfbfb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a2ab5 64) 0xb66edb4ddbb77acb) 64) 0x6e5dddbd71b77b97) 64) 0xf7f7f7f7f7f7f7f7),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a2ab5 64) 0xb76ec36ddbb77acb) 64) 0x6e5d9dbd75b779b7) 64) 0xf7f7f7f77f7f7f7f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb76edb65dbb77adb) 64) 0x6edddd9975b77bb7) 64) 0xf6fff6fff6fff6ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a9635a6aaab5 64) 0xb66edb6ddbb77acb) 64) 0x6edddd9d71b37bb7) 64) 0xf6f6fffff6f6ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b5b6a2ab5 64) 0xb76edb6ddbb77acb) 64) 0x6e5dddbd75b77bb7) 64) 0xf6f6f6f6ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aaa85 64) 0xb56edb6ddbb77adb) 64) 0x6e9ddc3d75b77bb3) 64) 0xf5fffff5f5fffff5),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aaab5 64) 0xb56edb6ddbb77adb) 64) 0x6edddc3d75b77bb7) 64) 0xf5fffafff5fffaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75b77bb7) 64) 0xf5fff5fffff5fff5),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb72edb65dbb77adb) 64) 0x6eddddb175b77bb7) 64) 0xf5fff5fffafffaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aa2b5 64) 0xb56edb2ddbb77adb) 64) 0x6edddc3d75b72bb7) 64) 0xf5fff5fff5fff5ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ec96ddbb77adb) 64) 0x6edd99bd75b77bb7) 64) 0xf5fff5ff5fff5fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aaab5 64) 0xb56edb6ddbb77adb) 64) 0x6edddc3d75b77bb7) 64) 0xf5ff5ffff5ff5fff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b586aaab5 64) 0xb56edb6ddbb77ada) 64) 0x6edddc3d75b37bb7) 64) 0xf5fafffff5faffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b596aaab1 64) 0xb76edb6ddbb77ada) 64) 0x6ed5ddbd75b77bb7) 64) 0xf5faf5faffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6aaab5 64) 0xb76edb0ddbb77ac3) 64) 0x6eddddbd75b76b97) 64) 0xf5f5fffffffff5f5),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6aaab5 64) 0xb70edb6ddbb77ac3) 64) 0x6eddddb574b77bb7) 64) 0xf5f5fffffafaffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a94b436aaab5 64) 0xb46edb6ddbb77ac3) 64) 0x6edddc3d71977bb7) 64) 0xf5f5fffff5f5ffff),5)]
def grid0_23 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6aaab5 64) 0xb762db6ddbb77ac3) 64) 0x6eddd5bc75b77bb7) 64) 0xf5f5ffff5f5fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6a8ab1 64) 0xb76edb6ddbb77ac3) 64) 0x6ec5ddbd75b77bb7) 64) 0xf5f5fafaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6a2a95 64) 0xb76edb6ddbb77ac3) 64) 0x6e1dddbd75b77bb7) 64) 0xf5f5f5f5ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4a5b6aaab5 64) 0xb56adb6ddbb778db) 64) 0x6edddc3c75b77bb7) 64) 0xf55ffffff55fffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd9377adb) 64) 0x6ed9ddbd75b77ba7) 64) 0xf3fffff3f3fffff3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb69dbb77adb) 64) 0x6eddddbd75b733b7) 64) 0xf3fffcfff3fffcff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda377adb) 64) 0x6eddddbd75377ba7) 64) 0xf3fff3fffff3fff3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb61dbb77adb) 64) 0x6eddddb975b773b7) 64) 0xf3fff3fffcfffcff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb76ecb6ddbb77adb) 64) 0x6edc9dbd75b77bb7) 64) 0xf3fff3ff3fff3fff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75937bb7) 64) 0xf3fcfffff3fcffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aaab5 64) 0xb76edb4ddb377ac9) 64) 0x6eddddbd75b77b87) 64) 0xf3f3fffffffff3f3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aaab5 64) 0xb76edb6ddbb77ac9) 64) 0x6eddddbd75b77bb7) 64) 0xf3f3fffffcfcffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aaab5 64) 0xb64edb6ddbb77ac9) 64) 0x6eddddbd70b77bb7) 64) 0xf3f3fffff3f3ffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aaab4 64) 0x376edb6ddbb77ac9) 64) 0x6edcddbd35b77bb7) 64) 0xf3f3ffff3f3fffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aaab5 64) 0xb76edb6ddbb77ac9) 64) 0x6eddddbd75b77bb7) 64) 0xf3f3fcfcffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6a0ab5 64) 0xb76edb6ddbb77ac9) 64) 0x6e4dddbd75b77bb7) 64) 0xf3f3f3f3ffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb29dbb77adb) 64) 0x6eddddbd75b763b7) 64) 0xf0fffffffffff0ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6eddddbd75b77bb7) 64) 0xf0fffffffff0ffff),1)]
def grid0_24 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aaab5 64) 0xb52edb6ddbb77adb) 64) 0x6edddc1575b77bb7) 64) 0xf0fffffff0ffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976edb6ddbb77adb) 64) 0x6edccdbd75b77bb7) 64) 0xf0ffffff0fffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa91 64) 0xb76edb6ddbb77adb) 64) 0x6e95ddbd75b77bb7) 64) 0xf0fffff0ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496aaab5 64) 0xb76edb6ddbb77ac0) 64) 0x6eddddbd75b77bb7) 64) 0xf0f0ffffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76edb6ddb977adb) 64) 0x6eddddbd75b27bb7) 64) 0xeffeeffeeffeeffe),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb65db977adb) 64) 0x6eddddb975b67bb7) 64) 0xefefefeffefefefe),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb766d96ddbb77adb) 64) 0x6eddd1bd75b77bb7) 64) 0xefefefefdfdfdfdf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aab5 64) 0xb76edb6cdbb77adb) 64) 0x64ddddbd75b77bb7) 64) 0xefefbfbfefefbfbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c5bb77adb) 64) 0x6cddddbd65b77bb7) 64) 0xefbfefbfefbfefbf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa76edb6ddbb77adb) 64) 0x6edddd8d75b77bb7) 64) 0xeeffffeeeeffffee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b47bb7) 64) 0xeeffeeffffeeffee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa76edb65dbb77adb) 64) 0x6edddd8975b77bb7) 64) 0xeeffeeffeeffeeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed86ddbb77adb) 64) 0x6eddd9bd75b75bb7) 64) 0xeeffeeffddffddff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa76edb6ddbb77adb) 64) 0x6edddd8d75b77bb7) 64) 0xeeffbbffeeffbbff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635a6aaab5 64) 0xa76e9b6ddbb77adb) 64) 0x6edddd8d75b17bb7) 64) 0xeeeeffffeeeeffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764db6ddbb77adb) 64) 0x6eddd5bd75a77bb7) 64) 0xeeeeffffddddffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628ab5 64) 0xb76edb6ddbb77adb) 64) 0x66cdddbd75b77bb7) 64) 0xeeeebbbbffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa76edb6ddbb77adb) 64) 0x6edddd8d75b77bb7) 64) 0xeebbffffeebbffff),3)]
def grid0_25 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6aaab5 64) 0xb74edb6ddbb77ad9) 64) 0x6eddddbd74b77bb7) 64) 0xebebffffebebffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb76edb6ddbb77ad9) 64) 0x6ecdddbd75b77bb7) 64) 0xebebebebffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5368aaa5 64) 0xb76ed96ddbb772db) 64) 0x6eddd9bd75977bb3) 64) 0xdffddffddffddffd),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b68aab5 64) 0xb76ed96ddbb772db) 64) 0x6eddd9bd75b77bb7) 64) 0xdfefdfefdfefdfef),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b6aa2a5 64) 0xb766db6ddbb76adb) 64) 0x6eddd5bd75b73bb3) 64) 0xdfdffdfddfdffdfd),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b6aaab5 64) 0xb766db6ddbb76adb) 64) 0x6eddd5bd75b77bb7) 64) 0xdfdfefefdfdfefef),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b68aab5 64) 0xb76edb6ddbb762db) 64) 0x6eddddbd75b77bb7) 64) 0xdfdfdfdffdfdfdfd),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b68aab5 64) 0xb76edb6ddbb762db) 64) 0x6eddddbd75b77bb7) 64) 0xdfdfdfdfefefefef),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b68aab5 64) 0xb766d96ddbb762db) 64) 0x6eddd1bd75b77bb7) 64) 0xdfdfdfdfdfdfdfdf),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b68aab5 64) 0xb76ec36ddbb762db) 64) 0x6edd9dbd75b779b7) 64) 0xdfdfdfdf7f7f7f7f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b4aaab5 64) 0xb766d36ddbb76adb) 64) 0x2eddd5bd75b779b7) 64) 0xdfdf7f7fdfdf7f7f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b68aab5 64) 0xb76ed96ddbb772db) 64) 0x6eddd9bd75b77bb7) 64) 0xdf7fdf7fdf7fdf7f),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b68aab5 64) 0xb76ed965dbb772db) 64) 0x6eddd99975b77bb7) 64) 0xdeffdeffdeffdeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad615a6aaab5 64) 0xb766db6ddbb76adb) 64) 0x6eddd59d75b37bb7) 64) 0xdedeffffdedeffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad695b68aab5 64) 0xb76edb6ddbb762db) 64) 0x6eddddbd75b77bb7) 64) 0xdedededeffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b6aaaa5 64) 0xb76edb6dd3b75adb) 64) 0x6edddcbd75b77bb1) 64) 0xddffffddddffffdd),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b6aaab5 64) 0xb76edb6ddbb75adb) 64) 0x6edddcbd75b77bb7) 64) 0xddffeeffddffeeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad2b5b68aab5 64) 0xb76cdb6dd3b752db) 64) 0x6eddddbd75a77bb5) 64) 0xddffddffffddffdd),5)]
def grid0_26 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad2b5b68aab5 64) 0xa76edb65dbb752db) 64) 0x6edddda975b77bb7) 64) 0xddffddffeeffeeff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b68a2b5 64) 0xb76ed86ddbb752db) 64) 0x6eddd8bd75b71bb7) 64) 0xddffddffddffddff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b6aaab5 64) 0xb76edb6ddbb75adb) 64) 0x6edddcbd75b77bb7) 64) 0xddff77ffddff77ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5a6aaab5 64) 0xb76e9b6ddbb75adb) 64) 0x6edddcbd75b17bb7) 64) 0xddeeffffddeeffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad2b5b68aab5 64) 0xb76edb6ddbb752db) 64) 0x6eddddbd75b77bb7) 64) 0xddeeddeeffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b6aaab5 64) 0xb76eda6dd3b74adb) 64) 0x6eddddbd75b75bb5) 64) 0xddddffffffffdddd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b6aaab5 64) 0xa76e9b6ddbb74adb) 64) 0x6eddddad75b57bb7) 64) 0xddddffffeeeeffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad09536aaab5 64) 0xb764db6ddbb74adb) 64) 0x6eddd4bd75877bb7) 64) 0xddddffffddddffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b6aaab5 64) 0xb76edb6ddbb74adb) 64) 0x6eddddbd75b77bb7) 64) 0xddddeeeeffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b68aab5 64) 0xb76edb6ddbb742db) 64) 0x6eddddbd75b77bb7) 64) 0xddddddddffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b4a2ab5 64) 0xb76edb6ddbb74adb) 64) 0x2e5dddbd75b77bb7) 64) 0xdddd7777ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b6aaab5 64) 0xb76edb6ddbb75adb) 64) 0x6edddcbd75b77bb7) 64) 0xdd77ffffdd77ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad2b5b68aab5 64) 0xb76edb6ddbb752db) 64) 0x6eddddbd75b77bb7) 64) 0xdd77dd77ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b68aab5 64) 0xb76ed96ddbb772db) 64) 0x6eddd9bd75b77bb7) 64) 0xd7ffd7ffd7ffd7ff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a9695b6aaab5 64) 0xb666db6ddbb76acb) 64) 0x6eddd5bd71b77bb7) 64) 0xd7d7ffffd7d7ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a9695b682ab5 64) 0xb76edb6ddbb762cb) 64) 0x6e5dddbd75b77bb7) 64) 0xd7d7d7d7ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b6aaab5 64) 0x976edb6ddbb73adb) 64) 0x6eddcdbd75b77bb7) 64) 0xcfffffcfcfffffcf),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b6aa2b5 64) 0x976edb69dbb73adb) 64) 0x6eddcdbd75b733b7) 64) 0xcffffcffcffffcff),3)]
def grid0_27 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0xb76edb6ddbb732db) 64) 0x6eddddbd75b77bb7) 64) 0xcfffcfffffcfffcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0xb76edb61dbb732db) 64) 0x6eddddb975b773b7) 64) 0xcfffcffffcfffcff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0x976ed96ddbb732db) 64) 0x6eddc9bd75b77bb7) 64) 0xcfffcfffcfffcfff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab4 64) 0xb76ecb6ddbb732db) 64) 0x6edc9dbd75b77bb7) 64) 0xcfffcfff3fff3fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b6aaab5 64) 0x976edb6ddbb73adb) 64) 0x6eddcdbd75b77bb7) 64) 0xcfff3fffcfff3fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b526aaab5 64) 0x976edb6ddbb73adb) 64) 0x6eddcdbd75937bb7) 64) 0xcffcffffcffcffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0xb76edb6ddbb732db) 64) 0x6eddddbd75b77bb7) 64) 0xcffccffcffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aaab5 64) 0xb76edb6ddbb72adb) 64) 0x6eddddbd75b77bb7) 64) 0xcfcfffffffffcfcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aaab5 64) 0xb76edb6ddbb72adb) 64) 0x6eddddbd75b77bb7) 64) 0xcfcffffffcfcffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aaab5 64) 0x9766db6ddbb72adb) 64) 0x6eddc5bd75b77bb7) 64) 0xcfcfffffcfcfffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aaab4 64) 0x376edb6ddbb72adb) 64) 0x6edcddbd35b77bb7) 64) 0xcfcfffff3f3fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aaab5 64) 0xb76edb6ddbb72adb) 64) 0x6eddddbd75b77bb7) 64) 0xcfcffcfcffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b68aab5 64) 0xb76edb6ddbb722db) 64) 0x6eddddbd75b77bb7) 64) 0xcfcfcfcfffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b42aab5 64) 0xb76edb6ddbb72adb) 64) 0x26ddddbd75b77bb7) 64) 0xcfcf3f3fffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b6aaab5 64) 0x976edb6ddbb73adb) 64) 0x6eddcdbd75b77bb7) 64) 0xcf3fffffcf3fffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0xb76edb6ddbb732db) 64) 0x6eddddbd75b77bb7) 64) 0xcf3fcf3fffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b6aaab5 64) 0xb76eda69dbb71adb) 64) 0x6eddddbd75b753b7) 64) 0xccffffffffffccff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b6aaab5 64) 0xb76c9b6ddbb71adb) 64) 0x6eddddbd75a57bb7) 64) 0xccffffffffccffff),5)]
def grid0_28 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b6aaab5 64) 0x876edb6ddbb71adb) 64) 0x6eddcc8d75b77bb7) 64) 0xccffffffccffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b6aaab5 64) 0xb76edb6ddbb71adb) 64) 0x6eddddbd75b77bb7) 64) 0xccffffccffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b68aab5 64) 0xb76edb6ddbb712db) 64) 0x6eddddbd75b77bb7) 64) 0xccffccffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b6aaab5 64) 0xb76edb6ddbb71adb) 64) 0x6eddddbd75b77bb7) 64) 0xccff33ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d295b6aaab5 64) 0xb76edb6ddbb70adb) 64) 0x6eddddbd75b77bb7) 64) 0xccccffffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b6aaab5 64) 0xb76edb6ddbb71adb) 64) 0x6eddddbd75b77bb7) 64) 0xcc33ffffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b6aaab5 64) 0x976edb6ddbb73adb) 64) 0x6eddcdbd75b77bb7) 64) 0xc3ffffffc3ffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0xb76edb6ddbb732db) 64) 0x6eddddbd75b77bb7) 64) 0xc3ffc3ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188695b6aaab5 64) 0xb76edb6ddbb72ac9) 64) 0x6eddddbd75b77bb7) 64) 0xc3c3ffffffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8b77adb) 64) 0x6ed9ddbd75377bb7) 64) 0xbffbbffbbffbbffb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b6a8ab5 64) 0x376edb6dd9b77a5b) 64) 0x6ec9ddbd35b77bb7) 64) 0xbfbffbfbbfbffbfb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b6aaab5 64) 0x376edb6ddbb77a5b) 64) 0x6eddddbd35b77bb7) 64) 0xbfbfefefbfbfefef),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b62aab5 64) 0xb74edb6ddab77a5b) 64) 0x66ddddbd74377bb7) 64) 0xbfbfbfbffbfbfbfb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b62aab5 64) 0xb76edb6ddbb77a5b) 64) 0x66ddddbd75b77bb7) 64) 0xbfbfbfbfefefefef),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b62aab5 64) 0x376edb6c5bb77a5b) 64) 0x64ddddbd25b77bb7) 64) 0xbfbfbfbfbfbfbfbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b62aab5 64) 0xb76ec36ddbb77a5b) 64) 0x66dd9dbd75b779b7) 64) 0xbfbfbfbf7f7f7f7f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb76edb65dbb77adb) 64) 0x6edddd9975b77bb7) 64) 0xbeffbeffbeffbeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d635a6aaab5 64) 0x376edb6ddbb77a5b) 64) 0x6edddd9d35b37bb7) 64) 0xbebeffffbebeffff),5)]
def grid0_29 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b5b62aab5 64) 0xb76edb6ddbb77a5b) 64) 0x66ddddbd75b77bb7) 64) 0xbebebebeffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6cd9b77adb) 64) 0x6cd9ddbd75b77bb7) 64) 0xbbffffbbbbffffbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d5ab77adb) 64) 0x6eddddbd65377bb7) 64) 0xbbffbbffffbbffbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa76edb65dbb77adb) 64) 0x6edddda975b77bb7) 64) 0xbbffbbffeeffeeff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb36ecb6ddbb77adb) 64) 0x6edd1dbd75b77bb7) 64) 0xbbffbbff77ff77ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddbb77adb) 64) 0x6eddddbd75b17bb7) 64) 0xbbeeffffbbeeffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0xb76edb6ddbb77a59) 64) 0x6eddddbd75b77bb7) 64) 0xbbbbffffffffbbbb),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0xa76e9b6ddbb77a59) 64) 0x6eddddad75b57bb7) 64) 0xbbbbffffeeeeffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0x374edb6ddbb77a59) 64) 0x6eddddbd34b77bb7) 64) 0xbbbbffffbbbbffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0xb26edb6ddbb77a59) 64) 0x6edd5dbd71b77bb7) 64) 0xbbbbffff7777ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0xb76edb6ddbb77a59) 64) 0x6eddddbd75b77bb7) 64) 0xbbbbeeeeffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b628ab5 64) 0xb76edb6ddbb77a59) 64) 0x66cdddbd75b77bb7) 64) 0xbbbbbbbbffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa35 64) 0xb76edb6cdbb77adb) 64) 0x68ddddbd75b77bb7) 64) 0xafffffafafffffaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e5b6d5bb77adb) 64) 0x6eddddbd45b77bb7) 64) 0xafffafffffafffaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb72edb65dbb77adb) 64) 0x6eddddb175b77bb7) 64) 0xafffaffffafffaff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ec96ddbb77adb) 64) 0x6edd99bd75b77bb7) 64) 0xafffafff5fff5fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b586aaab5 64) 0xb76edb6ddbb77ada) 64) 0x6eddddbd75b37bb7) 64) 0xaffaffffaffaffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b596aaab1 64) 0xb76edb6ddbb77ada) 64) 0x6ed5ddbd75b77bb7) 64) 0xaffaaffaffffffff),2)]
def grid0_30 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6aaab5 64) 0xb76edb6ddbb77a1b) 64) 0x6eddddbd75b77bb7) 64) 0xafafffffffffafaf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6aaab5 64) 0xb70edb6ddbb77a1b) 64) 0x6eddddb574b77bb7) 64) 0xafaffffffafaffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6aaab5 64) 0x376e5b6ddbb77a1b) 64) 0x6eddddbd15b77bb7) 64) 0xafafffffafafffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6aaab5 64) 0xb762db6ddbb77a1b) 64) 0x6eddd5bc75b77bb7) 64) 0xafafffff5f5fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6a8ab1 64) 0xb76edb6ddbb77a1b) 64) 0x6ec5ddbd75b77bb7) 64) 0xafaffafaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b62aa35 64) 0xb76edb6ddbb77a1b) 64) 0x62ddddbd75b77bb7) 64) 0xafafafafffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e1b6ddbb77adb) 64) 0x6eddddbd55b57bb7) 64) 0xaaffffffffaaffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa72edb6ddbb77adb) 64) 0x6edddd8575b77bb7) 64) 0xaaffffffaaffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16edb6ddbb77adb) 64) 0x6edd5d3d75b77bb7) 64) 0xaaffffff55ffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa31 64) 0xb76edb6ddbb77adb) 64) 0x6ad5ddbd75b77bb7) 64) 0xaaffffaaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b196aaab5 64) 0xb76edb6ddbb77a18) 64) 0x6eddddbd75b77bb7) 64) 0xaaaaffffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b6aaab5 64) 0xb56edb6ddbb77adb) 64) 0x6edddc3d75b77bb7) 64) 0xa5ffffffa5ffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b68aab5 64) 0xb76ed96ddbb772db) 64) 0x6eddd9bd75b77bb7) 64) 0x9fff9fff9fff9fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d695b6aaab5 64) 0x3766db6ddbb76a5b) 64) 0x6eddd5bd35b77bb7) 64) 0x9f9fffff9f9fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d695b60aab5 64) 0xb76edb6ddbb7625b) 64) 0x66ddddbd75b77bb7) 64) 0x9f9f9f9fffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b6aaab5 64) 0xb76edb6ddbb75adb) 64) 0x6edddcbd75b77bb7) 64) 0x99ffffff99ffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad2b5b68aab5 64) 0xb76edb6ddbb752db) 64) 0x6eddddbd75b77bb7) 64) 0x99ff99ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c295b6aaab5 64) 0xb76edb6ddbb74a59) 64) 0x6eddddbd75b77bb7) 64) 0x9999ffffffffffff),5)]
def grid0_31 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b2aaab5 64) 0xb76ecb6ddbb67adb) 64) 0x6edd9dbd75b77bb7) 64) 0x7ff77ff77ff77ff7),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b2aaab5 64) 0xb76ecb6ddbb67adb) 64) 0x6edd9dbd75b77bb7) 64) 0x7fdf7fdf7fdf7fdf),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b2aaab5 64) 0xb76ecb6c5bb67adb) 64) 0x6cdd9dbd65b77bb7) 64) 0x7fbf7fbf7fbf7fbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a2ab5 64) 0xb76edb4ddbb77adb) 64) 0x6e5dddbd75b77b97) 64) 0x7f7ff7f77f7ff7f7),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b62aab5 64) 0xb76edb6cdbb77adb) 64) 0x64ddddbd75b77bb7) 64) 0x7f7fbfbf7f7fbfbf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb66edb4ddbb67adb) 64) 0x2eddddbd71b77b97) 64) 0x7f7f7f7ff7f7f7f7),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb766d96ddbb67adb) 64) 0x2eddd1bd75b77bb7) 64) 0x7f7f7f7fdfdfdfdf),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0x376edb6d5bb67adb) 64) 0x2eddddbd25b77bb7) 64) 0x7f7f7f7fbfbfbfbf),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb76ec36ddbb67adb) 64) 0x2edd9dbd75b779b7) 64) 0x7f7f7f7f7f7f7f7f),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b5b2aa2b5 64) 0xb76ecb6ddbb67adb) 64) 0x6edd9cbd75b73bb7) 64) 0x7dff7dff7dff7dff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b536aaab5 64) 0xb76edb6ddbb77adb) 64) 0x6edddcbd75977bb7) 64) 0x7d7dffff7d7dffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb76edb6ddbb67adb) 64) 0x2eddddbd75b77bb7) 64) 0x7d7d7d7dffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b2aaab5 64) 0xb76ecb6ddbb67adb) 64) 0x6edd9dbd75b77bb7) 64) 0x7bff7bff7bff7bff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6aaab5 64) 0xb74edb6ddbb77ad9) 64) 0x6eddddbd74b77bb7) 64) 0x7b7bffff7b7bffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b0a8ab5 64) 0xb76edb6ddbb67ad9) 64) 0x2ecdddbd75b77bb7) 64) 0x7b7b7b7bffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b6aaab5 64) 0xb36edb6ddbb57adb) 64) 0x6edd5dbd75b77bb7) 64) 0x77ffff7777ffff77),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b6aa2b5 64) 0xb36eda6ddbb57adb) 64) 0x6edd5dbd75b71bb7) 64) 0x77ffddff77ffddff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b6aaab5 64) 0xb36edb6ddbb57adb) 64) 0x6edd5dbd75b77bb7) 64) 0x77ffbbff77ffbbff),1)]
def grid0_32 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76edb6ddbb47adb) 64) 0x6eddddbd75b77bb7) 64) 0x77ff77ffff77ff77),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76ed86ddbb47adb) 64) 0x6eddd9bd75b75bb7) 64) 0x77ff77ffddffddff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76edb6ddbb47adb) 64) 0x6eddddbd75b77bb7) 64) 0x77ff77ffbbffbbff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb36ecb6ddbb47adb) 64) 0x6edd1dbd75b77bb7) 64) 0x77ff77ff77ff77ff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b536aaab5 64) 0xb36cdb6ddbb57adb) 64) 0x6edd5dbd75877bb7) 64) 0x77ddffff77ddffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76edb6ddbb47adb) 64) 0x6eddddbd75b77bb7) 64) 0x77dd77ddffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b6aaab5 64) 0xb36edb6ddbb57adb) 64) 0x6edd5dbd75b77bb7) 64) 0x77bbffff77bbffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76edb6ddbb47adb) 64) 0x6eddddbd75b77bb7) 64) 0x77bb77bbffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0xb76ed34ddbb57acb) 64) 0x6eddddbd75b77997) 64) 0x7777ffffffff7777),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0xb764db6ddbb57acb) 64) 0x6eddd5bd75a77bb7) 64) 0x7777ffffddddffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0x374edb6ddbb57acb) 64) 0x6eddddbd34b77bb7) 64) 0x7777ffffbbbbffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0xb26edb6ddbb57acb) 64) 0x6edd5dbd71b77bb7) 64) 0x7777ffff7777ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0xb76edb6ddbb57acb) 64) 0x6eddddbd75b77bb7) 64) 0x7777ddddffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b628ab5 64) 0xb76edb6ddbb57acb) 64) 0x66cdddbd75b77bb7) 64) 0x7777bbbbffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b0a2ab5 64) 0xb76edb6ddbb47acb) 64) 0x2e5dddbd75b77bb7) 64) 0x77777777ffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b2aaab5 64) 0xb76ecb6ddbb67adb) 64) 0x6edd9dbd75b77bb7) 64) 0x6fff6fff6fff6fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb76edb6ddbb67adb) 64) 0x2eddddbd75b77bb7) 64) 0x6f6f6f6fffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a5635b6aaab5 64) 0xa36edb6ddbb57adb) 64) 0x6edd5d8d75b77bb7) 64) 0x66ffffff66ffffff),5)]
def grid0_33 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb76edb6ddbb47adb) 64) 0x6eddddbd75b77bb7) 64) 0x66ff66ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aaab5 64) 0xb76edb6ddbb57acb) 64) 0x6eddddbd75b77bb7) 64) 0x6666ffffffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa8b5 64) 0xb76edb6dcbb77adb) 64) 0x4eddddbd75b77b37) 64) 0x5fffff5f5fffff5f),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76edb2ddbb77adb) 64) 0x6eddddbd75b72bb7) 64) 0x5ffff5ff5ffff5ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b28aab5 64) 0xb76adb6dcbb672db) 64) 0x6eddddbc75b77b37) 64) 0x5fff5fffff5fff5f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b28aab5 64) 0xb56edb2ddbb672db) 64) 0x6edddd3d75b76bb7) 64) 0x5fff5ffff5fff5ff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b28aab5 64) 0xb76edb6ddbb672db) 64) 0x6eddddbd75b77bb7) 64) 0x5fff5fffafffafff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b436aaab5 64) 0xb76edb6ddbb77ad3) 64) 0x6eddddbd75977bb7) 64) 0x5ff5ffff5ff5ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b4b28aa95 64) 0xb76edb6ddbb672d3) 64) 0x6e9dddbd75b77bb7) 64) 0x5ff55ff5ffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b6aaab5 64) 0xb76e5b6ddbb77a9b) 64) 0x6eddddbd55b77bb7) 64) 0x5fafffff5fafffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b28aa35 64) 0xb76edb6ddbb6729b) 64) 0x6addddbd75b77bb7) 64) 0x5faf5fafffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6aaab5 64) 0xb76ed36dcbb768db) 64) 0x6eddddbd75b77937) 64) 0x5f5fffffffff5f5f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6aaab5 64) 0xb46edb6ddbb768db) 64) 0x6edddd3d71b77bb7) 64) 0x5f5ffffff5f5ffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6aaab5 64) 0x376e5b6ddbb768db) 64) 0x6eddddbd15b77bb7) 64) 0x5f5fffffafafffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6aaab5 64) 0xb762db6ddbb768db) 64) 0x6eddd5bc75b77bb7) 64) 0x5f5fffff5f5fffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6a2a95 64) 0xb76edb6ddbb768db) 64) 0x6e1dddbd75b77bb7) 64) 0x5f5ff5f5ffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b62aa35 64) 0xb76edb6ddbb768db) 64) 0x62ddddbd75b77bb7) 64) 0x5f5fafafffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b08a8b5 64) 0xb76edb6ddbb660db) 64) 0xeddddbd75b77bb7) 64) 0x5f5f5f5fffffffff),4)]
def grid0_34 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xb72edb6ddbb77adb) 64) 0x6edddd9575b77bb7) 64) 0x5affffff5affffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b28aab5 64) 0xb76edb6ddbb672db) 64) 0x6eddddbd75b77bb7) 64) 0x5aff5affffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac68596aaab5 64) 0xb76edb6ddbb768d8) 64) 0x6eddddbd75b77bb7) 64) 0x5a5affffffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b6aaab5 64) 0xb76eda2ddbb55adb) 64) 0x6eddddbd75b74bb7) 64) 0x55ffffffffff55ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b6aaab5 64) 0xb768db6ddbb55adb) 64) 0x6eddddbc75a77bb7) 64) 0x55ffffffff55ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b6aaab5 64) 0xa72edb6ddbb55adb) 64) 0x6edddda575b77bb7) 64) 0x55ffffffaaffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b5b6aaab5 64) 0xb16edb6ddbb55adb) 64) 0x6edd5c3d75b77bb7) 64) 0x55ffffff55ffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b6aa895 64) 0xb76edb6ddbb55adb) 64) 0x4e9dddbd75b77bb7) 64) 0x55ffff55ffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b6aaab5 64) 0xb76edb6ddbb55adb) 64) 0x6eddddbd75b77bb7) 64) 0x55ffaaffffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b28aab5 64) 0xb76edb6ddbb452db) 64) 0x6eddddbd75b77bb7) 64) 0x55ff55ffffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b196aaab5 64) 0xb76edb6ddbb55a9a) 64) 0x6eddddbd75b77bb7) 64) 0x55aaffffffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b6aaab5 64) 0xb76edb6ddbb548c3) 64) 0x6eddddbd75b77bb7) 64) 0x5555ffffffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b6aaab4 64) 0xb76edb6c9bb37adb) 64) 0x6cdcddbd75b77ab7) 64) 0x3fffff3f3fffff3f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b6aaab4 64) 0xb76edb6ddbb37adb) 64) 0x6edcddbd75b77bb7) 64) 0x3ffff3ff3ffff3ff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b6aaab4 64) 0xb76edb6ddbb37adb) 64) 0x6edcddbd75b77bb7) 64) 0x3fffcfff3fffcfff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0xb76edb6d1bb27adb) 64) 0x6eddddbd65b77ab7) 64) 0x3fff3fffff3fff3f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0xb76edb6ddbb27adb) 64) 0x6eddddbd75b77bb7) 64) 0x3fff3ffff3fff3ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0x976ed96ddbb27adb) 64) 0x6eddc9bd75b77bb7) 64) 0x3fff3fffcfffcfff),1)]
def grid0_35 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab4 64) 0xb76ecb6ddbb27adb) 64) 0x6edc9dbd75b77bb7) 64) 0x3fff3fff3fff3fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b6aaab4 64) 0xb76edb6ddbb37adb) 64) 0x6edcddbd75b77bb7) 64) 0x3ff3ffff3ff3ffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0xb76edb6ddbb27adb) 64) 0x6eddddbd75b77bb7) 64) 0x3ff33ff3ffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b6aaab4 64) 0xb76edb6ddbb37adb) 64) 0x6edcddbd75b77bb7) 64) 0x3fcfffff3fcfffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0xb76edb6ddbb27adb) 64) 0x6eddddbd75b77bb7) 64) 0x3fcf3fcfffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab5 64) 0xb76ed36d9bb37a5b) 64) 0x6eddddbd75b778b7) 64) 0x3f3fffffffff3f3f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab5 64) 0xb64edb6ddbb37a5b) 64) 0x6eddddbd70b77bb7) 64) 0x3f3ffffff3f3ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab5 64) 0x9766db6ddbb37a5b) 64) 0x6eddc5bd75b77bb7) 64) 0x3f3fffffcfcfffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab4 64) 0x376edb6ddbb37a5b) 64) 0x6edcddbd35b77bb7) 64) 0x3f3fffff3f3fffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6a0ab5 64) 0xb76edb6ddbb37a5b) 64) 0x6e4dddbd75b77bb7) 64) 0x3f3ff3f3ffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab5 64) 0xb76edb6ddbb37a5b) 64) 0x6eddddbd75b77bb7) 64) 0x3f3fcfcfffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b02aab5 64) 0xb76edb6ddbb27a5b) 64) 0x26ddddbd75b77bb7) 64) 0x3f3f3f3fffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad435b6aaab4 64) 0xb76edb6ddbb37adb) 64) 0x6edcdc9d75b77bb7) 64) 0x3cffffff3cffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab5 64) 0xb76edb6ddbb27adb) 64) 0x6eddddbd75b77bb7) 64) 0x3cff3cffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab5 64) 0xb76edb6ddbb37a5b) 64) 0x6eddddbd75b77bb7) 64) 0x3c3cffffffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0xb76edb6ddbb17adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ffffffffff33ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0xb76edb6ddbb17adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ffffffff33ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0x876edb6ddbb17adb) 64) 0x6eddcdad75b77bb7) 64) 0x33ffffffccffffff),4)]
def grid0_36 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab4 64) 0xb36edb6ddbb17adb) 64) 0x6edc5dbd75b77bb7) 64) 0x33ffffff33ffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0xb76edb6ddbb17adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ffff33ffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0xb76edb6ddbb17adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ffccffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b2aaab5 64) 0xb76edb6ddbb07adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ff33ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab5 64) 0xb76edb6ddbb17adb) 64) 0x6eddddbd75b77bb7) 64) 0x33ccffffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aaab5 64) 0xb76edb6ddbb17a49) 64) 0x6eddddbd75b77bb7) 64) 0x3333ffffffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aaab5 64) 0xb76edb6ddbb33adb) 64) 0x6eddddbd75b77bb7) 64) 0xfffffffffff0fff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aaab5 64) 0xb76a5b6ddbb33adb) 64) 0x6eddddbc55b77bb7) 64) 0xfffffffff0fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aaab5 64) 0xb52edb6ddbb33adb) 64) 0x6edddd3575b77bb7) 64) 0xffffffff0ffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aa835 64) 0xb76edb6ddbb33adb) 64) 0x4addddbd75b77bb7) 64) 0xfffff0fffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aaab5 64) 0xb76edb6ddbb33adb) 64) 0x6eddddbd75b77bb7) 64) 0xffff0ffffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b28aab5 64) 0xb76edb6ddbb232db) 64) 0x6eddddbd75b77bb7) 64) 0xfff0fffffffffff),1), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b496aaab5 64) 0xb76edb6ddbb33ad2) 64) 0x6eddddbd75b77bb7) 64) 0xff0ffffffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6aaab5 64) 0xb76edb6ddbb3281b) 64) 0x6eddddbd75b77bb7) 64) 0xf0fffffffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b6aaab5 64) 0xb76edb6ddbb11adb) 64) 0x6eddddbd75b77bb7) 64) 0xffffffffffffff),1)]
def batch0 := (((((grid0_0 ++ grid0_1) ++ (grid0_2 ++ grid0_3)) ++ ((grid0_4 ++ grid0_5) ++ (grid0_6 ++ (grid0_7 ++ grid0_8)))) ++ (((grid0_9 ++ grid0_10) ++ (grid0_11 ++ grid0_12)) ++ ((grid0_13 ++ grid0_14) ++ (grid0_15 ++ (grid0_16 ++ grid0_17))))) ++ ((((grid0_18 ++ grid0_19) ++ (grid0_20 ++ grid0_21)) ++ ((grid0_22 ++ grid0_23) ++ (grid0_24 ++ (grid0_25 ++ grid0_26)))) ++ (((grid0_27 ++ grid0_28) ++ (grid0_29 ++ (grid0_30 ++ grid0_31))) ++ ((grid0_32 ++ grid0_33) ++ (grid0_34 ++ (grid0_35 ++ grid0_36))))))
def grid1_0 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76ed20983277adb) 64) 0x6eddddbd75b74004) 64) 0xffffffffffff0000),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb7681b6d02077adb) 64) 0x6eddddbc45247a24) 64) 0xffffffffff00ff00),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb40edb01da077adb) 64) 0x6edddd3170366386) 64) 0xfffffffff0f0f0f0),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x87649861d3877adb) 64) 0x6eddc1a975a453b4) 64) 0xffffffffcccccccc),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x8764934d9b377adb) 64) 0x6eddc5ad75a57887) 64) 0xffffffffcccc3333),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876ed8611a377adb) 64) 0x6eddc9a9653752a7) 64) 0xffffffffcc33cc33),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9646d94dda377adb) 64) 0x6eddc1bd70377b87) 64) 0xffffffffc3c3c3c3),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x270e1b655a977adb) 64) 0x6edddda104347bb7) 64) 0xffffffffaaaaaaaa),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x3744d86d52b77adb) 64) 0x6eddd1bd24275bb5) 64) 0xffffffff99999999),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xa26e8345db977adb) 64) 0x6edd1da971b47997) 64) 0xffffffff66666666),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb702c165ca977adb) 64) 0x6edd91b074367937) 64) 0xffffffff5a5a5a5a),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16e082d5a977adb) 64) 0x6edd193d45344bb7) 64) 0xffffffff55aa55aa),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb060db6ddbb77adb) 64) 0x6edd553c71a77bb7) 64) 0xffffffff5555aaaa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb060c00dc3b77adb) 64) 0x6edd113c71a74915) 64) 0xffffffff55555555),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x376ec3611b877adb) 64) 0x6edc9db925b670b6) 64) 0xffffffff3c3c3c3c),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36c8b6dd3877adb) 64) 0x6edc1dbd75a47bb4) 64) 0xffffffff33cc33cc),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x324eda69d3a77adb) 64) 0x6edc5dbd30b753b4) 64) 0xffffffff3333cccc),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976ec96dda077adb) 64) 0x6edc89bd75367ba6) 64) 0xffffffff0ff00ff0),5)]
def grid1_1 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x17625b09db277adb) 64) 0x6edcc5bc15b76386) 64) 0xffffffff0f0ff0f0),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x1762416d0bb77adb) 64) 0x6edc81bc05b77837) 64) 0xffffffff0f0f0f0f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x812edb6d83277adb) 64) 0x6edc4d2575b77a24) 64) 0xffffffff00ffff00),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x812ec821dbb77adb) 64) 0x6edc092175b743b7) 64) 0xffffffff00ff00ff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x1b6ddbb77adb) 64) 0x6edc452410a57bb7) 64) 0xffffffff0000ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa801 64) 0xb76edb6c81277adb) 64) 0x4891ddbd75b77a20) 64) 0xffffff00ffffff00),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa811 64) 0xb76eda29dbb77adb) 64) 0x4a95ddbd75b743b7) 64) 0xffffff00ffff00ff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa811 64) 0xb7681b6ddbb77adb) 64) 0x4a95ddbc55a57bb7) 64) 0xffffff00ff00ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0281 64) 0xb76edb09d9277adb) 64) 0x6e01ddbd75b72382) 64) 0xfffff0f0fffff0f0),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0a91 64) 0xb76ed36d8bb77adb) 64) 0x6e05ddbd75b77837) 64) 0xfffff0f0ffff0f0f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0a91 64) 0xb40edb6ddbb77adb) 64) 0x6e05dd3570b77bb7) 64) 0xfffff0f0f0f0ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2a5 64) 0xb76eda69d3a77adb) 64) 0x6eddddbd75b713b0) 64) 0xffffccccffffcccc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x87649b6ddbb77adb) 64) 0x6eddc5ad75a57bb7) 64) 0xffffccccccccffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa2b5 64) 0xb76eda6899377adb) 64) 0x6cd9ddbd75b712a7) 64) 0xffffcc33ffffcc33),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6a0ab5 64) 0xb76edb4dd9377adb) 64) 0x6e49ddbd75b77b87) 64) 0xffffc3c3ffffc3c3),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628a31 64) 0xb76edb6cd9b77adb) 64) 0x60c1ddbd75b77bb7) 64) 0xffffaaaaffffaaaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628a31 64) 0xb76ed20dc3b77adb) 64) 0x62c5ddbd75b74915) 64) 0xffffaaaaffff5555),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b628a31 64) 0x270e1b6ddbb77adb) 64) 0x62c5dda514b57bb7) 64) 0xffffaaaaaaaaffff),6)]
def grid1_2 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6282a5 64) 0xb76eda6cd1b77adb) 64) 0x64c9ddbd75b71bb1) 64) 0xffff9999ffff9999),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2ab5 64) 0xb76ed34ddbb77adb) 64) 0x2e5dddbd75b77997) 64) 0xffff6666ffff6666),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a88b1 64) 0xb76ed36dc9b77adb) 64) 0xec1ddbd75b77937) 64) 0xffff5a5affff5a5a),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aa231 64) 0xb76eda2cd9b77adb) 64) 0x68d1ddbd75b70bb7) 64) 0xffff55aaffff55aa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2895 64) 0xb76edb6ddbb77adb) 64) 0xe1dddbd75b77bb7) 64) 0xffff5555ffffaaaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b4a2895 64) 0xb060db6ddbb77adb) 64) 0xe1d553c71a77bb7) 64) 0xffff55555555ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42a2a5 64) 0xb76ed3689ba77adb) 64) 0x24ddddbd75b730b2) 64) 0xffff3c3cffff3c3c),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb0) 64) 0xffff33ccffff33cc),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420ab5 64) 0xb76eda69d3a77adb) 64) 0x264dddbd75b753b4) 64) 0xffff3333ffffcccc),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420ab5 64) 0xb76ed34c99377adb) 64) 0x2449ddbd75b77887) 64) 0xffff3333ffff3333),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420ab4 64) 0x324edb6ddbb77adb) 64) 0x264c5dbd30b77bb7) 64) 0xffff33333333ffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaa81 64) 0xb76edb6dd9277adb) 64) 0x6e91ddbd75b77ba2) 64) 0xffff0ff0ffff0ff0),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42a835 64) 0xb76edb09db277adb) 64) 0x2ddddbd75b76386) 64) 0xffff0f0ffffff0f0),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b42a834 64) 0x17625b6ddbb77adb) 64) 0x2dcc5bc15b77bb7) 64) 0xffff0f0f0f0fffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6d83277adb) 64) 0x6eddddbd75b77a24) 64) 0xffff00ffffffff00),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x812edb6ddbb77adb) 64) 0x6edc4d2575b77bb7) 64) 0xffff00ff00ffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420811 64) 0xb76edb6ddbb77adb) 64) 0x205ddbd75b77bb7) 64) 0xffff0000ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b406aaa81 64) 0xb76edb6dd8077ad2) 64) 0x6e91ddbd75127ba2) 64) 0xfff0fff0fff0fff0),5)]
def grid1_3 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b496aaa91 64) 0xb76a5b6d0bb77ad2) 64) 0x6e95ddbc45b77a37) 64) 0xfff0fff0ff0fff0f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b496aaa91 64) 0xb52edb21dbb77ad2) 64) 0x6e95dd3175b763b7) 64) 0xfff0fff0f0fff0ff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaaa5 64) 0xb76c9b6dd3877adb) 64) 0x6eddddbd75807bb0) 64) 0xffccffccffccffcc),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x876ed861dbb77adb) 64) 0x6eddc9a975b753b7) 64) 0xffccffccccffccff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaab5 64) 0xb76c9b6c99377adb) 64) 0x6cd9ddbd75817aa7) 64) 0xffccff33ffccff33),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dd8377adb) 64) 0x6ed9ddbd75377ba7) 64) 0xffc3ffc3ffc3ffc3),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b186aaa31 64) 0xb76e1b6c58977a9a) 64) 0x68d1ddbd45307bb7) 64) 0xffaaffaaffaaffaa),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b196aaa31 64) 0xb768db6dc3b77a9a) 64) 0x6ad5ddbc75a77b35) 64) 0xffaaffaaff55ff55),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b196aaa31 64) 0xa72edb65dbb77a9a) 64) 0x6ad5dda175b77bb7) 64) 0xffaaffaaaaffaaff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b536aaaa5 64) 0xb76cdb6c50b77adb) 64) 0x6cd9ddbd65077bb1) 64) 0xff99ff99ff99ff99),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b07bb7) 64) 0xff66ff66ff66ff66),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a586aa8b1 64) 0xb76adb6dc89778da) 64) 0x4ed1ddbc75327b37) 64) 0xff5aff5aff5aff5a),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a436aaa31 64) 0xb768db6cd9b778d3) 64) 0x68d1ddbc75877bb7) 64) 0xff55ffaaff55ffaa),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a4b6aa895 64) 0xb76e1b6d5a9778d3) 64) 0x4e9dddbd45347bb7) 64) 0xff55ff55ffaaffaa),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a4b6aa895 64) 0xb16ec82ddbb778d3) 64) 0x4e9d193d75b74bb7) 64) 0xff55ff5555ff55ff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaaa5 64) 0xb76edb6c1b877adb) 64) 0x6cddddbd65927ab2) 64) 0xff3cff3cff3cff3c),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaaa5 64) 0xb76edb6dd3a77adb) 64) 0x6eddddbd75b77bb0) 64) 0xff33ffccff33ffcc),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76c9b6dd3877adb) 64) 0x6eddddbd75a47bb4) 64) 0xff33ff33ffccffcc),4)]
def grid1_4 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6c18377adb) 64) 0x6cd9ddbd65377aa7) 64) 0xff33ff33ff33ff33),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0xb36ecb6ddbb77adb) 64) 0x6edc1dbd75b77bb7) 64) 0xff33ff3333ff33ff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aaa81 64) 0xb76a5b6dd927789b) 64) 0x6e91ddbc55b77ba2) 64) 0xff0ffff0ff0ffff0),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aa835 64) 0xb76edb6dda07789b) 64) 0x4addddbd75367ba6) 64) 0xff0fff0ffff0fff0),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a1b6aa834 64) 0x976ec96ddbb7789b) 64) 0x4adc89bd75b77bb7) 64) 0xff0fff0f0fff0fff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a096aaab5 64) 0xb76edb6d83277892) 64) 0x6eddddbd75b77a24) 64) 0xff00ffffffffff00),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a096aaab4 64) 0x812edb6ddbb77892) 64) 0x6edc4d2575b77bb7) 64) 0xff00ffff00ffffff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad43526aa2a5 64) 0xb76edb61db877adb) 64) 0x6edddc99759233b2) 64) 0xfcfcfcfcfcfcfcfc),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0x9766d96ddbb77adb) 64) 0x6eddc1bd75b77bb7) 64) 0xfcfcfcfccfcfcfcf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad43526a0ab5 64) 0xb76edb4dd9377adb) 64) 0x6e49dc9d75937b87) 64) 0xfcfcf3f3fcfcf3f3),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aa2b5 64) 0xb76edb61d8377adb) 64) 0x6ed9dc99753733a7) 64) 0xfcf3fcf3fcf3fcf3),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac63586a8ab1 64) 0xb70edb65d8977ad8) 64) 0x6ec1dd9174327bb7) 64) 0xfafafafafafafafa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596a8ab1 64) 0xb46edb0ddbb77ad8) 64) 0x6ec5dd3d71b76b97) 64) 0xfafafafaf5f5f5f5),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b596a8ab1 64) 0x376e5b6d5bb77ad8) 64) 0x6ec5ddbd05b77bb7) 64) 0xfafafafaafafafaf),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac4b536a82a5 64) 0xb74edb6dd8b77ad9) 64) 0x6ec9dcbd74173bb3) 64) 0xf9f9f9f9f9f9f9f9),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a9635a6a2ab5 64) 0xb66edb45db977acb) 64) 0x6e5ddd9971b27b97) 64) 0xf6f6f6f6f6f6f6f6),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b586aa2b1 64) 0xb56edb2dd8977ada) 64) 0x6ed1dc3d75322bb7) 64) 0xf5faf5faf5faf5fa),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a94b436a8ab1 64) 0xb46edb6dd9b77ac3) 64) 0x6ec1dc3d71977bb7) 64) 0xf5f5fafaf5f5fafa),7)]
def grid1_5 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6a2a95 64) 0xb70edb65da977ac3) 64) 0x6e1dddb174367bb7) 64) 0xf5f5f5f5fafafafa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a96b4b6a2a95 64) 0xb762c16dcbb77ac3) 64) 0x6e1d91bc75b77937) 64) 0xf5f5f5f55f5f5f5f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b526aaaa5 64) 0xb76edb6ddb877adb) 64) 0x6eddddbd75927bb2) 64) 0xf3fcf3fcf3fcf3fc),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6aa2a5 64) 0xb64edb69dba77ac9) 64) 0x6eddddbd70b733b2) 64) 0xf3f3fcfcf3f3fcfc),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6a0ab5 64) 0xb76edb61db877ac9) 64) 0x6e4dddb975b673b6) 64) 0xf3f3f3f3fcfcfcfc),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6a0ab5 64) 0xb64edb4dd8377ac9) 64) 0x6e49ddbd70377b87) 64) 0xf3f3f3f3f3f3f3f3),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b5b6a0ab4 64) 0x376ec36d1bb77ac9) 64) 0x6e4c9dbd25b778b7) 64) 0xf3f3f3f33f3f3f3f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad435b6aaa81 64) 0xb52edb6dd9277adb) 64) 0x6e91dc1575b77ba2) 64) 0xf0fffff0f0fffff0),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76edb6dda077adb) 64) 0x6eddddbd75367ba6) 64) 0xf0fff0fffff0fff0),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x976ec96ddbb77adb) 64) 0x6edc89bd75b77bb7) 64) 0xf0fff0ff0fff0fff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496aaab5 64) 0xb76edb09db277ac0) 64) 0x6eddddbd75b76386) 64) 0xf0f0fffffffff0f0),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496aaab4 64) 0x17625b6ddbb77ac0) 64) 0x6edcc5bc15b77bb7) 64) 0xf0f0ffff0f0fffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496a0a91 64) 0xb76edb6ddbb77ac0) 64) 0x6e05ddbd75b77bb7) 64) 0xf0f0f0f0ffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635a6aaab5 64) 0xa76e9b65db977adb) 64) 0x6edddd8975b07bb7) 64) 0xeeeeeeeeeeeeeeee),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb764d86dd3b77adb) 64) 0x6eddd1bd75a75bb5) 64) 0xeeeeeeeedddddddd),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635a628ab5 64) 0xa76e9b6cd9b77adb) 64) 0x64c9dd8d75b17bb7) 64) 0xeeeebbbbeeeebbbb),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaab5 64) 0xa76edb6458b77adb) 64) 0x6cd9dd8965377bb7) 64) 0xeebbeebbeebbeebb),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b6a8ab5 64) 0xb74edb6dd8b77ad9) 64) 0x6ec9ddbd74377bb7) 64) 0xebebebebebebebeb),4)]
def grid1_6 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad615a68aab5 64) 0xb766d965db9762db) 64) 0x6eddd19975b27bb7) 64) 0xdededededededede),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5a68a2b5 64) 0xb76e986ddb9752db) 64) 0x6eddd8bd75b01bb7) 64) 0xddeeddeeddeeddee),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad09536aaab5 64) 0xb764db6ddbb74adb) 64) 0x6eddd4bd75877bb7) 64) 0xddddeeeeddddeeee),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad295b68aab5 64) 0xa76e9b65db9742db) 64) 0x6edddda975b47bb7) 64) 0xddddddddeeeeeeee),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad095368a2a5 64) 0xb764d86dd3b742db) 64) 0x6eddd0bd75871bb1) 64) 0xdddddddddddddddd),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad09534a2ab5 64) 0xb764d34ddbb74adb) 64) 0x2e5dd4bd75877997) 64) 0xdddd7777dddd7777),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b68a2b5 64) 0xb76ed86ddbb752db) 64) 0x6eddd8bd75b71bb7) 64) 0xdd77dd77dd77dd77),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a9695b682ab5 64) 0xb666d94ddbb762cb) 64) 0x6e5dd1bd71b77b97) 64) 0xd7d7d7d7d7d7d7d7),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5268aaa5 64) 0x976ed96ddb8732db) 64) 0x6eddc9bd75927bb2) 64) 0xcffccffccffccffc),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b6aa2a5 64) 0x9766db69dba72adb) 64) 0x6eddc5bd75b733b2) 64) 0xcfcffcfccfcffcfc),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b68aab5 64) 0xb76edb61db8722db) 64) 0x6eddddb975b673b6) 64) 0xcfcfcfcffcfcfcfc),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b68aab5 64) 0x9766d96ddbb722db) 64) 0x6eddc1bd75b77bb7) 64) 0xcfcfcfcfcfcfcfcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d695b42aab5 64) 0x9766d36c9bb72adb) 64) 0x24ddc5bd75b778b7) 64) 0xcfcf3f3fcfcf3f3f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0x976ed96c1bb732db) 64) 0x6cddc9bd65b77ab7) 64) 0xcf3fcf3fcf3fcf3f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b6aaaa5 64) 0x876edb6dd3a71adb) 64) 0x6eddcc8d75b77bb0) 64) 0xccffffccccffffcc),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b68aab5 64) 0xb76c9b6dd38712db) 64) 0x6eddddbd75a47bb4) 64) 0xccffccffffccffcc),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b68a2b5 64) 0x876ed861dbb712db) 64) 0x6eddc88975b713b7) 64) 0xccffccffccffccff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b6aaab5 64) 0x876edb6ddbb71adb) 64) 0x6eddcc8d75b77bb7) 64) 0xccff33ffccff33ff),5)]
def grid1_7 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d295b6aaab5 64) 0xb76eda69d3a70adb) 64) 0x6eddddbd75b753b4) 64) 0xccccffffffffcccc),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d01526aaab5 64) 0x87649b6ddbb70adb) 64) 0x6eddc48d75817bb7) 64) 0xccccffffccccffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d295b420ab5 64) 0xb76edb6ddbb70adb) 64) 0x264dddbd75b77bb7) 64) 0xcccc3333ffffffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b6aaab5 64) 0x876edb6ddbb71adb) 64) 0x6eddcc8d75b77bb7) 64) 0xcc33ffffcc33ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d2b5b68aab5 64) 0xb76edb6ddbb712db) 64) 0x6eddddbd75b77bb7) 64) 0xcc33cc33ffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d6b5b68aab5 64) 0x976ed96ddbb732db) 64) 0x6eddc9bd75b77bb7) 64) 0xc3ffc3ffc3ffc3ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188695b6aaab5 64) 0x9646db6ddbb72ac9) 64) 0x6eddc5bd70b77bb7) 64) 0xc3c3ffffc3c3ffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188695b680ab5 64) 0xb76edb6ddbb722c9) 64) 0x6e4dddbd75b77bb7) 64) 0xc3c3c3c3ffffffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d635a62aab5 64) 0x376edb645b977a5b) 64) 0x64dddd9925b27bb7) 64) 0xbebebebebebebebe),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5a6aaab5 64) 0xb76e9b6ddb977adb) 64) 0x6eddddbd75b07bb7) 64) 0xbbeebbeebbeebbee),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b6aaab5 64) 0x374edb6ddbb77a59) 64) 0x6eddddbd34b77bb7) 64) 0xbbbbeeeebbbbeeee),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b628ab5 64) 0xa76e9b65db977a59) 64) 0x66cddda975b47bb7) 64) 0xbbbbbbbbeeeeeeee),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b628ab5 64) 0x374edb6c58b77a59) 64) 0x64c9ddbd24377bb7) 64) 0xbbbbbbbbbbbbbbbb),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b5b628ab5 64) 0xb26ec34ddbb77a59) 64) 0x66cd1dbd71b77997) 64) 0xbbbbbbbb77777777),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b586aaab1 64) 0xb76edb6dd8977ada) 64) 0x6ed1ddbd75327bb7) 64) 0xaffaaffaaffaaffa),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b6a8ab1 64) 0x376e5b6dd9b77a1b) 64) 0x6ec1ddbd15b77bb7) 64) 0xafaffafaafaffafa),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b62aa35 64) 0xb70edb65da977a1b) 64) 0x62ddddb174367bb7) 64) 0xafafafaffafafafa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d6b1b62aa35 64) 0xb762c16dcbb77a1b) 64) 0x62dd91bc75b77937) 64) 0xafafafaf5f5f5f5f),5)]
def grid1_8 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b6aaa31 64) 0xa72edb6cd9b77adb) 64) 0x68d1dd8575b77bb7) 64) 0xaaffffaaaaffffaa),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb76e1b6d5a977adb) 64) 0x6eddddbd45347bb7) 64) 0xaaffaaffffaaffaa),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16ec82ddbb77adb) 64) 0x6edd193d75b74bb7) 64) 0xaaffaaff55ff55ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b196aaab5 64) 0xb76edb6ddbb77a18) 64) 0x6eddddbd75b77bb7) 64) 0xaaaaffffffffaaaa),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b196aaab5 64) 0xb060db6ddbb77a18) 64) 0x6edd553c71a77bb7) 64) 0xaaaaffff5555ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b19628a31 64) 0xb76edb6ddbb77a18) 64) 0x62c5ddbd75b77bb7) 64) 0xaaaaaaaaffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12d695b60aab5 64) 0x3766d96c5bb7625b) 64) 0x64ddd1bd25b77bb7) 64) 0x9f9f9f9f9f9f9f9f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad0b5b68a2b5 64) 0xb76ed86ddbb752db) 64) 0x6eddd8bd75b71bb7) 64) 0x99ff99ff99ff99ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c09536aaab5 64) 0x3744db6ddbb74a59) 64) 0x6eddd4bd34877bb7) 64) 0x9999ffff9999ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c295b608ab5 64) 0xb76edb6ddbb74259) 64) 0x66cdddbd75b77bb7) 64) 0x99999999ffffffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad4b530aa2a5 64) 0xb76ec36ddbb67adb) 64) 0x2edd9cbd759739b3) 64) 0x7d7d7d7d7d7d7d7d),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac6b5b0a8ab5 64) 0xb74ec36dd8b67ad9) 64) 0x2ec99dbd743779b7) 64) 0x7b7b7b7b7b7b7b7b),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b532aaaa5 64) 0xb36ccb6dd3b47adb) 64) 0x6edd1dbd75877bb1) 64) 0x77dd77dd77dd77dd),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a56b5b2aaab5 64) 0xb36ecb6c58b47adb) 64) 0x6cd91dbd65377bb7) 64) 0x77bb77bb77bb77bb),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b6aa2a5 64) 0xb26eda6dd3b57acb) 64) 0x6edd5dbd71b71bb1) 64) 0x7777dddd7777dddd),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b628ab5 64) 0xb26edb6cd9b57acb) 64) 0x64c95dbd71b77bb7) 64) 0x7777bbbb7777bbbb),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b0a2ab5 64) 0xb764d86dd3b47acb) 64) 0x2e5dd1bd75a75bb5) 64) 0x77777777dddddddd),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b0a2ab5 64) 0x374edb6d5ab47acb) 64) 0x2e5dddbd24377bb7) 64) 0x77777777bbbbbbbb),6)]
def grid1_9 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b0a2ab5 64) 0xb26ec34ddbb47acb) 64) 0x2e5d1dbd71b77997) 64) 0x7777777777777777),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b0aaab5 64) 0xb76ec36ddbb67adb) 64) 0x2edd9dbd75b779b7) 64) 0x6f6f6f6f6f6f6f6f),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a5635b2aaab5 64) 0xa36ecb65dbb47adb) 64) 0x6edd1d8975b77bb7) 64) 0x66ff66ff66ff66ff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1635a6aaab5 64) 0xa26e9b6ddbb57acb) 64) 0x6edd5d8d71b17bb7) 64) 0x6666ffff6666ffff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a16b5b0a2ab5 64) 0xb76edb6ddbb47acb) 64) 0x2e5dddbd75b77bb7) 64) 0x66666666ffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b4328aa85 64) 0xb76ec96ddbb672d3) 64) 0x6e9d99bd75977bb3) 64) 0x5ff55ff55ff55ff5),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b1b28aa35 64) 0xb76e496c5bb6729b) 64) 0x68dd99bd45b77bb7) 64) 0x5faf5faf5faf5faf),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b6a2285 64) 0xb762db0ddbb768db) 64) 0x6e1dd5bc75b72b93) 64) 0x5f5ff5f55f5ff5f5),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b62aa35 64) 0xb762db6cdbb768db) 64) 0x60ddd5bc75b77bb7) 64) 0x5f5fafaf5f5fafaf),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b08a8b5 64) 0xb46edb0ddbb660db) 64) 0xedddd3d71b76b97) 64) 0x5f5f5f5ff5f5f5f5),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b08a8b5 64) 0x376e5b6d5bb660db) 64) 0xeddddbd05b77bb7) 64) 0x5f5f5f5fafafafaf),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad685b08a8b5 64) 0xb762c16dcbb660db) 64) 0xedd91bc75b77937) 64) 0x5f5f5f5f5f5f5f5f),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad635b28aab5 64) 0xb72ec965dbb672db) 64) 0x6edd999175b77bb7) 64) 0x5aff5aff5aff5aff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac60586aaab5 64) 0xb702db6ddbb768d8) 64) 0x6eddd59474b37bb7) 64) 0x5a5affff5a5affff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac68590888b1 64) 0xb76edb6ddbb660d8) 64) 0xec5ddbd75b77bb7) 64) 0x5a5a5a5affffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b5b6aa885 64) 0xb16edb6dc3b55adb) 64) 0x4e9d5c3d75b77b31) 64) 0x55ffff5555ffff55),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b5b6aaab5 64) 0xb16edb6ddbb55adb) 64) 0x6edd5c3d75b77bb7) 64) 0x55ffaaff55ffaaff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b28aab5 64) 0xb768db6dc3b452db) 64) 0x6eddddbc75a77b35) 64) 0x55ff55ffff55ff55),7)]
def grid1_10 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b5b28aab5 64) 0xa72edb65dbb452db) 64) 0x6edddda175b77bb7) 64) 0x55ff55ffaaffaaff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b5b28a2b5 64) 0xb16ec82ddbb452db) 64) 0x6edd183d75b70bb7) 64) 0x55ff55ff55ff55ff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b186aaab5 64) 0xb16e1b6ddbb55a9a) 64) 0x6edd5c3d55b17bb7) 64) 0x55aaffff55aaffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a52b1928aa31 64) 0xb76edb6ddbb4529a) 64) 0x6ad5ddbd75b77bb7) 64) 0x55aa55aaffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b6aaab5 64) 0xb76ed20dc3b548c3) 64) 0x6eddddbd75b74915) 64) 0x5555ffffffff5555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b6aaab5 64) 0x270e1b6ddbb548c3) 64) 0x6edddda514b57bb7) 64) 0x5555ffffaaaaffff),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a108436aaab5 64) 0xb060db6ddbb548c3) 64) 0x6edd543c71877bb7) 64) 0x5555ffff5555ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b628a31 64) 0xb76edb6ddbb548c3) 64) 0x62c5ddbd75b77bb7) 64) 0x5555aaaaffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b082895 64) 0xb76edb6ddbb440c3) 64) 0xe1dddbd75b77bb7) 64) 0x55555555ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab4 64) 0xb76ecb6dd8327adb) 64) 0x6ed89dbd75377ba7) 64) 0x3ff33ff33ff33ff3),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad6b5b2aaab4 64) 0xb76ecb6ddbb27adb) 64) 0x6edc9dbd75b77bb7) 64) 0x3fcf3fcf3fcf3fcf),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6a0ab4 64) 0x376edb4dd9337a5b) 64) 0x6e48ddbd35b77b87) 64) 0x3f3ff3f33f3ff3f3),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b6aaab4 64) 0x376edb6ddbb37a5b) 64) 0x6edcddbd35b77bb7) 64) 0x3f3fcfcf3f3fcfcf),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b02aab5 64) 0xb64edb4dda327a5b) 64) 0x26ddddbd70377b87) 64) 0x3f3f3f3ff3f3f3f3),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b02aab5 64) 0x9766d96ddbb27a5b) 64) 0x26ddc1bd75b77bb7) 64) 0x3f3f3f3fcfcfcfcf),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b02aab4 64) 0x376ec36c1bb27a5b) 64) 0x24dc9dbd25b778b7) 64) 0x3f3f3f3f3f3f3f3f),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad435b2aa2b4 64) 0xb76ecb61dbb27adb) 64) 0x6edc9c9975b733b7) 64) 0x3cff3cff3cff3cff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d43526aaab4 64) 0x376edb6ddbb37a5b) 64) 0x6edcdc9d35937bb7) 64) 0x3c3cffff3c3cffff),6)]
def grid1_11 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d6b5b02aab5 64) 0xb76edb6ddbb27a5b) 64) 0x26ddddbd75b77bb7) 64) 0x3c3c3c3cffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aaab4 64) 0xb36edb6c99317adb) 64) 0x6cd85dbd75b77aa7) 64) 0x33ffff3333ffff33),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b6aa2b4 64) 0xb36eda69dbb17adb) 64) 0x6edc5dbd75b713b7) 64) 0x33ffccff33ffccff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b2aaab5 64) 0xb76edb6d1a307adb) 64) 0x6eddddbd65377aa7) 64) 0x33ff33ffff33ff33),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b2aaab5 64) 0x876ed861dbb07adb) 64) 0x6eddc9a975b753b7) 64) 0x33ff33ffccffccff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b2aaab4 64) 0xb36ecb6ddbb07adb) 64) 0x6edc1dbd75b77bb7) 64) 0x33ff33ff33ff33ff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b526aaab4 64) 0xb36c9b6ddbb17adb) 64) 0x6edc5dbd75817bb7) 64) 0x33ccffff33ccffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b5b2aaab5 64) 0xb76edb6ddbb07adb) 64) 0x6eddddbd75b77bb7) 64) 0x33cc33ccffffffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aaab5 64) 0xb76ed34d9b317a49) 64) 0x6eddddbd75b77887) 64) 0x3333ffffffff3333),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aaab5 64) 0x87649b6ddbb17a49) 64) 0x6eddc5ad75a57bb7) 64) 0x3333ffffccccffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aaab4 64) 0x324edb6ddbb17a49) 64) 0x6edc5dbd30b77bb7) 64) 0x3333ffff3333ffff),3), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aaab5 64) 0xb76edb6ddbb17a49) 64) 0x6eddddbd75b77bb7) 64) 0x3333ccccffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b020ab5 64) 0xb76edb6ddbb07a49) 64) 0x264dddbd75b77bb7) 64) 0x33333333ffffffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aa834 64) 0x976edb6c8bb33adb) 64) 0x48dccdbd75b77a37) 64) 0xfffff0f0fffff0f),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b6aa2b4 64) 0x976edb29dbb33adb) 64) 0x6edccdbd75b723b7) 64) 0xffff0ff0ffff0ff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b28aab5 64) 0xb76a5b6d0bb232db) 64) 0x6eddddbc45b77a37) 64) 0xfff0fffff0fff0f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b28aab5 64) 0xb52edb21dbb232db) 64) 0x6edddd3175b763b7) 64) 0xfff0ffff0fff0ff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b5b28aab4 64) 0x976ec96ddbb232db) 64) 0x6edc89bd75b77bb7) 64) 0xfff0fff0fff0fff),1)]
def grid1_12 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b406aaab4 64) 0x976edb6ddbb33ad2) 64) 0x6edccdbd75937bb7) 64) 0xff0ffff0ff0ffff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b4928aa91 64) 0xb76edb6ddbb232d2) 64) 0x6e95ddbd75b77bb7) 64) 0xff00ff0ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6aaab5 64) 0xb76ed36d8bb3281b) 64) 0x6eddddbd75b77837) 64) 0xf0fffffffff0f0f),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6aaab5 64) 0xb40edb6ddbb3281b) 64) 0x6edddd3570b77bb7) 64) 0xf0ffffff0f0ffff),8), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6aaab4 64) 0x17625b6ddbb3281b) 64) 0x6edcc5bc15b77bb7) 64) 0xf0fffff0f0fffff),4), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6a0a91 64) 0xb76edb6ddbb3281b) 64) 0x6e05ddbd75b77bb7) 64) 0xf0ff0f0ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b00a835 64) 0xb76edb6ddbb2201b) 64) 0x2ddddbd75b77bb7) 64) 0xf0f0f0fffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b6aaab5 64) 0xb76eda29dbb11adb) 64) 0x6eddddbd75b743b7) 64) 0xffffffffff00ff),6), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b6aaab5 64) 0xb7681b6ddbb11adb) 64) 0x6eddddbc55a57bb7) 64) 0xffffffff00ffff),7), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x85035b6aaab4 64) 0x812edb6ddbb11adb) 64) 0x6edc4c0575b77bb7) 64) 0xffffff00ffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b6aa811 64) 0xb76edb6ddbb11adb) 64) 0x4a95ddbd75b77bb7) 64) 0xffff00ffffffff),5), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b28aab5 64) 0xb76edb6ddbb012db) 64) 0x6eddddbd75b77bb7) 64) 0xff00ffffffffff),2), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28096aaab5 64) 0xb76edb6ddbb10800) 64) 0x6eddddbd75b77bb7) 64) 0xffffffffffff),5)]
def batch1 := (((grid1_0 ++ (grid1_1 ++ grid1_2)) ++ (grid1_3 ++ (grid1_4 ++ grid1_5))) ++ ((grid1_6 ++ (grid1_7 ++ grid1_8)) ++ ((grid1_9 ++ grid1_10) ++ (grid1_11 ++ grid1_12))))
def grid2_0 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x102077adb) 64) 0x6edc012000244004) 64) 0xffffffff00000000),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420810 64) 0x1b6ddbb77adb) 64) 0x204452410a57bb7) 64) 0xffff00000000ffff),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a096aa810 64) 0x812ec821dbb77892) 64) 0x4a94092175b743b7) 64) 0xff00ff0000ff00ff),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496a0a90 64) 0x1762416d0bb77ac0) 64) 0x6e0481bc05b77837) 64) 0xf0f0f0f00f0f0f0f),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d0152420ab5 64) 0x8764934c99370adb) 64) 0x2449c48d75817887) 64) 0xcccc3333cccc3333),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b68a2b5 64) 0x876ed860183712db) 64) 0x6cd9c889653712a7) 64) 0xcc33cc33cc33cc33),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188695b680ab5 64) 0x9646d94dd83722c9) 64) 0x6e49c1bd70377b87) 64) 0xc3c3c3c3c3c3c3c3),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b19628a31 64) 0xb060c00dc3b77a18) 64) 0x62c5113c71a74915) 64) 0xaaaaaaaa55555555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c09536082a5 64) 0x3744d86c50b74259) 64) 0x64c9d0bd24071bb1) 64) 0x9999999999999999),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1635a0a2ab5 64) 0xa26e8345db947acb) 64) 0x2e5d1d8971b07997) 64) 0x6666666666666666),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac60580888b1 64) 0xb702c165c89660d8) 64) 0xec1919074327937) 64) 0x5a5a5a5a5a5a5a5a),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b1828a231 64) 0xb16e082c5894529a) 64) 0x68d1183d45300bb7) 64) 0x55aa55aa55aa55aa),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a10843628a31 64) 0xb060db6cd9b548c3) 64) 0x60c1543c71877bb7) 64) 0x5555aaaa5555aaaa),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b082895 64) 0x270e1b655a9440c3) 64) 0xe1ddda104347bb7) 64) 0x55555555aaaaaaaa),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a10843082085 64) 0xb060c00dc3b440c3) 64) 0xe1d103c71870911) 64) 0x5555555555555555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d435202a2a4 64) 0x376ec3601b827a5b) 64) 0x24dc9c99259230b2) 64) 0x3c3c3c3c3c3c3c3c),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b522aaaa4 64) 0xb36c8b6dd3807adb) 64) 0x6edc1dbd75807bb0) 64) 0x33cc33cc33cc33cc),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aa2a4 64) 0x324eda69d3a17a49) 64) 0x6edc5dbd30b713b0) 64) 0x3333cccc3333cccc),9)]
def grid2_1 : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b020ab5 64) 0x87649861d3807a49) 64) 0x264dc1a975a453b4) 64) 0x33333333cccccccc),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b4028aa80 64) 0x976ec96dd80232d2) 64) 0x6e9089bd75127ba2) 64) 0xff00ff00ff00ff0),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6a0280 64) 0x17625b09d923281b) 64) 0x6e00c5bc15b72382) 64) 0xf0ff0f00f0ff0f0),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b00a835 64) 0xb40edb01da02201b) 64) 0x2dddd3170366386) 64) 0xf0f0f0ff0f0f0f0),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x85035b6aa800 64) 0x812edb6c81211adb) 64) 0x48904c0575b77a20) 64) 0xffff0000ffff00),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b28aab5 64) 0xb7681b6d020012db) 64) 0x6eddddbc45247a24) 64) 0xff00ffff00ff00),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28096aaab5 64) 0xb76ed20983210800) 64) 0x6eddddbd75b74004) 64) 0xffffffff0000),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6aaab4 64) 0x1b6ddbb10800) 64) 0x6edc440410817bb7) 64) 0xffff0000ffff),9)]
def batch2 := (grid2_0 ++ grid2_1)
def rootCuts : List (ℕ × ℕ) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a50b1828a231 64) 0xb16e082c5894529a) 64) 0x68d1183d45300bb7) 64) 0x55aa55aa55aa55aa),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b082895 64) 0x270e1b655a9440c3) 64) 0xe1ddda104347bb7) 64) 0x55555555aaaaaaaa),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b00a835 64) 0xb40edb01da02201b) 64) 0x2dddd3170366386) 64) 0xf0f0f0ff0f0f0f0),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x85035b6aa800 64) 0x812edb6c81211adb) 64) 0x48904c0575b77a20) 64) 0xffff0000ffff00),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28096aaab5 64) 0xb76ed20983210800) 64) 0x6eddddbd75b74004) 64) 0xffffffff0000),12), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x102077adb) 64) 0x6edc012000244004) 64) 0xffffffff00000000),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d0152420ab5 64) 0x8764934c99370adb) 64) 0x2449c48d75817887) 64) 0xcccc3333cccc3333),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c09536082a5 64) 0x3744d86c50b74259) 64) 0x64c9d0bd24071bb1) 64) 0x9999999999999999),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac60580888b1 64) 0xb702c165c89660d8) 64) 0xec1919074327937) 64) 0x5a5a5a5a5a5a5a5a),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a10843628a31 64) 0xb060db6cd9b548c3) 64) 0x60c1543c71877bb7) 64) 0x5555aaaa5555aaaa),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b020ab5 64) 0x87649861d3807a49) 64) 0x264dc1a975a453b4) 64) 0x33333333cccccccc),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd681b6a0280 64) 0x17625b09d923281b) 64) 0x6e00c5bc15b72382) 64) 0xf0ff0f00f0ff0f0),11), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6a096aa810 64) 0x812ec821dbb77892) 64) 0x4a94092175b743b7) 64) 0xff00ff0000ff00ff),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2d435202a2a4 64) 0x376ec3601b827a5b) 64) 0x24dc9c99259230b2) 64) 0x3c3c3c3c3c3c3c3c),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d6b4028aa80 64) 0x976ec96dd80232d2) 64) 0x6e9089bd75127ba2) 64) 0xff00ff00ff00ff0),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x852b5b28aab5 64) 0xb7681b6d020012db) 64) 0x6eddddbc45247a24) 64) 0xff00ffff00ff00),10), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b420810 64) 0x1b6ddbb77adb) 64) 0x204452410a57bb7) 64) 0xffff00000000ffff),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a86b496a0a90 64) 0x1762416d0bb77ac0) 64) 0x6e0481bc05b77837) 64) 0xf0f0f0f00f0f0f0f),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18d035b68a2b5 64) 0x876ed860183712db) 64) 0x6cd9c889653712a7) 64) 0xcc33cc33cc33cc33),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188695b680ab5 64) 0x9646d94dd83722c9) 64) 0x6e49c1bd70377b87) 64) 0xc3c3c3c3c3c3c3c3),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12c6b19628a31 64) 0xb060c00dc3b77a18) 64) 0x62c5113c71a74915) 64) 0xaaaaaaaa55555555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1635a0a2ab5 64) 0xa26e8345db947acb) 64) 0x2e5d1d8971b07997) 64) 0x6666666666666666),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a10843082085 64) 0xb060c00dc3b440c3) 64) 0xe1d103c71870911) 64) 0x5555555555555555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa56b522aaaa4 64) 0xb36c8b6dd3807adb) 64) 0x6edc1dbd75807bb0) 64) 0x33cc33cc33cc33cc),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206b5b6aa2a4 64) 0x324eda69d3a17a49) 64) 0x6edc5dbd30b713b0) 64) 0x3333cccc3333cccc),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6aaab4 64) 0x1b6ddbb10800) 64) 0x6edc440410817bb7) 64) 0xffff0000ffff),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb702c165ca977adb) 64) 0x6edd91b074367937) 64) 0xffffffff5a5a5a5a),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab5 64) 0xb16e082d5a977adb) 64) 0x6edd193d45344bb7) 64) 0xffffffff55aa55aa),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x17625b09db277adb) 64) 0x6edcc5bc15b76386) 64) 0xffffffff0f0ff0f0),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ad6b5b6aaab4 64) 0x812edb6d83277adb) 64) 0x6edc4d2575b77a24) 64) 0xffffffff00ffff00),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b6aaab5 64) 0xb76ed20dc3b548c3) 64) 0x6eddddbd75b74915) 64) 0x5555ffffffff5555),9), ((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a1284b6aaab5 64) 0x270e1b6ddbb548c3) 64) 0x6edddda514b57bb7) 64) 0x5555ffffaaaaffff),9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fromFourChecks (a : priceTests [] batch0 = true)
    (b : priceTests batch0 batch1 = true)
    (c : priceTests (batch1 ++ batch0) batch2 = true)
    (d : okE rootCuts (0,13) = true) : Imp 0 13 := by
  have v0' : Valid (batch0 ++ []) := stage (by intro x hx; simp at hx) a
  have v0 : Valid batch0 := by simpa using v0'
  have v1 := stage v0 b
  have v2 := stage v1 c
  have ss : rootCuts.all (fun e => (batch2 ++ batch1 ++ batch0).contains e) = true := by decide +kernel
  apply imp_okE (e := (0,13)) d
  intro e he
  have hb := List.all_eq_true.mp ss e he
  exact v2 e (by simpa [List.append_assoc] using hb)
end PEqualNP.Outside.Draft17094
