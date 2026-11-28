import PEqualNP.Defs

-- The generic text of this file (the kernel-run search and its soundness proof, the cut masks, the hash-split root checks, the circuit bridge) is adapted
-- from the merged PEqualNP.Outside.L_meta_49489 (willakone), which builds on the kernel-run template of the merged L_meta_30723
-- (xyzzyy, pull request 43863, Apache License 2.0); the per-row data (table, pair sample, face bounds, cut masks, root plan, witness) is generated for this table.

namespace PEqualNP.Outside.L_meta_48843
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff7) 64) 0xffdffefff5fff5b7) 64) 0xffbffd6fffadfff5) 64) 0xfff5bff6dffbfff7) 64) 0xffedbbb76ffffaff) 64) 0xff7fffdb77fffd7f) 64) 0xffbfffedfffeffff) 64) 0x0
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x40008) 64) 0x12444890000500) 64) 0x80002488000280) 64) 0x40001200010000) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x20020010008) 64) 0x2001000a000a48) 64) 0x4002900052000a) 64) 0xa400920000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1fff00000007) 64) 0xffc0c00000003ffe) 64) 0x37ffc7ffc6001b00) 64) 0x127024e10660c84) 64) 0x67884870253a04c2) 64) 0x47c42458123d3093) 64) 0x4049d80000000000) 64) 0x6d436a1b51) 64) 0xed436a1b547b50b1) 64) 0x5a8ad5237a8c6ed0) 64) 0x6ed18b56c5a80000) 64) 0xc3b876ffffa00) 64) 0x7fffc377fffd00) 64) 0x3fffec0000ffff) 64) 0xaaaaaaaaaaaaaaaa
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffc0000003ffc0) 64) 0x60000fff03ffe) 64) 0x800007ffd0ffc300) 64) 0x24d849b020a4189) 64) 0xd4092d84a6e21c4) 64) 0x94a4496c24a61126) 64) 0x7093680000000000) 64) 0x9accd676b2) 64) 0x5accd676b08eb592) 64) 0xe597ac46eda09974) 64) 0xdd7416b2cb580007) 64) 0xffe183b0600002ff) 64) 0xff7fffd87000017f) 64) 0xff80000dfffeffff) 64) 0xcccccccccccccccc
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7f) 64) 0xf80000007ff80007) 64) 0xffd01ffe00018000) 64) 0x7ffd00000ffd800) 64) 0x4b2896504a09c12) 64) 0x52492d2894944c09) 64) 0x612096944b4b2259) 64) 0x912cb00000000000) 64) 0x113d69ea4f4) 64) 0x93d69ea4f16cf504) 64) 0xb7a53c688fa555f5) 64) 0x11f424f6527bfff0) 64) 0x1b837000002ff) 64) 0xff00001b0000017f) 64) 0xffbfffedfffeffff) 64) 0xf0f0f0f0f0f0f0f0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ff00) 64) 0x7ffbffd0) 64) 0x1ffefff40000) 64) 0x7ffd7ffd6000000) 64) 0x8db11b62000d5a3) 64) 0x9b8231b118d86d51) 64) 0xb9c11b188d8c346d) 64) 0xe236c00000000000) 64) 0x1e49924c927) 64) 0x249f24f925b12027) 64) 0x3939c90d3109e665) 64) 0xe665b9201c93fff7) 64) 0xffec00376ffff800) 64) 0x1b77fffc00) 64) 0xdfffe0000) 64) 0xff00ff00ff00ff00
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ff7f) 64) 0xfbffdfff00000000) 64) 0x1ffefff5bffe) 64) 0xb000000000000000) 64) 0xf1c1e3836ce003c) 64) 0x1c03c1c1e0e0699e) 64) 0x3e05e3e0f1f0078e) 64) 0x3c7000000000000) 64) 0x1c71e38f1c7) 64) 0xc71838c1c1c1c006) 64) 0x3e31f16e3e2d8781) 64) 0x8780b1c418e3fff7) 64) 0xffedbb8000000000) 64) 0x1b77fffd7f) 64) 0xffbfffe000000000) 64) 0xffff0000ffff0000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ff7f) 64) 0xfbffdfff7ffbffd7) 64) 0xffd6c00000000000) 64) 0x0) 64) 0xfe01fc036ecd93f) 64) 0xe00bfe01ff00001f) 64) 0xc001fc00fe0007f0) 64) 0x3f8000000000000) 64) 0x1f81fc0fe07) 64) 0xf81fc0fe05fe05b7) 64) 0xc03e000fc001f801) 64) 0xf8013e009f03fff7) 64) 0xffedbbb76ffffaff) 64) 0xff7fffc000000000) 64) 0x0) 64) 0xffffffff00000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff7) 64) 0xffdffefff5fff5b7) 64) 0xffbffd6fffadfff5) 64) 0xfff5bff6dffbfff7) 64) 0xffedbbb76ffffaff) 64) 0xff7fffdb77fffd7f) 64) 0xffbfffedfffeffff) 64) 0xfee8eac8eae0c080
variable {R : ℕ → ℕ}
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
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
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
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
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
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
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
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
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
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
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
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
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
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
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
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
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
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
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
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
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
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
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
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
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
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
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
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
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
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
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
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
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
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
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
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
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
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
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
def NN : Nat := 490
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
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
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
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
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tstCore (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (tstCore d l e v F) (Nat.beq (cov d l v) l)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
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
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 80), (80, 97), (97, 100), (100, 118), (118, 135), (135, 137), (137, 155), (155, 159), (159, 162), (162, 165), (165, 183), (183, 200), (200, 202), (202, 220), (220, 223), (223, 227), (227, 230), (230, 234), (234, 238), (238, 241), (241, 244), (244, 259), (259, 274)]
def segsY : List (ℕ × ℕ) := [(274, 285), (285, 288), (288, 291), (291, 302), (302, 305), (305, 307), (307, 321), (321, 323), (323, 337), (337, 340), (340, 342), (342, 356), (356, 359), (359, 361), (361, 374), (374, 387), (387, 390), (390, 393), (393, 395), (395, 409), (409, 411), (411, 424), (424, 437), (437, 451), (451, 464), (464, 477), (477, 489)]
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
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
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
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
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
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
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
      simp only [Bool.not_false, if_true]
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
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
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
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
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
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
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
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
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
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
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
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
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
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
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
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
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
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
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
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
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
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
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
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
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
        simp only [cond_true, cond_false]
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
        simp only [cond_true, cond_false]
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
        simp only [cond_false]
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
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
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
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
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
  rw [key] at hst; simp at hst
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
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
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
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tstCore_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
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
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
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
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simpa only [tst, hcov] using tstCore_sound X hs hm hk
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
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
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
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
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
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
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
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
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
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
  have : Std.Symm (fun a c : L_meta_48843.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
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
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_48843.X → L_meta_48843.X → Bool) → List L_meta_48843.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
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
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_48843.X.s e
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
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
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
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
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
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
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
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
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
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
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
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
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
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_48843.X → L_meta_48843.X → Bool) → List L_meta_48843.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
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
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48843.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_9
def cutMasks : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x6d436a1b57) 64) 0xffc36a1b55fff0b1) 64) 0x5a8ad52fff8dfff1) 64) 0xfff18b56c5a849c0) 64) 0x938c3b876ffffa12) 64) 0x1c7fffc377fffd09) 64) 0x163fffec24d0ffff) 64) 0xaaaaaaaaaaaaaaaa), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fffffffffe) 64) 0x12bfffffff84afcf) 64) 0xfffffffc8573912f) 64) 0x912e7ff93fffffff) 64) 0xfffbe67cdee61dff) 64) 0xfff6b17ecf6e0eff) 64) 0xfffb70b3ffffed89) 64) 0x5555555555555555), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x9accd6fff2) 64) 0x5accd6fff08eb592) 64) 0xe5bffc4fffa09975) 64) 0xfff43ff2cb589367) 64) 0xffe183b0624352ff) 64) 0xff7fffd87125297f) 64) 0xff89298dfffeffff) 64) 0xcccccccccccccccc), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffffff894f) 64) 0xffffff894ffffe7f) 64) 0xffe853f9125fffff) 64) 0x228be94f3ffffffe) 64) 0xd93f7d6f9fffffdb) 64) 0x49ed64778ffffeed) 64) 0xa4fffffbb663db25) 64) 0x3333333333333333), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x113dffea4f4) 64) 0x93dffea4f1fff507) 64) 0xffa53c688fa5fff5) 64) 0x11f43ff6527bfff2) 64) 0x5941b837049492ff) 64) 0xff25251b0258497f) 64) 0xffbfffedfffeffff) 64) 0xf0f0f0f0f0f0f0f0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffe961ffff) 64) 0xffe961fffe930bfb) 64) 0x487fff9ffffeaa0b) 64) 0xffffdb09fffed35f) 64) 0xfffed7d8fffffdb4) 64) 0xb5ffffecffffffda) 64) 0x5aed2d37699bb4d3) 64) 0xf0f0f0f0f0f0f0f), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffd924c927) 64) 0x249ffefff5b12027) 64) 0xffbffd0d3109fff5) 64) 0xfff5b9201c93fff7) 64) 0xffec00376ffff88c) 64) 0x6c46361b77fffc46) 64) 0xc623630dfffe8db0) 64) 0xff00ff00ff00ff00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x21b7fffffff) 64) 0xffe0db06dbfffff8) 64) 0xc6c636fffffe199a) 64) 0x199a7ffffffdc93b) 64) 0x9277ffca97191fff) 64) 0xffffffe4ab918fff) 64) 0xfffffff2e487ffff) 64) 0xff00ff00ff00ff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff7) 64) 0xffd838c1c1c1c007) 64) 0xffbffd6fffad8781) 64) 0x8780b1c418e3fff7) 64) 0xffedbb800f0700f0) 64) 0x7078381b77fffd7f) 64) 0xffbfffe1e380f1c0) 64) 0xffff0000ffff0000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x238e1c70e38) 64) 0x38fffffffffffff9) 64) 0xc1ce0e91c1d3ffff) 64) 0xfffffffffffc38f8) 64) 0x71f24c7fffffffff) 64) 0xffffffe598707e87) 64) 0x7c383ffffffffff) 64) 0xffff0000ffff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff7) 64) 0xffdffefff5fff5b7) 64) 0xc03e000fc001f801) 64) 0xf8013e009f03fff7) 64) 0xffedbbb76ffffaff) 64) 0xff7fffc007f0007f) 64) 0x3f8001fc00fe00) 64) 0xffffffff00000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x207e03f01f8) 64) 0x7e03f01fa01fa4f) 64) 0xffffffffffffffff) 64) 0xfffffffffffc07f8) 64) 0xff244c9b007fd00) 64) 0x7f803fffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf78fbcfff7) 64) 0xffcfbcfff5fff5b3) 64) 0xbf3ffd65972dfff4) 64) 0xb3a5bff60ef0daa7) 64) 0xffedbb374ffffaff) 64) 0xff1bd51b47fffc7f) 64) 0xffbfffe9fffe36ac) 64) 0x6666666666666666), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffffff921c) 64) 0x487fff921f0a1edf) 64) 0xffe287ffffd3085f) 64) 0xfffa621bfffffffe) 64) 0x4abb67ecfca54fc9) 64) 0x55fffff6fe4b27e4) 64) 0xb2f2593f92b3ffff) 64) 0x9999999999999999), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x17e9ffebfa7) 64) 0xffdffebfa517a5b7) 64) 0xffafe96fffad3b25) 64) 0xfff5bff0d7d3fff2) 64) 0xcacdb3b46ffff8ff) 64) 0xff7fffda77fffd7f) 64) 0xff965d85fffe595a) 64) 0x5a5a5a5a5a5a5a5a), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffea0bfffa) 64) 0x816a0bfffffffbca) 64) 0x12ffffb40af7fffa) 64) 0x80de505f7ffe9a9f) 64) 0xfffafe5fda728fa6) 64) 0xa9d3946fcd3647d3) 64) 0x4cffffff4d4bffff) 64) 0xa5a5a5a5a5a5a5a5), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffda4ed277) 64) 0xffdffefff5fff0b7) 64) 0xffbffd2fff8d88b5) 64) 0x88b43276d93bfff7) 64) 0xffec3bb649ff029e) 64) 0x707fffda64ff814f) 64) 0xd03fffe1fffeffff) 64) 0x55aa55aa55aa55aa), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2763ffffff9) 64) 0x3623b11d8e358fe9) 64) 0x9c4ce3f1b47bfffb) 64) 0xfffbfff93ffd80fb) 64) 0x1ffe64ffffffdff) 64) 0xffb08767fffffeff) 64) 0xffd813bec0576039) 64) 0xaa55aa55aa55aa55), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff6) 64) 0x2a5b52da95fff0b7) 64) 0xffbffd6d44a1fff1) 64) 0xfff1ba96dd4bfff7) 64) 0xffe9aa076ffffae2) 64) 0x6c7fffdb571e707f) 64) 0xffb8f34dc750ffff) 64) 0x5555aaaa5555aaaa), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x255a2ad156f) 64) 0xfffffffffe456fc8) 64) 0x9b44dbbfffde16ae) 64) 0x16aefffd3ffc7138) 64) 0xe27e7ffcd1e11dff) 64) 0xff8e8967ffffff8e) 64) 0x11fffff3ffff1c49) 64) 0xaaaa5555aaaa5555), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffefff6) 64) 0x155ffefff5855586) 64) 0x9ab4d52fff8dfff1) 64) 0xfff1b556daabfff7) 64) 0xffe9a2b56ee1e0ff) 64) 0xff768e8377fffd76) 64) 0x163fffedd8d0ffff) 64) 0x55555555aaaaaaaa), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x26aa3551aaf) 64) 0xffe3551aaffffaff) 64) 0xfffffff34572692e) 64) 0x692f7ff9bffc4e38) 64) 0x9c7e7fcfffffff12) 64) 0x63fffffec89e0eff) 64) 0xffc4f0b3ffff1389) 64) 0xaaaaaaaa55555555), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1891ffefff6) 64) 0xc91ffefff1fff597) 64) 0xffbffc6fffa5fff5) 64) 0xfff43246d923fff7) 64) 0xffe1bbb766d7c26f) 64) 0xfc7fffdb737d6137) 64) 0xfe3fffecdff86ff6) 64) 0x3c3c3c3c3c3c3c3c), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffe5b72dbf) 64) 0xffe5b72dbe1dbf79) 64) 0xadcd6fd19dfe337e) 64) 0x337ffffb7ffe403c) 64) 0x807fd5789fffffff) 64) 0xffc8417c8fffffff) 64) 0xffe404bfffffffff) 64) 0xc3c3c3c3c3c3c3c3), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffd5f2fff5) 64) 0x7e5ffe8f953f95b7) 64) 0xffae654fffa9fff5) 64) 0x3b11bff2d7cbfff5) 64) 0x4b4d83a70ffffaff) 64) 0xff7fffd327fffd7f) 64) 0xffaa4a8952e4ffff) 64) 0x33cc33cc33cc33cc), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x281bfff406f) 64) 0xffec0dfffbfffe7a) 64) 0x237ffef4235e80ef) 64) 0xfffe506f3ffd5a5f) 64) 0xfff77d7af55a4f57) 64) 0x25ab527cfab4a6ab) 64) 0x62ffffffffff5695) 64) 0xcc33cc33cc33cc33), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffe8777) 64) 0xffd4eefff14f7597) 64) 0xffa65d68d38d1ef5) 64) 0xfff4bff6d3bbfff6) 64) 0xa8cd39306d4452ff) 64) 0xff7fffd317fffc6a) 64) 0xa33fffedfffeffff) 64) 0x3333cccc3333cccc), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2a22d11fffa) 64) 0x623fff488ffffe7b) 64) 0x247ffedffff3fffe) 64) 0xa50bd88f3ffcab9f) 64) 0xfff3cfef9fffff2b) 64) 0x39955c7df95557ff) 64) 0xffcaaa7a55e32ae5) 64) 0xcccc3333cccc3333), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffe88b7) 64) 0xffdffe88b5fff435) 64) 0x25bffc4fffa16175) 64) 0xfff53ff2d45bfff6) 64) 0xd6cd39a72ffffadb) 64) 0x366d5b9876d5297f) 64) 0xffb6a98dfffeffff) 64) 0x33333333cccccccc), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x29d2ce9fffa) 64) 0x5d2ce9fffa8f4fdf) 64) 0xffd653f6d25ffffe) 64) 0xda8bd74fbffc949f) 64) 0xfff3c7f9f244afff) 64) 0xfffffff78ffffe92) 64) 0xa4fffffa4a632525) 64) 0xcccccccc33333333), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffdffe6dd3) 64) 0xb749bafff5fff523) 64) 0x8ebffd65beacb391) 64) 0xfff5bff64eeb1a67) 64) 0xffedb8126ffffaff) 64) 0xff63130877fffd7f) 64) 0xffbfffe58d1cffff) 64) 0xff00ff00ff00ff0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x308b045ffff) 64) 0xffffffa22b222bff) 64) 0xffe30a9fffffffff) 64) 0x86e6229fffffff9) 64) 0xcb36d7ff938d8d38) 64) 0xd9ffffffa9c9c79c) 64) 0x9cce4e3fffff3963) 64) 0xf00ff00ff00ff00f), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffc8a6fff7) 64) 0xffdffe6531fff502) 64) 0x89bffd0fffadfff4) 64) 0x9674bff64a9aeba7) 64) 0xffec9bb70b9392ff) 64) 0xff5d1d0977fffd5d) 64) 0x5d2eaecdfffeffff) 64) 0xf0ff0f00f0ff0f0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x32b3fffaacc) 64) 0xab3159ffff52cbff) 64) 0xffeb32f94e772d8b) 64) 0xffffeacdfffffffa) 64) 0x28b3fc58fffffd44) 64) 0xc5ffffff9a2837ff) 64) 0xfffffff68a1b4513) 64) 0xf0f00f0ff0f00f0f), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ffc95efff7) 64) 0xffc95efff492f1b7) 64) 0xff9b3c674fa5fff4) 64) 0xe9f53ff6cd7ad4a7) 64) 0xffec93916ffff8b4) 64) 0xca7fffdb05a8497f) 64) 0xffbfffedfffeffff) 64) 0xf0f0f0ff0f0f0f0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3143fffa50c) 64) 0x943fffa50bffff4c) 64) 0x887fff9fffff520b) 64) 0xffffe509fffffffa) 64) 0x56b3fcffb4936fff) 64) 0xffa51aecffffffa5) 64) 0x5ad2ad36959b4ad3) 64) 0xf0f0f0f00f0f0f0f), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x239ffefff7) 64) 0xffdffefff470e021) 64) 0x708386fffadfff5) 64) 0xfff588e40471f1c3) 64) 0xe385bbb76ffff87c) 64) 0x1c3e0e0133e1f17f) 64) 0xffbfffedfffe7c70) 64) 0xffff0000ffff00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fff8e3c71f) 64) 0x1c78e3c71bffffff) 64) 0xffffff9cf0db9e1b) 64) 0x9e1affffffffffff) 64) 0xfffe4c4a981e1fff) 64) 0xfffffffffffffec1) 64) 0xc1e0e0f30707ffff) 64) 0xff0000ffff0000ff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1c9ffefff7) 64) 0xffc0e40721fff5b7) 64) 0xffbffd02f109fff5) 64) 0xfff587208391cec3) 64) 0x9d85bb83271ee2ff) 64) 0xff7fffdb77fffc39) 64) 0xc61ce30dfffe73b0) 64) 0xff00ffff00ff00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fff91bc8df) 64) 0x237fffffffb0da6f) 64) 0x6f836ffffffe19b) 64) 0xe19b7fffffffffff) 64) 0xfffe44fffffffd8c) 64) 0x13c609e4ac618fff) 64) 0xfffffff31887ffff) 64) 0xff00ff0000ff00ff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3f01f80fc0) 64) 0x3f1ffefff5fff5b7) 64) 0xffbffd6fffac7f80) 64) 0x7f818fc487e03f00) 64) 0x7e0008b76ffffaff) 64) 0xff7fffdb77fffd7f) 64) 0xffbfffe01f800fc0) 64) 0xffffffff0000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffffffffff) 64) 0xfff807c03bc03a4e) 64) 0x1f00e9e01d3ffff) 64) 0xffffffffffffffff) 64) 0xffffffc9bf00fdf0) 64) 0xff807e59f807ef8) 64) 0x7fc03ffffffffff) 64) 0xffff00000000ffff)]
def exclusions : List ℕ := []
def kz (Z : ℕ) : ℕ := (List.range 42).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (cutMasks.getD i 0) else x) 0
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
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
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
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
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
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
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
def MM : ℕ := 56
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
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
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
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
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_48843.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48843.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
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
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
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
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
lemma imp_ts {E Q : List (ℕ × ℕ)} {L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] 0 L) (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 (L - 1) t p.1 p.2 = false) : Imp E 0 L :=
  imp_of hE hp hL hI (Or.inr h)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩

inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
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
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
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
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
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
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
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
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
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
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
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
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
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
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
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
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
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
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, hcov]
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
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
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
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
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
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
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
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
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
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_48843.X → L_meta_48843.X → Bool) → List L_meta_48843.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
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
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_48843.X.s e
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
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_48843.X → L_meta_48843.X → Bool) → List L_meta_48843.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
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
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48843.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_48843.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48843.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
inductive Chain (P : Bool → ℕ → ℕ → Prop) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Chain P m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Chain P m T k t (insert (a ^^^ m) U) →
      Chain P m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → P d a b → Chain P m T k t (insert (op d a b) U) →
      Chain P m T (k + 1) t (insert a (insert b U))

lemma Chain.rebind {P R : Bool → ℕ → ℕ → Prop} {m T k t S} (h : Chain P m T k t S)
    (hr : ∀ d a b, a ≠ b → P d a b → R d a b) : Chain R m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hne hp) ih

lemma Chain.intoLive {P : Bool → ℕ → ℕ → Prop} {R : ℕ → ℕ} {m T k t S} (h : Chain P m T k t S)
    (hr : ∀ d a b, a ≠ b → P d a b → Al R d a b) : Live R m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hne hp) ih

lemma Chain.intoSol {P : Bool → ℕ → ℕ → Prop} {m T k t S} (h : Chain P m T k t S) :
    Sol Z0 m T k (S : Set ℕ) := (h.intoLive fun d a b _ _ => al0 d a b).sol

lemma Live.intoChain {P : Bool → ℕ → ℕ → Prop} {R : ℕ → ℕ} {m T k t S} (h : Live R m T k t S)
    (hr : ∀ d a b, Al R d a b → P d a b) : Chain P m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hne hp _ ih => exact .bi hne (hr _ _ _ hp) ih

lemma filteredFront {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ}
    {P R D : Bool → ℕ → ℕ → Prop}
    (endpoints : ∀ d a b, D d a b → a ∈ Q ∧ b ∈ Q)
    (allowed : ∀ d a b, P d a b → ¬ D d a b → R d a b)
    (hl : Chain P m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ (S : Set ℕ)))) :
    Chain R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ D d a b ∧ P d a b ∧
      Bi Z0 d a b S S1 ∧ Chain P m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.intoSol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : a ^^^ m ∉ Q := fun h => hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hxyD, hxyP, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).1)
      have ny : y ≠ a ^^^ m := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).2)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hxyD, hxyP,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    by_cases hW : D d0 a b
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW, hal0, hb0, hl⟩
    have hal : R d0 a b := allowed _ _ _ hal0 hW
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.intoSol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : op d0 a b ∉ Q := fun h => hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hxyD, hxyP, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).1)
      have ny : y ≠ o := fun e => hfR (e ▸ (endpoints _ _ _ hxyD).2)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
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
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hxyD, hxyP,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1


def RawLimit (R : ℕ → ℕ) (key : ℕ → ℕ → ℕ) (lo : ℕ) (_ : Bool) (a b : ℕ) : Prop :=
  R a ≠ 0 → R b ≠ 0 → lo ≤ key a b

lemma rankedFront {m T k t : ℕ} {S : Finset ℕ} {R : ℕ → ℕ} {key : ℕ → ℕ → ℕ} {lo cap : ℕ}
    (keyBound : ∀ a b, key a b < cap)
    (mixed : ∀ d a b, R a = 0 ∨ R b = 0 → Al R d a b)
    (bound : lo ≤ cap) (hl : Chain (RawLimit R key lo) m T k t S)
    (hm : ∀ j < k, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lo ≤ key a b ∧
      Bi Z0 d a b S S1 ∧ Chain (RawLimit R key (key a b)) m T k0 t S1 := by
  classical
  let valid := (Finset.range (cap + 1)).filter (fun i => Chain (RawLimit R key i) m T k t S)
  have hmlo : lo ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩
  let r := valid.max' ⟨lo, hmlo⟩
  have hrm : r ∈ valid := Finset.max'_mem _ _
  have hlo : lo ≤ r := Finset.le_max' _ _ hmlo
  obtain ⟨hrb, hr⟩ := Finset.mem_filter.mp hrm
  have hrcap : r ≤ cap := by have := Finset.mem_range.mp hrb; omega
  by_cases htop : r = cap
  · apply Or.inl
    apply hr.intoLive
    intro d a b _ hp
    apply mixed
    by_contra h
    push Not at h
    have hle := hp h.1 h.2
    have hlt := keyBound a b
    omega
  · have hnext : ¬ Chain (RawLimit R key (r+1)) m T k t S := by
      intro h
      have hh : r+1 ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have hn : r+1 ≤ r := Finset.le_max' _ _ hh
      omega
    have hsplit := filteredFront (Q := {w | R w ≠ 0})
      (P := RawLimit R key r) (R := RawLimit R key (r+1))
      (D := fun _ a b => R a ≠ 0 ∧ R b ≠ 0 ∧ key a b = r)
      (fun _ _ _ h => ⟨h.1,h.2.1⟩) (by
        intro d a b hp hn ha hb
        have he : key a b ≠ r := fun e => hn ⟨ha,hb,e⟩
        have hge := hp ha hb
        omega) hr hm
    rcases hsplit with h | ⟨j,d,a,b,U,he,⟨ha,hb,hkey⟩,_,hbi,hrest⟩
    · exact False.elim (hnext h)
    · exact Or.inr ⟨j,d,a,b,U,he,ha,hb,hkey.symm ▸ hlo,hbi,hkey.symm ▸ hrest⟩


def gateLabel (a : ℕ) : ℕ :=
  bif a.testBit 1 then 0 else bif a.testBit 2 then 1 else bif a.testBit 4 then 2 else
  bif a.testBit 8 then 3 else bif a.testBit 16 then 4 else bif a.testBit 32 then 5 else
  bif a.testBit 64 then 6 else 7

def gateRank (a b : ℕ) : ℕ :=
  8 * max (gateLabel a % 8) (gateLabel b % 8) + min (gateLabel a % 8) (gateLabel b % 8)

lemma gateRank_symm (a b : ℕ) : gateRank a b = gateRank b a := by
  simp only [gateRank, max_comm (gateLabel a % 8) _, min_comm (gateLabel a % 8) _]

lemma gateRank_lt (a b : ℕ) : gateRank a b < 64 := by
  unfold gateRank
  have ha := Nat.mod_lt (gateLabel a) (by decide : 0 < 8)
  have hb := Nat.mod_lt (gateLabel b) (by decide : 0 < 8)
  rcases le_total (gateLabel a % 8) (gateLabel b % 8) with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

noncomputable def rankedPair (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) (a c : X) : Bool :=
  if lo ≤ gateRank a.s c.s ∧ hb H (a.s+c.s) = true then
    node (F (gateRank a.s c.s)) d l m g e n z v (fun h _ => h a c)
  else false

noncomputable def rankedNode (F : ℕ → ℕ → List W → Bool) (d : Bool)
    (l m g e n z : ℕ) (v : List W) (lo H : ℕ) : Bool :=
  pairs (rankedPair F d l m g e n z v lo H) (fs (mkX d l (wst d l v) v))

lemma rankedNode_get {F : ℕ → ℕ → List W → Bool} {d : Bool}
    {l m g e n z : ℕ} {v : List W} {lo H : ℕ} (a c : W)
    (h : rankedNode F d l m g e n z v lo H = false)
    (ha : a ∈ v) (hc : c ∈ v) (hne : a.s ≠ c.s) (har : a.r ≠ 0) (hcr : c.r ≠ 0)
    (hle : lo ≤ gateRank a.s c.s) (hh : hb H (a.s+c.s) = true) :
    ∃ go : (X → X → Bool) → List X → Bool,
      node (F (gateRank a.s c.s)) d l m g e n z v go = false ∧
      ∀ f, go f (v.map (mkx d l (wst d l v))) = false →
        f (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨
        f (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false := by
  let A := mkx d l (wst d l v) a
  let B := mkx d l (wst d l v) c
  have hA : A ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem ha) har
  have hB : B ∈ fs (mkX d l (wst d l v) v) := by
    rw [mkX_eq]; exact fs_mem (List.mem_map_of_mem hc) hcr
  have hne' : A ≠ B := fun h => hne (congrArg X.s h)
  rcases pairs_any h hA hB hne' with hab | hba
  · refine ⟨fun f _ => f A B, ?_, fun _ hp => Or.inl hp⟩
    change (if lo ≤ gateRank a.s c.s ∧ hb H (a.s+c.s) = true then _ else false) = false at hab
    rw [if_pos ⟨hle,hh⟩] at hab
    exact hab
  · refine ⟨fun f _ => f B A, ?_, fun _ hp => Or.inr hp⟩
    change (if lo ≤ gateRank c.s a.s ∧ hb H (c.s+a.s) = true then _ else false) = false at hba
    have hle' : lo ≤ gateRank c.s a.s := (gateRank_symm _ _) ▸ hle
    have hh' : hb H (c.s+a.s) = true := (Nat.add_comm a.s c.s) ▸ hh
    rw [if_pos ⟨hle',hh'⟩] at hba
    change node (F (gateRank c.s a.s)) d l m g e n z v (fun f _ => f B A) = false at hba
    rw [gateRank_symm c.s a.s] at hba
    exact hba


lemma allHashes (x : ℕ) : hb FF x = true := by
  have h := ffull
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at h
  obtain ⟨p,hp,hb⟩ := h.1 (x%MM) (Nat.mod_lt _ (by decide))
  simp only [List.mem_singleton] at hp
  subst p
  rw [hb_mod]
  exact hb


namespace BinarySearch.Ordered

noncomputable def grow (l m g K : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t lo z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (rankedNode (ih (k-1) t) (pos t) l m g (k-t-y) v.length z v lo FF))) true (Nat.ble v.length 1)) fuel


section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma stepSorted (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lo z : ℕ) (v : List W) (S : Finset ℕ), f k t lo z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, lo ≤ 64 → Chain (RawLimit R gateRank lo) m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' lo : ℕ} (hk : k' ≤ k) (hrank : lo ≤ 64) (hchain : Chain (RawLimit R gateRank lo) m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → lo ≤ gateRank a.s c.s → ∃ go : (L_meta_48843.X → L_meta_48843.X → Bool) → List L_meta_48843.X → Bool,
      node (f (k - 1) t (gateRank a.s c.s)) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hl := hchain.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases rankedFront gateRank_lt hR2 hrank hchain hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hr, hb, chain1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · have hl1 := chain1.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb') hr
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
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
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (Nat.le_of_lt (gateRank_lt _ _)) chain1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem grow_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t lo z : ℕ) (v : List W) (S : Finset ℕ),
    grow l m g K fuel k t lo z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, lo ≤ 64 → Chain (RawLimit R gateRank lo) m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t lo z v S h; simp [grow] at h
  | succ fuel ih =>
    intro k t lo z v S h hs hcod k' hk hrank hchain hmW
    have hl := hchain.intoLive (R := Z0) (fun d a b _ _ => al0 d a b)
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (rankedNode (grow l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v lo FF))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine stepSorted X hR hR2 ih hs hcod hlen hk hrank hchain hmW hyk hy2 ?_
      intro a ha c hc hne har hcr hle
      exact rankedNode_get a c hy1 ha hc hne har hcr hle (allHashes _)

end sound
noncomputable def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (rankedNode (grow l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v 0 H))) true (Nat.ble v.length 1)
noncomputable def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (rankedNode (grow l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v 0 p.1)) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (rankedNode (grow l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v 0 p.1))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine stepSorted X hR hR2 (K := K) (f := grow l m g K K) (grow_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk (by decide : 0 ≤ 64) (hl.intoChain (fun _ _ _ _ _ _ => Nat.zero_le _)) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr hle
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    exact rankedNode_get a c (or_false' X (un2 p hpM)).1 ha hc hne har hcr hle hpb

end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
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
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch.Ordered
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

def pr (T : List (ℕ × ℕ)) (_ : ℕ) := T.filter (fun _ => true)

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.Ordered.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.Ordered.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.Ordered.rejectMinimum (Q := Q) (L := h+1) hp (by omega) (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk


def Entries (e : ℕ × ℕ) : Prop := Imp [] e.1 e.2 ∧ HasGrade 1 e ∧ HasGrade 2 (gradedRow 2 e)
abbrev Entry := {e // Entries e}

def contextRows (xs : List Entry) := xs.map Subtype.val

lemma contextSound (xs : List Entry) (x : ℕ × ℕ) (hx : x ∈ contextRows xs) : Entries x := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact v.property

lemma fromEntries (e : ℕ × ℕ) (xs : List Entry)
    (h1 : okE [] (contextRows xs) e = true)
    (h2 : gradeTest 1 (contextRows xs) e = true)
    (h3 : gradeTest 2 (contextRows xs) e = true) : Entries e := by
  have floor := imp_okE (E := []) (e := e) (Q := contextRows xs) (Or.inl rfl) h1 (fun x hx => (contextSound xs x hx).1)
  refine ⟨floor, ?_, checkedGrade (t := 2) (before := contextRows xs) (e := e) floor (fun x hx => (contextSound xs x hx).2.2) h3⟩
  have prior : ∀ x ∈ contextRows xs, HasGrade 1 (gradedRow 1 x) := by
    intro x hx
    simpa [gradedRow] using (contextSound xs x hx).2.1
  have hg := checkedGrade (t := 1) (before := contextRows xs) (e := e) floor prior h2
  simpa [gradedRow] using hg

def selBits (m c a b : ℕ) : ℕ :=
  (a &&& (m ^^^ (m &&& c))) ||| (b &&& (m &&& c))

def portAddr : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, j => (if c.testBit j then 2^cs.length else 0) + portAddr cs j

def portWord (m : ℕ) : List ℕ → ℕ → ℕ
  | [], w => if w.testBit 0 then m else 0
  | c::cs, w => selBits m c (portWord m cs w) (portWord m cs (w >>> (2^cs.length)))

lemma portWord_bit (m : ℕ) (cs : List ℕ) (w j : ℕ) :
    (portWord m cs w).testBit j = (m.testBit j && w.testBit (portAddr cs j)) := by
  induction cs generalizing w with
  | nil =>
    cases hw : w.testBit 0 <;> simp [portWord, portAddr, hw]
  | cons c cs ih =>
    simp only [portWord, selBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ih,
      Nat.testBit_shiftRight, portAddr]
    cases hm : m.testBit j <;> cases hc : c.testBit j <;> simp [hm, hc, Nat.add_comm]

def isoPins (a0 : ℕ) (ids : List ℕ) : List ℕ :=
  ids.map (fun i => if i = 7 then mz a0 else rawP.getD i 0)

def isoPull (a0 : ℕ) (ids : List ℕ) : ℕ → ℕ := portWord (mz a0) (isoPins a0 ids)

section coverPull
variable (a0 : ℕ) (ids : List ℕ)
lemma isoPull_xor (a b : ℕ) : (isoPull a0 ids) (a ^^^ b) = (isoPull a0 ids) a ^^^ (isoPull a0 ids) b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [isoPull, portWord_bit, Nat.testBit_xor]
  cases h : (mz a0).testBit j <;> simp [h]

lemma isoPull_op (d : Bool) (a b : ℕ) : (isoPull a0 ids) (op d a b) = op d ((isoPull a0 ids) a) ((isoPull a0 ids) b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [isoPull, portWord_bit, op_bit]
  cases d <;> cases h : (mz a0).testBit j <;> simp [h]

lemma isoPull_sol {m T q S} (h : Sol Z0 m T q S) : ∀ (U : Set ℕ),
    (∀ w ∈ S, (isoPull a0 ids) w ∈ U) → Sol Z0 ((isoPull a0 ids) m) ((isoPull a0 ids) T) q U := by
  induction h with
  | done h => exact fun U f => .done (f _ h)
  | un ha _ ih =>
    intro U f
    refine .un (f _ ha) (ih _ ?_)
    rintro w (rfl | hw)
    · rw [isoPull_xor]; exact Set.mem_insert _ _
    · exact Or.inr (f _ hw)
  | @bi q S d a b ha hb _ _ ih =>
    intro U f
    refine .bi (d := d) (f _ ha) (f _ hb) (al0 d _ _) (ih (insert (op d ((isoPull a0 ids) a) ((isoPull a0 ids) b)) U) ?_)
    rintro w (rfl | hw)
    · rw [isoPull_op]; exact Set.mem_insert _ _
    · exact Or.inr (f _ hw)

lemma isoPull_steps {m T q u S} (h : Steps m T q u S) : ∀ (U : Set ℕ),
    (∀ w ∈ S, (isoPull a0 ids) w ∈ U) → Steps ((isoPull a0 ids) m) ((isoPull a0 ids) T) q u U := by
  induction h with
  | done h => exact fun U f => .done (f _ h)
  | un ha _ ih =>
    intro U f
    refine .un (f _ ha) (ih _ ?_)
    rintro w (rfl | hw)
    · rw [isoPull_xor]; exact Set.mem_insert _ _
    · exact Or.inr (f _ hw)
  | @bi q u S d a b ha hb _ ih =>
    intro U f
    refine .bi (d := d) (f _ ha) (f _ hb) (ih (insert (op d ((isoPull a0 ids) a) ((isoPull a0 ids) b)) U) ?_)
    rintro w (rfl | hw)
    · rw [isoPull_op]; exact Set.mem_insert _ _
    · exact Or.inr (f _ hw)

end coverPull

def rawFace (a : ℕ) : List ℕ := (rawL []).map (fun w => w &&& mz a)
def stockFace (a : ℕ) : List ℕ := 0 :: mz a :: rawFace a
lemma stockFace_mem (a w : ℕ) : w ∈ stockFace a ↔ w ∈ C (mz a) (WZ [] a) := by
  simp only [stockFace,rawFace,List.mem_cons,List.mem_map,C,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,WZ,Set.mem_setOf_eq]
  constructor
  · rintro (h | h | ⟨v,hv,h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨v,hv,h.symm⟩
  · rintro (⟨v,hv,h⟩ | h | h)
    · exact Or.inr (Or.inr ⟨v,hv,h.symm⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

def portCheck (a b : ℕ) (ids : List ℕ) : Bool :=
  (isoPull a ids (mz b) == mz a) && (isoPull a ids (tz b) == tz a) &&
    (stockFace b).all (fun w => (stockFace a).contains (isoPull a ids w))

lemma transferEntries (a b p : ℕ) (ids : List ℕ) (cert : portCheck a b ids = true)
    (old : Entries (a,p)) : Entries (b,p) := by
  simp only [portCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at cert
  obtain ⟨⟨hm,ht⟩,hw⟩ := cert
  have hS (w : ℕ) (hw0 : w ∈ C (mz b) (WZ [] b)) : isoPull a ids w ∈ C (mz a) (WZ [] a) := by
    apply (stockFace_mem a _).mp
    simpa using hw w ((stockFace_mem b _).mpr hw0)
  have hG (t q : ℕ) (hg : HasGrade t (a,q)) : HasGrade t (b,q) := by
    intro k u hu hq hs
    apply hg k u hu hq
    change Steps (mz b) (tz b) k u (C (mz b) (WZ [] b)) at hs
    simpa only [hm,ht] using isoPull_steps a ids hs _ hS
  refine ⟨?_,hG 1 p old.2.1,hG 2 (p+1-2) old.2.2⟩
  intro k hk hs
  apply old.1 k hk
  simpa only [hm,ht] using isoPull_sol a ids hs _ hS

def feeRows (t : ℕ) (xs : List Entry) (z : ℕ) :=
  pr ((contextRows xs).map (gradedRow t)) z

lemma slicedGrade {z t : ℕ} {xs : List Entry}
    (floor : Imp [] z 10)
    (prior : ∀ x ∈ contextRows xs, HasGrade t (gradedRow t x))
    {M : List (ℕ × ℕ)} (hM : mFull M = true) (hp : pOk z (feeRows t xs z) = true)
    (checks : ∀ r ∈ M, BinarySearch.Ordered.chk [] (feeRows t xs z) z 10 t r.1 r.2 = false) :
    HasGrade t (gradedRow t (z,10)) := by
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor (h := 10) floor (nb p0) (nb p1)
  intro S sw hl
  refine BinarySearch.Ordered.rejectMinimum (Q := feeRows t xs z) (L := 11) hp (by decide) (by decide) ?_ sw hl floor M hM checks
  intro x hx
  change x ∈ pr ((contextRows xs).map (gradedRow t)) z at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
  exact prior y hy

lemma slicedEntries {z : ℕ} {xs : List Entry} {M : List (ℕ × ℕ)}
    (hf : okE [] (contextRows xs) (z,10) = true) (hm : mFull M = true)
    (hp1 : pOk z (feeRows 1 xs z) = true)
    (hp2 : pOk z (feeRows 2 xs z) = true)
    (h1 : ∀ r ∈ M, BinarySearch.Ordered.chk [] (feeRows 1 xs z) z 10 1 r.1 r.2 = false)
    (h2 : ∀ r ∈ M, BinarySearch.Ordered.chk [] (feeRows 2 xs z) z 10 2 r.1 r.2 = false) :
    Entries (z,10) := by
  have floor := imp_okE (E := []) (e := (z,10)) (Q := contextRows xs) (Or.inl rfl) hf (fun x hx => (contextSound xs x hx).1)
  refine ⟨floor,?_,slicedGrade floor (fun x hx => (contextSound xs x hx).2.2) hm hp2 h2⟩
  have prior : ∀ x ∈ contextRows xs, HasGrade 1 (gradedRow 1 x) := by
    intro x hx
    simpa [gradedRow] using (contextSound xs x hx).2.1
  have p := slicedGrade floor prior hm hp1 h1
  simpa [gradedRow] using p

def ctx152 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof152 : Entries (152,4) := fromEntries (152,4) ctx152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry152 : Entry := ⟨(152,4),proof152⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof164 : Entries (164,4) := transferEntries 152 164 4 [5, 4, 1, 1, 2, 0] (by decide +kernel) proof152
def entry164 : Entry := ⟨(164,4),proof164⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof328 : Entries (328,4) := transferEntries 152 328 4 [5, 2, 2, 4, 1, 0] (by decide +kernel) proof152
def entry328 : Entry := ⟨(328,4),proof328⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536 : Entries (536,4) := transferEntries 152 536 4 [5, 1, 4, 2, 1, 0] (by decide +kernel) proof152
def entry536 : Entry := ⟨(536,4),proof536⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof641 : Entries (641,4) := transferEntries 152 641 4 [5, 1, 1, 4, 0, 2] (by decide +kernel) proof152
def entry641 : Entry := ⟨(641,4),proof641⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1120 : Entries (1120,4) := transferEntries 152 1120 4 [2, 5, 2, 1, 4, 0] (by decide +kernel) proof152
def entry1120 : Entry := ⟨(1120,4),proof1120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2084 : Entries (2084,4) := transferEntries 152 2084 4 [1, 5, 4, 1, 2, 0] (by decide +kernel) proof152
def entry2084 : Entry := ⟨(2084,4),proof2084⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2177 : Entries (2177,4) := transferEntries 152 2177 4 [1, 5, 1, 4, 0, 2] (by decide +kernel) proof152
def entry2177 : Entry := ⟨(2177,4),proof2177⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2561 : Entries (2561,4) := transferEntries 152 2561 4 [1, 1, 5, 4, 0, 2] (by decide +kernel) proof152
def entry2561 : Entry := ⟨(2561,4),proof2561⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2564 : Entries (2564,4) := transferEntries 152 2564 4 [1, 1, 5, 4, 2, 0] (by decide +kernel) proof152
def entry2564 : Entry := ⟨(2564,4),proof2564⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2576 : Entries (2576,4) := transferEntries 152 2576 4 [1, 1, 5, 2, 4, 0] (by decide +kernel) proof152
def entry2576 : Entry := ⟨(2576,4),proof2576⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2624 : Entries (2624,4) := transferEntries 152 2624 4 [1, 1, 2, 5, 4, 0] (by decide +kernel) proof152
def entry2624 : Entry := ⟨(2624,4),proof2624⟩
def ctx8336 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8336 : Entries (8336,4) := fromEntries (8336,4) ctx8336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8336 : Entry := ⟨(8336,4),proof8336⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8480 : Entries (8480,4) := transferEntries 8336 8480 4 [5, 2, 4, 3, 0, 1] (by decide +kernel) proof8336
def entry8480 : Entry := ⟨(8480,4),proof8480⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof32900 : Entries (32900,4) := transferEntries 8336 32900 4 [5, 4, 3, 1, 2, 0] (by decide +kernel) proof8336
def entry32900 : Entry := ⟨(32900,4),proof32900⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33800 : Entries (33800,4) := transferEntries 8336 33800 4 [2, 5, 4, 0, 3, 1] (by decide +kernel) proof8336
def entry33800 : Entry := ⟨(33800,4),proof33800⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof526352 : Entries (526352,4) := transferEntries 8336 526352 4 [3, 1, 5, 2, 4, 0] (by decide +kernel) proof8336
def entry526352 : Entry := ⟨(526352,4),proof526352⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2097668 : Entries (2097668,4) := transferEntries 8336 2097668 4 [1, 3, 5, 4, 2, 0] (by decide +kernel) proof8336
def entry2097668 : Entry := ⟨(2097668,4),proof2097668⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554465 : Entries (33554465,4) := transferEntries 8336 33554465 4 [5, 4, 1, 3, 0, 2] (by decide +kernel) proof8336
def entry33554465 : Entry := ⟨(33554465,4),proof33554465⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554720 : Entries (33554720,4) := transferEntries 8336 33554720 4 [5, 2, 1, 3, 0, 4] (by decide +kernel) proof8336
def entry33554720 : Entry := ⟨(33554720,4),proof33554720⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33555488 : Entries (33555488,4) := transferEntries 8336 33555488 4 [2, 5, 1, 3, 0, 4] (by decide +kernel) proof8336
def entry33555488 : Entry := ⟨(33555488,4),proof33555488⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217761 : Entries (134217761,4) := transferEntries 8336 134217761 4 [5, 1, 4, 3, 0, 2] (by decide +kernel) proof8336
def entry134217761 : Entry := ⟨(134217761,4),proof134217761⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134219840 : Entries (134219840,4) := transferEntries 8336 134219840 4 [3, 1, 2, 5, 0, 4] (by decide +kernel) proof8336
def entry134219840 : Entry := ⟨(134219840,4),proof134219840⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870945 : Entries (536870945,4) := transferEntries 8336 536870945 4 [1, 5, 4, 3, 0, 2] (by decide +kernel) proof8336
def entry536870945 : Entry := ⟨(536870945,4),proof536870945⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536871008 : Entries (536871008,4) := transferEntries 8336 536871008 4 [1, 5, 2, 3, 0, 4] (by decide +kernel) proof8336
def entry536871008 : Entry := ⟨(536871008,4),proof536871008⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536871200 : Entries (536871200,4) := transferEntries 8336 536871200 4 [1, 2, 5, 3, 0, 4] (by decide +kernel) proof8336
def entry536871200 : Entry := ⟨(536871200,4),proof536871200⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483657 : Entries (2147483657,4) := transferEntries 8336 2147483657 4 [5, 4, 1, 0, 3, 2] (by decide +kernel) proof8336
def entry2147483657 : Entry := ⟨(2147483657,4),proof2147483657⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483912 : Entries (2147483912,4) := transferEntries 8336 2147483912 4 [5, 2, 1, 0, 3, 4] (by decide +kernel) proof8336
def entry2147483912 : Entry := ⟨(2147483912,4),proof2147483912⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147484680 : Entries (2147484680,4) := transferEntries 8336 2147484680 4 [2, 5, 1, 0, 3, 4] (by decide +kernel) proof8336
def entry2147484680 : Entry := ⟨(2147484680,4),proof2147484680⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934601 : Entries (8589934601,4) := transferEntries 8336 8589934601 4 [5, 1, 4, 0, 3, 2] (by decide +kernel) proof8336
def entry8589934601 : Entry := ⟨(8589934601,4),proof8589934601⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934664 : Entries (8589934664,4) := transferEntries 8336 8589934664 4 [5, 1, 2, 0, 3, 4] (by decide +kernel) proof8336
def entry8589934664 : Entry := ⟨(8589934664,4),proof8589934664⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589935624 : Entries (8589935624,4) := transferEntries 8336 8589935624 4 [2, 1, 5, 0, 3, 4] (by decide +kernel) proof8336
def entry8589935624 : Entry := ⟨(8589935624,4),proof8589935624⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738377 : Entries (34359738377,4) := transferEntries 8336 34359738377 4 [1, 5, 4, 0, 3, 2] (by decide +kernel) proof8336
def entry34359738377 : Entry := ⟨(34359738377,4),proof34359738377⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738944 : Entries (34359738944,4) := transferEntries 8336 34359738944 4 [1, 3, 2, 0, 5, 4] (by decide +kernel) proof8336
def entry34359738944 : Entry := ⟨(34359738944,4),proof34359738944⟩
def ctx22 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof22 : Entries (22,2) := fromEntries (22,2) ctx22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry22 : Entry := ⟨(22,2),proof22⟩
def ctx25 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof25 : Entries (25,2) := fromEntries (25,2) ctx25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry25 : Entry := ⟨(25,2),proof25⟩
def ctx26 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof26 : Entries (26,2) := fromEntries (26,2) ctx26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry26 : Entry := ⟨(26,2),proof26⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof37 : Entries (37,2) := transferEntries 25 37 2 [5, 4, 3, 1, 0, 0] (by decide +kernel) proof25
def entry37 : Entry := ⟨(37,2),proof37⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof38 : Entries (38,2) := transferEntries 26 38 2 [4, 5, 3, 0, 2, 0] (by decide +kernel) proof26
def entry38 : Entry := ⟨(38,2),proof38⟩
def ctx41 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof41 : Entries (41,2) := fromEntries (41,2) ctx41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry41 : Entry := ⟨(41,2),proof41⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof73 : Entries (73,2) := transferEntries 22 73 2 [5, 4, 1, 3, 0, 1] (by decide +kernel) proof22
def entry73 : Entry := ⟨(73,2),proof73⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof97 : Entries (97,2) := transferEntries 22 97 2 [5, 4, 1, 0, 3, 1] (by decide +kernel) proof22
def entry97 : Entry := ⟨(97,2),proof97⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof104 : Entries (104,2) := transferEntries 41 104 2 [5, 4, 0, 1, 1, 3] (by decide +kernel) proof41
def entry104 : Entry := ⟨(104,2),proof104⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof133 : Entries (133,2) := transferEntries 25 133 2 [5, 4, 1, 3, 0, 0] (by decide +kernel) proof25
def entry133 : Entry := ⟨(133,2),proof133⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof137 : Entries (137,2) := transferEntries 26 137 2 [4, 3, 0, 5, 0, 2] (by decide +kernel) proof26
def entry137 : Entry := ⟨(137,2),proof137⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof138 : Entries (138,2) := transferEntries 41 138 2 [5, 4, 1, 3, 1, 1] (by decide +kernel) proof41
def entry138 : Entry := ⟨(138,2),proof138⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof148 : Entries (148,2) := transferEntries 22 148 2 [5, 4, 0, 1, 1, 3] (by decide +kernel) proof22
def entry148 : Entry := ⟨(148,2),proof148⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof162 : Entries (162,2) := transferEntries 41 162 2 [5, 4, 1, 1, 3, 1] (by decide +kernel) proof41
def entry162 : Entry := ⟨(162,2),proof162⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof265 : Entries (265,2) := transferEntries 22 265 2 [5, 1, 4, 3, 0, 1] (by decide +kernel) proof22
def entry265 : Entry := ⟨(265,2),proof265⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274 : Entries (274,2) := transferEntries 22 274 2 [3, 1, 5, 1, 4, 0] (by decide +kernel) proof22
def entry274 : Entry := ⟨(274,2),proof274⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof276 : Entries (276,2) := transferEntries 25 276 2 [5, 0, 4, 0, 0, 3] (by decide +kernel) proof25
def entry276 : Entry := ⟨(276,2),proof276⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof289 : Entries (289,2) := transferEntries 22 289 2 [5, 1, 4, 0, 3, 1] (by decide +kernel) proof22
def entry289 : Entry := ⟨(289,2),proof289⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof290 : Entries (290,2) := transferEntries 26 290 2 [4, 2, 3, 0, 5, 0] (by decide +kernel) proof26
def entry290 : Entry := ⟨(290,2),proof290⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof292 : Entries (292,2) := transferEntries 25 292 2 [5, 0, 4, 1, 0, 3] (by decide +kernel) proof25
def entry292 : Entry := ⟨(292,2),proof292⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof296 : Entries (296,2) := transferEntries 41 296 2 [5, 0, 4, 1, 1, 3] (by decide +kernel) proof41
def entry296 : Entry := ⟨(296,2),proof296⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof321 : Entries (321,2) := transferEntries 25 321 2 [5, 0, 0, 4, 3, 0] (by decide +kernel) proof25
def entry321 : Entry := ⟨(321,2),proof321⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof322 : Entries (322,2) := transferEntries 22 322 2 [5, 1, 1, 4, 3, 0] (by decide +kernel) proof22
def entry322 : Entry := ⟨(322,2),proof322⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof336 : Entries (336,2) := transferEntries 25 336 2 [5, 0, 0, 0, 4, 3] (by decide +kernel) proof25
def entry336 : Entry := ⟨(336,2),proof336⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof352 : Entries (352,2) := transferEntries 22 352 2 [5, 1, 1, 0, 3, 4] (by decide +kernel) proof22
def entry352 : Entry := ⟨(352,2),proof352⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof386 : Entries (386,2) := transferEntries 26 386 2 [5, 2, 0, 4, 3, 0] (by decide +kernel) proof26
def entry386 : Entry := ⟨(386,2),proof386⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof392 : Entries (392,2) := transferEntries 26 392 2 [4, 2, 0, 5, 0, 3] (by decide +kernel) proof26
def entry392 : Entry := ⟨(392,2),proof392⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof416 : Entries (416,2) := transferEntries 26 416 2 [4, 2, 0, 0, 5, 3] (by decide +kernel) proof26
def entry416 : Entry := ⟨(416,2),proof416⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof517 : Entries (517,2) := transferEntries 25 517 2 [5, 1, 4, 3, 0, 0] (by decide +kernel) proof25
def entry517 : Entry := ⟨(517,2),proof517⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof521 : Entries (521,2) := transferEntries 26 521 2 [4, 0, 3, 5, 0, 2] (by decide +kernel) proof26
def entry521 : Entry := ⟨(521,2),proof521⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof522 : Entries (522,2) := transferEntries 41 522 2 [5, 1, 4, 3, 1, 1] (by decide +kernel) proof41
def entry522 : Entry := ⟨(522,2),proof522⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof529 : Entries (529,2) := transferEntries 25 529 2 [5, 1, 4, 0, 3, 0] (by decide +kernel) proof25
def entry529 : Entry := ⟨(529,2),proof529⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof530 : Entries (530,2) := transferEntries 26 530 2 [4, 0, 5, 2, 3, 0] (by decide +kernel) proof26
def entry530 : Entry := ⟨(530,2),proof530⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof545 : Entries (545,2) := transferEntries 26 545 2 [4, 0, 3, 0, 5, 2] (by decide +kernel) proof26
def entry545 : Entry := ⟨(545,2),proof545⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof578 : Entries (578,2) := transferEntries 26 578 2 [4, 0, 2, 5, 3, 0] (by decide +kernel) proof26
def entry578 : Entry := ⟨(578,2),proof578⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof584 : Entries (584,2) := transferEntries 26 584 2 [4, 0, 2, 5, 0, 3] (by decide +kernel) proof26
def entry584 : Entry := ⟨(584,2),proof584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof592 : Entries (592,2) := transferEntries 25 592 2 [5, 1, 0, 0, 4, 3] (by decide +kernel) proof25
def entry592 : Entry := ⟨(592,2),proof592⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof644 : Entries (644,2) := transferEntries 26 644 2 [4, 0, 0, 3, 2, 5] (by decide +kernel) proof26
def entry644 : Entry := ⟨(644,2),proof644⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof648 : Entries (648,2) := transferEntries 41 648 2 [5, 1, 1, 4, 1, 3] (by decide +kernel) proof41
def entry648 : Entry := ⟨(648,2),proof648⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1030 : Entries (1030,2) := transferEntries 22 1030 2 [1, 3, 5, 4, 1, 0] (by decide +kernel) proof22
def entry1030 : Entry := ⟨(1030,2),proof1030⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1033 : Entries (1033,2) := transferEntries 22 1033 2 [1, 5, 4, 3, 0, 1] (by decide +kernel) proof22
def entry1033 : Entry := ⟨(1033,2),proof1033⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1034 : Entries (1034,2) := transferEntries 26 1034 2 [2, 4, 3, 5, 0, 0] (by decide +kernel) proof26
def entry1034 : Entry := ⟨(1034,2),proof1034⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1044 : Entries (1044,2) := transferEntries 25 1044 2 [0, 5, 4, 0, 0, 3] (by decide +kernel) proof25
def entry1044 : Entry := ⟨(1044,2),proof1044⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048 : Entries (1048,2) := transferEntries 25 1048 2 [0, 5, 4, 0, 1, 3] (by decide +kernel) proof25
def entry1048 : Entry := ⟨(1048,2),proof1048⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1064 : Entries (1064,2) := transferEntries 41 1064 2 [0, 5, 4, 1, 1, 3] (by decide +kernel) proof41
def entry1064 : Entry := ⟨(1064,2),proof1064⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1089 : Entries (1089,2) := transferEntries 25 1089 2 [0, 5, 0, 4, 3, 0] (by decide +kernel) proof25
def entry1089 : Entry := ⟨(1089,2),proof1089⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1090 : Entries (1090,2) := transferEntries 22 1090 2 [1, 5, 1, 3, 4, 0] (by decide +kernel) proof22
def entry1090 : Entry := ⟨(1090,2),proof1090⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1096 : Entries (1096,2) := transferEntries 22 1096 2 [1, 5, 1, 3, 0, 4] (by decide +kernel) proof22
def entry1096 : Entry := ⟨(1096,2),proof1096⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1154 : Entries (1154,2) := transferEntries 26 1154 2 [2, 5, 0, 4, 3, 0] (by decide +kernel) proof26
def entry1154 : Entry := ⟨(1154,2),proof1154⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1160 : Entries (1160,2) := transferEntries 26 1160 2 [2, 4, 0, 5, 0, 3] (by decide +kernel) proof26
def entry1160 : Entry := ⟨(1160,2),proof1160⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1281 : Entries (1281,2) := transferEntries 25 1281 2 [0, 0, 5, 4, 3, 0] (by decide +kernel) proof25
def entry1281 : Entry := ⟨(1281,2),proof1281⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1344 : Entries (1344,2) := transferEntries 25 1344 2 [0, 0, 0, 5, 4, 3] (by decide +kernel) proof25
def entry1344 : Entry := ⟨(1344,2),proof1344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1540 : Entries (1540,2) := transferEntries 22 1540 2 [1, 0, 5, 4, 1, 3] (by decide +kernel) proof22
def entry1540 : Entry := ⟨(1540,2),proof1540⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1544 : Entries (1544,2) := transferEntries 26 1544 2 [2, 0, 4, 5, 0, 3] (by decide +kernel) proof26
def entry1544 : Entry := ⟨(1544,2),proof1544⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1600 : Entries (1600,2) := transferEntries 22 1600 2 [1, 0, 1, 3, 5, 4] (by decide +kernel) proof22
def entry1600 : Entry := ⟨(1600,2),proof1600⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1664 : Entries (1664,2) := transferEntries 26 1664 2 [2, 0, 0, 4, 3, 5] (by decide +kernel) proof26
def entry1664 : Entry := ⟨(1664,2),proof1664⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2053 : Entries (2053,2) := transferEntries 25 2053 2 [1, 5, 4, 3, 0, 0] (by decide +kernel) proof25
def entry2053 : Entry := ⟨(2053,2),proof2053⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2054 : Entries (2054,2) := transferEntries 26 2054 2 [0, 4, 5, 3, 2, 0] (by decide +kernel) proof26
def entry2054 : Entry := ⟨(2054,2),proof2054⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2057 : Entries (2057,2) := transferEntries 26 2057 2 [0, 4, 3, 5, 0, 2] (by decide +kernel) proof26
def entry2057 : Entry := ⟨(2057,2),proof2057⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2072 : Entries (2072,2) := transferEntries 26 2072 2 [0, 4, 3, 2, 0, 5] (by decide +kernel) proof26
def entry2072 : Entry := ⟨(2072,2),proof2072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2082 : Entries (2082,2) := transferEntries 41 2082 2 [1, 5, 4, 1, 3, 1] (by decide +kernel) proof41
def entry2082 : Entry := ⟨(2082,2),proof2082⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2180 : Entries (2180,2) := transferEntries 26 2180 2 [0, 4, 0, 3, 2, 5] (by decide +kernel) proof26
def entry2180 : Entry := ⟨(2180,2),proof2180⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2184 : Entries (2184,2) := transferEntries 41 2184 2 [1, 5, 1, 4, 1, 3] (by decide +kernel) proof41
def entry2184 : Entry := ⟨(2184,2),proof2184⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2320 : Entries (2320,2) := transferEntries 22 2320 2 [0, 1, 5, 1, 4, 3] (by decide +kernel) proof22
def entry2320 : Entry := ⟨(2320,2),proof2320⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2336 : Entries (2336,2) := transferEntries 26 2336 2 [0, 2, 4, 0, 5, 3] (by decide +kernel) proof26
def entry2336 : Entry := ⟨(2336,2),proof2336⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2368 : Entries (2368,2) := transferEntries 22 2368 2 [0, 1, 1, 5, 3, 4] (by decide +kernel) proof22
def entry2368 : Entry := ⟨(2368,2),proof2368⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2432 : Entries (2432,2) := transferEntries 26 2432 2 [0, 2, 0, 4, 3, 5] (by decide +kernel) proof26
def entry2432 : Entry := ⟨(2432,2),proof2432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2562 : Entries (2562,2) := transferEntries 41 2562 2 [1, 1, 5, 4, 3, 1] (by decide +kernel) proof41
def entry2562 : Entry := ⟨(2562,2),proof2562⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2568 : Entries (2568,2) := transferEntries 41 2568 2 [1, 1, 5, 4, 1, 3] (by decide +kernel) proof41
def entry2568 : Entry := ⟨(2568,2),proof2568⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2592 : Entries (2592,2) := transferEntries 41 2592 2 [1, 1, 5, 1, 4, 3] (by decide +kernel) proof41
def entry2592 : Entry := ⟨(2592,2),proof2592⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2688 : Entries (2688,2) := transferEntries 41 2688 2 [1, 1, 1, 5, 4, 3] (by decide +kernel) proof41
def entry2688 : Entry := ⟨(2688,2),proof2688⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476745 : Entries (68719476745,4) := transferEntries 152 68719476745 4 [5, 4, 4, 0, 1, 2] (by decide +kernel) proof152
def entry68719476745 : Entry := ⟨(68719476745,4),proof68719476745⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476769 : Entries (68719476769,4) := transferEntries 152 68719476769 4 [5, 4, 4, 1, 0, 2] (by decide +kernel) proof152
def entry68719476769 : Entry := ⟨(68719476769,4),proof68719476769⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906953 : Entries (274877906953,4) := transferEntries 152 274877906953 4 [4, 5, 4, 0, 1, 2] (by decide +kernel) proof152
def entry274877906953 : Entry := ⟨(274877906953,4),proof274877906953⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906977 : Entries (274877906977,4) := transferEntries 152 274877906977 4 [4, 5, 4, 1, 0, 2] (by decide +kernel) proof152
def entry274877906977 : Entry := ⟨(274877906977,4),proof274877906977⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627785 : Entries (1099511627785,4) := transferEntries 152 1099511627785 4 [5, 5, 4, 0, 1, 2] (by decide +kernel) proof152
def entry1099511627785 : Entry := ⟨(1099511627785,4),proof1099511627785⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627809 : Entries (1099511627809,4) := transferEntries 152 1099511627809 4 [5, 5, 4, 1, 0, 2] (by decide +kernel) proof152
def entry1099511627809 : Entry := ⟨(1099511627809,4),proof1099511627809⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65800 : Entries (65800,4) := transferEntries 152 65800 4 [5, 2, 0, 4, 1, 0] (by decide +kernel) proof152
def entry65800 : Entry := ⟨(65800,4),proof65800⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65824 : Entries (65824,4) := transferEntries 152 65824 4 [5, 2, 0, 1, 4, 0] (by decide +kernel) proof152
def entry65824 : Entry := ⟨(65824,4),proof65824⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof66568 : Entries (66568,4) := transferEntries 152 66568 4 [2, 5, 0, 4, 1, 0] (by decide +kernel) proof152
def entry66568 : Entry := ⟨(66568,4),proof66568⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof66592 : Entries (66592,4) := transferEntries 152 66592 4 [2, 5, 0, 1, 4, 0] (by decide +kernel) proof152
def entry66592 : Entry := ⟨(66592,4),proof66592⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof262216 : Entries (262216,4) := transferEntries 152 262216 4 [5, 0, 2, 4, 1, 0] (by decide +kernel) proof152
def entry262216 : Entry := ⟨(262216,4),proof262216⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof263176 : Entries (263176,4) := transferEntries 152 263176 4 [2, 0, 5, 4, 1, 0] (by decide +kernel) proof152
def entry263176 : Entry := ⟨(263176,4),proof263176⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof264256 : Entries (264256,4) := transferEntries 152 264256 4 [1, 0, 2, 5, 4, 0] (by decide +kernel) proof152
def entry264256 : Entry := ⟨(264256,4),proof264256⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048672 : Entries (1048672,4) := transferEntries 152 1048672 4 [0, 5, 2, 1, 4, 0] (by decide +kernel) proof152
def entry1048672 : Entry := ⟨(1048672,4),proof1048672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048864 : Entries (1048864,4) := transferEntries 152 1048864 4 [0, 2, 5, 1, 4, 0] (by decide +kernel) proof152
def entry1048864 : Entry := ⟨(1048864,4),proof1048864⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1049152 : Entries (1049152,4) := transferEntries 152 1049152 4 [0, 1, 2, 5, 4, 0] (by decide +kernel) proof152
def entry1049152 : Entry := ⟨(1049152,4),proof1049152⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16778242 : Entries (16778242,4) := transferEntries 152 16778242 4 [2, 5, 0, 4, 0, 1] (by decide +kernel) proof152
def entry16778242 : Entry := ⟨(16778242,4),proof16778242⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16778752 : Entries (16778752,4) := transferEntries 152 16778752 4 [2, 1, 4, 5, 4, 0] (by decide +kernel) proof152
def entry16778752 : Entry := ⟨(16778752,4),proof16778752⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67108882 : Entries (67108882,4) := transferEntries 152 67108882 4 [5, 0, 4, 2, 0, 1] (by decide +kernel) proof152
def entry67108882 : Entry := ⟨(67108882,4),proof67108882⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67109008 : Entries (67109008,4) := transferEntries 152 67109008 4 [5, 4, 1, 2, 4, 0] (by decide +kernel) proof152
def entry67109008 : Entry := ⟨(67109008,4),proof67109008⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67110928 : Entries (67110928,4) := transferEntries 152 67110928 4 [1, 4, 5, 2, 4, 0] (by decide +kernel) proof152
def entry67110928 : Entry := ⟨(67110928,4),proof67110928⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435600 : Entries (268435600,4) := transferEntries 152 268435600 4 [4, 5, 1, 2, 4, 0] (by decide +kernel) proof152
def entry268435600 : Entry := ⟨(268435600,4),proof268435600⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435984 : Entries (268435984,4) := transferEntries 152 268435984 4 [4, 1, 5, 2, 4, 0] (by decide +kernel) proof152
def entry268435984 : Entry := ⟨(268435984,4),proof268435984⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268436032 : Entries (268436032,4) := transferEntries 152 268436032 4 [4, 1, 2, 5, 4, 0] (by decide +kernel) proof152
def entry268436032 : Entry := ⟨(268436032,4),proof268436032⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073742082 : Entries (1073742082,4) := transferEntries 152 1073742082 4 [5, 2, 4, 4, 0, 1] (by decide +kernel) proof152
def entry1073742082 : Entry := ⟨(1073742082,4),proof1073742082⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073744128 : Entries (1073744128,4) := transferEntries 152 1073744128 4 [1, 2, 5, 5, 4, 0] (by decide +kernel) proof152
def entry1073744128 : Entry := ⟨(1073744128,4),proof1073744128⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4294967428 : Entries (4294967428,4) := transferEntries 152 4294967428 4 [5, 4, 1, 4, 2, 0] (by decide +kernel) proof152
def entry4294967428 : Entry := ⟨(4294967428,4),proof4294967428⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4294969408 : Entries (4294969408,4) := transferEntries 152 4294969408 4 [1, 5, 2, 5, 4, 0] (by decide +kernel) proof152
def entry4294969408 : Entry := ⟨(4294969408,4),proof4294969408⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869190 : Entries (17179869190,4) := transferEntries 152 17179869190 4 [0, 5, 4, 0, 2, 1] (by decide +kernel) proof152
def entry17179869190 : Entry := ⟨(17179869190,4),proof17179869190⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869316 : Entries (17179869316,4) := transferEntries 152 17179869316 4 [4, 5, 1, 4, 2, 0] (by decide +kernel) proof152
def entry17179869316 : Entry := ⟨(17179869316,4),proof17179869316⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869700 : Entries (17179869700,4) := transferEntries 152 17179869700 4 [4, 1, 5, 4, 2, 0] (by decide +kernel) proof152
def entry17179869700 : Entry := ⟨(17179869700,4),proof17179869700⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476760 : Entries (68719476760,4) := transferEntries 152 68719476760 4 [5, 4, 4, 2, 1, 0] (by decide +kernel) proof152
def entry68719476760 : Entry := ⟨(68719476760,4),proof68719476760⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719477768 : Entries (68719477768,4) := transferEntries 152 68719477768 4 [2, 5, 5, 4, 1, 0] (by decide +kernel) proof152
def entry68719477768 : Entry := ⟨(68719477768,4),proof68719477768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719477792 : Entries (68719477792,4) := transferEntries 152 68719477792 4 [2, 5, 5, 1, 4, 0] (by decide +kernel) proof152
def entry68719477792 : Entry := ⟨(68719477792,4),proof68719477792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719478785 : Entries (68719478785,4) := transferEntries 152 68719478785 4 [1, 5, 5, 4, 0, 2] (by decide +kernel) proof152
def entry68719478785 : Entry := ⟨(68719478785,4),proof68719478785⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719478800 : Entries (68719478800,4) := transferEntries 152 68719478800 4 [1, 5, 5, 2, 4, 0] (by decide +kernel) proof152
def entry68719478800 : Entry := ⟨(68719478800,4),proof68719478800⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906980 : Entries (274877906980,4) := transferEntries 152 274877906980 4 [4, 5, 4, 1, 2, 0] (by decide +kernel) proof152
def entry274877906980 : Entry := ⟨(274877906980,4),proof274877906980⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907208 : Entries (274877907208,4) := transferEntries 152 274877907208 4 [5, 2, 5, 4, 1, 0] (by decide +kernel) proof152
def entry274877907208 : Entry := ⟨(274877907208,4),proof274877907208⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907232 : Entries (274877907232,4) := transferEntries 152 274877907232 4 [5, 2, 5, 1, 4, 0] (by decide +kernel) proof152
def entry274877907232 : Entry := ⟨(274877907232,4),proof274877907232⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907457 : Entries (274877907457,4) := transferEntries 152 274877907457 4 [5, 1, 5, 4, 0, 2] (by decide +kernel) proof152
def entry274877907457 : Entry := ⟨(274877907457,4),proof274877907457⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907460 : Entries (274877907460,4) := transferEntries 152 274877907460 4 [5, 1, 5, 4, 2, 0] (by decide +kernel) proof152
def entry274877907460 : Entry := ⟨(274877907460,4),proof274877907460⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627842 : Entries (1099511627842,4) := transferEntries 152 1099511627842 4 [5, 5, 2, 4, 0, 1] (by decide +kernel) proof152
def entry1099511627842 : Entry := ⟨(1099511627842,4),proof1099511627842⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627848 : Entries (1099511627848,4) := transferEntries 152 1099511627848 4 [5, 5, 2, 4, 1, 0] (by decide +kernel) proof152
def entry1099511627848 : Entry := ⟨(1099511627848,4),proof1099511627848⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627872 : Entries (1099511627872,4) := transferEntries 152 1099511627872 4 [5, 5, 2, 1, 4, 0] (by decide +kernel) proof152
def entry1099511627872 : Entry := ⟨(1099511627872,4),proof1099511627872⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627905 : Entries (1099511627905,4) := transferEntries 152 1099511627905 4 [5, 5, 1, 4, 0, 2] (by decide +kernel) proof152
def entry1099511627905 : Entry := ⟨(1099511627905,4),proof1099511627905⟩
def ctx24 : List Entry := [entry152, entry536, entry68719476760, entry25, entry26, entry1048, entry2072]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof24 : Entries (24,5) := fromEntries (24,5) ctx24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry24 : Entry := ⟨(24,5),proof24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof36 : Entries (36,5) := transferEntries 24 36 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof24
def entry36 : Entry := ⟨(36,5),proof36⟩
def ctx72 : List Entry := [entry328, entry262216, entry8589934664, entry1099511627848, entry73, entry104, entry584, entry1096]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof72 : Entries (72,5) := fromEntries (72,5) ctx72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry72 : Entry := ⟨(72,5),proof72⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof96 : Entries (96,5) := transferEntries 72 96 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof72
def entry96 : Entry := ⟨(96,5),proof96⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof129 : Entries (129,5) := transferEntries 24 129 5 [4, 3, 1, 5, 0, 2] (by decide +kernel) proof24
def entry129 : Entry := ⟨(129,5),proof129⟩
def ctx132 : List Entry := [entry164, entry32900, entry4294967428, entry17179869316, entry133, entry148, entry644, entry2180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof132 : Entries (132,5) := fromEntries (132,5) ctx132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry132 : Entry := ⟨(132,5),proof132⟩
def ctx136 : List Entry := [entry152, entry137, entry138, entry392, entry648, entry1160, entry2184]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof136 : Entries (136,5) := fromEntries (136,5) ctx136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry136 : Entry := ⟨(136,5),proof136⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof144 : Entries (144,5) := transferEntries 132 144 5 [5, 4, 3, 1, 2, 0] (by decide +kernel) proof132
def entry144 : Entry := ⟨(144,5),proof144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof160 : Entries (160,5) := transferEntries 136 160 5 [5, 4, 1, 1, 2, 0] (by decide +kernel) proof136
def entry160 : Entry := ⟨(160,5),proof160⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof264 : Entries (264,5) := transferEntries 72 264 5 [5, 3, 4, 2, 1, 0] (by decide +kernel) proof72
def entry264 : Entry := ⟨(264,5),proof264⟩
def ctx320 : List Entry := [entry328, entry321, entry322, entry336, entry352, entry1344, entry2368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof320 : Entries (320,5) := fromEntries (320,5) ctx320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry320 : Entry := ⟨(320,5),proof320⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof513 : Entries (513,5) := transferEntries 24 513 5 [4, 1, 3, 5, 0, 2] (by decide +kernel) proof24
def entry513 : Entry := ⟨(513,5),proof513⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof516 : Entries (516,5) := transferEntries 132 516 5 [2, 3, 5, 4, 1, 0] (by decide +kernel) proof132
def entry516 : Entry := ⟨(516,5),proof516⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof520 : Entries (520,5) := transferEntries 136 520 5 [5, 1, 4, 2, 1, 0] (by decide +kernel) proof136
def entry520 : Entry := ⟨(520,5),proof520⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof528 : Entries (528,5) := transferEntries 24 528 5 [4, 1, 5, 2, 3, 0] (by decide +kernel) proof24
def entry528 : Entry := ⟨(528,5),proof528⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof576 : Entries (576,5) := transferEntries 132 576 5 [2, 3, 1, 0, 5, 4] (by decide +kernel) proof132
def entry576 : Entry := ⟨(576,5),proof576⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof640 : Entries (640,5) := transferEntries 136 640 5 [5, 1, 1, 4, 0, 2] (by decide +kernel) proof136
def entry640 : Entry := ⟨(640,5),proof640⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1088 : Entries (1088,5) := transferEntries 320 1088 5 [3, 5, 3, 1, 2, 0] (by decide +kernel) proof320
def entry1088 : Entry := ⟨(1088,5),proof1088⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2049 : Entries (2049,5) := transferEntries 24 2049 5 [1, 4, 3, 5, 0, 2] (by decide +kernel) proof24
def entry2049 : Entry := ⟨(2049,5),proof2049⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2052 : Entries (2052,5) := transferEntries 24 2052 5 [1, 4, 5, 3, 2, 0] (by decide +kernel) proof24
def entry2052 : Entry := ⟨(2052,5),proof2052⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2112 : Entries (2112,5) := transferEntries 132 2112 5 [3, 2, 1, 5, 0, 4] (by decide +kernel) proof132
def entry2112 : Entry := ⟨(2112,5),proof2112⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2176 : Entries (2176,5) := transferEntries 136 2176 5 [1, 5, 1, 4, 0, 2] (by decide +kernel) proof136
def entry2176 : Entry := ⟨(2176,5),proof2176⟩
def ctx8208 : List Entry := [entry8336, entry22, entry25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8208 : Entries (8208,5) := fromEntries (8208,5) ctx8208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8208 : Entry := ⟨(8208,5),proof8208⟩
def ctx8224 : List Entry := [entry8480, entry38, entry41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8224 : Entries (8224,5) := fromEntries (8224,5) ctx8224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8224 : Entry := ⟨(8224,5),proof8224⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof32776 : Entries (32776,5) := transferEntries 8224 32776 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof8224
def entry32776 : Entry := ⟨(32776,5),proof32776⟩
def ctx65544 : List Entry := [entry65800, entry66568, entry73, entry138]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65544 : Entries (65544,5) := fromEntries (65544,5) ctx65544 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry65544 : Entry := ⟨(65544,5),proof65544⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65568 : Entries (65568,5) := transferEntries 65544 65568 5 [5, 4, 0, 1, 2, 0] (by decide +kernel) proof65544
def entry65568 : Entry := ⟨(65568,5),proof65568⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65792 : Entries (65792,5) := transferEntries 24 65792 5 [5, 2, 0, 4, 3, 0] (by decide +kernel) proof24
def entry65792 : Entry := ⟨(65792,5),proof65792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof66560 : Entries (66560,5) := transferEntries 24 66560 5 [2, 5, 0, 4, 3, 0] (by decide +kernel) proof24
def entry66560 : Entry := ⟨(66560,5),proof66560⟩
def ctx131584 : List Entry := [entry641, entry578]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof131584 : Entries (131584,5) := fromEntries (131584,5) ctx131584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry131584 : Entry := ⟨(131584,5),proof131584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof133120 : Entries (133120,5) := transferEntries 131584 133120 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof131584
def entry133120 : Entry := ⟨(133120,5),proof133120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof262152 : Entries (262152,5) := transferEntries 65544 262152 5 [5, 0, 4, 2, 1, 0] (by decide +kernel) proof65544
def entry262152 : Entry := ⟨(262152,5),proof262152⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof262208 : Entries (262208,5) := transferEntries 24 262208 5 [4, 0, 2, 5, 3, 0] (by decide +kernel) proof24
def entry262208 : Entry := ⟨(262208,5),proof262208⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof263168 : Entries (263168,5) := transferEntries 132 263168 5 [1, 0, 5, 4, 2, 0] (by decide +kernel) proof132
def entry263168 : Entry := ⟨(263168,5),proof263168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof264192 : Entries (264192,5) := transferEntries 72 264192 5 [1, 2, 4, 5, 0, 2] (by decide +kernel) proof72
def entry264192 : Entry := ⟨(264192,5),proof264192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof524304 : Entries (524304,5) := transferEntries 8208 524304 5 [3, 1, 5, 2, 4, 0] (by decide +kernel) proof8208
def entry524304 : Entry := ⟨(524304,5),proof524304⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof524416 : Entries (524416,5) := transferEntries 131584 524416 5 [2, 3, 4, 5, 1, 0] (by decide +kernel) proof131584
def entry524416 : Entry := ⟨(524416,5),proof524416⟩
def ctx526336 : List Entry := [entry2561, entry526352]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof526336 : Entries (526336,5) := fromEntries (526336,5) ctx526336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry526336 : Entry := ⟨(526336,5),proof526336⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048640 : Entries (1048640,5) := transferEntries 24 1048640 5 [0, 4, 2, 3, 5, 0] (by decide +kernel) proof24
def entry1048640 : Entry := ⟨(1048640,5),proof1048640⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048832 : Entries (1048832,5) := transferEntries 132 1048832 5 [0, 1, 5, 2, 4, 0] (by decide +kernel) proof132
def entry1048832 : Entry := ⟨(1048832,5),proof1048832⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1049088 : Entries (1049088,5) := transferEntries 72 1049088 5 [2, 1, 4, 5, 0, 2] (by decide +kernel) proof72
def entry1049088 : Entry := ⟨(1049088,5),proof1049088⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2097280 : Entries (2097280,5) := transferEntries 131584 2097280 5 [3, 2, 4, 5, 1, 0] (by decide +kernel) proof131584
def entry2097280 : Entry := ⟨(2097280,5),proof2097280⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2097664 : Entries (2097664,5) := transferEntries 526336 2097664 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof526336
def entry2097664 : Entry := ⟨(2097664,5),proof2097664⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8389120 : Entries (8389120,5) := transferEntries 131584 8389120 5 [5, 4, 1, 0, 3, 2] (by decide +kernel) proof131584
def entry8389120 : Entry := ⟨(8389120,5),proof8389120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8390656 : Entries (8390656,5) := transferEntries 131584 8390656 5 [4, 5, 1, 3, 0, 2] (by decide +kernel) proof131584
def entry8390656 : Entry := ⟨(8390656,5),proof8390656⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16777218 : Entries (16777218,5) := transferEntries 72 16777218 5 [4, 5, 2, 0, 2, 1] (by decide +kernel) proof72
def entry16777218 : Entry := ⟨(16777218,5),proof16777218⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16777728 : Entries (16777728,5) := transferEntries 72 16777728 5 [4, 1, 2, 5, 2, 0] (by decide +kernel) proof72
def entry16777728 : Entry := ⟨(16777728,5),proof16777728⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16778240 : Entries (16778240,5) := transferEntries 24 16778240 5 [2, 4, 0, 5, 0, 3] (by decide +kernel) proof24
def entry16778240 : Entry := ⟨(16778240,5),proof16778240⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554433 : Entries (33554433,5) := transferEntries 8208 33554433 5 [5, 4, 1, 3, 0, 2] (by decide +kernel) proof8208
def entry33554433 : Entry := ⟨(33554433,5),proof33554433⟩
def ctx33554688 : List Entry := [entry328, entry33554720]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554688 : Entries (33554688,5) := fromEntries (33554688,5) ctx33554688 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry33554688 : Entry := ⟨(33554688,5),proof33554688⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67108866 : Entries (67108866,5) := transferEntries 72 67108866 5 [5, 2, 0, 4, 2, 1] (by decide +kernel) proof72
def entry67108866 : Entry := ⟨(67108866,5),proof67108866⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67108992 : Entries (67108992,5) := transferEntries 72 67108992 5 [5, 2, 1, 4, 2, 0] (by decide +kernel) proof72
def entry67108992 : Entry := ⟨(67108992,5),proof67108992⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67110912 : Entries (67110912,5) := transferEntries 72 67110912 5 [1, 2, 5, 4, 2, 0] (by decide +kernel) proof72
def entry67110912 : Entry := ⟨(67110912,5),proof67110912⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217729 : Entries (134217729,5) := transferEntries 8208 134217729 5 [5, 1, 4, 3, 0, 2] (by decide +kernel) proof8208
def entry134217729 : Entry := ⟨(134217729,5),proof134217729⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217760 : Entries (134217760,5) := transferEntries 8224 134217760 5 [5, 0, 3, 2, 1, 4] (by decide +kernel) proof8224
def entry134217760 : Entry := ⟨(134217760,5),proof134217760⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217792 : Entries (134217792,5) := transferEntries 33554688 134217792 5 [2, 3, 4, 5, 1, 0] (by decide +kernel) proof33554688
def entry134217792 : Entry := ⟨(134217792,5),proof134217792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134219776 : Entries (134219776,5) := transferEntries 526336 134219776 5 [5, 4, 2, 3, 0, 1] (by decide +kernel) proof526336
def entry134219776 : Entry := ⟨(134219776,5),proof134219776⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435520 : Entries (268435520,5) := transferEntries 132 268435520 5 [0, 2, 1, 5, 0, 4] (by decide +kernel) proof132
def entry268435520 : Entry := ⟨(268435520,5),proof268435520⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435584 : Entries (268435584,5) := transferEntries 72 268435584 5 [2, 5, 1, 4, 2, 0] (by decide +kernel) proof72
def entry268435584 : Entry := ⟨(268435584,5),proof268435584⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435968 : Entries (268435968,5) := transferEntries 65544 268435968 5 [2, 1, 5, 4, 2, 0] (by decide +kernel) proof65544
def entry268435968 : Entry := ⟨(268435968,5),proof268435968⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870913 : Entries (536870913,5) := transferEntries 8208 536870913 5 [1, 5, 4, 3, 0, 2] (by decide +kernel) proof8208
def entry536870913 : Entry := ⟨(536870913,5),proof536870913⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870976 : Entries (536870976,5) := transferEntries 8208 536870976 5 [1, 5, 2, 3, 0, 4] (by decide +kernel) proof8208
def entry536870976 : Entry := ⟨(536870976,5),proof536870976⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536871424 : Entries (536871424,5) := transferEntries 131584 536871424 5 [3, 4, 5, 2, 0, 1] (by decide +kernel) proof131584
def entry536871424 : Entry := ⟨(536871424,5),proof536871424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073741826 : Entries (1073741826,5) := transferEntries 72 1073741826 5 [5, 4, 2, 2, 0, 1] (by decide +kernel) proof72
def entry1073741826 : Entry := ⟨(1073741826,5),proof1073741826⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073742080 : Entries (1073742080,5) := transferEntries 24 1073742080 5 [4, 2, 5, 5, 0, 3] (by decide +kernel) proof24
def entry1073742080 : Entry := ⟨(1073742080,5),proof1073742080⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483649 : Entries (2147483649,5) := transferEntries 8208 2147483649 5 [5, 4, 1, 0, 3, 2] (by decide +kernel) proof8208
def entry2147483649 : Entry := ⟨(2147483649,5),proof2147483649⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4294967360 : Entries (4294967360,5) := transferEntries 132 4294967360 5 [2, 0, 1, 0, 5, 4] (by decide +kernel) proof132
def entry4294967360 : Entry := ⟨(4294967360,5),proof4294967360⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4294967424 : Entries (4294967424,5) := transferEntries 72 4294967424 5 [5, 2, 1, 2, 4, 0] (by decide +kernel) proof72
def entry4294967424 : Entry := ⟨(4294967424,5),proof4294967424⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934593 : Entries (8589934593,5) := transferEntries 8208 8589934593 5 [5, 1, 4, 0, 3, 2] (by decide +kernel) proof8208
def entry8589934593 : Entry := ⟨(8589934593,5),proof8589934593⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934656 : Entries (8589934656,5) := transferEntries 8208 8589934656 5 [5, 1, 2, 0, 3, 4] (by decide +kernel) proof8208
def entry8589934656 : Entry := ⟨(8589934656,5),proof8589934656⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869186 : Entries (17179869186,5) := transferEntries 72 17179869186 5 [2, 5, 0, 2, 4, 1] (by decide +kernel) proof72
def entry17179869186 : Entry := ⟨(17179869186,5),proof17179869186⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869312 : Entries (17179869312,5) := transferEntries 72 17179869312 5 [2, 5, 1, 2, 4, 0] (by decide +kernel) proof72
def entry17179869312 : Entry := ⟨(17179869312,5),proof17179869312⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869696 : Entries (17179869696,5) := transferEntries 72 17179869696 5 [2, 1, 5, 2, 4, 0] (by decide +kernel) proof72
def entry17179869696 : Entry := ⟨(17179869696,5),proof17179869696⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738369 : Entries (34359738369,5) := transferEntries 8208 34359738369 5 [1, 5, 4, 0, 3, 2] (by decide +kernel) proof8208
def entry34359738369 : Entry := ⟨(34359738369,5),proof34359738369⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738376 : Entries (34359738376,5) := transferEntries 8224 34359738376 5 [0, 5, 3, 1, 2, 4] (by decide +kernel) proof8224
def entry34359738376 : Entry := ⟨(34359738376,5),proof34359738376⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738432 : Entries (34359738432,5) := transferEntries 33554688 34359738432 5 [3, 2, 4, 1, 5, 0] (by decide +kernel) proof33554688
def entry34359738432 : Entry := ⟨(34359738432,5),proof34359738432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738880 : Entries (34359738880,5) := transferEntries 526336 34359738880 5 [4, 5, 2, 0, 3, 1] (by decide +kernel) proof526336
def entry34359738880 : Entry := ⟨(34359738880,5),proof34359738880⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476752 : Entries (68719476752,5) := transferEntries 24 68719476752 5 [4, 5, 5, 2, 3, 0] (by decide +kernel) proof24
def entry68719476752 : Entry := ⟨(68719476752,5),proof68719476752⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476768 : Entries (68719476768,5) := transferEntries 65544 68719476768 5 [5, 2, 2, 1, 0, 4] (by decide +kernel) proof65544
def entry68719476768 : Entry := ⟨(68719476768,5),proof68719476768⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719477760 : Entries (68719477760,5) := transferEntries 24 68719477760 5 [2, 5, 5, 4, 3, 0] (by decide +kernel) proof24
def entry68719477760 : Entry := ⟨(68719477760,5),proof68719477760⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719478784 : Entries (68719478784,5) := transferEntries 65544 68719478784 5 [1, 2, 2, 5, 0, 4] (by decide +kernel) proof65544
def entry68719478784 : Entry := ⟨(68719478784,5),proof68719478784⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof137438955520 : Entries (137438955520,5) := transferEntries 131584 137438955520 5 [4, 3, 0, 5, 1, 2] (by decide +kernel) proof131584
def entry137438955520 : Entry := ⟨(137438955520,5),proof137438955520⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906952 : Entries (274877906952,5) := transferEntries 65544 274877906952 5 [2, 5, 2, 0, 1, 4] (by decide +kernel) proof65544
def entry274877906952 : Entry := ⟨(274877906952,5),proof274877906952⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907200 : Entries (274877907200,5) := transferEntries 24 274877907200 5 [5, 2, 5, 4, 3, 0] (by decide +kernel) proof24
def entry274877907200 : Entry := ⟨(274877907200,5),proof274877907200⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877907456 : Entries (274877907456,5) := transferEntries 65544 274877907456 5 [2, 1, 2, 0, 5, 4] (by decide +kernel) proof65544
def entry274877907456 : Entry := ⟨(274877907456,5),proof274877907456⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof549755814400 : Entries (549755814400,5) := transferEntries 131584 549755814400 5 [3, 4, 0, 5, 1, 2] (by decide +kernel) proof131584
def entry549755814400 : Entry := ⟨(549755814400,5),proof549755814400⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627778 : Entries (1099511627778,5) := transferEntries 72 1099511627778 5 [2, 2, 4, 5, 0, 1] (by decide +kernel) proof72
def entry1099511627778 : Entry := ⟨(1099511627778,5),proof1099511627778⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627784 : Entries (1099511627784,5) := transferEntries 65544 1099511627784 5 [2, 2, 5, 0, 1, 4] (by decide +kernel) proof65544
def entry1099511627784 : Entry := ⟨(1099511627784,5),proof1099511627784⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627808 : Entries (1099511627808,5) := transferEntries 65544 1099511627808 5 [2, 2, 5, 1, 0, 4] (by decide +kernel) proof65544
def entry1099511627808 : Entry := ⟨(1099511627808,5),proof1099511627808⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627904 : Entries (1099511627904,5) := transferEntries 72 1099511627904 5 [2, 2, 1, 5, 0, 4] (by decide +kernel) proof72
def entry1099511627904 : Entry := ⟨(1099511627904,5),proof1099511627904⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof6 : Entries (6,4) := transferEntries 152 6 4 [0, 5, 4, 0, 2, 1] (by decide +kernel) proof152
def entry6 : Entry := ⟨(6,4),proof6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof18 : Entries (18,4) := transferEntries 152 18 4 [5, 0, 4, 2, 0, 1] (by decide +kernel) proof152
def entry18 : Entry := ⟨(18,4),proof18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof66 : Entries (66,4) := transferEntries 152 66 4 [5, 5, 2, 4, 0, 1] (by decide +kernel) proof152
def entry66 : Entry := ⟨(66,4),proof66⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof258 : Entries (258,4) := transferEntries 152 258 4 [5, 2, 4, 4, 0, 1] (by decide +kernel) proof152
def entry258 : Entry := ⟨(258,4),proof258⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1026 : Entries (1026,4) := transferEntries 152 1026 4 [2, 5, 0, 4, 0, 1] (by decide +kernel) proof152
def entry1026 : Entry := ⟨(1026,4),proof1026⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1536 : Entries (1536,4) := transferEntries 152 1536 4 [2, 1, 4, 5, 4, 0] (by decide +kernel) proof152
def entry1536 : Entry := ⟨(1536,4),proof1536⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2304 : Entries (2304,4) := transferEntries 152 2304 4 [1, 2, 5, 5, 4, 0] (by decide +kernel) proof152
def entry2304 : Entry := ⟨(2304,4),proof2304⟩
def ctx8388672 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8388672 : Entries (8388672,4) := fromEntries (8388672,4) ctx8388672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8388672 : Entry := ⟨(8388672,4),proof8388672⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8388736 : Entries (8388736,4) := transferEntries 152 8388736 4 [5, 4, 1, 2, 1, 0] (by decide +kernel) proof152
def entry8388736 : Entry := ⟨(8388736,4),proof8388736⟩
def ctx33554434 : List Entry := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554434 : Entries (33554434,4) := fromEntries (33554434,4) ctx33554434 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry33554434 : Entry := ⟨(33554434,4),proof33554434⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217730 : Entries (134217730,4) := transferEntries 33554434 134217730 4 [2, 3, 4, 5, 1, 0] (by decide +kernel) proof33554434
def entry134217730 : Entry := ⟨(134217730,4),proof134217730⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483650 : Entries (2147483650,4) := transferEntries 33554434 2147483650 4 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof33554434
def entry2147483650 : Entry := ⟨(2147483650,4),proof2147483650⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738370 : Entries (34359738370,4) := transferEntries 33554434 34359738370 4 [3, 2, 4, 1, 5, 0] (by decide +kernel) proof33554434
def entry34359738370 : Entry := ⟨(34359738370,4),proof34359738370⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof137438953476 : Entries (137438953476,4) := transferEntries 8388672 137438953476 4 [5, 2, 1, 4, 3, 0] (by decide +kernel) proof8388672
def entry137438953476 : Entry := ⟨(137438953476,4),proof137438953476⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2199023255554 : Entries (2199023255554,4) := transferEntries 33554434 2199023255554 4 [1, 3, 5, 4, 2, 0] (by decide +kernel) proof33554434
def entry2199023255554 : Entry := ⟨(2199023255554,4),proof2199023255554⟩
def ctx5 : List Entry := [entry37, entry133, entry517, entry2053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof5 : Entries (5,3) := fromEntries (5,3) ctx5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry5 : Entry := ⟨(5,3),proof5⟩
def ctx10 : List Entry := [entry26, entry138, entry522, entry1034]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof10 : Entries (10,3) := fromEntries (10,3) ctx10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry10 : Entry := ⟨(10,3),proof10⟩
def ctx20 : List Entry := [entry22, entry148, entry276, entry1044]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof20 : Entries (20,3) := fromEntries (20,3) ctx20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry20 : Entry := ⟨(20,3),proof20⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34 : Entries (34,3) := transferEntries 10 34 3 [4, 5, 3, 0, 2, 0] (by decide +kernel) proof10
def entry34 : Entry := ⟨(34,3),proof34⟩
def ctx40 : List Entry := [entry41, entry104, entry296, entry1064]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof40 : Entries (40,3) := fromEntries (40,3) ctx40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry40 : Entry := ⟨(40,3),proof40⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65 : Entries (65,3) := transferEntries 20 65 3 [5, 4, 1, 3, 0, 1] (by decide +kernel) proof20
def entry65 : Entry := ⟨(65,3),proof65⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof130 : Entries (130,3) := transferEntries 10 130 3 [5, 2, 0, 4, 3, 0] (by decide +kernel) proof10
def entry130 : Entry := ⟨(130,3),proof130⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof257 : Entries (257,3) := transferEntries 20 257 3 [5, 1, 4, 3, 0, 1] (by decide +kernel) proof20
def entry257 : Entry := ⟨(257,3),proof257⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof272 : Entries (272,3) := transferEntries 20 272 3 [3, 1, 5, 1, 4, 0] (by decide +kernel) proof20
def entry272 : Entry := ⟨(272,3),proof272⟩
def ctx384 : List Entry := [entry386, entry392, entry416, entry2432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof384 : Entries (384,3) := fromEntries (384,3) ctx384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry384 : Entry := ⟨(384,3),proof384⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof514 : Entries (514,3) := transferEntries 10 514 3 [4, 0, 5, 2, 3, 0] (by decide +kernel) proof10
def entry514 : Entry := ⟨(514,3),proof514⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1152 : Entries (1152,3) := transferEntries 384 1152 3 [4, 5, 3, 2, 1, 0] (by decide +kernel) proof384
def entry1152 : Entry := ⟨(1152,3),proof1152⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1280 : Entries (1280,3) := transferEntries 20 1280 3 [1, 1, 5, 3, 0, 4] (by decide +kernel) proof20
def entry1280 : Entry := ⟨(1280,3),proof1280⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2050 : Entries (2050,3) := transferEntries 10 2050 3 [0, 4, 5, 3, 2, 0] (by decide +kernel) proof10
def entry2050 : Entry := ⟨(2050,3),proof2050⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof260 : Entries (260,2) := transferEntries 25 260 2 [5, 0, 4, 0, 0, 3] (by decide +kernel) proof25
def entry260 : Entry := ⟨(260,2),proof260⟩
def ctx9216 : List Entry := [entry1030, entry1033]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof9216 : Entries (9216,5) := fromEntries (9216,5) ctx9216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry9216 : Entry := ⟨(9216,5),proof9216⟩
def ctx10240 : List Entry := [entry2054, entry2057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof10240 : Entries (10240,5) := fromEntries (10240,5) ctx10240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry10240 : Entry := ⟨(10240,5),proof10240⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33024 : Entries (33024,5) := transferEntries 9216 33024 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof9216
def entry33024 : Entry := ⟨(33024,5),proof33024⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33280 : Entries (33280,5) := transferEntries 10240 33280 5 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof10240
def entry33280 : Entry := ⟨(33280,5),proof33280⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8388610 : Entries (8388610,5) := transferEntries 10240 8388610 5 [3, 2, 4, 1, 0, 5] (by decide +kernel) proof10240
def entry8388610 : Entry := ⟨(8388610,5),proof8388610⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554944 : Entries (33554944,5) := transferEntries 10240 33554944 5 [4, 5, 1, 3, 0, 2] (by decide +kernel) proof10240
def entry33554944 : Entry := ⟨(33554944,5),proof33554944⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217856 : Entries (134217856,5) := transferEntries 10240 134217856 5 [4, 1, 5, 3, 0, 2] (by decide +kernel) proof10240
def entry134217856 : Entry := ⟨(134217856,5),proof134217856⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134218752 : Entries (134218752,5) := transferEntries 9216 134218752 5 [5, 1, 3, 4, 0, 2] (by decide +kernel) proof9216
def entry134218752 : Entry := ⟨(134218752,5),proof134218752⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870914 : Entries (536870914,5) := transferEntries 10240 536870914 5 [1, 4, 2, 3, 0, 5] (by decide +kernel) proof10240
def entry536870914 : Entry := ⟨(536870914,5),proof536870914⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536871040 : Entries (536871040,5) := transferEntries 10240 536871040 5 [1, 4, 5, 3, 0, 2] (by decide +kernel) proof10240
def entry536871040 : Entry := ⟨(536871040,5),proof536871040⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934594 : Entries (8589934594,5) := transferEntries 10240 8589934594 5 [4, 0, 3, 1, 2, 5] (by decide +kernel) proof10240
def entry8589934594 : Entry := ⟨(8589934594,5),proof8589934594⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934720 : Entries (8589934720,5) := transferEntries 10240 8589934720 5 [4, 1, 5, 0, 3, 2] (by decide +kernel) proof10240
def entry8589934720 : Entry := ⟨(8589934720,5),proof8589934720⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738496 : Entries (34359738496,5) := transferEntries 10240 34359738496 5 [1, 4, 5, 0, 3, 2] (by decide +kernel) proof10240
def entry34359738496 : Entry := ⟨(34359738496,5),proof34359738496⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738624 : Entries (34359738624,5) := transferEntries 9216 34359738624 5 [1, 5, 3, 0, 4, 2] (by decide +kernel) proof9216
def entry34359738624 : Entry := ⟨(34359738624,5),proof34359738624⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof137438953474 : Entries (137438953474,5) := transferEntries 10240 137438953474 5 [3, 1, 0, 2, 4, 5] (by decide +kernel) proof10240
def entry137438953474 : Entry := ⟨(137438953474,5),proof137438953474⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof549755813890 : Entries (549755813890,5) := transferEntries 10240 549755813890 5 [1, 3, 0, 4, 2, 5] (by decide +kernel) proof10240
def entry549755813890 : Entry := ⟨(549755813890,5),proof549755813890⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2199023255616 : Entries (2199023255616,5) := transferEntries 9216 2199023255616 5 [1, 0, 5, 4, 2, 3] (by decide +kernel) proof9216
def entry2199023255616 : Entry := ⟨(2199023255616,5),proof2199023255616⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16777232 : Entries (16777232,5) := transferEntries 320 16777232 5 [5, 2, 1, 3, 1, 0] (by decide +kernel) proof320
def entry16777232 : Entry := ⟨(16777232,5),proof16777232⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627780 : Entries (1099511627780,5) := transferEntries 320 1099511627780 5 [1, 1, 5, 2, 3, 0] (by decide +kernel) proof320
def entry1099511627780 : Entry := ⟨(1099511627780,5),proof1099511627780⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627792 : Entries (1099511627792,5) := transferEntries 320 1099511627792 5 [1, 1, 5, 3, 2, 0] (by decide +kernel) proof320
def entry1099511627792 : Entry := ⟨(1099511627792,5),proof1099511627792⟩
def ctx9 : List Entry := [entry2147483657, entry8589934601, entry34359738377, entry68719476745, entry274877906953, entry1099511627785, entry25, entry41, entry73, entry137, entry265, entry521, entry1033, entry2057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof9 : Entries (9,6) := fromEntries (9,6) ctx9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry9 : Entry := ⟨(9,6),proof9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33 : Entries (33,6) := transferEntries 9 33 6 [5, 4, 3, 1, 2, 0] (by decide +kernel) proof9
def entry33 : Entry := ⟨(33,6),proof33⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof288 : Entries (288,6) := transferEntries 9 288 6 [5, 0, 4, 1, 2, 3] (by decide +kernel) proof9
def entry288 : Entry := ⟨(288,6),proof288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1032 : Entries (1032,6) := transferEntries 9 1032 6 [0, 5, 4, 2, 1, 3] (by decide +kernel) proof9
def entry1032 : Entry := ⟨(1032,6),proof1032⟩
def ctx8320 : List Entry := [entry8336, entry137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8320 : Entries (8320,6) := fromEntries (8320,6) ctx8320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8320 : Entry := ⟨(8320,6),proof8320⟩
def ctx8448 : List Entry := [entry8480, entry265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8448 : Entries (8448,6) := fromEntries (8448,6) ctx8448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8448 : Entry := ⟨(8448,6),proof8448⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof32896 : Entries (32896,6) := transferEntries 8320 32896 6 [5, 4, 3, 1, 2, 0] (by decide +kernel) proof8320
def entry32896 : Entry := ⟨(32896,6),proof32896⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33555456 : Entries (33555456,6) := transferEntries 8448 33555456 6 [4, 5, 0, 2, 1, 3] (by decide +kernel) proof8448
def entry33555456 : Entry := ⟨(33555456,6),proof33555456⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536871168 : Entries (536871168,6) := transferEntries 8448 536871168 6 [0, 4, 5, 2, 1, 3] (by decide +kernel) proof8448
def entry536871168 : Entry := ⟨(536871168,6),proof536871168⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483904 : Entries (2147483904,6) := transferEntries 8448 2147483904 6 [5, 4, 0, 1, 2, 3] (by decide +kernel) proof8448
def entry2147483904 : Entry := ⟨(2147483904,6),proof2147483904⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16779264 : Entries (16779264,6) := transferEntries 9 16779264 6 [1, 5, 2, 4, 2, 3] (by decide +kernel) proof9
def entry16779264 : Entry := ⟨(16779264,6),proof16779264⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073742336 : Entries (1073742336,6) := transferEntries 9 1073742336 6 [5, 1, 2, 2, 4, 3] (by decide +kernel) proof9
def entry1073742336 : Entry := ⟨(1073742336,6),proof1073742336⟩
def ctx2560 : List Entry := [entry2561, entry2564, entry2576, entry2624, entry2562, entry2568, entry2592, entry2688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2560 : Entries (2560,7) := fromEntries (2560,7) ctx2560 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry2560 : Entry := ⟨(2560,7),proof2560⟩
def ctx33554464 : List Entry := [entry164, entry33554465, entry33554720, entry33555488, entry104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554464 : Entries (33554464,7) := fromEntries (33554464,7) ctx33554464 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry33554464 : Entry := ⟨(33554464,7),proof33554464⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870944 : Entries (536870944,7) := transferEntries 33554464 536870944 7 [3, 5, 4, 2, 1, 0] (by decide +kernel) proof33554464
def entry536870944 : Entry := ⟨(536870944,7),proof536870944⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483656 : Entries (2147483656,7) := transferEntries 33554464 2147483656 7 [5, 4, 3, 1, 2, 0] (by decide +kernel) proof33554464
def entry2147483656 : Entry := ⟨(2147483656,7),proof2147483656⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934600 : Entries (8589934600,7) := transferEntries 33554464 8589934600 7 [5, 3, 4, 1, 2, 0] (by decide +kernel) proof33554464
def entry8589934600 : Entry := ⟨(8589934600,7),proof8589934600⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4194560 : Entries (4194560,6) := transferEntries 9 4194560 6 [5, 0, 4, 2, 2, 3] (by decide +kernel) proof9
def entry4194560 : Entry := ⟨(4194560,6),proof4194560⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4195328 : Entries (4195328,6) := transferEntries 9 4195328 6 [0, 5, 4, 2, 2, 3] (by decide +kernel) proof9
def entry4195328 : Entry := ⟨(4195328,6),proof4195328⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4224 : Entries (4224,6) := transferEntries 9 4224 6 [5, 4, 1, 3, 2, 2] (by decide +kernel) proof9
def entry4224 : Entry := ⟨(4224,6),proof4224⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4608 : Entries (4608,6) := transferEntries 9 4608 6 [5, 1, 4, 3, 2, 2] (by decide +kernel) proof9
def entry4608 : Entry := ⟨(4608,6),proof4608⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16512 : Entries (16512,6) := transferEntries 9 16512 6 [5, 4, 1, 2, 3, 2] (by decide +kernel) proof9
def entry16512 : Entry := ⟨(16512,6),proof16512⟩
def ctx68719476737 : List Entry := [entry641, entry68719476745, entry68719476769, entry68719478785, entry321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476737 : Entries (68719476737,7) := fromEntries (68719476737,7) ctx68719476737 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry68719476737 : Entry := ⟨(68719476737,7),proof68719476737⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906945 : Entries (274877906945,7) := transferEntries 68719476737 274877906945 7 [3, 5, 3, 2, 1, 0] (by decide +kernel) proof68719476737
def entry274877906945 : Entry := ⟨(274877906945,7),proof274877906945⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627777 : Entries (1099511627777,7) := transferEntries 68719476737 1099511627777 7 [5, 5, 3, 2, 1, 0] (by decide +kernel) proof68719476737
def entry1099511627777 : Entry := ⟨(1099511627777,7),proof1099511627777⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476744 : Entries (68719476744,7) := transferEntries 2560 68719476744 7 [3, 2, 2, 1, 4, 0] (by decide +kernel) proof2560
def entry68719476744 : Entry := ⟨(68719476744,7),proof68719476744⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67108880 : Entries (67108880,7) := transferEntries 68719476737 67108880 7 [5, 2, 3, 0, 2, 1] (by decide +kernel) proof68719476737
def entry67108880 : Entry := ⟨(67108880,7),proof67108880⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627840 : Entries (1099511627840,7) := transferEntries 68719476737 1099511627840 7 [5, 5, 0, 3, 2, 1] (by decide +kernel) proof68719476737
def entry1099511627840 : Entry := ⟨(1099511627840,7),proof1099511627840⟩
def ctx67108864 : List Entry := [entry67108880, entry520, entry67108866, entry67108992, entry67110912, entry536, entry67108882, entry67109008, entry67110928]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof67108864 : Entries (67108864,8) := fromEntries (67108864,8) ctx67108864 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry67108864 : Entry := ⟨(67108864,8),proof67108864⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof17179869184 : Entries (17179869184,8) := transferEntries 67108864 17179869184 8 [1, 5, 3, 1, 2, 0] (by decide +kernel) proof67108864
def entry17179869184 : Entry := ⟨(17179869184,8),proof17179869184⟩
def ctx68719476736 : List Entry := [entry68719476737, entry68719476744, entry320, entry640, entry68719476752, entry68719476768, entry68719477760, entry68719478784, entry328, entry641, entry68719476745, entry68719476760, entry68719476769, entry68719477768, entry68719477792, entry68719478785, entry68719478800]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof68719476736 : Entries (68719476736,8) := fromEntries (68719476736,8) ctx68719476736 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry68719476736 : Entry := ⟨(68719476736,8),proof68719476736⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof274877906944 : Entries (274877906944,8) := transferEntries 68719476736 274877906944 8 [3, 5, 3, 1, 2, 0] (by decide +kernel) proof68719476736
def entry274877906944 : Entry := ⟨(274877906944,8),proof274877906944⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4 : Entries (4,7) := transferEntries 68719476737 4 7 [2, 5, 3, 2, 0, 1] (by decide +kernel) proof68719476737
def entry4 : Entry := ⟨(4,7),proof4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16 : Entries (16,7) := transferEntries 68719476737 16 7 [5, 2, 3, 0, 2, 1] (by decide +kernel) proof68719476737
def entry16 : Entry := ⟨(16,7),proof16⟩
def ctx256 : List Entry := [entry288, entry8448, entry4194560, entry536871168, entry2147483904, entry264, entry320, entry33024, entry65792, entry1048832, entry33554688, entry1073742080, entry34359738624, entry274877907200, entry258, entry328, entry2304, entry8480, entry65800, entry65824, entry1048864, entry33554720, entry536871200, entry1073742082, entry1073744128, entry2147483912, entry274877907208, entry274877907232, entry257, entry272, entry384, entry1280, entry260, entry265, entry274, entry276, entry289, entry290, entry292, entry296, entry321, entry322, entry336, entry352, entry386, entry392, entry416, entry1281]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof256 : Entries (256,7) := fromEntries (256,7) ctx256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry256 : Entry := ⟨(256,7),proof256⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1024 : Entries (1024,7) := transferEntries 256 1024 7 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof256
def entry1024 : Entry := ⟨(1024,7),proof1024⟩
def ctx4096 : List Entry := [entry4224, entry4608, entry5, entry10, entry26, entry37, entry133, entry138, entry517, entry522, entry1034, entry2053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4096 : Entries (4096,7) := fromEntries (4096,7) ctx4096 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry4096 : Entry := ⟨(4096,7),proof4096⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16384 : Entries (16384,7) := transferEntries 4096 16384 7 [4, 5, 3, 0, 2, 0] (by decide +kernel) proof4096
def entry16384 : Entry := ⟨(16384,7),proof16384⟩
def ctx524288 : List Entry := [entry513, entry524304, entry524416, entry526336, entry258, entry641, entry2561, entry526352, entry1073742082, entry274877907457, entry274, entry290, entry322, entry386, entry517, entry521, entry529, entry545]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof524288 : Entries (524288,7) := fromEntries (524288,7) ctx524288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry524288 : Entry := ⟨(524288,7),proof524288⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2097152 : Entries (2097152,7) := transferEntries 524288 2097152 7 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof524288
def entry2097152 : Entry := ⟨(2097152,7),proof2097152⟩
def ctx4194304 : List Entry := [entry4194560, entry4195328, entry20, entry40, entry22, entry41, entry104, entry148, entry276, entry296, entry1044, entry1064]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4194304 : Entries (4194304,7) := fromEntries (4194304,7) ctx4194304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry4194304 : Entry := ⟨(4194304,7),proof4194304⟩
def ctx65536 : List Entry := [entry65544, entry65568, entry65792, entry66560, entry65800, entry65824, entry66568, entry66592, entry65, entry130, entry73, entry97, entry138, entry162, entry321, entry386, entry1089, entry1154]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof65536 : Entries (65536,6) := fromEntries (65536,6) ctx65536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry65536 : Entry := ⟨(65536,6),proof65536⟩
def ctx128 : List Entry := [entry4224, entry8320, entry16512, entry32896, entry129, entry132, entry136, entry144, entry160, entry640, entry2176, entry524416, entry2097280, entry67108992, entry134217856, entry268435584, entry536871040, entry4294967424, entry8589934720, entry17179869312, entry34359738496, entry1099511627904, entry152, entry164, entry641, entry2177, entry8336, entry32900, entry8388736, entry67109008, entry268435600, entry4294967428, entry17179869316, entry1099511627905, entry130, entry384, entry1152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof128 : Entries (128,8) := fromEntries (128,8) ctx128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry128 : Entry := ⟨(128,8),proof128⟩
def ctx137438953472 : List Entry := [entry576, entry137438953474, entry137438955520, entry2624, entry1049152, entry268436032, entry34359738944, entry137438953476, entry384, entry386, entry392, entry416, entry578, entry584, entry592, entry1600, entry2432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof137438953472 : Entries (137438953472,7) := fromEntries (137438953472,7) ctx137438953472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry137438953472 : Entry := ⟨(137438953472,7),proof137438953472⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof549755813888 : Entries (549755813888,7) := transferEntries 137438953472 549755813888 7 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof137438953472
def entry549755813888 : Entry := ⟨(549755813888,7),proof549755813888⟩
def ctx262144 : List Entry := [entry262152, entry262208, entry263168, entry264192, entry262216, entry263176, entry264256, entry257, entry514, entry265, entry289, entry321, entry522, entry530, entry578, entry1281, entry2562]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof262144 : Entries (262144,7) := fromEntries (262144,7) ctx262144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry262144 : Entry := ⟨(262144,7),proof262144⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1048576 : Entries (1048576,7) := transferEntries 262144 1048576 7 [0, 5, 3, 1, 2, 0] (by decide +kernel) proof262144
def entry1048576 : Entry := ⟨(1048576,7),proof1048576⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof268435456 : Entries (268435456,7) := transferEntries 262144 268435456 7 [0, 1, 5, 3, 0, 2] (by decide +kernel) proof262144
def entry268435456 : Entry := ⟨(268435456,7),proof268435456⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof4294967296 : Entries (4294967296,7) := transferEntries 262144 4294967296 7 [1, 0, 5, 0, 3, 2] (by decide +kernel) proof262144
def entry4294967296 : Entry := ⟨(4294967296,7),proof4294967296⟩
def ctx2 : List Entry := [entry8388610, entry16777218, entry67108866, entry536870914, entry1073741826, entry8589934594, entry17179869186, entry137438953474, entry549755813890, entry1099511627778, entry6, entry18, entry66, entry258, entry1026, entry16778242, entry33554434, entry67108882, entry134217730, entry1073742082, entry2147483650, entry17179869190, entry34359738370, entry1099511627842, entry2199023255554, entry10, entry34, entry130, entry514, entry2050, entry22, entry26, entry38, entry138, entry162, entry274, entry290, entry322, entry386, entry522, entry530, entry578, entry1030, entry1034, entry1090, entry1154, entry2054, entry2082]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2 : Entries (2,7) := fromEntries (2,7) ctx2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry2 : Entry := ⟨(2,7),proof2⟩
def ctx2199023255552 : List Entry := [entry2199023255616, entry1536, entry2304, entry16778752, entry1073744128, entry2199023255554, entry1540, entry1544, entry1600, entry1664, entry2320, entry2336, entry2368, entry2432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2199023255552 : Entries (2199023255552,7) := fromEntries (2199023255552,7) ctx2199023255552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry2199023255552 : Entry := ⟨(2199023255552,7),proof2199023255552⟩
def ctx64 : List Entry := [entry1099511627840, entry72, entry96, entry320, entry576, entry1088, entry2112, entry262208, entry1048640, entry134217792, entry268435520, entry536870976, entry4294967360, entry8589934656, entry34359738432, entry2199023255616, entry66, entry328, entry1120, entry2624, entry262216, entry264256, entry1048672, entry1049152, entry8388672, entry134219840, entry268436032, entry536871008, entry4294969408, entry8589934664, entry34359738944, entry1099511627842, entry1099511627848, entry1099511627872, entry65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof64 : Entries (64,8) := fromEntries (64,8) ctx64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry64 : Entry := ⟨(64,8),proof64⟩
def ctx8388608 : List Entry := [entry24, entry36, entry8388610, entry8389120, entry8390656, entry152, entry164, entry536, entry2084, entry8388672, entry8388736, entry68719476760, entry274877906980]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8388608 : Entries (8388608,8) := fromEntries (8388608,8) ctx8388608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8388608 : Entry := ⟨(8388608,8),proof8388608⟩
def ctx16777216 : List Entry := [entry16779264, entry136, entry16777218, entry16777232, entry16777728, entry16778240, entry152, entry16778242, entry16778752]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof16777216 : Entries (16777216,8) := fromEntries (16777216,8) ctx16777216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry16777216 : Entry := ⟨(16777216,8),proof16777216⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1073741824 : Entries (1073741824,8) := transferEntries 16777216 1073741824 8 [4, 5, 1, 1, 2, 0] (by decide +kernel) proof16777216
def entry1073741824 : Entry := ⟨(1073741824,8),proof1073741824⟩
def ctx131072 : List Entry := [entry129, entry131584, entry133120, entry66, entry641, entry2177, entry1099511627842, entry1099511627905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof131072 : Entries (131072,8) := fromEntries (131072,8) ctx131072 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry131072 : Entry := ⟨(131072,8),proof131072⟩
def ctx512 : List Entry := [entry2560, entry4608, entry1073742336, entry513, entry516, entry520, entry528, entry576, entry640, entry33280, entry131584, entry1049088, entry2097664, entry8389120, entry16777728, entry33554944, entry268435968, entry536871424, entry17179869696, entry34359738880, entry274877907456, entry549755814400, entry536, entry641, entry1536, entry2561, entry2564, entry2576, entry2624, entry1049152, entry2097668, entry16778752, entry268435984, entry268436032, entry17179869700, entry34359738944, entry274877907457, entry274877907460]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof512 : Entries (512,9) := fromEntries (512,9) ctx512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry512 : Entry := ⟨(512,9),proof512⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2048 : Entries (2048,9) := transferEntries 512 2048 9 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof512
def entry2048 : Entry := ⟨(2048,9),proof2048⟩
def ctx8 : List Entry := [entry2147483656, entry8589934600, entry68719476744, entry9, entry1032, entry24, entry72, entry136, entry264, entry520, entry32776, entry65544, entry262152, entry34359738376, entry274877906952, entry1099511627784, entry152, entry328, entry536, entry33800, entry65800, entry66568, entry262216, entry263176, entry2147483657, entry2147483912, entry2147484680, entry8589934601, entry8589934664, entry8589935624, entry34359738377, entry68719476745, entry68719476760, entry68719477768, entry274877906953, entry274877907208, entry1099511627785, entry1099511627848]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8 : Entries (8,9) := fromEntries (8,9) ctx8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry8 : Entry := ⟨(8,9),proof8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof32 : Entries (32,9) := transferEntries 8 32 9 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof8
def entry32 : Entry := ⟨(32,9),proof32⟩
def ctx1 : List Entry := [entry68719476737, entry274877906945, entry1099511627777, entry9, entry33, entry129, entry513, entry2049, entry33554433, entry134217729, entry536870913, entry2147483649, entry8589934593, entry34359738369, entry641, entry2177, entry2561, entry33554465, entry134217761, entry536870945, entry2147483657, entry8589934601, entry34359738377, entry68719476745, entry68719476769, entry68719478785, entry274877906953, entry274877906977, entry274877907457, entry1099511627785, entry1099511627809, entry1099511627905]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1 : Entries (1,9) := fromEntries (1,9) ctx1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entry1 : Entry := ⟨(1,9),proof1⟩
def ctx536870912 : List Entry := [entry536870944, entry1032, entry536871168, entry2052, entry536870913, entry536870914, entry536870976, entry536871040, entry536871424]
def mask536870912 : List (ℕ × ℕ) := [(72039997271703295,1), (17596766224640,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536870912_1_0 : BinarySearch.Ordered.chk [] (feeRows 1 ctx536870912 536870912) 536870912 10 1 72039997271703295 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536870912_1_1 : BinarySearch.Ordered.chk [] (feeRows 1 ctx536870912 536870912) 536870912 10 1 17596766224640 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every536870912_1 : ∀ r ∈ mask536870912, BinarySearch.Ordered.chk [] (feeRows 1 ctx536870912 536870912) 536870912 10 1 r.1 r.2 = false := by
  intro r hr
  simp only [mask536870912, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact chk536870912_1_0
  · exact chk536870912_1_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536870912_2_0 : BinarySearch.Ordered.chk [] (feeRows 2 ctx536870912 536870912) 536870912 10 2 72039997271703295 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536870912_2_1 : BinarySearch.Ordered.chk [] (feeRows 2 ctx536870912 536870912) 536870912 10 2 17596766224640 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every536870912_2 : ∀ r ∈ mask536870912, BinarySearch.Ordered.chk [] (feeRows 2 ctx536870912 536870912) 536870912 10 2 r.1 r.2 = false := by
  intro r hr
  simp only [mask536870912, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact chk536870912_2_0
  · exact chk536870912_2_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof536870912 : Entries (536870912,10) := slicedEntries (xs := ctx536870912) (M := mask536870912) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) every536870912_1 every536870912_2
def entry536870912 : Entry := ⟨(536870912,10),proof536870912⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8589934592 : Entries (8589934592,10) := transferEntries 536870912 8589934592 10 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof536870912
def entry8589934592 : Entry := ⟨(8589934592,10),proof8589934592⟩
def ctx1099511627776 : List Entry := [entry2560, entry1099511627777, entry1099511627840, entry1099511627778, entry1099511627780, entry1099511627784, entry1099511627792, entry1099511627808, entry1099511627904]
def mask1099511627776 : List (ℕ × ℕ) := [(67268047232039679,1), (4507998747624448,0), (281548058263808,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_1_0 : BinarySearch.Ordered.chk [] (feeRows 1 ctx1099511627776 1099511627776) 1099511627776 10 1 67268047232039679 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_1_1 : BinarySearch.Ordered.chk [] (feeRows 1 ctx1099511627776 1099511627776) 1099511627776 10 1 4507998747624448 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_1_2 : BinarySearch.Ordered.chk [] (feeRows 1 ctx1099511627776 1099511627776) 1099511627776 10 1 281548058263808 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every1099511627776_1 : ∀ r ∈ mask1099511627776, BinarySearch.Ordered.chk [] (feeRows 1 ctx1099511627776 1099511627776) 1099511627776 10 1 r.1 r.2 = false := by
  intro r hr
  simp only [mask1099511627776, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact chk1099511627776_1_0
  · exact chk1099511627776_1_1
  · exact chk1099511627776_1_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_2_0 : BinarySearch.Ordered.chk [] (feeRows 2 ctx1099511627776 1099511627776) 1099511627776 10 2 67268047232039679 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_2_1 : BinarySearch.Ordered.chk [] (feeRows 2 ctx1099511627776 1099511627776) 1099511627776 10 2 4507998747624448 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099511627776_2_2 : BinarySearch.Ordered.chk [] (feeRows 2 ctx1099511627776 1099511627776) 1099511627776 10 2 281548058263808 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every1099511627776_2 : ∀ r ∈ mask1099511627776, BinarySearch.Ordered.chk [] (feeRows 2 ctx1099511627776 1099511627776) 1099511627776 10 2 r.1 r.2 = false := by
  intro r hr
  simp only [mask1099511627776, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact chk1099511627776_2_0
  · exact chk1099511627776_2_1
  · exact chk1099511627776_2_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof1099511627776 : Entries (1099511627776,10) := slicedEntries (xs := ctx1099511627776) (M := mask1099511627776) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) every1099511627776_1 every1099511627776_2
def entry1099511627776 : Entry := ⟨(1099511627776,10),proof1099511627776⟩
def ctx8192 : List Entry := [entry9, entry8320, entry8448, entry8208, entry8224, entry9216, entry10240]
def mask8192 : List (ℕ × ℕ) := [(66124624712875006,1), (1125899923619840,0), (4507997673881600,0), (281474977760256,0), (17592186306561,0), (4563484672,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_0 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 66124624712875006 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_1 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 1125899923619840 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_2 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 4507997673881600 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_3 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 281474977760256 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_4 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 17592186306561 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_1_5 : BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 4563484672 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every8192_1 : ∀ r ∈ mask8192, BinarySearch.Ordered.chk [] (feeRows 1 ctx8192 8192) 8192 10 1 r.1 r.2 = false := by
  intro r hr
  simp only [mask8192, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk8192_1_0
  · exact chk8192_1_1
  · exact chk8192_1_2
  · exact chk8192_1_3
  · exact chk8192_1_4
  · exact chk8192_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_0 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 66124624712875006 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_1 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 1125899923619840 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_2 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 4507997673881600 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_3 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 281474977760256 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_4 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 17592186306561 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8192_2_5 : BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 4563484672 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every8192_2 : ∀ r ∈ mask8192, BinarySearch.Ordered.chk [] (feeRows 2 ctx8192 8192) 8192 10 2 r.1 r.2 = false := by
  intro r hr
  simp only [mask8192, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk8192_2_0
  · exact chk8192_2_1
  · exact chk8192_2_2
  · exact chk8192_2_3
  · exact chk8192_2_4
  · exact chk8192_2_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof8192 : Entries (8192,10) := slicedEntries (xs := ctx8192) (M := mask8192) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) every8192_1 every8192_2
def entry8192 : Entry := ⟨(8192,10),proof8192⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof32768 : Entries (32768,10) := transferEntries 8192 32768 10 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof8192
def entry32768 : Entry := ⟨(32768,10),proof32768⟩
def ctx33554432 : List Entry := [entry33554464, entry33555456, entry72, entry132, entry33554433, entry33554688, entry33554944]
def mask33554432 : List (ℕ × ℕ) := [(67253754436452095,1), (4294967296,0), (16777472,0), (17592454479872,0), (4503668346847232,0), (282574488403968,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_0 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 67253754436452095 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_1 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 4294967296 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_2 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 16777472 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_3 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 17592454479872 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_4 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 4503668346847232 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_1_5 : BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 282574488403968 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every33554432_1 : ∀ r ∈ mask33554432, BinarySearch.Ordered.chk [] (feeRows 1 ctx33554432 33554432) 33554432 10 1 r.1 r.2 = false := by
  intro r hr
  simp only [mask33554432, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk33554432_1_0
  · exact chk33554432_1_1
  · exact chk33554432_1_2
  · exact chk33554432_1_3
  · exact chk33554432_1_4
  · exact chk33554432_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_0 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 67253754436452095 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_1 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 4294967296 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_2 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 16777472 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_3 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 17592454479872 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_4 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 4503668346847232 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33554432_2_5 : BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 282574488403968 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every33554432_2 : ∀ r ∈ mask33554432, BinarySearch.Ordered.chk [] (feeRows 2 ctx33554432 33554432) 33554432 10 2 r.1 r.2 = false := by
  intro r hr
  simp only [mask33554432, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk33554432_2_0
  · exact chk33554432_2_1
  · exact chk33554432_2_2
  · exact chk33554432_2_3
  · exact chk33554432_2_4
  · exact chk33554432_2_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof33554432 : Entries (33554432,10) := slicedEntries (xs := ctx33554432) (M := mask33554432) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) every33554432_1 every33554432_2
def entry33554432 : Entry := ⟨(33554432,10),proof33554432⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof2147483648 : Entries (2147483648,10) := transferEntries 33554432 2147483648 10 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof33554432
def entry2147483648 : Entry := ⟨(2147483648,10),proof2147483648⟩
def ctx134217728 : List Entry := [entry264, entry516, entry134217729, entry134217760, entry134217792, entry134217856, entry134218752, entry134219776]
def mask134217728 : List (ℕ × ℕ) := [(16777216,0), (67271351184916206,1), (1048576,0), (4503599627370496,0), (281474976710672,0), (1099511627777,0), (68719476992,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_0 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 16777216 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_1 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 67271351184916206 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_2 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 1048576 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_3 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 4503599627370496 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_4 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 281474976710672 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_5 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 1099511627777 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_1_6 : BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 68719476992 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every134217728_1 : ∀ r ∈ mask134217728, BinarySearch.Ordered.chk [] (feeRows 1 ctx134217728 134217728) 134217728 10 1 r.1 r.2 = false := by
  intro r hr
  simp only [mask134217728, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk134217728_1_0
  · exact chk134217728_1_1
  · exact chk134217728_1_2
  · exact chk134217728_1_3
  · exact chk134217728_1_4
  · exact chk134217728_1_5
  · exact chk134217728_1_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_0 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 16777216 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_1 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 67271351184916206 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_2 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 1048576 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_3 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 4503599627370496 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_4 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 281474976710672 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_5 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 1099511627777 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134217728_2_6 : BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 68719476992 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem every134217728_2 : ∀ r ∈ mask134217728, BinarySearch.Ordered.chk [] (feeRows 2 ctx134217728 134217728) 134217728 10 2 r.1 r.2 = false := by
  intro r hr
  simp only [mask134217728, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk134217728_2_0
  · exact chk134217728_2_1
  · exact chk134217728_2_2
  · exact chk134217728_2_3
  · exact chk134217728_2_4
  · exact chk134217728_2_5
  · exact chk134217728_2_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof134217728 : Entries (134217728,10) := slicedEntries (xs := ctx134217728) (M := mask134217728) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) every134217728_1 every134217728_2
def entry134217728 : Entry := ⟨(134217728,10),proof134217728⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proof34359738368 : Entries (34359738368,10) := transferEntries 134217728 34359738368 10 [4, 5, 3, 1, 2, 0] (by decide +kernel) proof134217728
def entry34359738368 : Entry := ⟨(34359738368,10),proof34359738368⟩
def rootEntries : List Entry := [entry8192, entry32768, entry33554432, entry134217728, entry536870912, entry2147483648, entry8589934592, entry34359738368, entry1099511627776, entry1, entry8, entry32, entry512, entry2048, entry64, entry128, entry131072, entry8388608, entry16777216, entry67108864, entry1073741824, entry17179869184, entry68719476736, entry274877906944, entry2, entry4, entry16, entry256, entry1024, entry4096, entry16384, entry262144, entry524288, entry1048576, entry2097152, entry4194304, entry268435456, entry4294967296, entry137438953472, entry549755813888, entry2199023255552, entry65536]
def rt := contextRows rootEntries
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := fun e he => (contextSound rootEntries e he).1
lemma gi : ∀ e ∈ rt, HasGrade 1 e := fun e he => (contextSound rootEntries e he).2.1
def rtTwo := rt.map (gradedRow 2)
lemma giTwo : ∀ e ∈ rtTwo, HasGrade 2 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact (contextSound rootEntries v hv).2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_p : pOk 0 rt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t0ok : chk [] rt 0 12 0 FF 1 = false := by decide +kernel
lemma k12t0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 0 p.1 p.2 = false := one k12t0ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t1ok : chk [] rt 0 12 1 FF 1 = false := by decide +kernel
lemma k12t1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 1 p.1 p.2 = false := one k12t1ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t2ok : chk [] rt 0 12 2 FF 1 = false := by decide +kernel
lemma k12t2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 2 p.1 p.2 = false := one k12t2ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t3ok : chk [] rt 0 12 3 FF 1 = false := by decide +kernel
lemma k12t3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 3 p.1 p.2 = false := one k12t3ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t4ok : chk [] rt 0 12 4 FF 1 = false := by decide +kernel
lemma k12t4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 4 p.1 p.2 = false := one k12t4ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t5ok : chk [] rt 0 12 5 FF 1 = false := by decide +kernel
lemma k12t5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 5 p.1 p.2 = false := one k12t5ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t6ok : chk [] rt 0 12 6 FF 1 = false := by decide +kernel
lemma k12t6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 6 p.1 p.2 = false := one k12t6ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t7ok : chk [] rt 0 12 7 FF 1 = false := by decide +kernel
lemma k12t7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 7 p.1 p.2 = false := one k12t7ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t8ok : chk [] rt 0 12 8 FF 1 = false := by decide +kernel
lemma k12t8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 8 p.1 p.2 = false := one k12t8ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t9ok : chk [] rt 0 12 9 FF 1 = false := by decide +kernel
lemma k12t9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 9 p.1 p.2 = false := one k12t9ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t10ok : chk [] rt 0 12 10 FF 1 = false := by decide +kernel
lemma k12t10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 10 p.1 p.2 = false := one k12t10ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t11ok : chk [] rt 0 12 11 FF 1 = false := by decide +kernel
lemma k12t11 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 11 p.1 p.2 = false := one k12t11ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t12ok : chk [] rt 0 12 12 FF 1 = false := by decide +kernel
lemma k12t12 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 12 p.1 p.2 = false := one k12t12ok
def rootPieces : List (ℕ × ℕ) := [(1,0), (4,0), (256,0), (1024,0), (16384,0), (65536,0), (1048576,0), (16777216,0), (4294967296,0), (17179869184,0), (68719476736,0), (1099511627776,0), (17592186044416,0), (1125899906842624,0), (4503599627370496,0), (66409312593820410,1)]
lemma pieces_cover : mFull rootPieces = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber0 : BinarySearch.Ordered.chk [] rt 0 13 1 1 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber1 : BinarySearch.Ordered.chk [] rt 0 13 1 4 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber2 : BinarySearch.Ordered.chk [] rt 0 13 1 256 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber3 : BinarySearch.Ordered.chk [] rt 0 13 1 1024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber4 : BinarySearch.Ordered.chk [] rt 0 13 1 16384 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber5 : BinarySearch.Ordered.chk [] rt 0 13 1 65536 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber6 : BinarySearch.Ordered.chk [] rt 0 13 1 1048576 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber7 : BinarySearch.Ordered.chk [] rt 0 13 1 16777216 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber8 : BinarySearch.Ordered.chk [] rt 0 13 1 4294967296 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber9 : BinarySearch.Ordered.chk [] rt 0 13 1 17179869184 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber10 : BinarySearch.Ordered.chk [] rt 0 13 1 68719476736 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber11 : BinarySearch.Ordered.chk [] rt 0 13 1 1099511627776 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber12 : BinarySearch.Ordered.chk [] rt 0 13 1 17592186044416 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber13 : BinarySearch.Ordered.chk [] rt 0 13 1 1125899906842624 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber14 : BinarySearch.Ordered.chk [] rt 0 13 1 4503599627370496 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gradeChamber15 : BinarySearch.Ordered.chk [] rt 0 13 1 66409312593820410 1 = false := by decide +kernel
lemma binary13pieces : ∀ p ∈ rootPieces, BinarySearch.Ordered.chk [] rt 0 13 1 p.1 p.2 = false := by
  intro p hp
  simp only [rootPieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gradeChamber0
  · exact gradeChamber1
  · exact gradeChamber2
  · exact gradeChamber3
  · exact gradeChamber4
  · exact gradeChamber5
  · exact gradeChamber6
  · exact gradeChamber7
  · exact gradeChamber8
  · exact gradeChamber9
  · exact gradeChamber10
  · exact gradeChamber11
  · exact gradeChamber12
  · exact gradeChamber13
  · exact gradeChamber14
  · exact gradeChamber15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma root_p_two : pOk 0 rtTwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber0 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 1 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber1 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 4 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber2 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 256 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber3 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 1024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber4 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 16384 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber5 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 65536 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber6 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 1048576 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber7 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 16777216 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber8 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 4294967296 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber9 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 17179869184 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber10 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 68719476736 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber11 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 1099511627776 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber12 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 17592186044416 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber13 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 1125899906842624 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber14 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 4503599627370496 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma secondChamber15 : BinarySearch.Ordered.chk [] rtTwo 0 13 2 66409312593820410 1 = false := by decide +kernel
lemma binary13two : ∀ p ∈ rootPieces, BinarySearch.Ordered.chk [] rtTwo 0 13 2 p.1 p.2 = false := by
  intro p hp
  simp only [rootPieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact secondChamber0
  · exact secondChamber1
  · exact secondChamber2
  · exact secondChamber3
  · exact secondChamber4
  · exact secondChamber5
  · exact secondChamber6
  · exact secondChamber7
  · exact secondChamber8
  · exact secondChamber9
  · exact secondChamber10
  · exact secondChamber11
  · exact secondChamber12
  · exact secondChamber13
  · exact secondChamber14
  · exact secondChamber15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_0 : chk [] rt 0 13 3 1 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_1 : chk [] rt 0 13 3 4 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_2 : chk [] rt 0 13 3 256 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_3 : chk [] rt 0 13 3 1024 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_4 : chk [] rt 0 13 3 16384 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_5 : chk [] rt 0 13 3 65536 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_6 : chk [] rt 0 13 3 1048576 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_7 : chk [] rt 0 13 3 16777216 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_8 : chk [] rt 0 13 3 4294967296 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_9 : chk [] rt 0 13 3 17179869184 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_10 : chk [] rt 0 13 3 68719476736 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_11 : chk [] rt 0 13 3 1099511627776 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_12 : chk [] rt 0 13 3 17592186044416 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_13 : chk [] rt 0 13 3 1125899906842624 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt13_3_14 : chk [] rt 0 13 3 4503599627370496 0 = false := by decide +kernel
noncomputable def nextTop (F : ℕ → ℕ → ℕ → List W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv F l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def nextStart (F : ℕ → ℕ → ℕ → List W → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => nextTop F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def nextCheck (F : ℕ → ℕ → ℕ → List W → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => nextStart F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

lemma next_check_same (Q : List (ℕ × ℕ)) (H ph : ℕ) :
    chk [] Q 0 13 3 H ph =
      nextCheck (look (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 13) [] Q 0 13 3 H ph := by
  simp only [chk,nextCheck,frc_eq,st_eq,startv,nextStart,topC,nextTop]

structure NextState where
  k : ℕ
  t : ℕ
  z : ℕ
  v : List W
deriving instance DecidableEq for W
deriving instance DecidableEq for NextState

def nextRaw (i : ℕ) : W := mkW (PZ rt) ((rawP.getD i 0) &&& mz 0)
def nextNeg (a : W) : W := ⟨a.s ^^^ mz 0,a.b,a.a,a.c,0⟩
def nextOp (join : Bool) (a b : W) : W :=
  if join then
    ⟨a.s ||| b.s,a.a &&& b.a,a.b ||| b.b,(a.a &&& b.a) ||| (a.b ||| b.b),0⟩
  else
    ⟨a.s &&& b.s,a.a ||| b.a,a.b &&& b.b,(a.a ||| b.a) ||| (a.b &&& b.b),0⟩
def atomW0 := nextRaw 0
def atomW1 := nextRaw 1
def atomW2 := nextRaw 2
def atomW3 := nextRaw 3
def atomW4 := nextRaw 4
def atomW5 := nextRaw 5
def atomW6 := nextNeg atomW0
def atomW7 := nextNeg atomW1
def atomW8 := nextNeg atomW2
def atomW9 := nextNeg atomW3
def atomW10 := nextNeg atomW4
def atomW11 := nextNeg atomW5
def nextWords : Array W := #[atomW0,atomW1,atomW2,atomW3,atomW4,atomW5,atomW6,atomW7,atomW8,atomW9,atomW10,atomW11,nextOp false atomW0 atomW7,nextOp true atomW0 atomW7,nextOp false atomW0 atomW8,nextOp true atomW0 atomW8,nextOp false atomW0 atomW9,nextOp true atomW0 atomW9,nextOp false atomW0 atomW10,nextOp true atomW0 atomW10,nextOp false atomW0 atomW11,nextOp true atomW0 atomW11,nextOp false atomW1 atomW6,nextOp true atomW1 atomW6,nextOp false atomW1 atomW8,nextOp true atomW1 atomW8,nextOp false atomW1 atomW9,nextOp true atomW1 atomW9,nextOp false atomW1 atomW10,nextOp true atomW1 atomW10,nextOp false atomW1 atomW11,nextOp true atomW1 atomW11,nextOp false atomW2 atomW6,nextOp true atomW2 atomW6,nextOp false atomW2 atomW7,nextOp true atomW2 atomW7,nextOp false atomW2 atomW9,nextOp true atomW2 atomW9,nextOp false atomW2 atomW10,nextOp true atomW2 atomW10,nextOp false atomW2 atomW11,nextOp true atomW2 atomW11,nextOp false atomW3 atomW6,nextOp true atomW3 atomW6,nextOp false atomW3 atomW7,nextOp true atomW3 atomW7,nextOp false atomW3 atomW8,nextOp true atomW3 atomW8,nextOp false atomW3 atomW10,nextOp true atomW3 atomW10,nextOp false atomW3 atomW11,nextOp true atomW3 atomW11,nextOp false atomW4 atomW6,nextOp true atomW4 atomW6,nextOp false atomW4 atomW7,nextOp true atomW4 atomW7,nextOp false atomW4 atomW8,nextOp true atomW4 atomW8,nextOp false atomW4 atomW9,nextOp true atomW4 atomW9,nextOp false atomW4 atomW11,nextOp true atomW4 atomW11,nextOp false atomW5 atomW6,nextOp true atomW5 atomW6,nextOp false atomW5 atomW7,nextOp true atomW5 atomW7,nextOp false atomW5 atomW8,nextOp true atomW5 atomW8,nextOp false atomW5 atomW9,nextOp true atomW5 atomW9,nextOp false atomW5 atomW10,nextOp true atomW5 atomW10,nextOp false atomW6 atomW7,nextOp true atomW6 atomW7,nextOp false atomW6 atomW8,nextOp true atomW6 atomW8,nextOp false atomW6 atomW9,nextOp true atomW6 atomW9,nextOp false atomW6 atomW10,nextOp true atomW6 atomW10,nextOp false atomW6 atomW11,nextOp true atomW6 atomW11,nextOp false atomW7 atomW8,nextOp true atomW7 atomW8,nextOp false atomW7 atomW9,nextOp true atomW7 atomW9,nextOp false atomW7 atomW10,nextOp true atomW7 atomW10,nextOp false atomW7 atomW11,nextOp true atomW7 atomW11,nextOp false atomW8 atomW9,nextOp true atomW8 atomW9,nextOp false atomW8 atomW10,nextOp true atomW8 atomW10,nextOp false atomW8 atomW11,nextOp true atomW8 atomW11,nextOp false atomW9 atomW10,nextOp true atomW9 atomW10,nextOp false atomW9 atomW11,nextOp true atomW9 atomW11,nextOp false atomW10 atomW11,nextOp true atomW10 atomW11]
def phaseZ (n : ℕ) : ℕ := pL [19,19,19,19,19,19,19,19,19,16 + ((n >>> 0) &&& 3),16 + ((n >>> 2) &&& 3),16 + ((n >>> 4) &&& 3),16 + ((n >>> 6) &&& 3),16 + ((n >>> 8) &&& 3),16 + ((n >>> 10) &&& 7),16 + ((n >>> 13) &&& 7),21,21,21,21,21,21,21,21,17 + ((n >>> 16) &&& 7),17 + ((n >>> 19) &&& 7),17 + ((n >>> 22) &&& 7),17 + ((n >>> 25) &&& 7),17 + ((n >>> 28) &&& 7),22,22,22,22,22,22,22,22,22,22,22,22,23]

def nextBank : ℕ → ℕ → List W
  | 0,_ => []
  | n+1,v => if v = 0 then [] else nextWords[(v % 128) - 1]?.getD ⟨0,0,0,0,0⟩ :: nextBank n (v / 128)
def phaseDecode (c : ℕ × ℕ) : NextState :=
  ⟨10+c.1%2,1+c.1%2,phaseZ (c.1/2),nextBank 9 c.2⟩
def phaseCodes : Array (ℕ × ℕ) := #[(843391997,5154503983750),(1914250223,4467579765570),(2227775166,4467581223558),(1378428391,4467580748422),(840508398,52811461111045),(818488254,52811463290885),(1380453887,571867668742790),(2451083246,4503826950918),(2252678904,8900261970566),(2450034662,571850216270598),(2417567630,571850218357588),(1380000248,45651757688226693),(2252678909,5085784507014),(2454083579,74801693655686),(840508398,4467581158022),(2303272735,4467580617350),(2450860008,4467579765578),(2319996542,426645414544006),(2252902142,48413416129030),(2387101439,571851818491398),(2450860008,8900260741962),(1378427366,391838729028101),(2435393414,4502373663366),(2252883710,571852015600262),(1380132347,4467580715654),(2384013039,4467579771910),(2317952871,4502314943110),(2435393431,5257583198854),(843615230,4467781075590),(642327294,56281524126213),(305734127,6759874803335814),(2454065147,9574616800494214),(810099614,571850219848326),(281616830,6759867301233286),(306520568,6764299703059078),(1380452862,55784856849908229),(2319656827,4467580551814),(2361992895,4467579772166),(1363748255,4467980386950),(1363748255,4467580781190),(2445617081,4467580240518),(2319525753,571850310664838),(2319656570,347824174728070),(1378427366,391838731142149),(1246306430,444580927422982),(839459814,6759867020881157),(2452099046,579067363590790),(2181637734,793205384634827398),(1380132347,8900378215046),(2251892463,4474825409158),(1246306687,268693426717189),(2437359515,66005602812550),(2451083246,4467579775750),(2249795310,48413414599686),(2453821434,8919850271366),(843391992,52811461110021),(2437437342,4491202151046),(2303272478,409396555334150),(2429044670,572090736537094),(2450016230,73197032772299526),(2319656827,8900357243526),(1892230079,4467579765572),(2303272735,4467959415430),(2320029311,215539182011014),(2386896633,4467579771654),(843615230,52811462672901),(1380131322,356654627488645),(2452117478,4467749716614),(2317952614,383008276267526),(575218302,6807282918670853),(1380000248,45603413806924422),(2319978110,54654558896554502),(2428839869,4467579945606),(2387119871,4467579772422),(2317952631,127921578623494),(2386896633,8900260748038),(2252678904,4467580994182),(2319656570,347480577344134),(2303272478,409053228499590),(2252902142,4467593872006),(2450860008,4502216328010),(105455870,7204035088155270),(2160666174,6196917347779206),(306520568,6759867022082694),(2450860013,4467579912838),(835265471,4467659440774),(2303272543,171902043734534),(1246307455,312296205255302),(2452039651,57209507611270),(2453948413,571851847828102),(2445821887,571851889771142),(2303272478,409396555351174),(1378427366,391461313053318),(2453690360,571869816275590),(2449811424,1139233647575882),(843619327,4467580535430),(1716069119,4467579765576),(1363747295,180732496495109),(2452039651,57209778209414),(2428839864,4467579774470),(2437097370,4467580912262),(2450038759,571850216931974),(843615230,52811461210629),(2453966840,4467592348494),(2453690360,571869803692678),(303636974,6759901658776198),(2437418910,574873608979078),(2252906239,4467580502662),(1917357055,4467579765574),(1378428391,4502335914630),(1363747295,180354809922182),(2452957161,4467580076678),(2436966361,572880731619974),(1917338623,571851818484550),(2428839864,8900260750854),(1246306430,444617969402244),(2248746726,571850217620102),(2185569912,6196917068628614),(2319978110,54610613074199174),(2437097435,4475630715526),(2244552383,4467655246470),(1246307455,312639532089862),(1917133817,8900260741952),(2227775166,48413416779526),(2425956270,4467858686804),(2453723129,571860676887174),(2429063102,4467592359430),(2437097370,8900403380870),(2451777506,4502352691846),(2420674462,571851828981254),(2420451224,1139233916020230),(2451777523,5188863722118),(776545023,4467579772678),(2452150247,4513213842054),(2317952631,127578251788934),(2453821434,4467732841094),(642327294,53181897802116),(2441684903,571850216768134),(843391992,52846091430149),(2453966840,8900260741966),(2303272478,409053230678662),(2451064814,576488780950278),(2453671928,73199336477016710),(2429067199,4467580469894),(1914250223,4502216328002),(2435393431,5257585377926),(1380393467,92771566273029),(2437437342,4491199971974),(2425956270,4502216328020),(306520573,6760553945039494),(2252902142,48413414699270),(1380131322,356311300686470),(2319656570,347823904178694),(2185793150,6196917081506438),(2185569912,6201349749604998),(2451087343,4467580437126),(842605551,4475362280070),(2425956270,4467579765588),(2445617081,8900261216902),(2452117478,4467749618310),(1380471294,435441507566214),(1246306430,444237600588422),(1648960127,6196917067400008),(2428839864,4467858695686),(1380471294,435819194139141),(105455870,6807282918670854),(2429044670,571851818495494),(843391997,52816827695621),(2442733487,4467580273286),(2453970937,8900261380742),(2319918715,83941113512454),(840508398,52811731709189),(2453966840,4467579765582),(2185569917,6197535272141446),(2451083246,4467592358662),(2451777506,8900399186566),(2319996542,426988741378566),(306743806,6759867034960518),(2451064814,571851818494726),(2252678909,48418244313606),(2361992895,4467858693382),(1380504063,224712961606149),(2317952871,4467580584582),(2252902142,4467776881286),(818488254,52811461111813),(2177443391,6196917142880902),(2437097370,8953683624582),(1363747230,418227008094725),(2424907686,571885918176084),(2436966296,571850356802182),(2453948408,571851818484558),(843619327,52811461106181),(2454083579,74801693753990),(2320029311,215882508845574),(2435393479,4476167586438),(2429063102,4467579776518),(818488254,4467860177542),(1913201639,571850216260418),(2319996542,426988741379334),(2452117478,4523951260294),(2219386526,571850219815558),(2453803002,1141742439088774),(2416519046,73196827956036436),(2252906239,48413414594822),(2428053423,4467580109446),(1892230079,4467858686788),(818488254,4467581256326),(2437418975,573018183107206),(2420678559,571850219061894),(1883841439,571850218357572),(2437437342,4491214733958),(2317952614,382665220031110),(810099614,6759867020898309),(2319525496,44477513900081798),(2453948408,1139438732264270),(2437097435,9930778198662),(2428053423,4467859030662),(2453180399,4467630080646),(642327294,448635647099526),(2227775166,4467860144774),(2249795310,4502217687686),(298394047,6759867100496518),(2252678904,48413414598662),(1380131322,356654356939269),(2160666174,6196917068857990),(2437418910,574875475526278),(38346878,871332213589869190),(2451777523,101224603042438),(2442733487,4502216835718),(776545023,52811461100222),(2303272543,171558716899974),(2425956270,4537918243668),(2449811429,571850216407686),(2451083246,4502216338182),(2319656570,347515207664262),(2437097370,4467997164166),(2182686318,6196951705322118),(2436966296,571903637045894),(2420656030,73197032774397446),(2453854203,8910723465862),(2244552383,48413415178758),(2445840319,4467651052166),(1378427383,136374344811142),(2453821434,8919862854278),(2420451229,571850218537606),(2429063102,4467858697734),(2452117478,4523963843206),(306743806,6759867222131334),(2182686318,6196917068759686),(2420451224,571850218366470),(306725374,865262980474929798),(2429067199,4467859391110),(2453966845,4467592561286),(1716069119,48413414589256),(2249795310,4467581125254),(2452099063,681766755041926),(2435393414,4467581043334),(2382964455,571850216266758),(2437437342,4491200070278),(1363747230,417849323700870),(2417567630,576283964687188),(2451646432,571850352607878),(273228190,865262978674983558),(2451087343,4502216999558),(842605551,52811521901061),(2384013039,4502216334342),(2453970937,4467580404358),(2317952614,382664949432966),(2185797247,6196917068137094),(843615230,4467593904774),(2428839864,8935962666502),(2317952614,383008278381574),(2248746726,6196917067459590),(2319525496,44521459734872966),(302588390,865262978672788102),(2453854203,4467661537926),(2319996799,4467695190662),(1378427383,136752031384069),(1246306687,268315740144262),(2437359515,66005600633478),(2319978367,571864984388230),(2453161967,571851868799622),(1380471294,435441507664518),(281616830,6759867022312070),(2450034662,571851826883334),(2451646432,576301144588934),(2428839869,4467858866822),(2452117495,5326302773894),(2437470111,4479390990982),(1380504063,224335275033222),(1917133817,4467579765568),(2451646449,664174556463750),(2429063102,4469469310470),(843391992,8900262003334),(2420674462,571850218368518),(2424907686,571850216260436),(2453803002,571869816226438),(2185774718,793205386432807558),(2450860013,4502216475270),(1380472319,4467716162182),(2435393479,5601451180678),(2452957161,8900261053062),(843391992,4467581026950),(1380131322,356276670366342),(1378427366,391461042455174),(2184783471,6196924313043590),(2450860008,13333740733258),(575218302,6641085134733958),(2219386526,6196917067476742),(2452099046,571871963710086),(2437437407,4476704457350),(2387119871,4467592355334),(2453180399,4467592725126),(2319918715,83597786677894),(2227775166,48413414600454),(642327294,51883477615110),(2353604255,571850218364166),(2451777506,13351191167622),(2185793150,6196917264515718),(2435393414,4557784613510),(2449811424,571850216260426),(2152277534,793205384637022854),(2452117495,5326302675590),(2437437407,4476704555654),(2445840319,4467592888966),(1380393467,92393879700102),(840508398,4502217720454),(2249795310,48413685197830),(2419664783,571850218701446),(1380471294,435819194139909),(2319996542,426645414642310),(839459814,571850217652870),(843596798,6759867034960389),(1380472319,4467716063878),(2453966845,4467609109126),(2251892463,48413471195654),(2452150247,4467665732230),(2451777506,4467580879494),(1380001273,571850331636358),(2453821434,4467732939398),(2453966840,8901871354702),(1246306430,444615287161349),(2435393414,4468013941382),(843596798,571852019794566),(1380452862,55736512981041798),(2319996799,4467695092358),(1917357055,4467592348486),(835265471,52811461722629),(2437470111,4467669926534),(1363747230,417849321521798),(306747903,6759867021591174),(239673599,6759867020828422),(2252678904,48448044918790),(1363747230,418227008111749),(303636974,6759867022213766),(2252883710,6196917081506310)]
def phaseBuckets : Array (List ℕ) := #[[85],[24,321],[199,266],[2,190],[165,214],[],[292],[224],[70],[100],[217],[38,90,158],[71],[],[213,318],[],[354],[62,180,246],[56,182,183],[10,45,260],[],[335],[104,154],[],[],[52,255],[],[],[252],[],[168],[86,109,239,344],[39,317],[117,118,210,300],[],[163],[101],[253,273],[],[48],[36,174,238,336],[116],[94],[7,112,169],[186],[13,22],[18,113,259,350],[136,196],[98,258],[],[197],[245],[226,230],[],[58,299,352],[191,296,323,355],[],[304],[37],[4,314],[27,142],[271],[14,220,276],[],[124],[222,325],[181],[201,268],[249],[],[82],[35,74],[81,244,270,302,312,332],[187],[241,290],[84,227,283],[],[30,96,133],[68,236],[],[],[],[],[],[184,257],[121],[],[44,277],[206,233],[],[99,261],[32],[89,134,195,198],[228],[76],[175],[],[],[],[203,216,267,293],[251,264,285],[122,351],[66,151,272],[67,297,320],[173],[157],[11,87,280],[126],[64,161,234],[],[193,327,353],[110,322],[106,152,176,274],[120],[340],[29,79],[43],[114,153],[6],[207],[95],[8],[123],[141,145,231],[229],[326,328],[209],[202,237,303],[],[93,279],[47],[63,160,162],[172,291],[17,77],[],[73,75,269],[281],[],[33,192,298],[338],[204],[135,143],[],[],[],[115],[],[5,21,103,125,189],[119,256],[149,150,286],[311],[105],[],[],[212],[146],[179],[60],[57,167],[139,177,250],[],[108],[],[],[278,288],[16],[221],[309],[46,148,247],[306],[88,155],[],[19],[],[],[170,307],[346],[127,200,319],[25,41],[23,34,78],[],[],[],[137,188],[],[185],[],[1],[9,138],[59,347],[72,83],[205],[20,51,92,194],[54],[107,171,316],[],[313],[65],[341],[3,343],[248],[97,130,329],[12,31,69,102],[218,284],[324],[310],[],[],[243],[91,337],[308],[],[147,294,345],[55],[],[],[132],[215,223,240,331],[287,333],[128,219],[232],[164],[111],[],[282,295],[0],[330],[129,156,315],[80],[],[],[49],[53,61],[263,289],[211],[15,225],[],[],[],[],[349],[40,166,262],[140,208],[],[26],[],[28,235,305],[342],[339],[301],[144,334],[131],[275],[159],[42,50,242],[178,265,348],[254]]

def phaseRow (i : ℕ) := phaseDecode ((phaseCodes[i]?).getD (0,0))
def phaseHash (r : NextState) := (17*(r.z%15013)+r.k*3+r.t+
  r.v.foldl (fun h w => (h*33+w.s%1021)%65521) 0)%257
def phaseHit (r : NextState) := ((phaseBuckets[phaseHash r]?).getD []).any
  (fun i => decide (i < 356 ∧ r = phaseRow i))
noncomputable def phaseEval (r : NextState) : Bool :=
  look (lz 0) (mz 0) (pL (rt.map fun _ => 16)) 13 r.k r.t r.z r.v
noncomputable def clippedPhase (k t z : ℕ) (v : List W) : Bool :=
  if phaseHit ⟨k,t,z,v⟩ then false else phaseEval ⟨k,t,z,v⟩
lemma clippedCorrect (h : ∀ i < 356, phaseEval (phaseRow i) = false) :
    clippedPhase = look (lz 0) (mz 0) (pL (rt.map fun _ => 16)) 13 := by
  funext k t z v
  unfold clippedPhase
  split
  · rename_i hit
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hit
    have hh : i < 356 ∧ (⟨k,t,z,v⟩ : NextState) = phaseRow i := of_decide_eq_true hi
    have hv := h i hh.1
    rw [← hh.2] at hv
    exact hv.symm
  · rfl
noncomputable def phasePage (off n : ℕ) :=
  (List.range n).all fun j => !phaseEval (phaseRow (off+j))
lemma phaseFromPage {off len i : ℕ} (h : phasePage off len = true)
    (lo : off ≤ i) (hi : i < off+len) : phaseEval (phaseRow i) = false := by
  have h' := List.all_eq_true.mp h (i-off) (List.mem_range.mpr (by omega))
  rw [show off + (i-off) = i by omega] at h'
  cases e : phaseEval (phaseRow i) with
  | false => rfl
  | true => simp [e] at h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut0 : phasePage 0 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut1 : phasePage 12 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut2 : phasePage 24 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut3 : phasePage 36 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut4 : phasePage 48 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut5 : phasePage 60 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut6 : phasePage 72 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut7 : phasePage 84 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut8 : phasePage 95 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut9 : phasePage 107 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut10 : phasePage 119 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut11 : phasePage 131 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut12 : phasePage 143 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut13 : phasePage 155 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut14 : phasePage 167 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut15 : phasePage 179 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut16 : phasePage 191 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut17 : phasePage 203 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut18 : phasePage 215 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut19 : phasePage 227 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut20 : phasePage 239 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut21 : phasePage 251 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut22 : phasePage 263 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut23 : phasePage 275 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut24 : phasePage 286 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut25 : phasePage 298 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut26 : phasePage 310 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut27 : phasePage 322 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut28 : phasePage 333 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseCut29 : phasePage 345 11 = true := by decide +kernel
lemma everyPhase (i : ℕ) (hi : i < 356) : phaseEval (phaseRow i) = false := by
  by_cases b0 : i < 12
  · exact phaseFromPage phaseCut0 (by omega) (by omega)
  by_cases b1 : i < 24
  · exact phaseFromPage phaseCut1 (by omega) (by omega)
  by_cases b2 : i < 36
  · exact phaseFromPage phaseCut2 (by omega) (by omega)
  by_cases b3 : i < 48
  · exact phaseFromPage phaseCut3 (by omega) (by omega)
  by_cases b4 : i < 60
  · exact phaseFromPage phaseCut4 (by omega) (by omega)
  by_cases b5 : i < 72
  · exact phaseFromPage phaseCut5 (by omega) (by omega)
  by_cases b6 : i < 84
  · exact phaseFromPage phaseCut6 (by omega) (by omega)
  by_cases b7 : i < 95
  · exact phaseFromPage phaseCut7 (by omega) (by omega)
  by_cases b8 : i < 107
  · exact phaseFromPage phaseCut8 (by omega) (by omega)
  by_cases b9 : i < 119
  · exact phaseFromPage phaseCut9 (by omega) (by omega)
  by_cases b10 : i < 131
  · exact phaseFromPage phaseCut10 (by omega) (by omega)
  by_cases b11 : i < 143
  · exact phaseFromPage phaseCut11 (by omega) (by omega)
  by_cases b12 : i < 155
  · exact phaseFromPage phaseCut12 (by omega) (by omega)
  by_cases b13 : i < 167
  · exact phaseFromPage phaseCut13 (by omega) (by omega)
  by_cases b14 : i < 179
  · exact phaseFromPage phaseCut14 (by omega) (by omega)
  by_cases b15 : i < 191
  · exact phaseFromPage phaseCut15 (by omega) (by omega)
  by_cases b16 : i < 203
  · exact phaseFromPage phaseCut16 (by omega) (by omega)
  by_cases b17 : i < 215
  · exact phaseFromPage phaseCut17 (by omega) (by omega)
  by_cases b18 : i < 227
  · exact phaseFromPage phaseCut18 (by omega) (by omega)
  by_cases b19 : i < 239
  · exact phaseFromPage phaseCut19 (by omega) (by omega)
  by_cases b20 : i < 251
  · exact phaseFromPage phaseCut20 (by omega) (by omega)
  by_cases b21 : i < 263
  · exact phaseFromPage phaseCut21 (by omega) (by omega)
  by_cases b22 : i < 275
  · exact phaseFromPage phaseCut22 (by omega) (by omega)
  by_cases b23 : i < 286
  · exact phaseFromPage phaseCut23 (by omega) (by omega)
  by_cases b24 : i < 298
  · exact phaseFromPage phaseCut24 (by omega) (by omega)
  by_cases b25 : i < 310
  · exact phaseFromPage phaseCut25 (by omega) (by omega)
  by_cases b26 : i < 322
  · exact phaseFromPage phaseCut26 (by omega) (by omega)
  by_cases b27 : i < 333
  · exact phaseFromPage phaseCut27 (by omega) (by omega)
  by_cases b28 : i < 345
  · exact phaseFromPage phaseCut28 (by omega) (by omega)
  exact phaseFromPage phaseCut29 (by omega) (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phaseGround : nextCheck clippedPhase [] rt 0 13 3 66409312593820410 1 = false := by decide +kernel
lemma fullNextPhase : chk [] rt 0 13 3 66409312593820410 1 = false := by
  rw [next_check_same,←clippedCorrect everyPhase]
  exact phaseGround
lemma rt13_3_15 : chk [] rt 0 13 3 66409312593820410 1 = false := fullNextPhase
lemma k13t3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 3 p.1 p.2 = false := by
  refine ⟨rootPieces,pieces_cover,?_⟩
  intro p hp
  simp only [rootPieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rt13_3_0
  · exact rt13_3_1
  · exact rt13_3_2
  · exact rt13_3_3
  · exact rt13_3_4
  · exact rt13_3_5
  · exact rt13_3_6
  · exact rt13_3_7
  · exact rt13_3_8
  · exact rt13_3_9
  · exact rt13_3_10
  · exact rt13_3_11
  · exact rt13_3_12
  · exact rt13_3_13
  · exact rt13_3_14
  · exact rt13_3_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t4ok : chk [] rt 0 13 4 FF 1 = false := by decide +kernel
lemma k13t4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 4 p.1 p.2 = false := one k13t4ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t5ok : chk [] rt 0 13 5 FF 1 = false := by decide +kernel
lemma k13t5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 5 p.1 p.2 = false := one k13t5ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t6ok : chk [] rt 0 13 6 FF 1 = false := by decide +kernel
lemma k13t6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 6 p.1 p.2 = false := one k13t6ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t7ok : chk [] rt 0 13 7 FF 1 = false := by decide +kernel
lemma k13t7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 7 p.1 p.2 = false := one k13t7ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t8ok : chk [] rt 0 13 8 FF 1 = false := by decide +kernel
lemma k13t8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 8 p.1 p.2 = false := one k13t8ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t9ok : chk [] rt 0 13 9 FF 1 = false := by decide +kernel
lemma k13t9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 9 p.1 p.2 = false := one k13t9ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t10ok : chk [] rt 0 13 10 FF 1 = false := by decide +kernel
lemma k13t10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 10 p.1 p.2 = false := one k13t10ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t11ok : chk [] rt 0 13 11 FF 1 = false := by decide +kernel
lemma k13t11 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 11 p.1 p.2 = false := one k13t11ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t12ok : chk [] rt 0 13 12 FF 1 = false := by decide +kernel
lemma k13t12 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 12 p.1 p.2 = false := one k13t12ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t13ok : chk [] rt 0 13 13 FF 1 = false := by decide +kernel
lemma k13t13 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 13 p.1 p.2 = false := one k13t13ok
lemma iroot : Imp [] 0 13 := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by
  interval_cases t
  · exact k12t0
  · exact k12t1
  · exact k12t2
  · exact k12t3
  · exact k12t4
  · exact k12t5
  · exact k12t6
  · exact k12t7
  · exact k12t8
  · exact k12t9
  · exact k12t10
  · exact k12t11
  · exact k12t12)
lemma liveMaskConstant (m a : ℕ) (ha : a ∈ ({0,m} : Set ℕ)) : a &&& m = a := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> simp

lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 13 t S) : False := by
  have hmin : ∀ q < 13, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq
  have hm0 : Min Z0 (mz 0) (tz 0) 13 t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩
  have htk : t < 14 := by have := hm0.size.2; omega
  by_cases et : t = 1
  · subst t
    have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
    have h0 : tz 0 ≠ 0 := by decide +kernel
    have h1 : tz 0 ≠ mz 0 := by decide +kernel
    have hb : ∀ a ∈ S, a &&& mz 0 = a := by
      intro a ha
      rcases hS ha with ⟨w,hw,rfl⟩ | h
      · rw [Nat.and_assoc,Nat.and_self]
      · exact liveMaskConstant (mz 0) a h
    obtain ⟨hz,ho⟩ := hm0.proper hT h0 h1 hb
    apply BinarySearch.Ordered.rejectMinimum (L := 14) (Q := rt) root_p (by decide) (by decide) gi ?_ hl iroot rootPieces pieces_cover binary13pieces
    · intro a ha
      rcases hS ha with h | h
      · exact h
      · simp at h
        rcases h with rfl | rfl
        · exact (hz ha).elim
        · exact (ho ha).elim
  by_cases et2 : t = 2
  · subst t
    have hT : tz 0 &&& mz 0 = tz 0 := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
    have h0 : tz 0 ≠ 0 := by decide +kernel
    have h1 : tz 0 ≠ mz 0 := by decide +kernel
    have hb : ∀ a ∈ S, a &&& mz 0 = a := by
      intro a ha
      rcases hS ha with ⟨w,hw,rfl⟩ | h
      · rw [Nat.and_assoc,Nat.and_self]
      · exact liveMaskConstant (mz 0) a h
    obtain ⟨hz,ho⟩ := hm0.proper hT h0 h1 hb
    apply BinarySearch.Ordered.rejectMinimum (L := 14) (Q := rtTwo) root_p_two (by decide) (by decide) giTwo ?_ hl iroot rootPieces pieces_cover binary13two
    · intro a ha
      rcases hS ha with h | h
      · exact h
      · simp at h
        rcases h with rfl | rfl
        · exact (hz ha).elim
        · exact (ho ha).elim
  have hthree : 3 ≤ t := by omega
  apply imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin
  right
  interval_cases t
  · exact k13t3
  · exact k13t4
  · exact k13t5
  · exact k13t6
  · exact k13t7
  · exact k13t8
  · exact k13t9
  · exact k13t10
  · exact k13t11
  · exact k13t12
  · exact k13t13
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
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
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
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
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
def f (x : Fin 6 → Bool) : Bool := (x 0 && x 1 && x 2) || (x 1 && x 2 && x 3) || (x 0 && x 2 && x 4) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 0 && x 1 && x 5) || (x 1 && x 2 && x 5) || (x 0 && x 3 && x 5) || (x 1 && x 3 && x 4 && x 5) || (x 2 && x 3 && x 4 && x 5)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 1 0 &&& rawP.getD 2 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0 &&& rawP.getD 5 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length t S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.and, i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op false (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.or, i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op true (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        have go := ex_sol m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
        obtain ⟨k, hk, t, S1, hS1, hl1⟩ := go.live
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [Finset.insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact Or.inr ⟨t + 1, by omega, _, hsub, hlu⟩
          · exact Or.inl (hlu.sol.mono (by simp; omega) hsub)
        · exact Or.inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length t S0 := by
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276677320 * 2 ^ 32 + 3940597888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [11, 18]⟩],19⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gates, o⟩, fits, size, computes⟩ := h
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hws : witness.size = 14 := rfl
  have hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (computes y).trans (f_target y).symm
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have hge : 14 ≤ gates.length := by
      by_contra hlt
      rcases bridge_not gates o fits hnot hf with hsol | ⟨t, ht1, S0, hS0, hl0⟩
      · exact iroot (gates.length - 1) (by omega) hsol
      · by_cases hlt2 : gates.length < 13
        · exact iroot gates.length hlt2 (hl0.W hS0)
        · have heq : gates.length = 13 := by omega
          rw [heq] at hl0
          exact iroot_pos ht1 hS0 hl0
    exact ⟨witness, witness_mono, by omega, witness_eval⟩
  · refine ⟨⟨gates, o⟩, fun g hg => ?_, size, computes⟩
    obtain ⟨ho, hl⟩ := fits g hg
    change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at ho
    have hmono : g.op = GateOp.and ∨ g.op = GateOp.or := by
      rcases ho with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnot ⟨g, hg, h⟩).elim
    exact ⟨hmono, hl⟩

end sixin
end PEqualNP.Outside.L_meta_48843

theorem PEqualNP.Outside.L_meta_48843 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 3940597888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677320 * 2 ^ 32 + 3940597888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_48843.solve
