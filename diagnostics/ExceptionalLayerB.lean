import PEqualNP.Defs

namespace Chain109270Four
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

def Ordered (S : Finset ℕ) (i j : Nat) := ∀ w∈S, w.testBit i=true → w.testBit j=true

theorem orderedBi {a b d U i j} (h : Ordered (insert a (insert b U)) i j) :
    Ordered (insert (op d a b) U) i j := by
  intro w wm
  rcases Finset.mem_insert.mp wm with rfl|wm
  · have aa := h a (by simp)
    have bb := h b (by simp)
    cases d
    · simp only [op_bit,Bool.cond_false,Bool.and_eq_true]
      exact fun q => ⟨aa q.1,bb q.2⟩
    · simp only [op_bit,Bool.cond_true,Bool.or_eq_true]
      exact fun q => q.imp aa bb
  · exact h w (by simp [wm])

theorem zeroRise {k t S m T i j} (live : Live R m T k t S) (ht : t=0) (order : Ordered S i j) :
    T.testBit i=true → T.testBit j=true := by
  induction live with
  | stop => exact order T (by simp)
  | un _ _ => omega
  | bi _ _ _ ih => exact ih ht (orderedBi order)

theorem oneRise {k t S m T i j l q} (live : Live R m T k t S) (ht : t≤1)
    (mj : m.testBit j=true) (ml : m.testBit l=true)
    (ab : Ordered S i j) (bc : Ordered S j l) (cd : Ordered S l q) :
    (T.testBit i=true → T.testBit j=true) ∨ (T.testBit l=true → T.testBit q=true) := by
  induction live with
  | stop => exact Or.inl (ab T (by simp))
  | bi _ _ _ ih => exact ih ht (orderedBi ab) (orderedBi bc) (orderedBi cd)
  | @un k t a U tail ih =>
    have zero : t=0 := by omega
    cases aj : a.testBit j with
    | false =>
      apply Or.inl
      apply zeroRise tail zero
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp [Nat.testBit_xor,mj,aj]
      · exact ab w (by simp [hw])
    | true =>
      apply Or.inr
      have al := bc a (by simp) aj
      apply zeroRise tail zero
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp [Nat.testBit_xor,ml,al]
      · exact cd w (by simp [hw])

theorem rejectTwoDrops {k t S m T i j l q} (live : Live R m T k t S) (ht : t≤1)
    (mj : m.testBit j=true) (ml : m.testBit l=true)
    (ab : Ordered S i j) (bc : Ordered S j l) (cd : Ordered S l q)
    (a : T.testBit i=true) (b : T.testBit j=false)
    (c : T.testBit l=true) (d : T.testBit q=false) : False := by
  rcases oneRise live ht mj ml ab bc cd with h|h
  · have bad := h a
    rw [b] at bad
    contradiction
  · have bad := h c
    rw [d] at bad
    contradiction

end Chain109270Four

namespace Raw109270Four
def target : Nat := 18368189228952643712
def rawWords : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def sig (j : Nat) : Nat :=
  if j<30 then
    let ab := pairs.getD (j/2) (0,0)
    let a := rawWords.getD ab.1 0
    let b := rawWords.getD ab.2 0
    if j%2=0 then a &&& b else a ||| b
  else (rawWords.getD (j-30) 0) ^^^ (2^64-1)

abbrev Row := Nat × Nat
abbrev Weights := List (Row × Nat)
def OK (e : Row) := if e.1≥64 then decide (e.1=64 ∧ (e.2=37 ∨ e.2=42)) else decide (e.1<64 ∧ e.2<64) && target.testBit e.1 && !target.testBit e.2
def obs (dir : Bool) (j : Nat) (e : Row) : Bool :=
  if e.1≥64 then !(decide (((sig j).testBit 21=true → (sig j).testBit 5=true) ∧ ((sig j).testBit 5=true → (sig j).testBit 38=true) ∧ ((sig j).testBit 38=true → (sig j).testBit e.2=true)))
  else if dir then (sig j).testBit e.1 && !(sig j).testBit e.2 else (sig j).testBit e.1 != (sig j).testBit e.2
def cover (dir : Bool) (b : Finset Nat) (e : Row) := ∃ i∈b,obs dir i e=true
def Feasible (dir : Bool) (fixed free : Finset Nat) (k : Nat) := ∃ unknown : Finset Nat,
  unknown ⊆ free ∧ unknown.card≤k ∧ ∀ e,OK e=true → cover dir fixed e ∨ cover dir unknown e

open Chain109270Four
theorem agree {R : Nat → Nat} {m T k t : Nat} {S : Finset Nat} {i j : Nat}
    (live : Live R m T k t S)
    (mode : m.testBit i=m.testBit j) (all : ∀ w∈S,w.testBit i=w.testBit j) :
    T.testBit i=T.testBit j := by
  induction live with
  | stop => exact all T (by simp)
  | @un k t a U _ ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simp only [Nat.testBit_xor,all a (by simp),mode]
    · exact all w (by simp [hw])
  | @bi k t d a b U _ _ _ ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simp only [op_bit,all a (by simp),all b (by simp)]
    · exact all w (by simp [hw])

theorem liveFront {k t : Nat} {S fixed gates : Finset Nat} {d : Bool}
    (live : Live Z0 (2^64-1) target k t S)
    (uses : ∀ w∈S,∃ i∈fixed∪gates,w=sig i) (limited : t≤1) (dir : d=true → t=0)
    (sub : gates⊆Finset.range 30) :
    Feasible d fixed (Finset.range 30) gates.card := by
  refine ⟨gates,sub,le_rfl,?_⟩
  intro e good
  by_contra! h
  have cold (i) (hi : i∈fixed∪gates) : obs d i e=false := by
    apply Bool.eq_false_iff.mpr
    intro on
    rcases Finset.mem_union.mp hi with a|b
    · exact h.1 ⟨i,a,on⟩
    · exact h.2 ⟨i,b,on⟩
  by_cases wide : e.1≥64
  · have legal : e.1=64 ∧ (e.2=37 ∨ e.2=42) := by simpa [OK,wide] using good
    have chain (w) (hw : w∈S) :
        (w.testBit 21=true → w.testBit 5=true) ∧ (w.testBit 5=true → w.testBit 38=true) ∧
        (w.testBit 38=true → w.testBit e.2=true) := by
      obtain ⟨j,hj,rfl⟩ := uses w hw
      simpa [obs,wide] using cold j hj
    have last : target.testBit e.2=false := by
      rcases legal.2 with he | he <;> rw [he] <;> decide
    exact rejectTwoDrops live limited (by decide : (2^64-1 : Nat).testBit 5=true)
      (by decide : (2^64-1 : Nat).testBit 38=true)
      (fun w hw => (chain w hw).1) (fun w hw => (chain w hw).2.1) (fun w hw => (chain w hw).2.2)
      (by decide) (by decide) (by decide) last
  ·
    obtain ⟨⟨sz,yes⟩,no⟩ := (show ((e.1<64 ∧ e.2<64) ∧ target.testBit e.1=true) ∧ target.testBit e.2=false by
      simpa only [OK,if_neg wide,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using good)
    cases d
    · have eq := agree (i:=e.1) (j:=e.2) live (by simp only [Nat.testBit_two_pow_sub_one,sz.1,sz.2]) (fun w hw => by
        obtain ⟨i,hi,rfl⟩ := uses w hw
        simpa [obs,wide] using cold i hi)
      rw [yes,no] at eq
      contradiction
    · have monot : Ordered S e.1 e.2 := by
        intro w hw
        obtain ⟨i,hi,rfl⟩ := uses w hw
        have hh : ((sig i).testBit e.1 && !(sig i).testBit e.2) = false := by
          simpa only [obs, if_neg wide, if_true] using cold i hi
        intro cp
        cases cn : (sig i).testBit e.2
        · simp [cp, cn] at hh
        · rfl
      have eq := zeroRise live (dir rfl) monot yes
      rw [no] at eq
      contradiction

theorem downBudget {d fixed free k K} (h : Feasible d fixed free k) (sz : k≤K) :
    Feasible d fixed free K := by
  obtain ⟨S,sub,card,total⟩ := h
  exact ⟨S,sub,card.trans sz,total⟩

def col (d : Bool) (i : Nat) (ws : Weights) : Nat := (ws.map fun ew => if obs d i ew.1 then ew.2 else 0).sum
def mass (ws : Weights) : Nat := (ws.map Prod.snd).sum
def rowOK (d : Bool) (fixed : Finset Nat) (ws : Weights) :=
  ws.all (fun ew => OK ew.1 && decide (∀ i∈fixed,obs d i ew.1=false))
def colOK (d : Bool) (free : Finset Nat) (ws : Weights) (den : Nat) :=
  decide (∀ i∈free,col d i ws≤den)

theorem lowerSum (d : Bool) (S : Finset Nat) (ws : Weights) (hit : ∀ ew∈ws,cover d S ew.1) :
    mass ws ≤ ∑ j ∈ S, col d j ws := by
  induction ws with
  | nil => simp [mass,col]
  | cons w tail ih =>
    obtain ⟨i,ins,oi⟩ := hit w (by simp)
    have one : w.2 ≤ ∑ j ∈ S, (if obs d j w.1 then w.2 else 0) := by
      have hh := Finset.single_le_sum (f:=fun j => if obs d j w.1 then w.2 else 0)
        (fun j (_ : j∈S) => Nat.zero_le _) ins
      simpa only [oi,ite_true] using hh
    have old := ih (fun ew h => hit ew (List.mem_cons_of_mem _ h))
    simp only [mass,List.map_cons,List.sum_cons] at one old ⊢
    change w.2 + (List.map Prod.snd tail).sum ≤
      ∑ j ∈ S, ((if obs d j w.1 then w.2 else 0) + col d j tail)
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add one old

theorem leaf {d fixed free k} (ws : Weights) (den : Nat) (a : rowOK d fixed ws=true)
    (b : colOK d free ws den=true) (c : k*den < mass ws) : ¬Feasible d fixed free k := by
  rintro ⟨S,sub,sz,good⟩
  have hits (ew) (h : ew∈ws) : cover d S ew.1 := by
    have hh := List.all_eq_true.mp a ew h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨ok,none⟩ := hh
    rcases good _ ok with prev|fine
    · obtain ⟨i,mi,v⟩ := prev
      have vv := none i mi
      simp [v] at vv
    · exact fine
  have per (i) (mi : i∈S) : col d i ws≤den :=
    (of_decide_eq_true b) i (sub mi)
  have whole : (∑ i ∈ S,col d i ws) ≤ S.card*den := by
    simpa using (Finset.sum_le_sum per)
  exact (Nat.not_lt_of_ge ((lowerSum d S ws hits).trans (whole.trans (Nat.mul_le_mul_right den sz)))) c

theorem fork {d fixed free k} (g : Nat)
    (left : ¬Feasible d (insert g fixed) (free.erase g) (k-1))
    (right : ¬Feasible d fixed (free.erase g) k) : ¬Feasible d fixed free k := by
  rintro ⟨S,inc,sz,total⟩
  by_cases used : g∈S
  · apply left
    refine ⟨S.erase g,fun j h => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,inc (Finset.mem_erase.mp h).2⟩,?_,?_⟩
    · rw [Finset.card_erase_of_mem used]
      omega
    · intro e ok
      rcases total e ok with ⟨j,h,v⟩|⟨j,h,v⟩
      · exact Or.inl ⟨j,Finset.mem_insert_of_mem h,v⟩
      · by_cases eq : j=g
        · exact Or.inl ⟨j,Finset.mem_insert.mpr (Or.inl eq),v⟩
        · exact Or.inr ⟨j,Finset.mem_erase.mpr ⟨eq,h⟩,v⟩
  · apply right
    exact ⟨S,fun j h => Finset.mem_erase.mpr ⟨fun eq => used (eq ▸ h),inc h⟩,sz,total⟩

theorem R1x4x0 : ¬Feasible false (insert 1 (insert 26 (insert 0 {34}))) ((((Finset.range 30).erase 0).erase 26).erase 1) 3 := leaf [((13,5),2),((14,10),3),((21,17),4),((26,18),3),((38,6),3),((13,37),3),((38,37),2),((41,42),3),((22,17),1),((64,42),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x1 : ¬Feasible false (insert 26 (insert 0 {34})) ((((Finset.range 30).erase 0).erase 26).erase 1) 4 := leaf [((13,12),1),((21,20),1),((26,18),1),((30,28),1),((51,19),1),((54,52),1),((60,56),2),((25,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x2 : ¬Feasible false (insert 26 (insert 0 {34})) (((Finset.range 30).erase 0).erase 26) 4 := fork 1 R1x4x0 R1x4x1

theorem R1x4x3 : ¬Feasible false (insert 1 (insert 4 (insert 0 {34}))) (((((Finset.range 30).erase 0).erase 26).erase 4).erase 1) 3 := leaf [((13,9),3),((14,6),6),((41,9),8),((53,49),5),((60,28),3),((14,42),2),((22,50),4),((38,42),3),((58,49),2),((64,37),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x4 : ¬Feasible false (insert 4 (insert 0 {34})) (((((Finset.range 30).erase 0).erase 26).erase 4).erase 1) 4 := leaf [((22,18),1),((38,36),1),((41,9),1),((53,52),1),((58,50),1),((58,56),1),((60,28),1),((60,56),1),((21,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x5 : ¬Feasible false (insert 4 (insert 0 {34})) ((((Finset.range 30).erase 0).erase 26).erase 4) 4 := fork 1 R1x4x3 R1x4x4

theorem R1x4x6 : ¬Feasible false (insert 12 (insert 0 {34})) (((((Finset.range 30).erase 0).erase 26).erase 4).erase 12) 4 := leaf [((13,9),18),((25,24),28),((35,3),25),((41,9),5),((45,37),11),((51,19),14),((57,49),49),((57,56),4),((60,28),34),((60,52),1),((14,42),1),((21,49),14),((22,28),9),((38,44),21),((64,37),1),((64,42),29)] 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x7 : ¬Feasible false (insert 19 (insert 0 {34})) ((((((Finset.range 30).erase 0).erase 26).erase 4).erase 12).erase 19) 4 := leaf [((13,9),2),((14,10),2),((14,12),3),((26,24),2),((29,28),6),((38,6),4),((41,9),6),((45,37),3),((51,19),1),((60,28),1),((60,52),5),((26,56),1),((38,42),5),((41,37),2),((41,42),5),((64,37),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x8 : ¬Feasible false (insert 0 {34}) ((((((Finset.range 30).erase 0).erase 26).erase 4).erase 12).erase 19) 5 := leaf [((23,19),2),((41,33),2),((41,40),1),((58,50),2),((58,56),1),((60,28),2),((41,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x9 : ¬Feasible false (insert 0 {34}) (((((Finset.range 30).erase 0).erase 26).erase 4).erase 12) 5 := fork 19 R1x4x7 R1x4x8

theorem R1x4x10 : ¬Feasible false (insert 0 {34}) ((((Finset.range 30).erase 0).erase 26).erase 4) 5 := fork 12 R1x4x6 R1x4x9

theorem R1x4x11 : ¬Feasible false (insert 0 {34}) (((Finset.range 30).erase 0).erase 26) 5 := fork 4 R1x4x5 R1x4x10

theorem R1x4x12 : ¬Feasible false (insert 0 {34}) ((Finset.range 30).erase 0) 5 := fork 26 R1x4x2 R1x4x11

theorem R1x4x13 : ¬Feasible false (insert 2 (insert 27 (insert 10 {34}))) (((((Finset.range 30).erase 0).erase 10).erase 27).erase 2) 3 := leaf [((11,9),3),((11,10),2),((35,33),3),((41,9),3),((45,37),5),((51,50),4),((60,56),1),((26,50),4),((51,28),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x14 : ¬Feasible false (insert 27 (insert 10 {34})) (((((Finset.range 30).erase 0).erase 10).erase 27).erase 2) 4 := leaf [((7,6),3),((11,9),1),((11,10),1),((13,9),2),((29,28),1),((41,9),2),((43,42),1),((45,37),2),((45,44),1),((51,50),2),((53,49),1),((58,50),1),((58,56),2),((60,28),1),((26,28),2),((35,37),4)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x15 : ¬Feasible false (insert 27 (insert 10 {34})) ((((Finset.range 30).erase 0).erase 10).erase 27) 4 := fork 2 R1x4x13 R1x4x14

theorem R1x4x16 : ¬Feasible false (insert 9 (insert 19 (insert 10 {34}))) ((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 9) 3 := leaf [((13,9),2),((35,3),2),((35,34),5),((41,9),4),((45,37),6),((45,44),3),((51,49),8),((60,56),5),((11,42),4),((21,52),10),((26,28),1)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x17 : ¬Feasible false (insert 19 (insert 10 {34})) ((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 9) 4 := leaf [((7,6),2),((11,9),2),((11,10),2),((13,5),2),((38,6),3),((41,9),1),((51,19),1),((51,50),2),((60,28),1),((21,28),2),((26,56),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x18 : ¬Feasible false (insert 19 (insert 10 {34})) (((((Finset.range 30).erase 0).erase 10).erase 27).erase 19) 4 := fork 9 R1x4x16 R1x4x17

theorem R1x4x19 : ¬Feasible false (insert 4 (insert 8 (insert 10 {34}))) (((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8).erase 4) 3 := leaf [((11,9),1),((14,6),1),((21,17),1),((38,6),2),((60,52),1),((21,19),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x20 : ¬Feasible false (insert 8 (insert 10 {34})) (((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8).erase 4) 4 := leaf [((7,6),1),((11,3),2),((11,10),2),((13,5),2),((13,9),1),((27,19),1),((35,33),2),((38,6),1),((58,50),1),((11,42),1),((21,52),2),((25,19),1),((25,56),1),((60,19),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x21 : ¬Feasible false (insert 8 (insert 10 {34})) ((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8) 4 := fork 4 R1x4x19 R1x4x20

theorem R1x4x22 : ¬Feasible false (insert 2 (insert 10 {34})) (((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8).erase 2) 4 := leaf [((11,9),2),((25,17),1),((35,34),2),((38,6),1),((45,37),1),((51,19),1),((60,19),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x23 : ¬Feasible false (insert 10 {34}) (((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8).erase 2) 5 := leaf [((13,5),1),((27,19),1),((35,3),2),((35,34),1),((53,49),1),((53,52),1),((60,28),1),((21,28),1),((21,49),1),((35,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x24 : ¬Feasible false (insert 10 {34}) ((((((Finset.range 30).erase 0).erase 10).erase 27).erase 19).erase 8) 5 := fork 2 R1x4x22 R1x4x23

theorem R1x4x25 : ¬Feasible false (insert 10 {34}) (((((Finset.range 30).erase 0).erase 10).erase 27).erase 19) 5 := fork 8 R1x4x21 R1x4x24

theorem R1x4x26 : ¬Feasible false (insert 10 {34}) ((((Finset.range 30).erase 0).erase 10).erase 27) 5 := fork 19 R1x4x18 R1x4x25

theorem R1x4x27 : ¬Feasible false (insert 10 {34}) (((Finset.range 30).erase 0).erase 10) 5 := fork 27 R1x4x15 R1x4x26

theorem R1x4x28 : ¬Feasible false (insert 2 (insert 19 (insert 3 {34}))) ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 2) 3 := leaf [((11,9),2),((45,37),1),((46,44),1),((51,19),2),((54,52),1),((60,28),2),((60,52),1),((7,37),1),((25,28),1),((41,44),1),((11,6),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x29 : ¬Feasible false (insert 19 (insert 3 {34})) ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 2) 4 := leaf [((7,5),3),((7,6),6),((11,9),2),((13,9),8),((14,6),7),((29,28),1),((30,28),3),((35,3),7),((39,37),7),((45,44),6),((53,52),1),((60,28),7),((41,37),5),((15,44),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x30 : ¬Feasible false (insert 19 (insert 3 {34})) (((((Finset.range 30).erase 0).erase 10).erase 3).erase 19) 4 := fork 2 R1x4x28 R1x4x29

theorem R1x4x31 : ¬Feasible false (insert 2 (insert 13 (insert 3 {34}))) (((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 13).erase 2) 3 := leaf [((11,3),1),((11,9),1),((38,6),1),((41,9),1),((22,19),1),((38,44),1),((41,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x32 : ¬Feasible false (insert 13 (insert 3 {34})) (((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 13).erase 2) 4 := leaf [((7,3),8),((7,6),4),((11,3),5),((11,9),1),((45,44),3),((46,44),1),((53,49),4),((53,52),1),((58,50),1),((60,28),4),((21,49),3),((38,44),2),((39,44),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x33 : ¬Feasible false (insert 13 (insert 3 {34})) ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 13) 4 := fork 2 R1x4x31 R1x4x32

theorem R1x4x34 : ¬Feasible false (insert 3 {34}) ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 19).erase 13) 5 := leaf [((7,3),2),((7,5),1),((22,20),3),((26,18),2),((38,6),1),((39,37),3),((41,33),3),((53,49),2),((60,52),1),((22,19),1),((41,44),1),((14,3),1),((30,49),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x35 : ¬Feasible false (insert 3 {34}) (((((Finset.range 30).erase 0).erase 10).erase 3).erase 19) 5 := fork 13 R1x4x33 R1x4x34

theorem R1x4x36 : ¬Feasible false (insert 3 {34}) ((((Finset.range 30).erase 0).erase 10).erase 3) 5 := fork 19 R1x4x30 R1x4x35

theorem R1x4x37 : ¬Feasible false (insert 18 {34}) (((((Finset.range 30).erase 0).erase 10).erase 3).erase 18) 5 := leaf [((7,5),3),((11,10),4),((23,19),2),((30,28),1),((35,3),2),((38,34),2),((46,44),1),((51,49),1),((51,50),2),((38,42),2),((23,56),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x38 : ¬Feasible false (insert 4 {34}) ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 18).erase 4) 5 := leaf [((7,5),1),((14,10),2),((35,34),2),((46,44),1),((51,49),1),((54,50),1),((60,28),1),((26,19),1),((23,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x39 : ¬Feasible false {34} ((((((Finset.range 30).erase 0).erase 10).erase 3).erase 18).erase 4) 6 := leaf [((7,5),6),((11,3),6),((11,10),9),((14,10),11),((22,18),5),((29,28),3),((38,6),2),((43,42),3),((45,37),10),((46,42),1),((46,44),10),((51,50),13),((60,28),2),((60,56),11),((22,28),3),((25,19),5),((15,42),4)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x4x40 : ¬Feasible false {34} (((((Finset.range 30).erase 0).erase 10).erase 3).erase 18) 6 := fork 4 R1x4x38 R1x4x39

theorem R1x4x41 : ¬Feasible false {34} ((((Finset.range 30).erase 0).erase 10).erase 3) 6 := fork 18 R1x4x37 R1x4x40

theorem R1x4x42 : ¬Feasible false {34} (((Finset.range 30).erase 0).erase 10) 6 := fork 3 R1x4x36 R1x4x41

theorem R1x4x43 : ¬Feasible false {34} ((Finset.range 30).erase 0) 6 := fork 10 R1x4x27 R1x4x42

theorem R1x4x44 : ¬Feasible false {34} (Finset.range 30) 6 := fork 0 R1x4x12 R1x4x43

theorem uniqueSig : ∀ i j : Fin 36, sig i=sig j → i=j := by decide +kernel

theorem firstLayerCost {k t front : Nat} {S fixed gates : Finset Nat} {d : Bool}
    (mn : Min Z0 (2^64-1) target k t S)
    (layer : S=(fixed∪gates).image sig)
    (frontPaid : S.card ≤ front)
    (fixedRaw : ∀ i∈fixed, 30 ≤ i ∧ i < 36) (sub : gates⊆Finset.range 30)
    (limited : t≤1) (dir : d=true → t=0)
    (excl : ¬ Feasible d fixed (Finset.range 30) (7-fixed.card)) :
    15+t ≤ front+k := by
  have haz (i) (hi : i∈fixed∪gates) : i < 36 := by
    rcases Finset.mem_union.mp hi with a|b
    · exact (fixedRaw _ a).2
    · have h := Finset.mem_range.mp (sub b)
      omega
  have inj : Set.InjOn sig ((fixed∪gates : Finset Nat) : Set Nat) := by
    intro a ha b hb eq
    exact congrArg Fin.val (uniqueSig ⟨a,haz a ha⟩ ⟨b,haz b hb⟩ eq)
  have dis : Disjoint fixed gates := Finset.disjoint_left.mpr fun i h1 h2 => by
    have low := (fixedRaw _ h1).1
    have high := Finset.mem_range.mp (sub h2)
    omega
  have card : S.card=fixed.card+gates.card := by
    rw [layer,Finset.card_image_of_injOn inj,Finset.card_union_of_disjoint dis]
  have uses : ∀ w∈S,∃ i∈fixed∪gates,w=sig i := by
    intro w h
    rw [layer] at h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    exact ⟨i,hi,eq.symm⟩
  have cost : 8≤S.card := by
    by_contra! h
    exact excl (downBudget (liveFront mn.1 uses limited dir sub) (by omega))
  have sz := mn.size.1
  omega


theorem bankCost1x4 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({34}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (limited : t≤1) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub limited
      (by simp : false=true → t=0) R1x4x44

end Raw109270Four
