import PEqualNP.Defs

namespace Chain109270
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

end Chain109270

namespace Raw109270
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
def OK (e : Row) := decide (e.1<64 ∧ e.2<64) && target.testBit e.1 && !target.testBit e.2
def obs (dir : Bool) (j : Nat) (e : Row) : Bool :=
  if dir then (sig j).testBit e.1 && !(sig j).testBit e.2 else (sig j).testBit e.1 != (sig j).testBit e.2
def cover (dir : Bool) (b : Finset Nat) (e : Row) := ∃ i∈b,obs dir i e=true
def Feasible (dir : Bool) (fixed free : Finset Nat) (k : Nat) := ∃ unknown : Finset Nat,
  unknown ⊆ free ∧ unknown.card≤k ∧ ∀ e,OK e=true → cover dir fixed e ∨ cover dir unknown e

open Chain109270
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
    (uses : ∀ w∈S,∃ i∈fixed∪gates,w=sig i) (dir : d=true → t=0)
    (sub : gates⊆Finset.range 30) :
    Feasible d fixed (Finset.range 30) gates.card := by
  refine ⟨gates,sub,le_rfl,?_⟩
  intro e good
  obtain ⟨⟨sz,yes⟩,no⟩ := (show ((e.1<64 ∧ e.2<64) ∧ target.testBit e.1=true) ∧ target.testBit e.2=false by
    simpa only [OK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using good)
  by_contra! h
  have cold (i) (hi : i∈fixed∪gates) : obs d i e=false := by
    apply Bool.eq_false_iff.mpr
    intro on
    rcases Finset.mem_union.mp hi with a|b
    · exact h.1 ⟨i,a,on⟩
    · exact h.2 ⟨i,b,on⟩
  cases d
  · have eq := agree (i:=e.1) (j:=e.2) live (by simp only [Nat.testBit_two_pow_sub_one,sz.1,sz.2]) (fun w hw => by
      obtain ⟨i,hi,rfl⟩ := uses w hw
      simpa [obs] using cold i hi)
    rw [yes,no] at eq
    contradiction
  · have monot : Ordered S e.1 e.2 := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := uses w hw
      have hh := cold i hi
      cases cp : (sig i).testBit e.1 <;> cases cn : (sig i).testBit e.2 <;> simp_all [obs]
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

theorem R0xx0 : ¬Feasible false (insert 24 (insert 23 (insert 10 (∅ : Finset Nat)))) ((((Finset.range 30).erase 10).erase 23).erase 24) 4 := leaf [((13,12),1),((14,6),2),((21,5),1),((22,6),2),((26,24),1),((35,33),3),((35,34),2),((38,6),1),((41,33),1),((45,44),1),((53,52),2),((60,28),3),((60,56),1),((11,19),2),((21,49),1),((35,37),1),((41,49),1),((58,28),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx1 : ¬Feasible false (insert 23 (insert 10 (∅ : Finset Nat))) ((((Finset.range 30).erase 10).erase 23).erase 24) 5 := leaf [((11,3),1),((14,6),1),((22,6),1),((25,9),2),((25,17),2),((26,10),1),((35,33),1),((41,40),1),((51,50),2),((58,56),2),((60,28),3),((60,44),1),((60,52),1),((60,56),1),((35,28),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx2 : ¬Feasible false (insert 23 (insert 10 (∅ : Finset Nat))) (((Finset.range 30).erase 10).erase 23) 5 := fork 24 R0xx0 R0xx1

theorem R0xx3 : ¬Feasible false (insert 26 (insert 11 (insert 10 (∅ : Finset Nat)))) (((((Finset.range 30).erase 10).erase 23).erase 11).erase 26) 4 := leaf [((7,6),2),((11,3),2),((13,5),2),((21,5),3),((21,20),3),((25,9),2),((35,34),2),((38,6),2),((43,42),1),((51,19),2),((58,42),3),((13,37),1),((25,49),2),((26,28),5),((26,50),1),((35,37),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx4 : ¬Feasible false (insert 13 (insert 11 (insert 10 (∅ : Finset Nat)))) ((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13) 4 := leaf [((7,6),7),((11,3),4),((14,6),3),((25,9),7),((29,28),6),((35,3),13),((43,42),7),((53,37),9),((53,52),1),((58,42),3),((58,50),8),((60,28),11),((11,42),3),((26,28),9),((13,3),4),((60,50),5),((35,44),3)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx5 : ¬Feasible false (insert 0 (insert 11 (insert 10 (∅ : Finset Nat)))) (((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0) 4 := leaf [((13,12),1),((21,20),1),((26,18),1),((35,3),3),((41,9),1),((41,33),2),((53,37),2),((60,28),1),((60,52),2),((26,28),2),((26,42),1),((41,49),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx6 : ¬Feasible false (insert 17 (insert 11 (insert 10 (∅ : Finset Nat)))) ((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17) 4 := leaf [((7,6),1),((11,10),2),((25,24),1),((26,10),2),((35,3),2),((38,6),1),((41,33),1),((45,37),1),((51,50),1),((53,37),3),((60,52),3),((35,37),2),((53,19),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx7 : ¬Feasible false (insert 5 (insert 11 (insert 10 (∅ : Finset Nat)))) (((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17).erase 5) 4 := leaf [((11,3),1),((11,10),1),((21,5),4),((26,10),4),((43,42),2),((45,37),2),((51,19),4),((57,49),1),((57,56),1),((60,28),4),((21,19),1),((21,28),3),((26,28),3),((35,37),4),((35,42),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx8 : ¬Feasible false (insert 2 (insert 11 (insert 10 (∅ : Finset Nat)))) ((((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17).erase 5).erase 2) 4 := leaf [((11,10),3),((13,5),3),((21,5),4),((41,9),3),((51,19),1),((58,42),1),((58,50),5),((60,28),5),((60,52),1),((25,56),1),((26,28),3),((35,36),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx9 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) ((((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17).erase 5).erase 2) 5 := leaf [((7,6),7),((14,6),2),((21,20),1),((41,9),8),((53,37),1),((58,42),1),((60,52),6),((21,19),6),((21,52),3),((25,56),3),((35,37),2),((11,5),3),((43,37),2),((58,52),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx10 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) (((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17).erase 5) 5 := fork 2 R0xx8 R0xx9

theorem R0xx11 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0).erase 17) 5 := fork 5 R0xx7 R0xx10

theorem R0xx12 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13).erase 0) 5 := fork 17 R0xx6 R0xx11

theorem R0xx13 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 23).erase 11).erase 26).erase 13) 5 := fork 0 R0xx5 R0xx12

theorem R0xx14 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) (((((Finset.range 30).erase 10).erase 23).erase 11).erase 26) 5 := fork 13 R0xx4 R0xx13

theorem R0xx15 : ¬Feasible false (insert 11 (insert 10 (∅ : Finset Nat))) ((((Finset.range 30).erase 10).erase 23).erase 11) 5 := fork 26 R0xx3 R0xx14

theorem R0xx16 : ¬Feasible false (insert 12 (insert 10 (∅ : Finset Nat))) (((((Finset.range 30).erase 10).erase 23).erase 11).erase 12) 5 := leaf [((13,9),1),((21,20),2),((22,6),1),((25,9),1),((26,10),1),((35,33),1),((35,34),1),((41,33),2),((51,19),2),((60,28),1),((60,56),2),((25,19),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx17 : ¬Feasible false (insert 14 (insert 10 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14) 5 := leaf [((11,9),1),((13,9),1),((21,5),1),((21,17),1),((26,18),1),((38,6),1),((41,40),2),((60,28),1),((60,52),1),((35,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx18 : ¬Feasible false (insert 28 (insert 10 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14).erase 28) 5 := leaf [((7,6),1),((11,9),3),((11,10),2),((13,5),1),((13,9),16),((21,5),16),((26,18),21),((26,24),13),((41,9),7),((41,40),10),((51,49),17),((53,49),1),((58,50),1),((60,56),6),((26,42),1),((35,19),1),((41,37),5),((41,42),4)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx19 : ¬Feasible false (insert 0 (insert 10 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14).erase 28).erase 0) 5 := leaf [((13,9),1),((14,6),1),((21,17),1),((25,24),1),((26,24),1),((38,6),1),((41,9),1),((53,37),1),((58,42),1),((58,50),1),((41,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx20 : ¬Feasible false (insert 10 (∅ : Finset Nat)) ((((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14).erase 28).erase 0) 6 := leaf [((11,9),1),((13,9),1),((22,6),1),((27,19),1),((51,49),1),((51,50),1),((26,56),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx21 : ¬Feasible false (insert 10 (∅ : Finset Nat)) (((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14).erase 28) 6 := fork 0 R0xx19 R0xx20

theorem R0xx22 : ¬Feasible false (insert 10 (∅ : Finset Nat)) ((((((Finset.range 30).erase 10).erase 23).erase 11).erase 12).erase 14) 6 := fork 28 R0xx18 R0xx21

theorem R0xx23 : ¬Feasible false (insert 10 (∅ : Finset Nat)) (((((Finset.range 30).erase 10).erase 23).erase 11).erase 12) 6 := fork 14 R0xx17 R0xx22

theorem R0xx24 : ¬Feasible false (insert 10 (∅ : Finset Nat)) ((((Finset.range 30).erase 10).erase 23).erase 11) 6 := fork 12 R0xx16 R0xx23

theorem R0xx25 : ¬Feasible false (insert 10 (∅ : Finset Nat)) (((Finset.range 30).erase 10).erase 23) 6 := fork 11 R0xx15 R0xx24

theorem R0xx26 : ¬Feasible false (insert 10 (∅ : Finset Nat)) ((Finset.range 30).erase 10) 6 := fork 23 R0xx2 R0xx25

theorem R0xx27 : ¬Feasible false (insert 8 (insert 9 (insert 19 (∅ : Finset Nat)))) (((((Finset.range 30).erase 10).erase 19).erase 9).erase 8) 4 := leaf [((13,5),5),((13,9),4),((14,6),2),((21,5),1),((25,9),6),((30,28),8),((51,49),8),((53,37),2),((60,44),7),((60,52),2),((60,56),3),((11,42),8),((14,28),1),((21,52),7),((38,42),5),((41,37),1)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx28 : ¬Feasible false (insert 9 (insert 19 (∅ : Finset Nat))) (((((Finset.range 30).erase 10).erase 19).erase 9).erase 8) 5 := leaf [((11,9),7),((14,6),2),((22,6),9),((25,9),12),((30,28),14),((39,37),2),((41,9),2),((43,42),14),((46,42),2),((51,19),21),((53,37),2),((53,52),9),((60,52),12),((60,56),7),((41,37),9)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx29 : ¬Feasible false (insert 9 (insert 19 (∅ : Finset Nat))) ((((Finset.range 30).erase 10).erase 19).erase 9) 5 := fork 8 R0xx27 R0xx28

theorem R0xx30 : ¬Feasible false (insert 7 (insert 6 (insert 19 (∅ : Finset Nat)))) ((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 7) 4 := leaf [((7,5),6),((13,9),3),((14,6),6),((14,10),3),((30,28),6),((35,3),3),((41,9),3),((51,19),10),((51,49),10),((60,28),6),((60,52),3),((60,56),6),((13,28),17),((35,50),6),((38,42),6),((41,37),3)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx31 : ¬Feasible false (insert 6 (insert 19 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 7) 5 := leaf [((7,5),4),((7,6),3),((13,12),12),((14,6),8),((14,10),1),((22,6),3),((22,20),3),((38,6),4),((39,37),4),((41,9),8),((43,42),3),((51,19),3),((58,42),6),((60,44),6),((60,56),6),((26,42),3),((38,42),4)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx32 : ¬Feasible false (insert 6 (insert 19 (∅ : Finset Nat))) (((((Finset.range 30).erase 10).erase 19).erase 9).erase 6) 5 := fork 7 R0xx30 R0xx31

theorem R0xx33 : ¬Feasible false (insert 16 (insert 28 (insert 19 (∅ : Finset Nat)))) (((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 16) 4 := leaf [((7,6),1),((11,10),2),((13,9),1),((22,6),1),((25,9),2),((29,28),2),((30,28),2),((41,9),1),((60,52),2),((60,56),1),((21,37),1),((38,42),1),((23,37),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx34 : ¬Feasible false (insert 14 (insert 28 (insert 19 (∅ : Finset Nat)))) ((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 16).erase 14) 4 := leaf [((13,5),1),((13,9),1),((13,12),1),((14,12),1),((35,34),1),((38,6),1),((39,37),1),((41,9),1),((38,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx35 : ¬Feasible false (insert 28 (insert 19 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 16).erase 14) 5 := leaf [((14,6),9),((14,10),6),((21,5),14),((29,28),27),((30,28),4),((38,6),14),((41,9),3),((46,42),3),((51,49),20),((51,50),11),((60,52),6),((60,56),6),((21,37),8),((26,42),22),((38,37),4),((41,42),4)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx36 : ¬Feasible false (insert 28 (insert 19 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 16) 5 := fork 14 R0xx34 R0xx35

theorem R0xx37 : ¬Feasible false (insert 28 (insert 19 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28) 5 := fork 16 R0xx33 R0xx36

theorem R0xx38 : ¬Feasible false (insert 27 (insert 19 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27) 5 := leaf [((7,6),1),((13,9),4),((21,5),6),((25,24),5),((45,44),1),((51,49),4),((51,50),3),((53,52),2),((58,42),4),((60,28),6),((60,44),2),((60,52),2),((13,37),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx39 : ¬Feasible false (insert 0 (insert 19 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0) 5 := leaf [((14,6),4),((22,20),2),((25,24),6),((38,6),3),((41,9),3),((51,19),3),((53,37),4),((58,42),6),((60,28),3),((60,52),2),((60,56),2),((38,37),2),((21,9),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx40 : ¬Feasible false (insert 7 (insert 19 (∅ : Finset Nat))) (((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0).erase 7) 5 := leaf [((13,5),2),((13,9),2),((14,6),3),((14,10),3),((25,9),6),((29,28),9),((38,6),3),((41,9),3),((51,49),8),((51,50),8),((53,37),6),((60,28),8)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx41 : ¬Feasible false (insert 2 (insert 19 (∅ : Finset Nat))) ((((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0).erase 7).erase 2) 5 := leaf [((11,9),1),((11,10),4),((14,6),6),((25,24),2),((35,34),2),((38,6),2),((41,9),5),((51,19),1),((51,49),3),((58,42),2),((60,28),2),((60,44),6),((14,44),1),((22,52),3),((25,28),2),((35,49),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx42 : ¬Feasible false (insert 19 (∅ : Finset Nat)) ((((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0).erase 7).erase 2) 6 := leaf [((7,6),12),((11,10),2),((13,9),5),((13,12),2),((21,5),10),((43,42),7),((51,19),4),((51,49),4),((58,42),4),((58,56),2),((60,28),12),((21,28),7),((7,10),1),((23,10),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx43 : ¬Feasible false (insert 19 (∅ : Finset Nat)) (((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0).erase 7) 6 := fork 2 R0xx41 R0xx42

theorem R0xx44 : ¬Feasible false (insert 19 (∅ : Finset Nat)) ((((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27).erase 0) 6 := fork 7 R0xx40 R0xx43

theorem R0xx45 : ¬Feasible false (insert 19 (∅ : Finset Nat)) (((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28).erase 27) 6 := fork 0 R0xx39 R0xx44

theorem R0xx46 : ¬Feasible false (insert 19 (∅ : Finset Nat)) ((((((Finset.range 30).erase 10).erase 19).erase 9).erase 6).erase 28) 6 := fork 27 R0xx38 R0xx45

theorem R0xx47 : ¬Feasible false (insert 19 (∅ : Finset Nat)) (((((Finset.range 30).erase 10).erase 19).erase 9).erase 6) 6 := fork 28 R0xx37 R0xx46

theorem R0xx48 : ¬Feasible false (insert 19 (∅ : Finset Nat)) ((((Finset.range 30).erase 10).erase 19).erase 9) 6 := fork 6 R0xx32 R0xx47

theorem R0xx49 : ¬Feasible false (insert 19 (∅ : Finset Nat)) (((Finset.range 30).erase 10).erase 19) 6 := fork 9 R0xx29 R0xx48

theorem R0xx50 : ¬Feasible false (insert 23 (insert 4 (insert 22 (∅ : Finset Nat)))) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 23) 4 := leaf [((7,5),1),((14,6),1),((21,20),2),((26,10),3),((26,18),1),((26,24),2),((35,33),1),((35,34),1),((39,37),1),((53,37),3),((54,52),1),((60,52),1),((14,42),3),((21,28),1),((21,49),3),((35,42),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx51 : ¬Feasible false (insert 4 (insert 22 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 23) 5 := leaf [((7,3),7),((7,5),2),((14,10),7),((14,12),8),((21,5),1),((22,18),8),((25,9),1),((26,18),4),((41,9),4),((51,19),11),((51,49),4),((60,44),1),((60,52),8),((7,19),8),((22,19),4),((26,56),3)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx52 : ¬Feasible false (insert 4 (insert 22 (∅ : Finset Nat))) (((((Finset.range 30).erase 10).erase 19).erase 22).erase 4) 5 := fork 23 R0xx50 R0xx51

theorem R0xx53 : ¬Feasible false (insert 24 (insert 2 (insert 22 (∅ : Finset Nat)))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 24) 4 := leaf [((11,10),2),((14,6),2),((22,6),2),((22,20),2),((41,9),2),((46,44),2),((51,19),1),((51,50),1),((22,19),1),((22,50),1),((41,49),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx54 : ¬Feasible false (insert 2 (insert 22 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 24) 5 := leaf [((14,6),2),((14,10),1),((22,6),1),((25,9),1),((25,24),1),((26,10),1),((39,37),1),((41,9),1),((57,49),3),((57,56),2),((60,44),2),((25,19),2),((26,50),2),((35,28),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx55 : ¬Feasible false (insert 2 (insert 22 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2) 5 := fork 24 R0xx53 R0xx54

theorem R0xx56 : ¬Feasible false (insert 29 (insert 22 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29) 5 := leaf [((7,3),3),((11,9),2),((23,19),1),((25,17),1),((29,28),3),((43,42),2),((45,37),3),((53,37),1),((58,42),1),((58,50),1),((21,49),1),((22,28),1),((22,50),1),((41,42),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx57 : ¬Feasible false (insert 12 (insert 22 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12) 5 := leaf [((7,3),10),((7,6),8),((13,9),2),((21,5),1),((21,17),6),((23,19),2),((25,17),9),((29,28),5),((35,3),1),((41,33),10),((45,44),16),((51,49),1),((51,50),2),((53,37),12),((53,52),2),((57,49),2),((14,42),10),((21,49),1),((25,19),12),((13,50),10)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx58 : ¬Feasible false (insert 8 (insert 22 (∅ : Finset Nat))) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12).erase 8) 5 := leaf [((7,3),8),((7,6),8),((11,3),7),((11,9),7),((13,12),6),((21,17),3),((23,19),12),((25,17),13),((25,24),6),((30,28),4),((41,33),8),((53,37),8),((58,50),7),((58,56),7),((11,19),3),((15,42),6),((25,10),3),((43,49),2),((13,50),8)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx59 : ¬Feasible false (insert 0 (insert 22 (∅ : Finset Nat))) ((((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12).erase 8).erase 0) 5 := leaf [((7,3),6),((11,3),11),((23,19),17),((25,9),7),((25,17),2),((30,28),7),((41,33),9),((45,44),9),((57,56),4),((58,50),11),((58,56),3),((11,19),4),((14,42),2),((21,49),5),((38,37),1),((41,42),5),((13,33),2),((30,50),1),((13,50),9),((14,49),7)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx60 : ¬Feasible false (insert 22 (∅ : Finset Nat)) ((((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12).erase 8).erase 0) 6 := leaf [((7,3),2),((7,6),1),((11,3),2),((11,9),1),((23,19),1),((27,19),1),((29,28),1),((30,28),2),((39,37),1),((43,42),2),((51,49),1),((53,37),1),((58,50),2),((14,42),1),((15,49),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx61 : ¬Feasible false (insert 22 (∅ : Finset Nat)) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12).erase 8) 6 := fork 0 R0xx59 R0xx60

theorem R0xx62 : ¬Feasible false (insert 22 (∅ : Finset Nat)) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29).erase 12) 6 := fork 8 R0xx58 R0xx61

theorem R0xx63 : ¬Feasible false (insert 22 (∅ : Finset Nat)) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2).erase 29) 6 := fork 12 R0xx57 R0xx62

theorem R0xx64 : ¬Feasible false (insert 22 (∅ : Finset Nat)) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 4).erase 2) 6 := fork 29 R0xx56 R0xx63

theorem R0xx65 : ¬Feasible false (insert 22 (∅ : Finset Nat)) (((((Finset.range 30).erase 10).erase 19).erase 22).erase 4) 6 := fork 2 R0xx55 R0xx64

theorem R0xx66 : ¬Feasible false (insert 22 (∅ : Finset Nat)) ((((Finset.range 30).erase 10).erase 19).erase 22) 6 := fork 4 R0xx52 R0xx65

theorem R0xx67 : ¬Feasible false (insert 26 (insert 3 (insert 0 (∅ : Finset Nat)))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 3).erase 26) 4 := leaf [((13,5),3),((13,9),1),((13,12),1),((23,19),1),((25,9),3),((30,28),5),((35,3),2),((38,6),1),((53,37),2),((53,49),3),((58,42),1),((25,49),1),((26,50),1),((38,33),1),((38,49),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx68 : ¬Feasible false (insert 3 (insert 0 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 3).erase 26) 5 := leaf [((7,3),1),((14,6),1),((38,6),1),((41,9),1),((53,37),1),((53,49),1),((54,52),1),((57,49),1),((58,50),1),((60,28),1),((41,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx69 : ¬Feasible false (insert 3 (insert 0 (∅ : Finset Nat))) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 3) 5 := fork 26 R0xx67 R0xx68

theorem R0xx70 : ¬Feasible false (insert 0 (∅ : Finset Nat)) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 3) 6 := leaf [((14,12),2),((25,17),2),((25,24),2),((38,6),1),((38,34),4),((41,9),1),((51,19),1),((54,50),4),((58,50),2),((60,28),1),((7,19),2),((38,37),2),((38,50),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx71 : ¬Feasible false (insert 0 (∅ : Finset Nat)) (((((Finset.range 30).erase 10).erase 19).erase 22).erase 0) 6 := fork 3 R0xx69 R0xx70

theorem R0xx72 : ¬Feasible false (insert 16 (insert 20 (insert 27 (∅ : Finset Nat)))) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20).erase 16) 4 := leaf [((7,6),1),((14,12),2),((25,9),2),((35,34),2),((38,34),2),((45,37),2),((45,44),1),((60,28),2),((7,19),2),((26,48),1),((27,49),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx73 : ¬Feasible false (insert 2 (insert 20 (insert 27 (∅ : Finset Nat)))) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20).erase 16).erase 2) 4 := leaf [((25,9),2),((26,10),2),((26,24),4),((38,34),4),((39,37),6),((41,9),4),((43,42),4),((45,37),1),((51,49),4),((60,28),2),((26,50),8),((38,44),4),((38,50),1),((41,44),3)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx74 : ¬Feasible false (insert 20 (insert 27 (∅ : Finset Nat))) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20).erase 16).erase 2) 5 := leaf [((7,6),1),((11,9),3),((13,9),1),((29,28),1),((38,34),5),((39,37),3),((45,44),5),((51,49),1),((58,50),2),((60,28),3),((60,52),1),((7,19),4),((26,50),1),((39,49),1),((39,50),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx75 : ¬Feasible false (insert 20 (insert 27 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20).erase 16) 5 := fork 2 R0xx73 R0xx74

theorem R0xx76 : ¬Feasible false (insert 20 (insert 27 (∅ : Finset Nat))) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20) 5 := fork 16 R0xx72 R0xx75

theorem R0xx77 : ¬Feasible false (insert 27 (∅ : Finset Nat)) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 20) 6 := leaf [((22,6),1),((23,19),6),((26,10),6),((30,28),1),((39,37),3),((46,44),3),((51,49),1),((53,37),6),((53,49),6),((54,50),12),((54,52),3),((58,50),6),((60,28),6),((13,37),5),((22,19),6),((41,44),5)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx78 : ¬Feasible false (insert 27 (∅ : Finset Nat)) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27) 6 := fork 20 R0xx76 R0xx77

theorem R0xx79 : ¬Feasible false (insert 4 (insert 3 (insert 2 (∅ : Finset Nat)))) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3).erase 4) 4 := leaf [((7,5),12),((14,6),12),((22,20),2),((26,18),2),((30,28),7),((35,3),12),((38,6),9),((53,37),7),((58,42),14),((60,28),2),((7,37),2),((22,19),9),((14,3),2),((60,49),7),((35,44),2)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx80 : ¬Feasible false (insert 13 (insert 3 (insert 2 (∅ : Finset Nat)))) ((((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3).erase 4).erase 13) 4 := leaf [((11,3),1),((14,12),1),((26,10),1),((38,6),1),((51,19),1),((53,37),1),((22,19),1),((25,19),1),((41,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx81 : ¬Feasible false (insert 3 (insert 2 (∅ : Finset Nat))) ((((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3).erase 4).erase 13) 5 := leaf [((7,5),2),((25,17),2),((41,33),2),((51,19),1),((51,49),1),((11,19),1),((22,19),1),((41,44),1),((14,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx82 : ¬Feasible false (insert 3 (insert 2 (∅ : Finset Nat))) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3).erase 4) 5 := fork 13 R0xx80 R0xx81

theorem R0xx83 : ¬Feasible false (insert 3 (insert 2 (∅ : Finset Nat))) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3) 5 := fork 4 R0xx79 R0xx82

theorem R0xx84 : ¬Feasible false (insert 2 (∅ : Finset Nat)) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 3) 6 := leaf [((7,5),1),((25,24),1),((35,3),1),((38,34),1),((54,50),1),((58,50),1),((38,50),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx85 : ¬Feasible false (insert 2 (∅ : Finset Nat)) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2) 6 := fork 3 R0xx83 R0xx84

theorem R0xx86 : ¬Feasible false (insert 16 (∅ : Finset Nat)) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 16) 6 := leaf [((7,3),1),((7,5),1),((21,20),1),((27,19),1),((45,44),1),((46,42),1),((53,49),2),((58,50),1),((60,28),1),((7,19),1),((7,37),1),((38,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx87 : ¬Feasible false (insert 4 (∅ : Finset Nat)) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 16).erase 4) 6 := leaf [((14,6),1),((22,20),1),((30,28),1),((38,6),3),((38,34),4),((39,37),3),((51,19),2),((53,49),4),((58,50),2),((60,28),1),((21,52),1),((39,19),2),((7,44),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx88 : ¬Feasible false (∅ : Finset Nat) (((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 16).erase 4) 7 := leaf [((7,3),2),((7,6),1),((11,3),3),((27,19),1),((38,6),3),((38,34),1),((39,37),4),((43,42),1),((45,44),1),((51,19),1),((53,49),2),((53,52),1),((54,50),2),((58,42),1),((7,19),1),((21,52),2),((25,19),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R0xx89 : ¬Feasible false (∅ : Finset Nat) ((((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2).erase 16) 7 := fork 4 R0xx87 R0xx88

theorem R0xx90 : ¬Feasible false (∅ : Finset Nat) (((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27).erase 2) 7 := fork 16 R0xx86 R0xx89

theorem R0xx91 : ¬Feasible false (∅ : Finset Nat) ((((((Finset.range 30).erase 10).erase 19).erase 22).erase 0).erase 27) 7 := fork 2 R0xx85 R0xx90

theorem R0xx92 : ¬Feasible false (∅ : Finset Nat) (((((Finset.range 30).erase 10).erase 19).erase 22).erase 0) 7 := fork 27 R0xx78 R0xx91

theorem R0xx93 : ¬Feasible false (∅ : Finset Nat) ((((Finset.range 30).erase 10).erase 19).erase 22) 7 := fork 0 R0xx71 R0xx92

theorem R0xx94 : ¬Feasible false (∅ : Finset Nat) (((Finset.range 30).erase 10).erase 19) 7 := fork 22 R0xx66 R0xx93

theorem R0xx95 : ¬Feasible false (∅ : Finset Nat) ((Finset.range 30).erase 10) 7 := fork 19 R0xx49 R0xx94

theorem R0xx96 : ¬Feasible false (∅ : Finset Nat) (Finset.range 30) 7 := fork 10 R0xx26 R0xx95

theorem R1x0x0 : ¬Feasible false (insert 12 (insert 26 (insert 14 {30}))) ((((Finset.range 30).erase 14).erase 26).erase 12) 3 := leaf [((14,10),6),((22,18),1),((25,17),3),((38,6),4),((38,36),1),((53,37),1),((53,49),1),((60,44),4),((13,37),2),((35,49),1),((35,9),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x1 : ¬Feasible false (insert 15 (insert 26 (insert 14 {30}))) (((((Finset.range 30).erase 14).erase 26).erase 12).erase 15) 3 := leaf [((14,6),1),((14,10),1),((38,6),1),((53,49),1),((14,28),1),((25,49),1),((35,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x2 : ¬Feasible false (insert 26 (insert 14 {30})) (((((Finset.range 30).erase 14).erase 26).erase 12).erase 15) 4 := leaf [((11,3),5),((14,12),6),((25,9),6),((35,3),1),((35,33),2),((46,44),2),((51,19),2),((53,37),2),((60,56),6),((25,49),2),((35,37),1),((11,37),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x3 : ¬Feasible false (insert 26 (insert 14 {30})) ((((Finset.range 30).erase 14).erase 26).erase 12) 4 := fork 15 R1x0x1 R1x0x2

theorem R1x0x4 : ¬Feasible false (insert 26 (insert 14 {30})) (((Finset.range 30).erase 14).erase 26) 4 := fork 12 R1x0x0 R1x0x3

theorem R1x0x5 : ¬Feasible false (insert 15 (insert 17 (insert 14 {30}))) (((((Finset.range 30).erase 14).erase 26).erase 17).erase 15) 3 := leaf [((14,10),1),((25,17),1),((35,3),3),((45,37),1),((58,50),3),((60,56),2),((38,42),1),((38,52),1),((41,37),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x6 : ¬Feasible false (insert 17 (insert 14 {30})) (((((Finset.range 30).erase 14).erase 26).erase 17).erase 15) 4 := leaf [((13,9),1),((14,6),1),((14,10),1),((21,5),1),((25,9),1),((25,17),1),((35,33),2),((38,34),1),((51,19),2),((53,37),2),((53,49),1),((58,50),1),((60,52),1),((14,44),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x7 : ¬Feasible false (insert 17 (insert 14 {30})) ((((Finset.range 30).erase 14).erase 26).erase 17) 4 := fork 15 R1x0x5 R1x0x6

theorem R1x0x8 : ¬Feasible false (insert 12 (insert 13 (insert 14 {30}))) ((((((Finset.range 30).erase 14).erase 26).erase 17).erase 13).erase 12) 3 := leaf [((7,3),2),((25,9),2),((38,6),1),((41,9),1),((51,19),1),((60,28),1),((60,56),2),((21,49),2),((38,44),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x9 : ¬Feasible false (insert 13 (insert 14 {30})) ((((((Finset.range 30).erase 14).erase 26).erase 17).erase 13).erase 12) 4 := leaf [((11,3),1),((11,9),2),((14,6),1),((14,10),1),((41,9),1),((58,50),1),((60,28),2),((14,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x10 : ¬Feasible false (insert 13 (insert 14 {30})) (((((Finset.range 30).erase 14).erase 26).erase 17).erase 13) 4 := fork 12 R1x0x8 R1x0x9

theorem R1x0x11 : ¬Feasible false (insert 18 (insert 14 {30})) ((((((Finset.range 30).erase 14).erase 26).erase 17).erase 13).erase 18) 4 := leaf [((7,5),1),((35,33),1),((41,9),2),((58,50),2),((60,28),1),((38,52),1),((41,37),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x12 : ¬Feasible false (insert 14 {30}) ((((((Finset.range 30).erase 14).erase 26).erase 17).erase 13).erase 18) 5 := leaf [((11,9),2),((14,10),2),((26,18),2),((39,37),1),((41,9),2),((45,37),4),((60,28),3),((60,52),2),((60,56),1),((14,42),1),((21,49),1),((35,5),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x13 : ¬Feasible false (insert 14 {30}) (((((Finset.range 30).erase 14).erase 26).erase 17).erase 13) 5 := fork 18 R1x0x11 R1x0x12

theorem R1x0x14 : ¬Feasible false (insert 14 {30}) ((((Finset.range 30).erase 14).erase 26).erase 17) 5 := fork 13 R1x0x10 R1x0x13

theorem R1x0x15 : ¬Feasible false (insert 14 {30}) (((Finset.range 30).erase 14).erase 26) 5 := fork 17 R1x0x7 R1x0x14

theorem R1x0x16 : ¬Feasible false (insert 14 {30}) ((Finset.range 30).erase 14) 5 := fork 26 R1x0x4 R1x0x15

theorem R1x0x17 : ¬Feasible false (insert 20 (insert 16 (insert 11 {30}))) (((((Finset.range 30).erase 14).erase 11).erase 16).erase 20) 3 := leaf [((14,6),2),((14,10),3),((25,9),3),((25,17),4),((30,28),2),((45,37),1),((60,28),6),((7,19),2),((14,18),1),((11,37),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x18 : ¬Feasible false (insert 18 (insert 16 (insert 11 {30}))) ((((((Finset.range 30).erase 14).erase 11).erase 16).erase 20).erase 18) 3 := leaf [((23,19),1),((26,10),1),((26,18),1),((30,28),1),((41,9),1),((53,37),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x19 : ¬Feasible false (insert 16 (insert 11 {30})) ((((((Finset.range 30).erase 14).erase 11).erase 16).erase 20).erase 18) 4 := leaf [((13,5),4),((14,6),1),((21,5),2),((22,6),5),((22,20),2),((23,19),4),((46,42),6),((60,28),4),((60,44),7),((60,52),5),((11,19),5),((26,28),6),((41,49),1),((45,19),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x20 : ¬Feasible false (insert 16 (insert 11 {30})) (((((Finset.range 30).erase 14).erase 11).erase 16).erase 20) 4 := fork 18 R1x0x18 R1x0x19

theorem R1x0x21 : ¬Feasible false (insert 16 (insert 11 {30})) ((((Finset.range 30).erase 14).erase 11).erase 16) 4 := fork 20 R1x0x17 R1x0x20

theorem R1x0x22 : ¬Feasible false (insert 12 (insert 10 (insert 11 {30}))) ((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12) 3 := leaf [((38,6),3),((41,9),1),((41,33),2),((53,37),1),((58,42),1),((60,44),2),((21,19),1),((26,42),1),((35,19),1),((35,37),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x23 : ¬Feasible false (insert 18 (insert 10 (insert 11 {30}))) (((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12).erase 18) 3 := leaf [((22,6),1),((38,6),2),((41,9),1),((41,33),1),((51,19),1),((58,42),3),((58,50),1),((21,19),2),((21,37),1),((43,37),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x24 : ¬Feasible false (insert 20 (insert 10 (insert 11 {30}))) ((((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12).erase 18).erase 20) 3 := leaf [((14,6),2),((26,10),1),((45,37),2),((51,19),1),((60,28),2),((11,19),1),((26,50),1),((35,37),2),((26,12),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x25 : ¬Feasible false (insert 10 (insert 11 {30})) ((((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12).erase 18).erase 20) 4 := leaf [((14,6),12),((22,6),19),((25,9),2),((38,6),9),((51,19),9),((58,42),3),((58,50),8),((60,44),6),((60,52),9),((26,28),19),((26,42),2),((35,37),22),((58,28),12)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x26 : ¬Feasible false (insert 10 (insert 11 {30})) (((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12).erase 18) 4 := fork 20 R1x0x24 R1x0x25

theorem R1x0x27 : ¬Feasible false (insert 10 (insert 11 {30})) ((((((Finset.range 30).erase 14).erase 11).erase 16).erase 10).erase 12) 4 := fork 18 R1x0x23 R1x0x26

theorem R1x0x28 : ¬Feasible false (insert 10 (insert 11 {30})) (((((Finset.range 30).erase 14).erase 11).erase 16).erase 10) 4 := fork 12 R1x0x22 R1x0x27

theorem R1x0x29 : ¬Feasible false (insert 11 {30}) (((((Finset.range 30).erase 14).erase 11).erase 16).erase 10) 5 := leaf [((22,6),13),((22,18),2),((30,28),6),((38,34),4),((39,37),13),((41,9),2),((46,42),9),((51,19),11),((54,52),2),((58,42),2),((58,50),9),((60,28),2),((22,28),4),((38,44),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x30 : ¬Feasible false (insert 11 {30}) ((((Finset.range 30).erase 14).erase 11).erase 16) 5 := fork 10 R1x0x28 R1x0x29

theorem R1x0x31 : ¬Feasible false (insert 11 {30}) (((Finset.range 30).erase 14).erase 11) 5 := fork 16 R1x0x21 R1x0x30

theorem R1x0x32 : ¬Feasible false (insert 22 (insert 12 (insert 13 {30}))) ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 12).erase 22) 3 := leaf [((13,9),1),((23,19),1),((26,10),3),((41,9),1),((51,19),1),((53,37),1),((21,49),2),((25,19),1),((38,44),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x33 : ¬Feasible false (insert 16 (insert 12 (insert 13 {30}))) (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 12).erase 22).erase 16) 3 := leaf [((14,10),1),((26,10),1),((53,37),1),((60,28),1),((60,56),1),((7,19),1),((25,19),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x34 : ¬Feasible false (insert 12 (insert 13 {30})) (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 12).erase 22).erase 16) 4 := leaf [((13,9),3),((25,9),2),((35,3),12),((38,6),7),((46,42),4),((53,49),19),((58,42),13),((60,28),10),((60,56),2),((21,37),2),((25,19),2),((38,44),13),((35,9),2),((38,24),6)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x35 : ¬Feasible false (insert 12 (insert 13 {30})) ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 12).erase 22) 4 := fork 16 R1x0x33 R1x0x34

theorem R1x0x36 : ¬Feasible false (insert 12 (insert 13 {30})) (((((Finset.range 30).erase 14).erase 11).erase 13).erase 12) 4 := fork 22 R1x0x32 R1x0x35

theorem R1x0x37 : ¬Feasible false (insert 13 {30}) (((((Finset.range 30).erase 14).erase 11).erase 13).erase 12) 5 := leaf [((11,9),2),((22,6),2),((26,18),1),((46,42),2),((51,19),1),((58,50),1),((58,56),1),((26,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x38 : ¬Feasible false (insert 13 {30}) ((((Finset.range 30).erase 14).erase 11).erase 13) 5 := fork 12 R1x0x36 R1x0x37

theorem R1x0x39 : ¬Feasible false (insert 20 (insert 0 (insert 1 {30}))) (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 0).erase 20) 3 := leaf [((11,3),2),((14,10),1),((26,10),2),((38,34),1),((51,19),2),((60,28),2),((60,52),2),((7,19),1),((13,37),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x40 : ¬Feasible false (insert 0 (insert 1 {30})) (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 0).erase 20) 4 := leaf [((21,5),2),((21,17),1),((51,19),1),((53,49),1),((58,42),1),((60,52),1),((60,56),1),((22,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x41 : ¬Feasible false (insert 0 (insert 1 {30})) ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 0) 4 := fork 20 R1x0x39 R1x0x40

theorem R1x0x42 : ¬Feasible false (insert 1 {30}) ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 0) 5 := leaf [((7,5),1),((13,5),1),((21,17),2),((26,10),1),((45,37),1),((51,49),2),((58,42),1),((60,28),1),((7,37),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x43 : ¬Feasible false (insert 1 {30}) (((((Finset.range 30).erase 14).erase 11).erase 13).erase 1) 5 := fork 0 R1x0x41 R1x0x42

theorem R1x0x44 : ¬Feasible false (insert 10 {30}) ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 10) 5 := leaf [((13,5),2),((26,10),1),((26,24),1),((35,33),2),((41,9),1),((53,49),2),((58,42),1),((26,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x45 : ¬Feasible false (insert 22 {30}) (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 10).erase 22) 5 := leaf [((13,5),1),((21,17),1),((22,20),2),((26,10),2),((45,37),1),((54,52),2),((26,56),1),((22,48),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x46 : ¬Feasible false {30} (((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 10).erase 22) 6 := leaf [((22,20),2),((26,10),1),((38,34),1),((45,37),1),((53,49),1),((54,52),2),((60,56),1),((7,37),1),((22,52),1),((26,56),1),((27,37),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x0x47 : ¬Feasible false {30} ((((((Finset.range 30).erase 14).erase 11).erase 13).erase 1).erase 10) 6 := fork 22 R1x0x45 R1x0x46

theorem R1x0x48 : ¬Feasible false {30} (((((Finset.range 30).erase 14).erase 11).erase 13).erase 1) 6 := fork 10 R1x0x44 R1x0x47

theorem R1x0x49 : ¬Feasible false {30} ((((Finset.range 30).erase 14).erase 11).erase 13) 6 := fork 1 R1x0x43 R1x0x48

theorem R1x0x50 : ¬Feasible false {30} (((Finset.range 30).erase 14).erase 11) 6 := fork 13 R1x0x38 R1x0x49

theorem R1x0x51 : ¬Feasible false {30} ((Finset.range 30).erase 14) 6 := fork 11 R1x0x31 R1x0x50

theorem R1x0x52 : ¬Feasible false {30} (Finset.range 30) 6 := fork 14 R1x0x16 R1x0x51

theorem R1x1x0 : ¬Feasible false (insert 5 (insert 20 (insert 4 {31}))) ((((Finset.range 30).erase 4).erase 20).erase 5) 3 := leaf [((13,9),1),((25,9),1),((35,3),1),((60,28),1),((21,28),1),((35,42),1),((38,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x1 : ¬Feasible false (insert 20 (insert 4 {31})) ((((Finset.range 30).erase 4).erase 20).erase 5) 4 := leaf [((7,6),2),((13,9),2),((14,6),2),((25,9),2),((38,6),1),((41,9),1),((51,19),1),((51,50),2),((58,50),2),((60,28),1),((38,50),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x2 : ¬Feasible false (insert 20 (insert 4 {31})) (((Finset.range 30).erase 4).erase 20) 4 := fork 5 R1x1x0 R1x1x1

theorem R1x1x3 : ¬Feasible false (insert 2 (insert 23 (insert 4 {31}))) (((((Finset.range 30).erase 4).erase 20).erase 23).erase 2) 3 := leaf [((21,5),1),((22,6),2),((53,37),6),((58,42),3),((58,50),7),((60,28),1),((60,44),2),((60,56),8),((14,42),4),((21,37),3),((35,6),5)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x4 : ¬Feasible false (insert 5 (insert 23 (insert 4 {31}))) ((((((Finset.range 30).erase 4).erase 20).erase 23).erase 2).erase 5) 3 := leaf [((21,5),1),((22,6),1),((46,42),1),((53,49),1),((60,44),1),((21,28),1),((22,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x5 : ¬Feasible false (insert 23 (insert 4 {31})) ((((((Finset.range 30).erase 4).erase 20).erase 23).erase 2).erase 5) 4 := leaf [((21,20),1),((22,6),2),((26,18),1),((51,50),1),((60,28),1),((60,52),1),((60,56),1),((21,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x6 : ¬Feasible false (insert 23 (insert 4 {31})) (((((Finset.range 30).erase 4).erase 20).erase 23).erase 2) 4 := fork 5 R1x1x4 R1x1x5

theorem R1x1x7 : ¬Feasible false (insert 23 (insert 4 {31})) ((((Finset.range 30).erase 4).erase 20).erase 23) 4 := fork 2 R1x1x3 R1x1x6

theorem R1x1x8 : ¬Feasible false (insert 8 (insert 4 {31})) (((((Finset.range 30).erase 4).erase 20).erase 23).erase 8) 4 := leaf [((7,6),1),((13,9),1),((21,5),2),((22,18),2),((58,42),1),((60,28),1),((60,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x9 : ¬Feasible false (insert 27 (insert 4 {31})) ((((((Finset.range 30).erase 4).erase 20).erase 23).erase 8).erase 27) 4 := leaf [((7,6),2),((13,9),1),((21,5),2),((22,18),1),((41,9),2),((46,42),1),((53,37),2),((53,49),1),((58,42),2),((58,50),2),((60,56),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x10 : ¬Feasible false (insert 4 {31}) ((((((Finset.range 30).erase 4).erase 20).erase 23).erase 8).erase 27) 5 := leaf [((14,6),4),((14,10),4),((21,5),1),((21,17),4),((21,20),4),((26,10),1),((38,6),1),((41,9),5),((51,19),4),((54,50),4),((60,44),4),((21,37),3),((26,42),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x11 : ¬Feasible false (insert 4 {31}) (((((Finset.range 30).erase 4).erase 20).erase 23).erase 8) 5 := fork 27 R1x1x9 R1x1x10

theorem R1x1x12 : ¬Feasible false (insert 4 {31}) ((((Finset.range 30).erase 4).erase 20).erase 23) 5 := fork 8 R1x1x8 R1x1x11

theorem R1x1x13 : ¬Feasible false (insert 4 {31}) (((Finset.range 30).erase 4).erase 20) 5 := fork 23 R1x1x7 R1x1x12

theorem R1x1x14 : ¬Feasible false (insert 4 {31}) ((Finset.range 30).erase 4) 5 := fork 20 R1x1x2 R1x1x13

theorem R1x1x15 : ¬Feasible false (insert 3 (insert 6 (insert 2 {31}))) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 3) 3 := leaf [((11,3),1),((38,6),1),((41,9),1),((45,37),1),((58,42),1),((26,50),1),((41,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x16 : ¬Feasible false (insert 6 (insert 2 {31})) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 3) 4 := leaf [((11,10),2),((13,5),1),((22,18),1),((25,17),1),((41,9),1),((60,56),1),((38,42),1),((41,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x17 : ¬Feasible false (insert 6 (insert 2 {31})) ((((Finset.range 30).erase 4).erase 2).erase 6) 4 := fork 3 R1x1x15 R1x1x16

theorem R1x1x18 : ¬Feasible false (insert 20 (insert 3 (insert 2 {31}))) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 3).erase 20) 3 := leaf [((14,6),1),((25,9),2),((38,6),1),((41,33),3),((51,19),2),((60,28),1),((26,50),1),((41,44),2),((25,12),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x19 : ¬Feasible false (insert 8 (insert 3 (insert 2 {31}))) (((((((Finset.range 30).erase 4).erase 2).erase 6).erase 3).erase 20).erase 8) 3 := leaf [((14,6),1),((26,10),1),((53,37),1),((60,28),1),((11,19),1),((22,19),1),((25,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x20 : ¬Feasible false (insert 3 (insert 2 {31})) (((((((Finset.range 30).erase 4).erase 2).erase 6).erase 3).erase 20).erase 8) 4 := leaf [((22,6),1),((35,3),3),((38,6),2),((53,37),5),((57,49),2),((58,42),1),((58,50),2),((60,52),1),((22,19),2),((25,28),1),((41,44),4),((41,20),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x21 : ¬Feasible false (insert 3 (insert 2 {31})) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 3).erase 20) 4 := fork 8 R1x1x19 R1x1x20

theorem R1x1x22 : ¬Feasible false (insert 3 (insert 2 {31})) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 3) 4 := fork 20 R1x1x18 R1x1x21

theorem R1x1x23 : ¬Feasible false (insert 2 {31}) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 3) 5 := leaf [((11,10),2),((21,5),1),((27,19),1),((35,3),1),((38,34),1),((46,42),1),((53,37),1),((57,56),1),((60,52),1),((25,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x24 : ¬Feasible false (insert 2 {31}) ((((Finset.range 30).erase 4).erase 2).erase 6) 5 := fork 3 R1x1x22 R1x1x23

theorem R1x1x25 : ¬Feasible false (insert 2 {31}) (((Finset.range 30).erase 4).erase 2) 5 := fork 6 R1x1x17 R1x1x24

theorem R1x1x26 : ¬Feasible false (insert 7 (insert 18 (insert 6 {31}))) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 18).erase 7) 3 := leaf [((21,17),2),((26,18),2),((38,6),1),((41,9),1),((51,19),1),((60,28),1),((13,28),2),((35,50),2),((41,37),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x27 : ¬Feasible false (insert 18 (insert 6 {31})) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 18).erase 7) 4 := leaf [((7,3),1),((7,6),1),((11,10),1),((22,6),1),((25,17),1),((41,40),1),((51,19),1),((60,44),1),((13,44),1),((41,37),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x28 : ¬Feasible false (insert 18 (insert 6 {31})) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 18) 4 := fork 7 R1x1x26 R1x1x27

theorem R1x1x29 : ¬Feasible false (insert 6 {31}) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 18) 5 := leaf [((7,6),4),((13,5),14),((13,9),21),((14,6),7),((23,19),2),((27,19),5),((41,9),2),((43,42),8),((45,37),10),((45,44),16),((46,42),10),((51,19),4),((53,49),10),((60,28),11),((60,44),2),((60,52),7),((13,28),16),((15,50),13)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x30 : ¬Feasible false (insert 6 {31}) ((((Finset.range 30).erase 4).erase 2).erase 6) 5 := fork 18 R1x1x28 R1x1x29

theorem R1x1x31 : ¬Feasible false (insert 20 (insert 1 {31})) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 1).erase 20) 4 := leaf [((7,3),1),((13,9),1),((14,6),2),((25,9),1),((25,17),1),((38,6),1),((43,42),3),((51,50),1),((58,42),1),((60,28),3),((60,52),1),((7,19),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x32 : ¬Feasible false (insert 1 {31}) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 1).erase 20) 5 := leaf [((7,6),1),((11,10),3),((13,5),1),((13,9),1),((21,5),3),((23,19),1),((25,9),3),((45,37),2),((51,19),4),((51,50),2),((53,49),5),((58,42),1),((60,28),1),((60,52),2),((22,42),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x33 : ¬Feasible false (insert 1 {31}) (((((Finset.range 30).erase 4).erase 2).erase 6).erase 1) 5 := fork 20 R1x1x31 R1x1x32

theorem R1x1x34 : ¬Feasible false (insert 18 {31}) ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 1).erase 18) 5 := leaf [((21,5),1),((23,19),1),((26,10),1),((26,18),1),((29,28),2),((45,44),1),((57,56),1),((21,52),1),((25,56),1),((41,37),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x35 : ¬Feasible false {31} ((((((Finset.range 30).erase 4).erase 2).erase 6).erase 1).erase 18) 6 := leaf [((13,5),1),((13,9),2),((23,19),1),((25,9),1),((27,19),1),((29,28),3),((45,37),2),((45,44),1),((53,52),1),((57,56),1),((60,44),1),((60,56),1),((13,44),1),((21,52),1),((15,50),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x1x36 : ¬Feasible false {31} (((((Finset.range 30).erase 4).erase 2).erase 6).erase 1) 6 := fork 18 R1x1x34 R1x1x35

theorem R1x1x37 : ¬Feasible false {31} ((((Finset.range 30).erase 4).erase 2).erase 6) 6 := fork 1 R1x1x33 R1x1x36

theorem R1x1x38 : ¬Feasible false {31} (((Finset.range 30).erase 4).erase 2) 6 := fork 6 R1x1x30 R1x1x37

theorem R1x1x39 : ¬Feasible false {31} ((Finset.range 30).erase 4) 6 := fork 2 R1x1x25 R1x1x38

theorem R1x1x40 : ¬Feasible false {31} (Finset.range 30) 6 := fork 4 R1x1x14 R1x1x39

theorem R1x2x0 : ¬Feasible false (insert 15 (insert 0 (insert 4 {32}))) ((((Finset.range 30).erase 4).erase 0).erase 15) 3 := leaf [((14,6),1),((22,6),1),((30,28),2),((35,3),8),((53,52),3),((54,52),3),((58,42),4),((58,50),4),((60,28),7),((21,28),2),((21,6),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x1 : ¬Feasible false (insert 1 (insert 0 (insert 4 {32}))) (((((Finset.range 30).erase 4).erase 0).erase 15).erase 1) 3 := leaf [((26,10),3),((38,6),3),((41,9),1),((53,37),5),((58,50),2),((60,28),2),((60,52),2),((21,37),2),((38,37),4),((14,5),1),((26,17),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x2 : ¬Feasible false (insert 0 (insert 4 {32})) (((((Finset.range 30).erase 4).erase 0).erase 15).erase 1) 4 := leaf [((14,6),1),((22,20),1),((38,6),1),((38,36),1),((41,9),1),((53,37),1),((53,52),1),((60,44),1),((26,40),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x3 : ¬Feasible false (insert 0 (insert 4 {32})) ((((Finset.range 30).erase 4).erase 0).erase 15) 4 := fork 1 R1x2x1 R1x2x2

theorem R1x2x4 : ¬Feasible false (insert 0 (insert 4 {32})) (((Finset.range 30).erase 4).erase 0) 4 := fork 15 R1x2x0 R1x2x3

theorem R1x2x5 : ¬Feasible false (insert 5 (insert 25 (insert 4 {32}))) (((((Finset.range 30).erase 4).erase 0).erase 25).erase 5) 3 := leaf [((11,9),1),((25,9),1),((26,10),1),((35,33),1),((41,9),1),((51,19),1),((58,56),2),((60,28),2),((7,37),1),((21,28),2),((51,42),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x6 : ¬Feasible false (insert 25 (insert 4 {32})) (((((Finset.range 30).erase 4).erase 0).erase 25).erase 5) 4 := leaf [((7,6),6),((14,12),1),((26,10),2),((26,24),2),((35,3),2),((35,33),6),((51,50),6),((58,50),4),((21,52),2),((22,28),1),((22,52),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x7 : ¬Feasible false (insert 25 (insert 4 {32})) ((((Finset.range 30).erase 4).erase 0).erase 25) 4 := fork 5 R1x2x5 R1x2x6

theorem R1x2x8 : ¬Feasible false (insert 5 (insert 9 (insert 4 {32}))) ((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 5) 3 := leaf [((25,9),1),((26,24),1),((41,9),1),((54,52),1),((60,44),1),((35,42),1),((35,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x9 : ¬Feasible false (insert 9 (insert 4 {32})) ((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 5) 4 := leaf [((14,6),2),((21,5),5),((22,6),4),((22,20),3),((26,18),6),((35,34),7),((58,50),3),((60,52),2),((21,52),1),((35,49),5),((35,50),4),((38,44),6),((7,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x10 : ¬Feasible false (insert 9 (insert 4 {32})) (((((Finset.range 30).erase 4).erase 0).erase 25).erase 9) 4 := fork 5 R1x2x8 R1x2x9

theorem R1x2x11 : ¬Feasible false (insert 13 (insert 29 (insert 4 {32}))) (((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 13) 3 := leaf [((7,6),9),((21,20),1),((51,19),3),((53,37),2),((58,56),8),((60,28),4),((21,37),7),((26,19),1),((35,50),1),((26,40),2)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x12 : ¬Feasible false (insert 29 (insert 4 {32})) (((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 13) 4 := leaf [((7,5),2),((7,6),6),((14,6),3),((26,24),3),((39,37),11),((51,49),4),((51,50),6),((58,42),3),((60,28),10),((21,28),10),((22,52),2),((35,42),6),((26,33),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x13 : ¬Feasible false (insert 29 (insert 4 {32})) ((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29) 4 := fork 13 R1x2x11 R1x2x12

theorem R1x2x14 : ¬Feasible false (insert 5 (insert 16 (insert 4 {32}))) ((((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 16).erase 5) 3 := leaf [((11,9),1),((22,6),1),((22,20),1),((25,9),2),((26,10),1),((41,9),2),((53,37),3),((22,52),3),((26,19),1),((35,42),4),((7,28),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x15 : ¬Feasible false (insert 16 (insert 4 {32})) ((((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 16).erase 5) 4 := leaf [((7,5),2),((7,6),3),((14,6),3),((21,5),3),((21,20),2),((22,6),2),((26,18),3),((35,34),1),((41,9),1),((60,28),2),((60,52),3),((35,50),4)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x16 : ¬Feasible false (insert 16 (insert 4 {32})) (((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 16) 4 := fork 5 R1x2x14 R1x2x15

theorem R1x2x17 : ¬Feasible false (insert 4 {32}) (((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29).erase 16) 5 := leaf [((7,6),10),((21,5),9),((21,20),1),((22,6),9),((26,10),3),((30,28),2),((38,6),21),((39,37),12),((41,9),16),((46,44),2),((58,50),3),((58,56),7),((26,50),7),((35,49),12),((7,28),2),((35,56),4),((39,28),2)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x18 : ¬Feasible false (insert 4 {32}) ((((((Finset.range 30).erase 4).erase 0).erase 25).erase 9).erase 29) 5 := fork 16 R1x2x16 R1x2x17

theorem R1x2x19 : ¬Feasible false (insert 4 {32}) (((((Finset.range 30).erase 4).erase 0).erase 25).erase 9) 5 := fork 29 R1x2x13 R1x2x18

theorem R1x2x20 : ¬Feasible false (insert 4 {32}) ((((Finset.range 30).erase 4).erase 0).erase 25) 5 := fork 9 R1x2x10 R1x2x19

theorem R1x2x21 : ¬Feasible false (insert 4 {32}) (((Finset.range 30).erase 4).erase 0) 5 := fork 25 R1x2x7 R1x2x20

theorem R1x2x22 : ¬Feasible false (insert 4 {32}) ((Finset.range 30).erase 4) 5 := fork 0 R1x2x4 R1x2x21

theorem R1x2x23 : ¬Feasible false (insert 0 (insert 1 (insert 6 {32}))) (((((Finset.range 30).erase 4).erase 6).erase 1).erase 0) 3 := leaf [((13,5),1),((22,6),1),((51,19),1),((57,49),1),((60,28),1),((41,42),1),((26,9),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x24 : ¬Feasible false (insert 1 (insert 6 {32})) (((((Finset.range 30).erase 4).erase 6).erase 1).erase 0) 4 := leaf [((11,9),1),((11,10),1),((22,6),1),((25,17),1),((35,3),1),((35,33),1),((58,50),1),((60,28),1),((35,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x25 : ¬Feasible false (insert 1 (insert 6 {32})) ((((Finset.range 30).erase 4).erase 6).erase 1) 4 := fork 0 R1x2x23 R1x2x24

theorem R1x2x26 : ¬Feasible false (insert 9 (insert 8 (insert 6 {32}))) ((((((Finset.range 30).erase 4).erase 6).erase 1).erase 8).erase 9) 3 := leaf [((11,3),8),((22,6),1),((22,20),1),((39,37),3),((51,49),1),((54,52),4),((60,44),4),((13,44),6),((25,19),3),((38,44),2),((11,56),3),((13,52),1)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x27 : ¬Feasible false (insert 8 (insert 6 {32})) ((((((Finset.range 30).erase 4).erase 6).erase 1).erase 8).erase 9) 4 := leaf [((11,10),1),((13,5),1),((58,56),1),((60,28),1),((13,28),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x28 : ¬Feasible false (insert 8 (insert 6 {32})) (((((Finset.range 30).erase 4).erase 6).erase 1).erase 8) 4 := fork 9 R1x2x26 R1x2x27

theorem R1x2x29 : ¬Feasible false (insert 16 (insert 6 {32})) ((((((Finset.range 30).erase 4).erase 6).erase 1).erase 8).erase 16) 4 := leaf [((7,5),1),((11,3),1),((11,10),4),((14,6),4),((22,20),5),((26,18),4),((41,9),5),((45,37),3),((45,44),8),((60,28),1),((7,37),3),((13,28),4),((26,56),3),((35,50),4),((41,56),4)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x30 : ¬Feasible false (insert 6 {32}) ((((((Finset.range 30).erase 4).erase 6).erase 1).erase 8).erase 16) 5 := leaf [((35,33),1),((38,6),2),((38,36),1),((41,9),2),((41,40),2),((45,37),1),((45,44),2),((46,44),1),((51,19),2),((57,49),1),((58,56),3),((35,50),1),((41,56),1),((39,28),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x31 : ¬Feasible false (insert 6 {32}) (((((Finset.range 30).erase 4).erase 6).erase 1).erase 8) 5 := fork 16 R1x2x29 R1x2x30

theorem R1x2x32 : ¬Feasible false (insert 6 {32}) ((((Finset.range 30).erase 4).erase 6).erase 1) 5 := fork 8 R1x2x28 R1x2x31

theorem R1x2x33 : ¬Feasible false (insert 6 {32}) (((Finset.range 30).erase 4).erase 6) 5 := fork 1 R1x2x25 R1x2x32

theorem R1x2x34 : ¬Feasible false (insert 24 (insert 1 (insert 0 (insert 8 {32})))) (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 1).erase 24) 2 := leaf [((14,6),1),((22,6),1),((38,6),1),((41,49),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x35 : ¬Feasible false (insert 1 (insert 0 (insert 8 {32}))) (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 1).erase 24) 3 := leaf [((21,5),1),((27,19),1),((58,42),1),((60,52),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x36 : ¬Feasible false (insert 1 (insert 0 (insert 8 {32}))) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 1) 3 := fork 24 R1x2x34 R1x2x35

theorem R1x2x37 : ¬Feasible false (insert 0 (insert 8 {32})) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 1) 4 := leaf [((13,12),1),((21,5),1),((27,19),1),((54,52),1),((25,56),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x38 : ¬Feasible false (insert 0 (insert 8 {32})) (((((Finset.range 30).erase 4).erase 6).erase 8).erase 0) 4 := fork 1 R1x2x36 R1x2x37

theorem R1x2x39 : ¬Feasible false (insert 12 (insert 8 {32})) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 12) 4 := leaf [((7,6),1),((13,5),1),((21,20),1),((25,9),1),((51,49),1),((53,37),1),((11,42),1),((25,19),1),((25,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x40 : ¬Feasible false (insert 8 {32}) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 0).erase 12) 5 := leaf [((7,6),7),((11,9),113),((11,10),142),((14,6),85),((25,9),7),((27,19),163),((29,28),71),((30,28),106),((45,37),35),((51,49),142),((53,37),135),((58,50),78),((60,28),35),((11,19),7),((11,42),106),((27,50),7),((15,52),78)] 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x41 : ¬Feasible false (insert 8 {32}) (((((Finset.range 30).erase 4).erase 6).erase 8).erase 0) 5 := fork 12 R1x2x39 R1x2x40

theorem R1x2x42 : ¬Feasible false (insert 8 {32}) ((((Finset.range 30).erase 4).erase 6).erase 8) 5 := fork 0 R1x2x38 R1x2x41

theorem R1x2x43 : ¬Feasible false (insert 25 (insert 2 {32})) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 25) 4 := leaf [((22,20),2),((25,9),3),((25,24),2),((26,18),2),((39,37),2),((51,19),1),((51,50),4),((57,49),1),((58,56),2),((60,28),3),((11,19),2),((41,49),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x44 : ¬Feasible false (insert 2 {32}) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 25) 5 := leaf [((11,3),2),((13,5),1),((22,6),1),((25,9),2),((41,33),1),((43,42),1),((51,49),1),((51,50),1),((53,37),1),((57,56),1),((58,56),1),((60,28),2),((38,28),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x45 : ¬Feasible false (insert 2 {32}) (((((Finset.range 30).erase 4).erase 6).erase 8).erase 2) 5 := fork 25 R1x2x43 R1x2x44

theorem R1x2x46 : ¬Feasible false (insert 24 (insert 26 {32})) (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26).erase 24) 4 := leaf [((7,6),1),((22,20),1),((29,28),1),((51,19),1),((51,50),1),((53,37),1),((11,19),1),((13,37),1),((41,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x47 : ¬Feasible false (insert 26 {32}) (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26).erase 24) 5 := leaf [((25,9),4),((26,10),18),((27,19),25),((29,28),29),((30,28),2),((51,19),6),((51,49),2),((51,50),29),((53,37),6),((58,42),9),((60,44),2),((13,37),9),((25,49),4),((26,50),2),((41,42),2),((29,37),16)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x48 : ¬Feasible false (insert 26 {32}) ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26) 5 := fork 24 R1x2x46 R1x2x47

theorem R1x2x49 : ¬Feasible false (insert 28 {32}) (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26).erase 28) 5 := leaf [((25,9),7),((29,28),19),((38,6),3),((41,9),13),((43,42),11),((45,37),13),((45,44),4),((51,49),3),((51,50),8),((57,49),3),((58,50),11),((60,52),1),((21,37),10),((26,42),1),((38,37),2),((41,42),3),((43,19),9)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x50 : ¬Feasible false {32} (((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26).erase 28) 6 := leaf [((29,28),1),((41,9),1),((45,37),1),((45,44),2),((51,19),3),((51,50),4),((53,37),3),((57,49),2),((58,42),2),((58,56),1),((60,28),3),((11,19),1),((41,49),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x2x51 : ¬Feasible false {32} ((((((Finset.range 30).erase 4).erase 6).erase 8).erase 2).erase 26) 6 := fork 28 R1x2x49 R1x2x50

theorem R1x2x52 : ¬Feasible false {32} (((((Finset.range 30).erase 4).erase 6).erase 8).erase 2) 6 := fork 26 R1x2x48 R1x2x51

theorem R1x2x53 : ¬Feasible false {32} ((((Finset.range 30).erase 4).erase 6).erase 8) 6 := fork 2 R1x2x45 R1x2x52

theorem R1x2x54 : ¬Feasible false {32} (((Finset.range 30).erase 4).erase 6) 6 := fork 8 R1x2x42 R1x2x53

theorem R1x2x55 : ¬Feasible false {32} ((Finset.range 30).erase 4) 6 := fork 6 R1x2x33 R1x2x54

theorem R1x2x56 : ¬Feasible false {32} (Finset.range 30) 6 := fork 4 R1x2x22 R1x2x55

theorem R1x3x0 : ¬Feasible false (insert 23 (insert 1 (insert 0 {33}))) ((((Finset.range 30).erase 0).erase 1).erase 23) 3 := leaf [((22,6),5),((25,9),6),((38,34),4),((53,49),4),((58,42),1),((60,28),8),((14,42),5),((21,49),3),((38,37),4),((41,42),6),((21,50),1),((22,49),3)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x1 : ¬Feasible false (insert 10 (insert 1 (insert 0 {33}))) (((((Finset.range 30).erase 0).erase 1).erase 23).erase 10) 3 := leaf [((13,9),3),((25,9),1),((38,6),5),((41,9),5),((53,37),5),((58,42),3),((60,28),3),((60,56),3),((35,19),2),((41,42),4),((21,18),3)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x2 : ¬Feasible false (insert 2 (insert 1 (insert 0 {33}))) ((((((Finset.range 30).erase 0).erase 1).erase 23).erase 10).erase 2) 3 := leaf [((14,10),1),((21,5),4),((41,9),3),((46,42),4),((51,19),4),((60,28),1),((60,44),1),((26,42),3),((38,50),2),((22,17),3),((41,10),1),((38,17),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x3 : ¬Feasible false (insert 1 (insert 0 {33})) ((((((Finset.range 30).erase 0).erase 1).erase 23).erase 10).erase 2) 4 := leaf [((13,9),9),((14,10),6),((21,5),3),((22,6),3),((22,18),9),((38,6),1),((41,9),1),((51,19),1),((60,28),14),((7,19),6),((38,37),12)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x4 : ¬Feasible false (insert 1 (insert 0 {33})) (((((Finset.range 30).erase 0).erase 1).erase 23).erase 10) 4 := fork 2 R1x3x2 R1x3x3

theorem R1x3x5 : ¬Feasible false (insert 1 (insert 0 {33})) ((((Finset.range 30).erase 0).erase 1).erase 23) 4 := fork 10 R1x3x1 R1x3x4

theorem R1x3x6 : ¬Feasible false (insert 1 (insert 0 {33})) (((Finset.range 30).erase 0).erase 1) 4 := fork 23 R1x3x0 R1x3x5

theorem R1x3x7 : ¬Feasible false (insert 6 (insert 0 {33})) ((((Finset.range 30).erase 0).erase 1).erase 6) 4 := leaf [((13,12),1),((14,10),1),((30,28),1),((38,6),1),((41,9),1),((53,49),1),((58,56),1),((60,44),1),((41,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x8 : ¬Feasible false (insert 2 (insert 0 {33})) (((((Finset.range 30).erase 0).erase 1).erase 6).erase 2) 4 := leaf [((14,12),1),((21,5),1),((35,3),1),((46,42),1),((57,56),1),((58,42),1),((58,56),1),((60,28),1),((25,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x9 : ¬Feasible false (insert 0 {33}) (((((Finset.range 30).erase 0).erase 1).erase 6).erase 2) 5 := leaf [((7,3),1),((21,20),1),((25,9),1),((29,28),1),((41,9),1),((41,40),1),((54,50),1),((58,56),2),((60,44),1),((21,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x10 : ¬Feasible false (insert 0 {33}) ((((Finset.range 30).erase 0).erase 1).erase 6) 5 := fork 2 R1x3x8 R1x3x9

theorem R1x3x11 : ¬Feasible false (insert 0 {33}) (((Finset.range 30).erase 0).erase 1) 5 := fork 6 R1x3x7 R1x3x10

theorem R1x3x12 : ¬Feasible false (insert 0 {33}) ((Finset.range 30).erase 0) 5 := fork 1 R1x3x6 R1x3x11

theorem R1x3x13 : ¬Feasible false (insert 6 (insert 8 (insert 7 {33}))) (((((Finset.range 30).erase 0).erase 7).erase 8).erase 6) 3 := leaf [((7,5),1),((13,9),1),((38,6),1),((38,34),1),((51,49),1),((13,28),1),((26,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x14 : ¬Feasible false (insert 8 (insert 7 {33})) (((((Finset.range 30).erase 0).erase 7).erase 8).erase 6) 4 := leaf [((7,3),1),((21,5),2),((29,28),1),((46,42),1),((51,49),2),((60,28),1),((25,56),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x15 : ¬Feasible false (insert 8 (insert 7 {33})) ((((Finset.range 30).erase 0).erase 7).erase 8) 4 := fork 6 R1x3x13 R1x3x14

theorem R1x3x16 : ¬Feasible false (insert 3 (insert 2 (insert 7 {33}))) ((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 3) 3 := leaf [((30,28),1),((35,3),1),((51,49),1),((53,37),1),((60,28),1),((7,37),1),((25,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x17 : ¬Feasible false (insert 2 (insert 7 {33})) ((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 3) 4 := leaf [((25,24),1),((35,33),1),((41,9),1),((54,50),1),((35,50),1)] 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x18 : ¬Feasible false (insert 2 (insert 7 {33})) (((((Finset.range 30).erase 0).erase 7).erase 8).erase 2) 4 := fork 3 R1x3x16 R1x3x17

theorem R1x3x19 : ¬Feasible false (insert 10 (insert 7 {33})) ((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 10) 4 := leaf [((11,9),4),((29,28),12),((41,9),14),((51,19),6),((51,49),7),((51,50),8),((53,49),12),((53,52),1),((57,56),1),((60,28),2),((13,28),9),((21,19),2),((35,37),9),((35,50),14)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x20 : ¬Feasible false (insert 15 (insert 7 {33})) (((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 10).erase 15) 4 := leaf [((7,3),2),((38,6),1),((41,9),1),((46,42),2),((51,19),1),((51,49),2),((51,50),2),((53,52),2),((60,28),1),((15,28),2),((23,49),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x21 : ¬Feasible false (insert 7 {33}) (((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 10).erase 15) 5 := leaf [((7,3),1),((11,9),5),((23,19),3),((29,28),3),((35,3),1),((38,6),1),((39,37),3),((46,42),1),((53,37),1),((53,52),1),((7,37),2),((13,28),1),((35,50),3),((39,50),1)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x22 : ¬Feasible false (insert 7 {33}) ((((((Finset.range 30).erase 0).erase 7).erase 8).erase 2).erase 10) 5 := fork 15 R1x3x20 R1x3x21

theorem R1x3x23 : ¬Feasible false (insert 7 {33}) (((((Finset.range 30).erase 0).erase 7).erase 8).erase 2) 5 := fork 10 R1x3x19 R1x3x22

theorem R1x3x24 : ¬Feasible false (insert 7 {33}) ((((Finset.range 30).erase 0).erase 7).erase 8) 5 := fork 2 R1x3x18 R1x3x23

theorem R1x3x25 : ¬Feasible false (insert 7 {33}) (((Finset.range 30).erase 0).erase 7) 5 := fork 8 R1x3x15 R1x3x24

theorem R1x3x26 : ¬Feasible false (insert 14 (insert 11 (insert 2 {33}))) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 14) 3 := leaf [((11,10),2),((35,3),2),((38,34),2),((38,36),3),((41,9),2),((43,42),2),((60,28),3),((60,44),2),((38,52),1),((11,28),1),((11,44),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x27 : ¬Feasible false (insert 11 (insert 2 {33})) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 14) 4 := leaf [((11,10),2),((22,6),6),((22,20),2),((26,10),1),((35,34),3),((39,37),5),((43,42),1),((51,50),1),((54,52),1),((58,42),4),((60,28),4),((35,19),2),((27,28),2),((27,44),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x28 : ¬Feasible false (insert 11 (insert 2 {33})) (((((Finset.range 30).erase 0).erase 7).erase 2).erase 11) 4 := fork 14 R1x3x26 R1x3x27

theorem R1x3x29 : ¬Feasible false (insert 9 (insert 16 (insert 2 {33}))) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16).erase 9) 3 := leaf [((7,5),3),((22,6),2),((22,18),1),((26,10),2),((43,42),1),((51,50),1),((60,44),1),((25,56),1),((41,44),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x30 : ¬Feasible false (insert 16 (insert 2 {33})) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16).erase 9) 4 := leaf [((11,9),4),((11,10),3),((22,6),2),((25,9),2),((26,10),2),((35,34),2),((41,40),3),((58,42),2),((60,28),4),((7,37),1),((14,44),1),((22,19),6),((26,56),2),((41,44),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x31 : ¬Feasible false (insert 16 (insert 2 {33})) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16) 4 := fork 9 R1x3x29 R1x3x30

theorem R1x3x32 : ¬Feasible false (insert 15 (insert 2 {33})) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16).erase 15) 4 := leaf [((11,10),4),((35,34),10),((38,6),9),((38,34),2),((41,9),2),((51,19),8),((51,49),9),((58,42),1),((58,56),13),((60,56),6),((14,28),8),((22,19),9),((35,49),14),((41,44),2),((38,3),3)] 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x33 : ¬Feasible false (insert 2 {33}) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16).erase 15) 5 := leaf [((11,9),8),((11,10),5),((22,6),3),((25,9),3),((35,33),8),((35,34),2),((38,6),1),((51,19),2),((58,42),1),((60,44),3),((22,19),1),((41,44),2),((38,19),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x34 : ¬Feasible false (insert 2 {33}) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 11).erase 16) 5 := fork 15 R1x3x32 R1x3x33

theorem R1x3x35 : ¬Feasible false (insert 2 {33}) (((((Finset.range 30).erase 0).erase 7).erase 2).erase 11) 5 := fork 16 R1x3x31 R1x3x34

theorem R1x3x36 : ¬Feasible false (insert 2 {33}) ((((Finset.range 30).erase 0).erase 7).erase 2) 5 := fork 11 R1x3x28 R1x3x35

theorem R1x3x37 : ¬Feasible false (insert 4 (insert 20 {33})) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4) 4 := leaf [((7,6),1),((11,9),2),((14,10),1),((26,10),1),((38,6),1),((51,19),1),((53,52),1),((38,50),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x38 : ¬Feasible false (insert 20 {33}) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4) 5 := leaf [((7,3),3),((7,6),4),((29,28),1),((35,33),6),((43,42),6),((58,42),3),((60,28),1),((7,19),3),((13,44),3),((21,52),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x39 : ¬Feasible false (insert 20 {33}) (((((Finset.range 30).erase 0).erase 7).erase 2).erase 20) 5 := fork 4 R1x3x37 R1x3x38

theorem R1x3x40 : ¬Feasible false (insert 10 (insert 4 {33})) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4).erase 10) 4 := leaf [((7,6),6),((11,9),2),((22,6),2),((35,3),5),((51,50),2),((53,37),4),((53,49),6),((58,42),4),((21,37),1),((26,42),2),((35,37),1),((21,3),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x41 : ¬Feasible false (insert 4 {33}) (((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4).erase 10) 5 := leaf [((7,6),2),((11,9),1),((22,6),1),((23,19),2),((46,42),2),((51,49),1),((60,44),1),((14,28),1),((38,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x42 : ¬Feasible false (insert 4 {33}) ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4) 5 := fork 10 R1x3x40 R1x3x41

theorem R1x3x43 : ¬Feasible false {33} ((((((Finset.range 30).erase 0).erase 7).erase 2).erase 20).erase 4) 6 := leaf [((7,6),7),((13,9),3),((22,6),6),((23,19),5),((39,37),3),((43,42),3),((45,44),5),((51,49),1),((53,37),2),((53,49),3),((58,42),1),((60,28),1),((60,44),3),((60,56),1),((13,44),2),((21,52),1),((29,42),4)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x3x44 : ¬Feasible false {33} (((((Finset.range 30).erase 0).erase 7).erase 2).erase 20) 6 := fork 4 R1x3x42 R1x3x43

theorem R1x3x45 : ¬Feasible false {33} ((((Finset.range 30).erase 0).erase 7).erase 2) 6 := fork 20 R1x3x39 R1x3x44

theorem R1x3x46 : ¬Feasible false {33} (((Finset.range 30).erase 0).erase 7) 6 := fork 2 R1x3x36 R1x3x45

theorem R1x3x47 : ¬Feasible false {33} ((Finset.range 30).erase 0) 6 := fork 7 R1x3x25 R1x3x46

theorem R1x3x48 : ¬Feasible false {33} (Finset.range 30) 6 := fork 0 R1x3x12 R1x3x47

theorem R1x5x0 : ¬Feasible false (insert 1 (insert 21 (insert 0 {35}))) ((((Finset.range 30).erase 0).erase 21).erase 1) 3 := leaf [((11,3),1),((22,6),1),((53,37),1),((53,49),1),((54,50),1),((60,52),4),((7,19),1),((41,42),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x1 : ¬Feasible false (insert 21 (insert 0 {35})) ((((Finset.range 30).erase 0).erase 21).erase 1) 4 := leaf [((21,20),4),((26,24),1),((41,33),3),((41,40),1),((46,44),2),((54,52),1),((58,56),1),((60,44),2),((60,56),2),((38,50),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x2 : ¬Feasible false (insert 21 (insert 0 {35})) (((Finset.range 30).erase 0).erase 21) 4 := fork 1 R1x5x0 R1x5x1

theorem R1x5x3 : ¬Feasible false (insert 7 (insert 1 (insert 0 {35}))) (((((Finset.range 30).erase 0).erase 21).erase 1).erase 7) 3 := leaf [((13,9),2),((25,9),1),((53,37),1),((54,50),1),((57,49),1),((38,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x4 : ¬Feasible false (insert 2 (insert 1 (insert 0 {35}))) ((((((Finset.range 30).erase 0).erase 21).erase 1).erase 7).erase 2) 3 := leaf [((26,10),2),((41,33),1),((46,42),2),((53,37),1),((41,49),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x5 : ¬Feasible false (insert 1 (insert 0 {35})) ((((((Finset.range 30).erase 0).erase 21).erase 1).erase 7).erase 2) 4 := leaf [((11,3),1),((13,9),2),((22,6),1),((25,9),1),((38,34),1),((58,42),1),((38,37),1),((53,42),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x6 : ¬Feasible false (insert 1 (insert 0 {35})) (((((Finset.range 30).erase 0).erase 21).erase 1).erase 7) 4 := fork 2 R1x5x4 R1x5x5

theorem R1x5x7 : ¬Feasible false (insert 1 (insert 0 {35})) ((((Finset.range 30).erase 0).erase 21).erase 1) 4 := fork 7 R1x5x3 R1x5x6

theorem R1x5x8 : ¬Feasible false (insert 14 (insert 0 {35})) (((((Finset.range 30).erase 0).erase 21).erase 1).erase 14) 4 := leaf [((13,9),1),((14,12),1),((21,20),1),((25,9),1),((26,18),1),((41,33),1),((41,40),1),((60,56),1),((38,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x9 : ¬Feasible false (insert 2 (insert 0 {35})) ((((((Finset.range 30).erase 0).erase 21).erase 1).erase 14).erase 2) 4 := leaf [((13,5),1),((14,12),1),((21,5),7),((22,6),3),((25,24),4),((26,24),8),((46,42),2),((54,52),8),((57,49),2),((58,42),8),((58,50),1),((26,28),1),((41,50),3)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x10 : ¬Feasible false (insert 0 {35}) ((((((Finset.range 30).erase 0).erase 21).erase 1).erase 14).erase 2) 5 := leaf [((11,3),2),((13,9),3),((21,20),2),((22,6),2),((38,34),1),((38,36),3),((41,33),1),((53,49),1),((53,52),3),((54,52),1),((58,42),3),((58,56),1),((26,28),2),((41,56),2)] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x11 : ¬Feasible false (insert 0 {35}) (((((Finset.range 30).erase 0).erase 21).erase 1).erase 14) 5 := fork 2 R1x5x9 R1x5x10

theorem R1x5x12 : ¬Feasible false (insert 0 {35}) ((((Finset.range 30).erase 0).erase 21).erase 1) 5 := fork 14 R1x5x8 R1x5x11

theorem R1x5x13 : ¬Feasible false (insert 0 {35}) (((Finset.range 30).erase 0).erase 21) 5 := fork 1 R1x5x7 R1x5x12

theorem R1x5x14 : ¬Feasible false (insert 0 {35}) ((Finset.range 30).erase 0) 5 := fork 21 R1x5x2 R1x5x13

theorem R1x5x15 : ¬Feasible false (insert 4 (insert 2 (insert 5 {35}))) (((((Finset.range 30).erase 0).erase 5).erase 2).erase 4) 3 := leaf [((22,18),3),((22,20),1),((25,9),3),((26,10),2),((26,24),3),((35,33),2),((53,37),1),((26,19),1),((35,42),2),((35,49),1),((38,52),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x16 : ¬Feasible false (insert 2 (insert 5 {35})) (((((Finset.range 30).erase 0).erase 5).erase 2).erase 4) 4 := leaf [((11,9),1),((14,10),1),((22,6),1),((25,9),1),((25,17),1),((30,28),1),((41,33),1),((43,42),1),((25,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x17 : ¬Feasible false (insert 2 (insert 5 {35})) ((((Finset.range 30).erase 0).erase 5).erase 2) 4 := fork 4 R1x5x15 R1x5x16

theorem R1x5x18 : ¬Feasible false (insert 6 (insert 4 (insert 5 {35}))) ((((((Finset.range 30).erase 0).erase 5).erase 2).erase 4).erase 6) 3 := leaf [((7,5),11),((13,9),11),((22,6),4),((46,44),2),((51,49),2),((53,49),2),((54,50),2),((58,42),2),((60,44),1),((21,19),1),((26,28),3),((35,42),8),((26,3),2),((60,37),1)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x19 : ¬Feasible false (insert 14 (insert 4 (insert 5 {35}))) (((((((Finset.range 30).erase 0).erase 5).erase 2).erase 4).erase 6).erase 14) 3 := leaf [((11,9),1),((13,9),1),((22,18),1),((25,9),1),((21,28),1),((35,42),1),((38,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x20 : ¬Feasible false (insert 4 (insert 5 {35})) (((((((Finset.range 30).erase 0).erase 5).erase 2).erase 4).erase 6).erase 14) 4 := leaf [((13,9),1),((14,10),1),((21,5),2),((22,6),1),((22,20),1),((30,28),1),((51,49),2),((58,42),1),((26,19),2),((51,44),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x21 : ¬Feasible false (insert 4 (insert 5 {35})) ((((((Finset.range 30).erase 0).erase 5).erase 2).erase 4).erase 6) 4 := fork 14 R1x5x19 R1x5x20

theorem R1x5x22 : ¬Feasible false (insert 4 (insert 5 {35})) (((((Finset.range 30).erase 0).erase 5).erase 2).erase 4) 4 := fork 6 R1x5x18 R1x5x21

theorem R1x5x23 : ¬Feasible false (insert 5 {35}) (((((Finset.range 30).erase 0).erase 5).erase 2).erase 4) 5 := leaf [((11,3),1),((11,9),2),((13,5),2),((14,10),2),((21,5),1),((23,19),2),((27,19),1),((29,28),3),((43,42),2),((51,49),2),((58,42),2),((13,28),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x24 : ¬Feasible false (insert 5 {35}) ((((Finset.range 30).erase 0).erase 5).erase 2) 5 := fork 4 R1x5x22 R1x5x23

theorem R1x5x25 : ¬Feasible false (insert 5 {35}) (((Finset.range 30).erase 0).erase 5) 5 := fork 2 R1x5x17 R1x5x24

theorem R1x5x26 : ¬Feasible false (insert 6 (insert 2 (insert 3 {35}))) ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 2).erase 6) 3 := leaf [((7,5),2),((22,6),5),((26,18),12),((30,28),3),((35,33),5),((38,36),2),((45,37),5),((60,44),2),((22,28),1),((38,44),1),((41,44),8),((22,3),3),((22,9),2)] 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x27 : ¬Feasible false (insert 12 (insert 2 (insert 3 {35}))) (((((((Finset.range 30).erase 0).erase 5).erase 3).erase 2).erase 6).erase 12) 3 := leaf [((22,6),2),((25,9),2),((35,33),1),((41,33),1),((54,52),1),((60,52),1),((22,19),2),((25,19),1),((38,44),1),((41,44),2)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x28 : ¬Feasible false (insert 2 (insert 3 {35})) (((((((Finset.range 30).erase 0).erase 5).erase 3).erase 2).erase 6).erase 12) 4 := leaf [((11,9),2),((14,6),2),((26,10),1),((54,52),1),((58,50),1),((22,19),1),((43,52),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x29 : ¬Feasible false (insert 2 (insert 3 {35})) ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 2).erase 6) 4 := fork 12 R1x5x27 R1x5x28

theorem R1x5x30 : ¬Feasible false (insert 2 (insert 3 {35})) (((((Finset.range 30).erase 0).erase 5).erase 3).erase 2) 4 := fork 6 R1x5x26 R1x5x29

theorem R1x5x31 : ¬Feasible false (insert 3 {35}) (((((Finset.range 30).erase 0).erase 5).erase 3).erase 2) 5 := leaf [((7,3),1),((7,6),2),((13,9),1),((14,6),2),((23,19),1),((26,18),1),((39,37),1),((51,49),2),((53,37),1),((53,52),2),((58,42),1),((13,28),1)] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x32 : ¬Feasible false (insert 3 {35}) ((((Finset.range 30).erase 0).erase 5).erase 3) 5 := fork 2 R1x5x30 R1x5x31

theorem R1x5x33 : ¬Feasible false (insert 13 (insert 12 {35})) ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 13) 4 := leaf [((7,6),2),((21,5),2),((21,17),1),((21,20),2),((22,18),1),((25,9),1),((25,24),1),((35,34),4),((46,42),3),((60,56),1),((13,28),1),((25,19),4),((35,50),2),((38,44),2)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x34 : ¬Feasible false (insert 12 {35}) ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 13) 5 := leaf [((7,5),3),((7,6),1),((13,5),2),((21,5),1),((21,20),5),((22,18),2),((22,20),1),((25,17),2),((35,33),2),((35,34),5),((41,33),2),((51,49),4),((60,52),4),((35,50),1)] 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x35 : ¬Feasible false (insert 12 {35}) (((((Finset.range 30).erase 0).erase 5).erase 3).erase 12) 5 := fork 13 R1x5x33 R1x5x34

theorem R1x5x36 : ¬Feasible false (insert 7 {35}) ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 7) 5 := leaf [((11,9),14),((14,6),19),((29,28),2),((30,28),1),((39,37),5),((46,42),6),((46,44),1),((51,49),17),((51,50),29),((54,50),6),((58,50),21),((13,28),10),((26,28),6),((35,50),2),((38,42),10),((11,18),3),((11,20),9)] 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x37 : ¬Feasible false (insert 10 {35}) (((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 7).erase 10) 5 := leaf [((7,6),4),((14,6),2),((22,6),1),((25,9),1),((35,34),4),((53,37),1),((57,49),2),((58,56),3),((60,56),1),((41,49),2),((60,42),1)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x38 : ¬Feasible false {35} (((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 7).erase 10) 6 := leaf [((7,6),4),((11,9),1),((14,6),1),((14,10),1),((22,18),2),((26,18),2),((30,28),2),((35,34),4),((39,37),1),((46,44),1),((51,49),1),((60,52),1),((60,56),1),((38,42),3)] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R1x5x39 : ¬Feasible false {35} ((((((Finset.range 30).erase 0).erase 5).erase 3).erase 12).erase 7) 6 := fork 10 R1x5x37 R1x5x38

theorem R1x5x40 : ¬Feasible false {35} (((((Finset.range 30).erase 0).erase 5).erase 3).erase 12) 6 := fork 7 R1x5x36 R1x5x39

theorem R1x5x41 : ¬Feasible false {35} ((((Finset.range 30).erase 0).erase 5).erase 3) 6 := fork 12 R1x5x35 R1x5x40

theorem R1x5x42 : ¬Feasible false {35} (((Finset.range 30).erase 0).erase 5) 6 := fork 3 R1x5x32 R1x5x41

theorem R1x5x43 : ¬Feasible false {35} ((Finset.range 30).erase 0) 6 := fork 5 R1x5x25 R1x5x42

theorem R1x5x44 : ¬Feasible false {35} (Finset.range 30) 6 := fork 0 R1x5x14 R1x5x43

theorem R2x01x0 : ¬Feasible true {30,31} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,49),1),((21,52),1),((26,50),1),((26,56),1),((35,19),2),((22,6),1),((25,9),1),((60,28),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x02x0 : ¬Feasible true {30,32} (Finset.range 30) 5 := leaf [((7,19),1),((11,19),1),((13,37),1),((14,42),1),((21,37),1),((21,52),1),((26,42),1),((26,56),1),((35,49),1),((35,50),1),((38,6),1),((41,9),1),((60,28),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x03x0 : ¬Feasible true {30,33} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((35,19),1),((38,6),1),((41,9),1),((60,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x04x0 : ¬Feasible true {30,34} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((35,3),2),((60,28),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x05x0 : ¬Feasible true {30,35} (Finset.range 30) 5 := leaf [((7,19),4),((11,19),3),((21,28),1),((22,28),1),((25,28),1),((26,28),1),((35,19),1),((35,49),4),((35,50),3),((38,42),1),((41,42),1),((13,9),2),((14,6),2),((21,5),3),((26,10),4),((53,37),1),((60,28),4),((60,44),1),((60,52),2),((60,56),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x12x0 : ¬Feasible true {31,32} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((35,19),1),((38,6),1),((41,9),1),((60,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x13x0 : ¬Feasible true {31,33} (Finset.range 30) 5 := leaf [((7,19),1),((11,19),1),((13,37),1),((14,42),1),((21,37),1),((21,52),1),((26,42),1),((26,56),1),((35,49),1),((35,50),1),((38,6),1),((41,9),1),((60,28),1),((60,44),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x14x0 : ¬Feasible true {31,34} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((38,6),1),((41,9),1),((51,19),1),((60,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x15x0 : ¬Feasible true {31,35} (Finset.range 30) 5 := leaf [((7,19),4),((11,19),3),((21,28),2),((22,28),1),((25,28),1),((26,28),1),((35,19),1),((35,49),3),((35,50),4),((38,37),1),((41,37),1),((41,44),1),((13,9),1),((14,6),2),((25,9),1),((26,10),5),((41,9),1),((53,37),2),((60,28),4),((60,44),1),((60,56),3)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x23x0 : ¬Feasible true {32,33} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((35,19),2),((60,28),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x24x0 : ¬Feasible true {32,34} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((38,6),1),((41,9),1),((51,19),1),((60,28),1)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x25x0 : ¬Feasible true {32,35} (Finset.range 30) 5 := leaf [((7,19),2),((11,19),3),((13,28),1),((14,28),1),((21,28),2),((22,28),1),((35,19),2),((35,49),3),((35,50),3),((38,44),1),((41,42),1),((41,49),1),((13,9),1),((14,6),2),((22,6),4),((25,9),4),((53,37),1),((58,42),2),((60,28),4),((60,52),1),((60,56),2)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x34x0 : ¬Feasible true {33,34} (Finset.range 30) 5 := leaf [((7,37),1),((11,42),1),((13,37),1),((14,42),1),((21,37),1),((21,49),1),((21,52),1),((26,42),1),((26,50),1),((26,56),1),((35,3),2),((60,28),2)] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x35x0 : ¬Feasible true {33,35} (Finset.range 30) 5 := leaf [((7,19),7),((11,19),1),((13,28),2),((14,28),1),((25,28),2),((26,28),3),((35,19),3),((35,49),5),((35,50),5),((38,37),2),((41,42),1),((41,44),1),((41,49),2),((14,6),4),((21,5),1),((25,9),2),((26,10),8),((53,37),5),((60,28),6),((60,56),5)] 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem R2x45x0 : ¬Feasible true {34,35} (Finset.range 30) 5 := leaf [((21,19),2),((22,28),2),((25,28),4),((26,19),3),((35,37),1),((38,37),2),((38,42),2),((38,44),2),((41,37),2),((41,42),2),((7,6),1),((13,9),2),((14,6),4),((21,5),1),((26,10),3),((41,9),3),((51,49),2),((51,50),2),((53,49),2),((60,28),3),((60,44),1),((60,56),1)] 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniqueSig : ∀ i j : Fin 36, sig i=sig j → i=j := by decide +kernel

theorem firstLayerCost {k t front : Nat} {S fixed gates : Finset Nat} {d : Bool}
    (mn : Min Z0 (2^64-1) target k t S)
    (layer : S=(fixed∪gates).image sig)
    (frontPaid : S.card ≤ front)
    (fixedRaw : ∀ i∈fixed, 30 ≤ i ∧ i < 36) (sub : gates⊆Finset.range 30)
    (dir : d=true → t=0)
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
    exact excl (downBudget (liveFront mn.1 uses dir sub) (by omega))
  have sz := mn.size.1
  omega

theorem bankCost0x {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=((∅ : Finset Nat)∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R0xx96

theorem bankCost1x0 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R1x0x52

theorem bankCost1x1 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({31}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R1x1x40

theorem bankCost1x2 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({32}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R1x2x56

theorem bankCost1x3 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({33}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R1x3x48

theorem bankCost1x5 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : false=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R1x5x44

theorem bankCost2x01 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30,31}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x01x0

theorem bankCost2x02 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30,32}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x02x0

theorem bankCost2x03 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30,33}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x03x0

theorem bankCost2x04 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30,34}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x04x0

theorem bankCost2x05 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({30,35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x05x0

theorem bankCost2x12 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({31,32}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x12x0

theorem bankCost2x13 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({31,33}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x13x0

theorem bankCost2x14 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({31,34}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x14x0

theorem bankCost2x15 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({31,35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x15x0

theorem bankCost2x23 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({32,33}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x23x0

theorem bankCost2x24 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({32,34}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x24x0

theorem bankCost2x25 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({32,35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x25x0

theorem bankCost2x34 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({33,34}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x34x0

theorem bankCost2x35 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({33,35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x35x0

theorem bankCost2x45 {k t front : Nat} {S gates : Finset Nat}
    (mn : Min Z0 (2^64-1) target k t S) (layer : S=({34,35}∪gates).image sig)
    (pay : S.card≤front) (sub : gates⊆Finset.range 30) (dir : true=true → t=0) :
    15+t ≤ front+k := firstLayerCost mn layer pay (by decide +kernel) sub dir R2x45x0

end Raw109270
