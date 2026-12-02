import PEqualNP.Defs

namespace Chain96905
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

end Chain96905

namespace Raw96905
def target : Nat := 4276808928 * 2^32 + 4008241280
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

def col (d : Bool) (i : Nat) (ws : Weights) : Nat := (ws.map fun ew => if obs d i ew.1 then ew.2 else 0).sum
def mass (ws : Weights) : Nat := (ws.map Prod.snd).sum
def rowOK (d : Bool) (fixed : Finset Nat) (ws : Weights) :=
  ws.all (fun ew => OK ew.1 && !(fixed.toList.any fun i => obs d i ew.1))
def colOK (d : Bool) (free : Finset Nat) (ws : Weights) (den : Nat) :=
  free.toList.all (fun i => decide (col d i ws≤den))


open Chain96905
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
  · have eq := agree live (by simp [Nat.testBit_two_pow_sub_one,sz.1,sz.2]) (fun w hw => by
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

end Raw96905
