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

end Chain96905

namespace Chain96905.Trees
variable {R : Nat → Nat}
inductive Form where
  | leaf (w : Nat)
  | neg (v : Form)
  | bin (d : Bool) (x y : Form)
def Form.eval (m : Nat) : Form → Nat
  | .leaf w => w
  | .neg v => v.eval m ^^^ m
  | .bin d x y => op d (x.eval m) (y.eval m)
def Form.leaves : Form → Finset Nat
  | .leaf w => {w}
  | .neg v => v.leaves
  | .bin _ x y => x.leaves∪y.leaves
def Form.ReadOnce : Form → Prop
  | .leaf _ => True
  | .neg v => v.ReadOnce
  | .bin _ x y => x.ReadOnce ∧ y.ReadOnce ∧ Disjoint x.leaves y.leaves
structure Forest (m : Nat) (A S : Finset Nat) (f : Nat → Form) : Prop where
  eval : ∀ w∈S,(f w).eval m=w
  leaves : ∀ w∈S,(f w).leaves⊆A
  unique : ∀ w∈S,(f w).ReadOnce
  pair : ∀ a∈S,∀ b∈S,a≠b → Disjoint (f a).leaves (f b).leaves

lemma step {m A S U v} {f : Nat→Form} (h : Forest m A S f) (sub : U⊆S) (fresh : v∉U) (e : Form)
    (eval : e.eval m=v) (leaves : e.leaves⊆A) (once : e.ReadOnce)
    (sep : ∀ w∈U,Disjoint e.leaves (f w).leaves) :
    Forest m A (insert v U) (fun w=>if w=v then e else f w) := by
  have ne {w} (hw : w∈U) : w≠v := fun eq => fresh (eq ▸ hw)
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simpa using eval
    · simpa [ne hw] using h.eval w (sub hw)
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simpa using leaves
    · simpa [ne hw] using h.leaves w (sub hw)
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · simpa using once
    · simpa [ne hw] using h.unique w (sub hw)
  · intro a ha b hb ab
    by_cases av : a=v
    · subst a
      have bv : b≠v := Ne.symm ab
      have bu : b∈U := (Finset.mem_insert.mp hb).resolve_left bv
      simpa [bv] using sep b bu
    · have au : a∈U := (Finset.mem_insert.mp ha).resolve_left av
      by_cases bv : b=v
      · subst b
        simpa [av] using (sep a au).symm
      · have bu : b∈U := (Finset.mem_insert.mp hb).resolve_left bv
        simpa [av,bv] using h.pair a (sub au) b (sub bu) ab

/-- A minimal continuation at the binary leaf threshold is a physical read-once
formula in its live words. This also accounts for arbitrary intermediate NOTs. -/
theorem realize {m T k t : Nat} {S A : Finset Nat} (mn : Min R m T k t S)
    (tight : k+1≤S.card+t) (f : Nat→Form) (bank : Forest m A S f) :
    ∃ e : Form,e.eval m=T ∧ e.leaves⊆A ∧ e.ReadOnce := by
  obtain ⟨hl,hm⟩:=mn
  induction hl generalizing f with
  | stop => exact ⟨f T,bank.eval T (by simp),bank.leaves T (by simp),bank.unique T (by simp)⟩
  | @un k t a U tail ih =>
    have st : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U,rfl,rfl⟩
    have nn:=st.min tail hm
    have fresh : a ^^^ m ∉ U := fun w => st.fresh tail hm (sub_C _ _ (by simp [w]))
    have sz:=nn.size.1
    rw [Finset.card_insert_of_notMem fresh] at sz
    have na : a∉U := by intro ha; rw [Finset.insert_eq_of_mem ha] at tight; omega
    have ca:=Finset.card_insert_le a U
    have ha : a∈insert a U := by simp
    refine ih (by rw [Finset.card_insert_of_notMem fresh]; omega) (fun w => if w = a ^^^ m then Form.neg (f a) else f w) ?_ nn.2
    apply step bank (Finset.subset_insert _ _) fresh (.neg (f a))
    · simp [Form.eval,bank.eval a ha]
    · exact bank.leaves a ha
    · exact bank.unique a ha
    · intro w hw; exact bank.pair a ha w (Finset.mem_insert_of_mem hw) (fun eq=>na (eq ▸ hw))
  | @bi k t d a b U hab hal tail ih =>
    have st : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab,U,rfl,rfl,hal⟩
    have nn:=st.min tail hm
    have fresh : op d a b ∉ U := fun w => st.fresh tail hm (sub_C _ _ (by simp [w]))
    have sz:=nn.size.1
    rw [Finset.card_insert_of_notMem fresh] at sz
    have ca:=Finset.card_insert_le a (insert b U)
    have cb:=Finset.card_insert_le b U
    have na : a∉U := by
      intro ha
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at tight
      omega
    have nb : b∉U := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at tight ca
      omega
    have ha : a∈insert a (insert b U) := by simp
    have hb : b∈insert a (insert b U) := by simp
    have su : U⊆insert a (insert b U) := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    refine ih (by rw [Finset.card_insert_of_notMem fresh]; omega) (fun w => if w = op d a b then Form.bin d (f a) (f b) else f w) ?_ nn.2
    apply step bank su fresh (.bin d (f a) (f b))
    · simp only [Form.eval,bank.eval a ha,bank.eval b hb]
    · exact Finset.union_subset (bank.leaves _ ha) (bank.leaves _ hb)
    · exact ⟨bank.unique _ ha,bank.unique _ hb,bank.pair _ ha _ hb hab⟩
    · intro w hw
      exact Finset.disjoint_union_left.mpr ⟨bank.pair a ha w (su hw) (fun eq=>na (eq ▸ hw)),
        bank.pair b hb w (su hw) (fun eq=>nb (eq ▸ hw))⟩

theorem readOnce {m T k t : Nat} {S : Finset Nat} (mn : Min R m T k t S) (tight : k+1≤S.card+t) :
    ∃ e : Form,e.eval m=T ∧ e.leaves⊆S ∧ e.ReadOnce := by
  apply realize mn tight Form.leaf
  constructor
  · intro w _; rfl
  · intro w hw; exact Finset.singleton_subset_iff.mpr hw
  · intro w _; trivial
  · intro a _ b _ ne; simpa [Form.leaves] using ne
end Chain96905.Trees
namespace Chain96905.Trees
variable {R : Nat → Nat}
def join (d a b : Bool) := bif d then a || b else a && b
def bit (m : Nat) (e : Form) (p : Nat) := (e.eval m).testBit p
lemma bin_bit (m : Nat) (l r : Form) (d : Bool) (p : Nat) : bit m (.bin d l r) p=join d (bit m l p) (bit m r p) := by
  simp only [bit,Form.eval,op_bit,join]
lemma same {m : Nat} {e : Form} {p n : Nat} (mask : m.testBit p=m.testBit n)
    (eq : ∀ w∈e.leaves,w.testBit p=w.testBit n) : bit m e p=bit m e n := by
  induction e with
  | leaf w => exact eq w (by simp [Form.leaves])
  | neg v ih =>
    have h:=ih eq
    simpa only [bit,Form.eval,Nat.testBit_xor,mask,show (v.eval m).testBit p=(v.eval m).testBit n from h]
  | bin d l r il ir =>
    rw [bin_bit,bin_bit,il (fun w h=>eq w (Finset.mem_union_left _ h)),ir (fun w h=>eq w (Finset.mem_union_right _ h))]
lemma opposite : ∀ a : Bool,(!a)≠a := by decide
lemma impossible_cross : ∀ d a b a' b' : Bool, join d a b=d → join d a' b=(!d) → join d a b'=(!d) → False := by decide
lemma transfer_left : ∀ d o a b a' : Bool,join d a b=o → join d a' b=(!o) → a=o ∧ a'=(!o) := by decide
lemma transfer_right : ∀ d o a b b' : Bool,join d a b=o → join d a b'=(!o) → b=o ∧ b'=(!o) := by decide

/-- The selected forced positive/negative input pairs connect the coordinate set
A via shared positive rows, and separately via shared negative rows. -/
def Knotted (A : Finset Nat) (E : Nat → Nat → Nat → Prop) :=
  ∀ B : Finset Nat, (∃ i∈A,i∈B) → (∃ j∈A,j∉B) →
    (∃ i∈A,i∈B ∧ ∃ j∈A,j∉B ∧ ∃ p n v,E i p n ∧ E j p v) ∧
    (∃ i∈A,i∈B ∧ ∃ j∈A,j∉B ∧ ∃ p n v,E i p n ∧ E j v n)

theorem no_tree {m : Nat} {S A : Finset Nat} (E : Nat → Nat → Nat → Prop)
    (many : 2≤A.card) (has : ∀ i∈A,∃ p n,E i p n) (conn : Knotted A E)
    (mask : ∀ i∈A,∀ p n,E i p n → m.testBit p=true ∧ m.testBit n=true)
    (only : ∀ i∈A,∀ p n,E i p n → ∀ w∈S,w≠i → w.testBit p=w.testBit n)
    (e : Form) (o : Bool) (sub : e.leaves⊆S) (once : e.ReadOnce)
    (hit : ∀ i∈A,∀ p n,E i p n → bit m e p=o ∧ bit m e n=(!o)) : False := by
  classical
  have stable (w : Form) (subw : w.leaves⊆S) {i p n} (hi : i∈A) (h : E i p n) (absent : i∉w.leaves) : bit m w p=bit m w n := by
    have ok := mask i hi p n h
    apply same (ok.1.trans ok.2.symm)
    intro u hu
    exact only i hi p n h u (subw hu) (fun eq=>absent (eq ▸ hu))
  induction e generalizing o with
  | leaf w =>
    have other : ∃ i∈A,i≠w := by
      by_contra! h
      have le : A⊆{w} := fun i hi=>Finset.mem_singleton.mpr (h i hi)
      have cc:=Finset.card_le_card le
      simp only [Finset.card_singleton] at cc
      omega
    obtain ⟨i,hi,ne⟩:=other
    obtain ⟨p,n,h⟩:=has i hi
    have sw:=stable (.leaf w) sub hi h (by simpa [Form.leaves] using ne)
    exact opposite o ((hit i hi p n h).2.symm.trans (sw.symm.trans (hit i hi p n h).1))
  | neg v ih =>
    apply ih (!o) sub once
    intro i hi p n h
    have ok:=mask i hi p n h
    have val:=hit i hi p n h
    simp only [bit,Form.eval,Nat.testBit_xor,ok.1,ok.2,Bool.xor_true] at val ⊢
    cases o <;> simp_all only [Bool.not_true,Bool.not_false,Bool.not_eq_true',Bool.not_eq_false'] <;> trivial
  | bin d l r il ir =>
    have sl : l.leaves⊆S := (Finset.subset_union_left).trans sub
    have sr : r.leaves⊆S := (Finset.subset_union_right).trans sub
    have contains {i} (hi : i∈A) : i∈l.leaves ∪ r.leaves := by
      by_contra notin
      obtain ⟨p,n,h⟩:=has i hi
      have sw:=stable (.bin d l r) sub hi h notin
      exact opposite o ((hit i hi p n h).2.symm.trans (sw.symm.trans (hit i hi p n h).1))
    have rightFree {i} (hin : i∈l.leaves) : i∉r.leaves := fun h=>Finset.disjoint_left.mp once.2.2 hin h
    have hv (i : Nat) (hi : i∈A) (p n : Nat) (h : E i p n) := hit i hi p n h
    simp only [bin_bit] at hv
    by_cases left : ∃ i∈A,i∈l.leaves
    · by_cases right : ∃ j∈A,j∉l.leaves
      · obtain ⟨pp,nn⟩:=conn l.leaves left right
        by_cases od : o=d
        · subst o
          obtain ⟨i,hi,li,j,hj,nj,p,n,v,h,q⟩:=pp
          have s1:=stable r sr hi h (rightFree li)
          have s2:=stable l sl hj q nj
          exact impossible_cross d _ _ _ _ (hv i hi p n h).1 (s1.symm ▸ (hv i hi p n h).2) (s2.symm ▸ (hv j hj p v q).2)
        · have inv : (!o)=d := by cases o <;> cases d <;> simp_all
          obtain ⟨i,hi,li,j,hj,nj,p,n,v,h,q⟩:=nn
          have s1:=stable r sr hi h (rightFree li)
          have s2:=stable l sl hj q nj
          have dd : o=(!d) := by rw [←inv,Bool.not_not]
          exact impossible_cross d _ _ _ _ ((hv i hi p n h).2.trans inv)
            (s1 ▸ ((hv i hi p n h).1.trans dd)) (s2 ▸ ((hv j hj v n q).1.trans dd))
      · apply il o sl once.1
        intro i hi p n h
        have inL : i∈l.leaves := by by_contra nh; exact right ⟨i,hi,nh⟩
        have st:=stable r sr hi h (rightFree inL)
        exact transfer_left d o _ _ _ (hv i hi p n h).1 (st.symm ▸ (hv i hi p n h).2)
    · apply ir o sr once.2.1
      intro i hi p n h
      have absent : i∉l.leaves := fun h=>left ⟨i,hi,h⟩
      have st:=stable l sl hi h absent
      exact transfer_right d o _ _ _ (hv i hi p n h).1 (st.symm ▸ (hv i hi p n h).2)
end Chain96905.Trees
namespace Chain96905.Trees
/-- Four forced row pairs suffice for a knot whenever the first two share a
positive row and the second two share a negative row, in opposite coordinates. -/
theorem pairKnot (a b : Nat) (E : Nat → Nat → Nat → Prop) {p n1 n2 p1 p2 n : Nat}
    (r1 : E a p n1) (r2 : E b p n2) (c1 : E a p1 n) (c2 : E b p2 n) : Knotted {a,b} E := by
  intro B inside outside
  have split : (a∈B ∧ b∉B) ∨ (b∈B ∧ a∉B) := by
    obtain ⟨i,hi,bi⟩:=inside
    obtain ⟨j,hj,bj⟩:=outside
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto
  rcases split with h|h
  · exact ⟨⟨a,by simp,h.1,b,by simp,h.2,p,n1,n2,r1,r2⟩,⟨a,by simp,h.1,b,by simp,h.2,p1,n,p2,c1,c2⟩⟩
  · exact ⟨⟨b,by simp,h.1,a,by simp,h.2,p,n2,n1,r2,r1⟩,⟨b,by simp,h.1,a,by simp,h.2,p2,n,p1,c2,c1⟩⟩
namespace Sample
abbrev a : Nat := 0xaaaaaaaaaaaaaaaa
abbrev b : Nat := 0xffffffff00000000
abbrev m : Nat := 0xffffffffffffffff
abbrev target : Nat := 0xfee8eac8eae8c880
def bank : Finset Nat := {0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0x8888888888888888,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xff000000ff000000}
def E (i p n : Nat) := (i=a ∧ p=45 ∧ n=44) ∨ (i=b ∧ p=45 ∧ n=13) ∨ (i=a ∧ p=29 ∧ n=28) ∨ (i=b ∧ p=60 ∧ n=28)
private theorem conn : Knotted {a,b} E := pairKnot a b E (p:=45) (n1:=44) (n2:=13) (p1:=29) (p2:=60) (n:=28)
  (by left; decide) (by right; left; decide) (by right; right; left; decide) (by right; right; right; decide)
theorem excluded {k t : Nat} {R : Nat → Nat} (mn : Min R m target k t bank) (budget : k≤9+t) : False := by
  have tight : k+1≤bank.card+t := by
    have size : bank.card=10 := by decide +kernel
    omega
  obtain ⟨e,ev,sub,once⟩:=readOnce mn tight
  refine no_tree (m:=m) E (S:=bank) (A:={a,b}) (by decide +kernel) ?_ conn ?_ ?_ e true sub once ?_
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨45,44,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨45,13,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · intro i _ p n h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  · intro i _ p n h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  · intro i _ p n h
    unfold bit
    rw [ev]
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
end Sample
end Chain96905.Trees
