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

inductive SplitShape (m T : Nat) (A : Finset Nat) : Prop
  | plain (e : Form) (eval : e.eval m=T) (support : e.leaves⊆A) (once : e.ReadOnce)
  | unary (a : Nat) (U : Finset Nat) (f : Nat→Form) (e : Form)
      (bank : Forest m A U f) (share : a∈U)
      (eval : e.eval m=T) (support : e.leaves⊆insert (a ^^^ m) U) (once : e.ReadOnce)
  | binary (d : Bool) (a b : Nat) (U : Finset Nat) (f : Nat→Form) (e : Form)
      (bank : Forest m A (insert a (insert b U)) f) (ne : a≠b)
      (aShared : a∈U) (bConsumed : b∉U) (eval : e.eval m=T)
      (support : e.leaves⊆insert (op d a b) U) (once : e.ReadOnce)

theorem splitRealize {R : Nat→Nat} {m T k t : Nat} {S A : Finset Nat}
    (mn : Min R m T k t S) (near : k≤S.card+t) (f : Nat→Form) (bank : Forest m A S f) :
    SplitShape m T A := by
  obtain ⟨hl,hm⟩:=mn
  induction hl generalizing f with
  | stop => exact .plain (f T) (bank.eval T (by simp)) (bank.leaves T (by simp)) (bank.unique T (by simp))
  | @un k t a U tail ih =>
    have st : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U,rfl,rfl⟩
    have nn:=st.min tail hm
    have fresh : a ^^^ m ∉ U := fun w => st.fresh tail hm (sub_C _ _ (by simp [w]))
    by_cases na : a∈U
    · rw [Finset.insert_eq_of_mem na] at near bank
      obtain ⟨e,ev,sup,once⟩:=readOnce nn (by rw [Finset.card_insert_of_notMem fresh]; omega)
      exact .unary a U f e bank na ev sup once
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
    have ca:=Finset.card_insert_le a (insert b U)
    have cb:=Finset.card_insert_le b U
    have sz:=nn.size.1
    rw [Finset.card_insert_of_notMem fresh] at sz
    by_cases na : a∈U
    · have nb : b∉U := by
        intro hb
        rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem na] at near
        omega
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem na)] at near
      obtain ⟨e,ev,sup,once⟩:=readOnce nn (by rw [Finset.card_insert_of_notMem fresh]; omega)
      exact .binary d a b U f e bank hab na nb ev sup once
    by_cases nb : b∈U
    · rw [Finset.insert_eq_of_mem nb] at near ca
      obtain ⟨e,ev,sup,once⟩:=readOnce nn (by rw [Finset.card_insert_of_notMem fresh]; omega)
      rw [op_comm d a b] at sup
      rw [Finset.insert_comm a b] at bank
      exact .binary d b a U f e bank hab.symm nb na ev sup once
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

theorem singleShare {R : Nat→Nat} {m T k t : Nat} {S : Finset Nat}
    (mn : Min R m T k t S) (near : k≤S.card+t) : SplitShape m T S := by
  apply splitRealize mn near Form.leaf
  constructor
  · intro w _; rfl
  · intro w hw; exact Finset.singleton_subset_iff.mpr hw
  · intro w _; trivial
  · intro a _ b _ ne; simpa [Form.leaves] using ne
end Chain96905.Trees
namespace Chain96905.Trees

def Form.row (flip : Bool) (x : Nat→Bool) : Form→Bool
  | .leaf w => x w
  | .neg e => (e.row flip x) ^^ flip
  | .bin d u v => bif d then u.row flip x || v.row flip x else u.row flip x && v.row flip x

def Form.bind (f : Nat→Form) : Form→Form
  | .leaf w => f w
  | .neg e => .neg (e.bind f)
  | .bin d u v => .bin d (u.bind f) (v.bind f)

theorem Form.row_eval (e : Form) (m r : Nat) :
    e.row (m.testBit r) (fun w=>w.testBit r)=(e.eval m).testBit r := by
  induction e with
  | leaf => rfl
  | neg u ih => simp [Form.row,Form.eval,Nat.testBit_xor,ih]
  | bin d u v ihu ihv => simp [Form.row,Form.eval,op_bit,ihu,ihv]

theorem Form.row_congr (e : Form) {b : Bool} {x y : Nat→Bool}
    (agreement : ∀ w∈e.leaves,x w=y w) : e.row b x=e.row b y := by
  induction e with
  | leaf w => exact agreement w (by simp [Form.leaves])
  | neg u ih => simp [Form.row,ih agreement]
  | bin d u v ihu ihv =>
    have h₁:=ihu (fun w (hw : w∈u.leaves)=>agreement w (Finset.mem_union_left _ hw))
    have h₂:=ihv (fun w (hw : w∈v.leaves)=>agreement w (Finset.mem_union_right _ hw))
    simp [Form.row,h₁,h₂]

theorem Form.row_bind (e : Form) (f : Nat→Form) (b : Bool) (x : Nat→Bool) :
    (e.bind f).row b x=e.row b (fun w=>(f w).row b x) := by
  induction e with
  | leaf => rfl
  | neg u ih => simp [Form.bind,Form.row,ih]
  | bin d u v ihu ihv => simp [Form.bind,Form.row,ihu,ihv]

theorem Form.bind_support (e : Form) (f : Nat→Form) {z : Nat} :
    z∈(e.bind f).leaves ↔ ∃ w∈e.leaves,z∈(f w).leaves := by
  induction e with
  | leaf w => simp [Form.bind,Form.leaves]
  | neg u ih => exact ih
  | bin d u v ihu ihv =>
    simp only [Form.bind,Form.leaves,Finset.mem_union,ihu,ihv]
    constructor
    · rintro (⟨w,hw,h⟩|⟨w,hw,h⟩)
      · exact ⟨w,Or.inl hw,h⟩
      · exact ⟨w,Or.inr hw,h⟩
    · rintro ⟨w,hw,h⟩
      rcases hw with h₁|h₂
      · exact Or.inl ⟨w,h₁,h⟩
      · exact Or.inr ⟨w,h₂,h⟩

theorem Form.bind_once (e : Form) (f : Nat→Form) (once : e.ReadOnce)
    (each : ∀ w∈e.leaves,(f w).ReadOnce)
    (apart : ∀ w∈e.leaves,∀ z∈e.leaves,w≠z → Disjoint (f w).leaves (f z).leaves) :
    (e.bind f).ReadOnce := by
  induction e with
  | leaf w => exact each w (by simp [Form.leaves])
  | neg u ih => exact ih once each apart
  | bin d u v ihu ihv =>
    have l : ∀ w∈u.leaves,w∈(Form.bin d u v).leaves := fun _ h=>Finset.mem_union_left _ h
    have r : ∀ w∈v.leaves,w∈(Form.bin d u v).leaves := fun _ h=>Finset.mem_union_right _ h
    refine ⟨ihu once.1 (fun w h=>each w (l _ h)) (fun w hw z hz=>apart w (l _ hw) z (l _ hz)),
      ihv once.2.1 (fun w h=>each w (r _ h)) (fun w hw z hz=>apart w (r _ hw) z (r _ hz)),?_⟩
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨a,ha,xa⟩:=(u.bind_support f).mp h₁
    obtain ⟨b,hb,xb⟩:=(v.bind_support f).mp h₂
    have ne : a≠b := fun eq=>Finset.disjoint_left.mp once.2.2 ha (eq ▸ hb)
    exact Finset.disjoint_left.mp (apart a (l _ ha) b (r _ hb) ne) xa xb

def Form.raised (e : Form) := e.bind fun w=>.leaf (w+2)
theorem Form.raised_mem (e : Form) (x : Nat) :
    x∈e.raised.leaves ↔ ∃ w∈e.leaves,x=w+2 := by
  simp [Form.raised,Form.bind_support,Form.leaves]
theorem Form.raised_once (e : Form) (h : e.ReadOnce) : e.raised.ReadOnce := by
  apply e.bind_once _ h
  · intro w hw; trivial
  · intro a ha b hb ne
    simpa [Form.leaves] using ne
theorem Form.raised_disj {a b : Form} (h : Disjoint a.leaves b.leaves) :
    Disjoint a.raised.leaves b.raised.leaves := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,hv,rfl⟩:=(a.raised_mem x).mp hx
  obtain ⟨z,hz,eq⟩:=(b.raised_mem _).mp hy
  exact Finset.disjoint_left.mp h hv (by simpa using (show v∈b.leaves from (show v=z by omega) ▸ hz))
theorem Form.raised_high (e : Form) {z : Nat} (h : z∈e.raised.leaves) : 2≤z := by
  obtain ⟨w,_,rfl⟩:=(e.raised_mem _).mp h
  omega

end Chain96905.Trees
namespace Chain96905.Trees

def bits (m : Nat) (g : Form) (p : Nat) (k : Nat) : Bool :=
  if k<2 then (g.eval m).testBit p else (k-2).testBit p
def available (A : Finset Nat) (g : Form) (k : Nat) : Prop :=
  k<2 ∨ ∃ w∈A\g.leaves,k=w+2
def Column (m : Nat) (g : Form) (v : Nat) (f : Form) :=
  ∀ p,f.row (m.testBit p) (bits m g p)=v.testBit p

theorem raised_column (m : Nat) (g e : Form) : Column m g (e.eval m) e.raised := by
  intro p
  simp only [Form.raised,Form.row_bind,Form.row,bits,Nat.not_lt.mpr (Nat.le_add_left 2 _),ite_false,Nat.add_sub_cancel]
  exact e.row_eval m p

theorem hole_column {m a : Nat} {g : Form} (ev : g.eval m=a) {i : Nat} (small : i<2) :
    Column m g a (.leaf i) := by
  intro p
  simp [Form.row,bits,small,ev]

structure TwoHoles (m T : Nat) (A : Finset Nat) : Prop where
  model : ∃ g e : Form,g.ReadOnce ∧ g.leaves⊆A ∧ e.ReadOnce ∧
    (∀ i∈e.leaves,available A g i) ∧ Column m g T e

def slot (a : Nat) (f : Nat→Form) (w : Nat) : Form := if w=a then .leaf 0 else (f w).raised

theorem constructHoles {m T v a : Nat} {A S U : Finset Nat} {f : Nat→Form} {q e : Form}
    (bank : Forest m A S f) (su : U⊆S) (ha : a∈S) (old : e.eval m=T)
    (support : e.leaves⊆insert v U) (once : e.ReadOnce) (qo : q.ReadOnce)
    (qvars : ∀ i∈q.leaves,available A (f a) i) (qval : Column m (f a) v q)
    (separate : ∀ w∈U,Disjoint q.leaves (slot a f w).leaves) : TwoHoles m T A := by
  classical
  let g:=f a
  let repl:=fun w=>if w=v then q else slot a f w
  have oldvars {w} (hw : w∈U) : ∀ i∈(slot a f w).leaves,available A g i := by
    by_cases h : w=a
    · simp [slot,h,Form.leaves,available]
    · intro i hi
      rw [slot,if_neg h] at hi
      obtain ⟨z,hz,rfl⟩:=((f w).raised_mem _).mp hi
      exact Or.inr ⟨z,Finset.mem_sdiff.mpr ⟨bank.leaves w (su hw) hz,fun eq=>
        Finset.disjoint_left.mp (bank.pair w (su hw) a ha h) hz eq⟩,rfl⟩
  have oldpair {w z} (hw : w∈U) (hz : z∈U) (dif : w≠z) :
      Disjoint (slot a f w).leaves (slot a f z).leaves := by
    by_cases l : w=a <;> by_cases r : z=a
    · exact False.elim (dif (l.trans r.symm))
    · simp only [slot,if_pos l,if_neg r,Form.leaves,Finset.disjoint_singleton_left]
      intro mem
      have:=Form.raised_high _ mem
      omega
    · simp only [slot,if_neg l,if_pos r,Form.leaves,Finset.disjoint_singleton_right]
      intro mem
      have:=Form.raised_high _ mem
      omega
    · simp only [slot,if_neg l,if_neg r]
      exact Form.raised_disj (bank.pair w (su hw) z (su hz) dif)
  have oldval {w} (hw : w∈U) : Column m g w (slot a f w) := by
    by_cases hh : w=a
    · subst w
      simpa [slot] using (hole_column (bank.eval a ha) (i:=0) (by decide))
    · simpa [slot,hh,bank.eval w (su hw)] using raised_column m g (f w)
  have get {w} (hw : w∈e.leaves) (hn : w≠v) : w∈U :=
    (Finset.mem_insert.mp (support hw)).resolve_left hn
  refine ⟨g,e.bind repl,bank.unique a ha,bank.leaves a ha,?_,?_,?_⟩
  · apply e.bind_once _ once
    · intro w hw
      by_cases vv : w=v
      · simpa [repl,vv] using qo
      · by_cases aa : w=a
        · simp only [repl,if_neg vv,slot,if_pos aa,Form.ReadOnce]
        · simpa [repl,vv,slot,aa] using (f w).raised_once (bank.unique w (su (get hw vv)))
    · intro w hw z hz ne
      by_cases v1 : w=v <;> by_cases v2 : z=v
      · exact False.elim (ne (v1.trans v2.symm))
      · simpa [repl,v1,v2] using separate z (get hz v2)
      · simpa [repl,v1,v2] using (separate w (get hw v1)).symm
      · simpa [repl,v1,v2] using oldpair (get hw v1) (get hz v2) ne
  · intro i hi
    obtain ⟨w,hw,hi⟩:=(e.bind_support repl).mp hi
    by_cases eq : w=v
    · exact qvars i (by simpa [repl,eq] using hi)
    · exact oldvars (get hw eq) i (by simpa [repl,eq] using hi)
  · intro p
    rw [Form.row_bind,←old,←Form.row_eval]
    apply e.row_congr
    intro w hw
    by_cases eq : w=v
    · subst w; simpa [repl] using qval p
    · simpa [repl,eq] using oldval (get hw eq) p

theorem disjointOne (a : Nat) (f : Nat→Form) (w : Nat) : 1∉(slot a f w).leaves := by
  by_cases eq : w=a
  · simp [slot,eq,Form.leaves]
  · simp only [slot,if_neg eq]
    intro h
    have := Form.raised_high _ h
    omega

theorem physicalTwoHoles {m T : Nat} {A : Finset Nat} (sh : SplitShape m T A) :
    (∃ e : Form,e.eval m=T ∧ e.leaves⊆A ∧ e.ReadOnce) ∨ TwoHoles m T A := by
  cases sh with
  | plain e ev sup once => exact Or.inl ⟨e,ev,sup,once⟩
  | unary a U f e bank share ev sup once =>
    apply Or.inr
    apply constructHoles (q:=Form.neg (.leaf 1)) bank (fun _ hw=>hw) share ev sup once
    · trivial
    · simp [Form.leaves,available]
    · intro p; simp [Form.row,Nat.testBit_xor,bits,bank.eval a share]
    · intro w hw
      simpa [Form.leaves] using disjointOne a f w
  | binary d a b U f e bank ne share consumed ev sup once =>
    apply Or.inr
    have ha : a∈insert a (insert b U) := by simp
    have hb : b∈insert a (insert b U) := by simp
    have sa : U⊆insert a (insert b U) := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    apply constructHoles (q:=Form.bin d (.leaf 1) (f b).raised) bank sa ha ev sup once
    · refine ⟨trivial,(f b).raised_once (bank.unique b hb),?_⟩
      simp only [Form.leaves,Finset.disjoint_singleton_left]
      intro h; have:=Form.raised_high _ h; omega
    · intro i hi
      rcases Finset.mem_union.mp hi with h|h
      · have : i=1:=Finset.mem_singleton.mp h
        simp [this,available]
      · obtain ⟨z,hz,rfl⟩:=((f b).raised_mem _).mp h
        exact Or.inr ⟨z,Finset.mem_sdiff.mpr ⟨bank.leaves b hb hz,fun hh=>
          Finset.disjoint_left.mp (bank.pair b hb a ha ne.symm) hz hh⟩,rfl⟩
    · intro p
      have rhs:=(raised_column m (f a) (f b)) p
      rw [bank.eval b hb] at rhs
      simp [Form.row,rhs,bits,bank.eval a ha,op_bit]
    · intro w hw
      apply Finset.disjoint_union_left.mpr
      refine ⟨by simpa [Form.leaves] using disjointOne a f w,?_⟩
      by_cases h : w=a
      · simp only [slot,if_pos h,Form.leaves,Finset.disjoint_singleton_right]
        intro mem; have:=Form.raised_high _ mem; omega
      · simp only [slot,if_neg h]
        exact Form.raised_disj (bank.pair b hb w (sa hw) (fun eq=>consumed (eq ▸ hw)))

theorem oneSharedReadOnce {R : Nat→Nat} {m T k t : Nat} {A : Finset Nat}
    (mn : Min R m T k t A) (near : k≤A.card+t) :
    (∃ e : Form,e.eval m=T ∧ e.leaves⊆A ∧ e.ReadOnce) ∨ TwoHoles m T A :=
  physicalTwoHoles (singleShare mn near)

end Chain96905.Trees
