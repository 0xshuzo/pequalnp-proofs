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

def Agree (A : Finset Nat) (p q : Nat) := ∀ w∈A,w.testBit p=w.testBit q
def Determines (m T : Nat) (A : Finset Nat) (e : Form) :=
  ∀ p q, m.testBit p=m.testBit q → Agree (A\e.leaves) p q →
    (e.eval m).testBit p=(e.eval m).testBit q → T.testBit p=T.testBit q

theorem Form.same_bits (e : Form) {m p q : Nat} (mask : m.testBit p=m.testBit q)
    (leaves : Agree e.leaves p q) : (e.eval m).testBit p=(e.eval m).testBit q := by
  induction e with
  | leaf w => exact leaves _ (by simp [Form.leaves])
  | neg u ih => simp only [Form.eval,Nat.testBit_xor,ih leaves,mask]
  | bin d u v ihu ihv =>
    have lu : Agree u.leaves p q := fun w h=>leaves _ (Finset.mem_union_left _ h)
    have lv : Agree v.leaves p q := fun w h=>leaves _ (Finset.mem_union_right _ h)
    simp only [Form.eval,op_bit,ihu lu,ihv lv]

theorem forest_fiber {m : Nat} {A S : Finset Nat} {f : Nat→Form} (h : Forest m A S f)
    {a : Nat} (ha : a∈S) {p q : Nat} (mask : m.testBit p=m.testBit q)
    (same : Agree (A\(f a).leaves) p q)
    (cut : ((f a).eval m).testBit p=((f a).eval m).testBit q) :
    Agree S p q := by
  intro b hb
  by_cases eq : b=a
  · subst b; rwa [h.eval a ha] at cut
  · rw [←h.eval b hb]
    apply (f b).same_bits mask
    intro w hw
    apply same
    exact Finset.mem_sdiff.mpr ⟨h.leaves b hb hw,fun hh=>Finset.disjoint_left.mp (h.pair b hb a ha eq) hw hh⟩

theorem ShapeFactors {m T : Nat} {A : Finset Nat} (h : SplitShape m T A) :
    (∃ e : Form,e.eval m=T ∧ e.leaves⊆A ∧ e.ReadOnce) ∨
    (∃ e : Form,e.leaves⊆A ∧ e.ReadOnce ∧ Determines m T A e) := by
  cases h with
  | plain e ev sup once => exact Or.inl ⟨e,ev,sup,once⟩
  | unary a U f e bank share ev sup once =>
    refine Or.inr ⟨f a,bank.leaves a share,bank.unique a share,?_⟩
    intro p q mask same cut
    have old:=forest_fiber bank share mask same cut
    rw [←ev]
    apply e.same_bits mask
    intro w hw
    rcases Finset.mem_insert.mp (sup hw) with rfl|wk
    · simp [Nat.testBit_xor,old a share,mask]
    · exact old w wk
  | binary d a b U f e bank ne share consumed ev sup once =>
    have ha : a∈insert a (insert b U) := by simp
    have hb : b∈insert a (insert b U) := by simp
    refine Or.inr ⟨f a,bank.leaves a ha,bank.unique a ha,?_⟩
    intro p q mask same cut
    have old:=forest_fiber bank ha mask same cut
    rw [←ev]
    apply e.same_bits mask
    intro w hw
    rcases Finset.mem_insert.mp (sup hw) with rfl|wk
    · simp only [op_bit,old a ha,old b hb]
    · exact old w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem wk))

theorem withinFiber {m T : Nat} {A : Finset Nat} {e : Form} (h : Determines m T A e)
    (p q z : Nat) (mq : m.testBit p=m.testBit q) (mz : m.testBit p=m.testBit z)
    (sq : Agree (A\e.leaves) p q) (sz : Agree (A\e.leaves) p z)
    (mix : T.testBit p≠T.testBit z) :
    ((e.eval m).testBit p=(e.eval m).testBit q) ↔ (T.testBit p=T.testBit q) := by
  constructor
  · exact h p q mq sq
  · intro yes
    by_contra different
    have opposite : (e.eval m).testBit p≠(e.eval m).testBit z := fun eq=>mix (h p z mz sz eq)
    have eq : (e.eval m).testBit q=(e.eval m).testBit z := by
      cases (e.eval m).testBit p <;> cases (e.eval m).testBit q <;> cases (e.eval m).testBit z <;> simp_all
    have qz:=h q z (mq.symm.trans mz) (fun w hw=>(sq w hw).symm.trans (sz w hw)) eq
    exact mix (yes.trans qz)

theorem oneShareParity {R : Nat→Nat} {m T k t : Nat} {A : Finset Nat}
    (mn : Min R m T k t A) (near : k≤A.card+t) :
    (∃ e : Form,e.eval m=T ∧ e.leaves⊆A ∧ e.ReadOnce) ∨
    (∃ e : Form,e.leaves⊆A ∧ e.ReadOnce ∧
        ∀ p q z, m.testBit p=m.testBit q → m.testBit p=m.testBit z →
        Agree (A\e.leaves) p q → Agree (A\e.leaves) p z → T.testBit p≠T.testBit z →
        (((e.eval m).testBit p=(e.eval m).testBit q) ↔ T.testBit p=T.testBit q)) := by
  rcases ShapeFactors (singleShare mn near) with h|⟨e,s,o,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e,s,o,withinFiber h⟩
end Chain96905.Trees
