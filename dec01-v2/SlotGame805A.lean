import Mathlib

namespace Choice805.SlotRelabel

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Bool → Tree α → Tree α → Tree α

def Tree.leaves {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .fork _ l r => l.leaves ++ r.leaves

def Tree.map {α β : Type} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork op l r => .fork op (l.map f) (r.map f)

def Tree.eval {α : Type} (f : α → Bool) : Tree α → Bool
  | .leaf a => f a
  | .fork op l r => if op then l.eval f && r.eval f else l.eval f || r.eval f

theorem Tree.eval_map {α β : Type} (g : β → Bool) (f : α → β) (t : Tree α) :
    (t.map f).eval g = t.eval (g ∘ f) := by
  induction t <;> simp_all [Tree.map,Tree.eval]

private theorem lift_perm {α β : Type} (f : β → α) {xs ys : List α}
    (p : xs.Perm ys) (l : List β) (h : l.map f=xs) :
    ∃ r : List β, l.Perm r ∧ r.map f=ys := by
  induction p generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,h⟩
  | cons a perm ih =>
    cases l with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      obtain ⟨r,pr,hr⟩ := ih bs hbs
      exact ⟨b::r,pr.cons b,by simp [hb,hr]⟩
  | swap a b tail =>
    cases l with
    | nil => simp at h
    | cons c cs =>
      cases cs with
      | nil => simp at h
      | cons d ds =>
        obtain ⟨hc,hs⟩:=List.cons.inj h
        obtain ⟨hd,hds⟩:=List.cons.inj hs
        exact ⟨d::c::ds,List.Perm.swap _ _ _,by simp [hc,hd,hds]⟩
  | trans p q ih jq =>
    obtain ⟨s,ps,hs⟩:=ih l h
    obtain ⟨r,pr,hr⟩:=jq s hs
    exact ⟨r,ps.trans pr,hr⟩

private theorem split_prefix {α β : Type} (f : β → α) (t : Tree α) (l : List β)
    (rest : List α) (h : l.map f=t.leaves++rest) :
    ∃ (s : Tree β) (extra : List β), s.map f=t ∧ s.leaves++extra=l ∧ extra.map f=rest := by
  induction t generalizing l rest with
  | leaf a =>
    cases l with
    | nil => simp [Tree.leaves] at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      exact ⟨.leaf b,bs,by simp [Tree.map,hb],rfl,hbs⟩
  | fork op a b ia ib =>
    have h' : l.map f=a.leaves++(b.leaves++rest) := by simpa [Tree.leaves,List.append_assoc] using h
    obtain ⟨sa,afterA,ma,la,ea⟩:=ia l (b.leaves++rest) h'
    obtain ⟨sb,afterB,mb,lb,eb⟩:=ib afterA rest ea
    exact ⟨.fork op sa sb,afterB,by simp [Tree.map,ma,mb],
      by simpa [Tree.leaves,List.append_assoc,lb] using la,eb⟩

/-- Every occurrence can be given its own physical name while preserving the
entire tree, including both opcodes and arbitrary repetitions of input literals. -/
theorem label_occurrences {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) :
    ∃ s : Tree β, s.map f=t ∧ s.leaves.Perm bank := by
  obtain ⟨r,pr,hr⟩:=lift_perm f p bank rfl
  obtain ⟨s,tail,ms,ls,ht⟩:=split_prefix f t r [] (by simpa using hr)
  have te : tail=[] := by simpa using ht
  have eq : s.leaves=r := by simpa [te] using ls
  exact ⟨s,ms,eq ▸ pr.symm⟩

theorem physical_bank {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) (distinct : bank.Nodup) :
    ∃ s : Tree β, s.leaves.Nodup ∧ s.leaves.Perm bank ∧
      ∀ x : α → Bool, s.eval (x ∘ f) = t.eval x := by
  obtain ⟨s,ms,pr⟩:=label_occurrences f bank t p
  exact ⟨s,pr.nodup_iff.mpr distinct,pr,fun x => by rw [←Tree.eval_map,ms]⟩

end Choice805.SlotRelabel

namespace Choice805.SlotRelabel
variable {α : Type} [DecidableEq α]

def branchRel (side : α → Bool) (op : Bool) (a b : α → α → Bool) (x y : α) :=
  if side x then (if side y then a x y else op)
  else if side y then op else b x y

def meetAt : Tree α → α → α → Bool
  | .leaf _,_,_ => false
  | .fork op l r,x,y =>
    branchRel (fun k => decide (k∈l.leaves)) op (meetAt l) (meetAt r) x y

def answer (p n : α → Bool) : Tree α → α
  | .leaf k => k
  | .fork true l r => if l.eval n then answer p n r else answer p n l
  | .fork false l r => if l.eval p then answer p n l else answer p n r

private theorem answer_mem (t : Tree α) (p n : α → Bool) : answer p n t ∈ t.leaves := by
  induction t with
  | leaf k => simp [Tree.leaves,answer]
  | fork op a b ia ib =>
    cases op <;> simp only [answer,Tree.leaves,List.mem_append] <;> split <;> tauto

private theorem outside_answer (a b : Tree α) (nd : (a.leaves++b.leaves).Nodup)
    (p n : α → Bool) : answer p n b ∉ a.leaves := by
  intro h
  exact (List.nodup_append.mp nd).2.2 _ h _ (answer_mem b p n) rfl

theorem row_meet (t : Tree α) (nd : t.leaves.Nodup) (p n m : α → Bool)
    (different : answer p n t≠answer p m t) : meetAt t (answer p n t) (answer p m t)=true := by
  induction t with
  | leaf => exact (different rfl).elim
  | fork op a b ia ib =>
    obtain ⟨na,nb,_⟩:=List.nodup_append.mp nd
    have out:=outside_answer a b nd
    cases op
    · cases ha : a.eval p <;>
        simp only [answer,ha,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]
    · cases ha : a.eval n <;> cases hb : a.eval m <;>
        simp only [answer,ha,hb,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]

theorem column_join (t : Tree α) (nd : t.leaves.Nodup) (p q n : α → Bool)
    (different : answer p n t≠answer q n t) : meetAt t (answer p n t) (answer q n t)=false := by
  induction t with
  | leaf => exact (different rfl).elim
  | fork op a b ia ib =>
    obtain ⟨na,nb,_⟩:=List.nodup_append.mp nd
    have out:=outside_answer a b nd
    cases op
    · cases ha : a.eval p <;> cases hb : a.eval q <;>
        simp only [answer,ha,hb,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]
    · cases ha : a.eval n <;>
        simp only [answer,ha,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]

private theorem success (t : Tree α) (p n : α → Bool) (yes : t.eval p=true)
    (no : t.eval n=false) : p (answer p n t)=true ∧ n (answer p n t)=false := by
  induction t with
  | leaf k => exact ⟨yes,no⟩
  | fork op a b ia ib =>
    cases op
    · have miss : a.eval n=false ∧ b.eval n=false := by simpa [Tree.eval] using no
      cases ev : a.eval p
      · have hit : b.eval p=true := by simpa [Tree.eval,ev] using yes
        simpa [answer,ev] using ib hit miss.2
      · simpa [answer,ev] using ia ev miss.1
    · have hit : a.eval p=true ∧ b.eval p=true := by simpa [Tree.eval] using yes
      cases ev : a.eval n
      · simpa [answer,ev] using ia hit.1 ev
      · have miss : b.eval n=false := by simpa [Tree.eval,ev] using no
        simpa [answer,ev] using ib hit.2 miss

/-- The same physical edge relation works simultaneously across any two finite
families of boards. Each position is named independently even when its literal
agrees with the literal at another position. -/
theorem slots_game {β P N : Type} (raw : α → β) (bank : List α) (t : Tree β)
    (perm : (bank.map raw).Perm t.leaves) (distinct : bank.Nodup)
    (rows : P → β → Bool) (cols : N → β → Bool) :
    ∃ (edge : α → α → Bool) (pick : P → N → α),
      (∀ p n, t.eval (rows p)=true → t.eval (cols n)=false →
        rows p (raw (pick p n))=true ∧ cols n (raw (pick p n))=false) ∧
      (∀ p n m, pick p n≠pick p m → edge (pick p n) (pick p m)=true) ∧
      (∀ p q n, pick p n≠pick q n → edge (pick p n) (pick q n)=false) := by
  obtain ⟨s,nd,_,sim⟩:=physical_bank raw bank t perm distinct
  refine ⟨meetAt s,fun p n => answer (rows p ∘ raw) (cols n ∘ raw) s,?_,?_,?_⟩
  · intro p n y z
    exact success s _ _ ((sim _).trans y) ((sim _).trans z)
  · intro p n m diff
    exact row_meet s nd _ _ _ diff
  · intro p q n diff
    exact column_join s nd _ _ _ diff

end Choice805.SlotRelabel
