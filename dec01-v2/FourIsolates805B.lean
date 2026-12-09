import Mathlib
import Std.Tactic.BVDecide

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

theorem success (t : Tree α) (p n : α → Bool) (yes : t.eval p=true)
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

namespace Choice805.SlotRelabel
variable {α : Type} [DecidableEq α]
def PathFree (e : α → α → Bool) : Prop := ∀ a b c d,
  ¬(e a b=true ∧ e b c=true ∧ e c d=true ∧ e a c=false ∧ e a d=false ∧ e b d=false)
private theorem forkFree (side : α → Bool) (cut : Bool) (x y : α → α → Bool)
    (hx : PathFree x) (hy : PathFree y) : PathFree (branchRel side cut x y) := by
  intro a b c d pat
  have nx := hx a b c d
  have ny := hy a b c d
  cases a0 : side a <;> cases a1 : side b <;> cases a2 : side c <;> cases a3 : side d <;>
    cases cut <;> simp [branchRel,a0,a1,a2,a3] at pat <;> tauto
theorem meet_free (t : Tree α) : PathFree (meetAt t) := by
  induction t with
  | leaf => intro a b c d; simp [meetAt]
  | fork op a b ha hb => exact forkFree _ _ _ _ ha hb
theorem meet_sym (t : Tree α) (i j : α) : meetAt t i j=meetAt t j i := by
  induction t with
  | leaf => rfl
  | fork op a b ha hb =>
    by_cases hi : i∈a.leaves <;> by_cases hj : j∈a.leaves <;> simp [meetAt,branchRel,hi,hj,ha,hb]
end Choice805.SlotRelabel

namespace Choice805.FourIsolates
open Choice805.SlotRelabel
abbrev Q := Fin 16
abbrev V := Fin 12
abbrev R := Fin 4
abbrev C := Fin 7
def raw : Q → V := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 3, 4]
def positive : R → Nat := ![585, 778, 785, 1106]
def negative : C → Nat := ![1297, 777, 338, 840, 1097, 1290, 89]

def val (x : Nat) (i : V) := !x.testBit i.val
set_option maxHeartbeats 0 in
private theorem barred (e : Q → Q → Bool) (r : R → Q → Bool) (c : C → Q → Bool)
    (h0 : ¬(e 0 6=true ∧ e 6 12=true ∧ e 8 12=true ∧ e 0 12=false ∧ e 0 8=false ∧ e 6 8=false))
    (h1 : ¬(e 0 8=true ∧ e 8 10=true ∧ e 6 10=true ∧ e 0 10=false ∧ e 0 6=false ∧ e 6 8=false))
    (h2 : ¬(e 0 8=true ∧ e 8 10=true ∧ e 10 12=true ∧ e 0 10=false ∧ e 0 12=false ∧ e 8 12=false))
    (h3 : ¬(e 0 8=true ∧ e 8 10=true ∧ e 10 14=true ∧ e 0 10=false ∧ e 0 14=false ∧ e 8 14=false))
    (h4 : ¬(e 0 12=true ∧ e 10 12=true ∧ e 3 10=true ∧ e 0 10=false ∧ e 0 3=false ∧ e 3 12=false))
    (h5 : ¬(e 0 3=true ∧ e 0 6=true ∧ e 6 10=true ∧ e 3 6=false ∧ e 3 10=false ∧ e 0 10=false))
    (h6 : ¬(e 3 8=true ∧ e 8 10=true ∧ e 10 14=true ∧ e 3 10=false ∧ e 3 14=false ∧ e 8 14=false))
    (h7 : ¬(e 3 10=true ∧ e 8 10=true ∧ e 8 12=true ∧ e 3 8=false ∧ e 3 12=false ∧ e 10 12=false))
    (h8 : ¬(e 3 10=true ∧ e 8 10=true ∧ e 8 14=true ∧ e 3 8=false ∧ e 3 14=false ∧ e 10 14=false))
    (h9 : ¬(e 3 12=true ∧ e 0 12=true ∧ e 0 10=true ∧ e 0 3=false ∧ e 3 10=false ∧ e 10 12=false))
    (h10 : ¬(e 0 6=true ∧ e 0 3=true ∧ e 3 8=true ∧ e 3 6=false ∧ e 6 8=false ∧ e 0 8=false))
    (h11 : ¬(e 6 10=true ∧ e 8 10=true ∧ e 8 12=true ∧ e 6 8=false ∧ e 6 12=false ∧ e 10 12=false))
    (h12 : ¬(e 6 10=true ∧ e 0 6=true ∧ e 0 14=true ∧ e 0 10=false ∧ e 10 14=false ∧ e 6 14=false))
    (h13 : ¬(e 6 10=true ∧ e 6 12=true ∧ e 12 14=true ∧ e 10 12=false ∧ e 10 14=false ∧ e 6 14=false))
    (h14 : ¬(e 8 12=true ∧ e 8 10=true ∧ e 10 14=true ∧ e 10 12=false ∧ e 12 14=false ∧ e 8 14=false))
    (h15 : r 0 8=true → r 0 10=true → e 8 10=true)
    (h16 : r 1 0=true → r 1 6=true → e 0 6=true)
    (h17 : r 1 0=true → r 1 10=true → e 0 10=true)
    (h18 : r 1 6=true → r 1 10=true → e 6 10=true)
    (h19 : r 1 10=true → r 1 12=true → e 10 12=true)
    (h20 : r 2 3=true → r 2 10=true → e 3 10=true)
    (h21 : r 2 10=true → r 2 14=true → e 10 14=true)
    (h22 : r 3 0=true → r 3 3=true → e 0 3=true)
    (h23 : r 3 0=true → r 3 8=true → e 0 8=true)
    (h24 : r 3 0=true → r 3 14=true → e 0 14=true)
    (h25 : r 3 3=true → r 3 8=true → e 3 8=true)
    (h26 : r 3 3=true → r 3 12=true → e 3 12=true)
    (h27 : r 3 8=true → r 3 12=true → e 8 12=true)
    (h28 : r 3 8=true → r 3 14=true → e 8 14=true)
    (h29 : r 3 12=true → r 3 14=true → e 12 14=true)
    (h30 : c 0 0=true → c 0 10=true → e 0 10=false)
    (h31 : c 0 8=true → c 0 10=true → e 8 10=false)
    (h32 : c 0 10=true → c 0 12=true → e 10 12=false)
    (h33 : c 1 0=true → c 1 8=true → e 0 8=false)
    (h34 : c 1 3=true → c 1 8=true → e 3 8=false)
    (h35 : c 1 3=true → c 1 12=true → e 3 12=false)
    (h36 : c 1 8=true → c 1 12=true → e 8 12=false)
    (h37 : c 1 8=true → c 1 14=true → e 8 14=false)
    (h38 : c 3 6=true → c 3 8=true → e 6 8=false)
    (h39 : c 5 3=true → c 5 10=true → e 3 10=false)
    (h40 : c 5 8=true → c 5 10=true → e 8 10=false)
    (h41 : c 5 10=true → c 5 14=true → e 10 14=false)
    (h42 : c 6 0=true → c 6 3=true → e 0 3=false)
    (h43 : c 6 0=true → c 6 6=true → e 0 6=false)
    (h44 : c 6 0=true → c 6 14=true → e 0 14=false)
    (h45 : c 6 3=true → c 6 6=true → e 3 6=false)
    (h46 : c 6 3=true → c 6 12=true → e 3 12=false)
    (h47 : c 6 3=true → c 6 14=true → e 3 14=false)
    (h48 : c 6 6=true → c 6 12=true → e 6 12=false)
    (h49 : c 6 6=true → c 6 14=true → e 6 14=false)
    (h50 : c 6 12=true → c 6 14=true → e 12 14=false)
    (h51 : ((r 0 8 && c 1 8))=true)
    (h52 : ((r 0 8 && c 3 8))=true)
    (h53 : ((r 0 10 && c 4 10))=true)
    (h54 : ((r 1 0 && c 1 0) || (r 1 12 && c 1 12))=true)
    (h55 : ((r 1 6 && c 3 6))=true)
    (h56 : ((r 1 10 && c 5 10))=true)
    (h57 : ((r 2 10 && c 0 10))=true)
    (h58 : ((r 2 3 && c 1 3) || (r 2 14 && c 1 14))=true)
    (h59 : ((r 2 3 && c 6 3) || (r 2 6 && c 6 6) || (r 2 14 && c 6 14))=true)
    (h60 : ((r 3 0 && c 0 0) || (r 3 8 && c 0 8) || (r 3 12 && c 0 12))=true)
    (h61 : ((r 3 8 && c 2 8))=true)
    (h62 : ((r 3 8 && c 5 8) || (r 3 3 && c 5 3) || (r 3 14 && c 5 14))=true)
    (h63 : ((r 3 0 && c 6 0) || (r 3 3 && c 6 3) || (r 3 12 && c 6 12) || (r 3 14 && c 6 14))=true)
    : False := by bv_decide

/-- Four legal rows cannot all be accepted with these sixteen negative
physical leaves while the listed seven bad four-sets are rejected. -/
theorem excluded (t : Choice805.SlotRelabel.Tree V) (inventory : ((List.finRange 16).map raw).Perm t.leaves)
    (yes : ∀ i : R, t.eval (val (positive i))=true)
    (no : ∀ i : C, t.eval (val (negative i))=false) : False := by
  classical
  obtain ⟨u,nd,_,sim⟩:=physical_bank raw (List.finRange 16) t inventory (by decide)
  let e:=meetAt u
  let pick:=fun (i:R) (j:C) => answer (val (positive i) ∘ raw) (val (negative j) ∘ raw) u
  let r:=fun (i:R) (k:Q) => decide (∃ j:C,pick i j=k)
  let c:=fun (j:C) (k:Q) => decide (∃ i:R,pick i j=k)
  have sym : ∀ a b, e a b=e b a := meet_sym u
  have path : PathFree e := meet_free u
  have play (i:R) (j:C) : ∃ k,r i k=true ∧ c j k=true :=
    ⟨pick i j,decide_eq_true ⟨j,rfl⟩,decide_eq_true ⟨i,rfl⟩⟩
  have bits (i:R) (j:C) : val (positive i) (raw (pick i j))=true ∧ val (negative j) (raw (pick i j))=false :=
    success u _ _ ((sim _).trans (yes i)) ((sim _).trans (no j))
  have valid (i:R) (j:C) (k:Q) (rk:r i k=true) (ck:c j k=true) :
      val (positive i) (raw k)=true ∧ val (negative j) (raw k)=false := by
    obtain ⟨jj,hh⟩:=of_decide_eq_true rk
    obtain ⟨ii,hg⟩:=of_decide_eq_true ck
    exact ⟨hh ▸ (bits i jj).1,hg ▸ (bits ii j).2⟩
  have rr (i:R) (a b:Q) (lt:a<b) (h:r i a=true) (l:r i b=true) : e a b=true := by
    obtain ⟨j,q⟩:=of_decide_eq_true h
    obtain ⟨k,z⟩:=of_decide_eq_true l
    have diff : pick i j≠pick i k := by rw [q,z]; exact ne_of_lt lt
    exact q ▸ z ▸ row_meet u nd _ _ _ diff
  have cc (j:C) (a b:Q) (lt:a<b) (h:c j a=true) (l:c j b=true) : e a b=false := by
    obtain ⟨i,q⟩:=of_decide_eq_true h
    obtain ⟨k,z⟩:=of_decide_eq_true l
    have diff : pick i j≠pick k j := by rw [q,z];exact ne_of_lt lt
    exact q ▸ z ▸ column_join u nd _ _ _ diff
  apply barred e r c
  · have hp:=path 0 6 12 8
    rw [sym 12 8] at hp
    exact hp
  · have hp:=path 0 8 10 6
    rw [sym 10 6,sym 8 6] at hp
    exact hp
  · have hp:=path 0 8 10 12
    exact hp
  · have hp:=path 0 8 10 14
    exact hp
  · have hp:=path 0 12 10 3
    rw [sym 12 10,sym 10 3,sym 12 3] at hp
    exact hp
  · have hp:=path 3 0 6 10
    rw [sym 3 0] at hp
    exact hp
  · have hp:=path 3 8 10 14
    exact hp
  · have hp:=path 3 10 8 12
    rw [sym 10 8] at hp
    exact hp
  · have hp:=path 3 10 8 14
    rw [sym 10 8] at hp
    exact hp
  · have hp:=path 3 12 0 10
    rw [sym 12 0,sym 3 0,sym 12 10] at hp
    exact hp
  · have hp:=path 6 0 3 8
    rw [sym 6 0,sym 6 3] at hp
    exact hp
  · have hp:=path 6 10 8 12
    rw [sym 10 8] at hp
    exact hp
  · have hp:=path 10 6 0 14
    rw [sym 10 6,sym 6 0,sym 10 0] at hp
    exact hp
  · have hp:=path 10 6 12 14
    rw [sym 10 6] at hp
    exact hp
  · have hp:=path 12 8 10 14
    rw [sym 12 8,sym 12 10] at hp
    exact hp
  · exact rr 0 8 10 (by decide)
  · exact rr 1 0 6 (by decide)
  · exact rr 1 0 10 (by decide)
  · exact rr 1 6 10 (by decide)
  · exact rr 1 10 12 (by decide)
  · exact rr 2 3 10 (by decide)
  · exact rr 2 10 14 (by decide)
  · exact rr 3 0 3 (by decide)
  · exact rr 3 0 8 (by decide)
  · exact rr 3 0 14 (by decide)
  · exact rr 3 3 8 (by decide)
  · exact rr 3 3 12 (by decide)
  · exact rr 3 8 12 (by decide)
  · exact rr 3 8 14 (by decide)
  · exact rr 3 12 14 (by decide)
  · exact cc 0 0 10 (by decide)
  · exact cc 0 8 10 (by decide)
  · exact cc 0 10 12 (by decide)
  · exact cc 1 0 8 (by decide)
  · exact cc 1 3 8 (by decide)
  · exact cc 1 3 12 (by decide)
  · exact cc 1 8 12 (by decide)
  · exact cc 1 8 14 (by decide)
  · exact cc 3 6 8 (by decide)
  · exact cc 5 3 10 (by decide)
  · exact cc 5 8 10 (by decide)
  · exact cc 5 10 14 (by decide)
  · exact cc 6 0 3 (by decide)
  · exact cc 6 0 6 (by decide)
  · exact cc 6 0 14 (by decide)
  · exact cc 6 3 6 (by decide)
  · exact cc 6 3 12 (by decide)
  · exact cc 6 3 14 (by decide)
  · exact cc 6 6 12 (by decide)
  · exact cc 6 6 14 (by decide)
  · exact cc 6 12 14 (by decide)
  · obtain ⟨k,rk,ck⟩:=play 0 1
    have hit:=valid 0 1 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 0)=true ∧ val (negative 1) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 1)=true ∧ val (negative 1) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 2)=true ∧ val (negative 1) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 3)=true ∧ val (negative 1) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 4)=true ∧ val (negative 1) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 5)=true ∧ val (negative 1) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 6)=true ∧ val (negative 1) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 7)=true ∧ val (negative 1) (raw 7)=false)) hit)
    · change r 0 8=true at rk
      change c 1 8=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 9)=true ∧ val (negative 1) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 10)=true ∧ val (negative 1) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 11)=true ∧ val (negative 1) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 12)=true ∧ val (negative 1) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 13)=true ∧ val (negative 1) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 14)=true ∧ val (negative 1) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 15)=true ∧ val (negative 1) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 0 3
    have hit:=valid 0 3 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 0)=true ∧ val (negative 3) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 1)=true ∧ val (negative 3) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 2)=true ∧ val (negative 3) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 3)=true ∧ val (negative 3) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 4)=true ∧ val (negative 3) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 5)=true ∧ val (negative 3) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 6)=true ∧ val (negative 3) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 7)=true ∧ val (negative 3) (raw 7)=false)) hit)
    · change r 0 8=true at rk
      change c 3 8=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 9)=true ∧ val (negative 3) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 10)=true ∧ val (negative 3) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 11)=true ∧ val (negative 3) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 12)=true ∧ val (negative 3) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 13)=true ∧ val (negative 3) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 14)=true ∧ val (negative 3) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 15)=true ∧ val (negative 3) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 0 4
    have hit:=valid 0 4 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 0)=true ∧ val (negative 4) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 1)=true ∧ val (negative 4) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 2)=true ∧ val (negative 4) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 3)=true ∧ val (negative 4) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 4)=true ∧ val (negative 4) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 5)=true ∧ val (negative 4) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 6)=true ∧ val (negative 4) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 7)=true ∧ val (negative 4) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 8)=true ∧ val (negative 4) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 9)=true ∧ val (negative 4) (raw 9)=false)) hit)
    · change r 0 10=true at rk
      change c 4 10=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 11)=true ∧ val (negative 4) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 12)=true ∧ val (negative 4) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 13)=true ∧ val (negative 4) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 14)=true ∧ val (negative 4) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 0) (raw 15)=true ∧ val (negative 4) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 1 1
    have hit:=valid 1 1 k rk ck
    fin_cases k
    · change r 1 0=true at rk
      change c 1 0=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 1)=true ∧ val (negative 1) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 2)=true ∧ val (negative 1) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 3)=true ∧ val (negative 1) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 4)=true ∧ val (negative 1) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 5)=true ∧ val (negative 1) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 6)=true ∧ val (negative 1) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 7)=true ∧ val (negative 1) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 8)=true ∧ val (negative 1) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 9)=true ∧ val (negative 1) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 10)=true ∧ val (negative 1) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 11)=true ∧ val (negative 1) (raw 11)=false)) hit)
    · change r 1 12=true at rk
      change c 1 12=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 13)=true ∧ val (negative 1) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 14)=true ∧ val (negative 1) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 15)=true ∧ val (negative 1) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 1 3
    have hit:=valid 1 3 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 0)=true ∧ val (negative 3) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 1)=true ∧ val (negative 3) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 2)=true ∧ val (negative 3) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 3)=true ∧ val (negative 3) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 4)=true ∧ val (negative 3) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 5)=true ∧ val (negative 3) (raw 5)=false)) hit)
    · change r 1 6=true at rk
      change c 3 6=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 7)=true ∧ val (negative 3) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 8)=true ∧ val (negative 3) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 9)=true ∧ val (negative 3) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 10)=true ∧ val (negative 3) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 11)=true ∧ val (negative 3) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 12)=true ∧ val (negative 3) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 13)=true ∧ val (negative 3) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 14)=true ∧ val (negative 3) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 15)=true ∧ val (negative 3) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 1 5
    have hit:=valid 1 5 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 0)=true ∧ val (negative 5) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 1)=true ∧ val (negative 5) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 2)=true ∧ val (negative 5) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 3)=true ∧ val (negative 5) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 4)=true ∧ val (negative 5) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 5)=true ∧ val (negative 5) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 6)=true ∧ val (negative 5) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 7)=true ∧ val (negative 5) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 8)=true ∧ val (negative 5) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 9)=true ∧ val (negative 5) (raw 9)=false)) hit)
    · change r 1 10=true at rk
      change c 5 10=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 11)=true ∧ val (negative 5) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 12)=true ∧ val (negative 5) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 13)=true ∧ val (negative 5) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 14)=true ∧ val (negative 5) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 1) (raw 15)=true ∧ val (negative 5) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 2 0
    have hit:=valid 2 0 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 0)=true ∧ val (negative 0) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 1)=true ∧ val (negative 0) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 2)=true ∧ val (negative 0) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 3)=true ∧ val (negative 0) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 4)=true ∧ val (negative 0) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 5)=true ∧ val (negative 0) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 6)=true ∧ val (negative 0) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 7)=true ∧ val (negative 0) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 8)=true ∧ val (negative 0) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 9)=true ∧ val (negative 0) (raw 9)=false)) hit)
    · change r 2 10=true at rk
      change c 0 10=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 11)=true ∧ val (negative 0) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 12)=true ∧ val (negative 0) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 13)=true ∧ val (negative 0) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 14)=true ∧ val (negative 0) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 15)=true ∧ val (negative 0) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 2 1
    have hit:=valid 2 1 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 0)=true ∧ val (negative 1) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 1)=true ∧ val (negative 1) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 2)=true ∧ val (negative 1) (raw 2)=false)) hit)
    · change r 2 3=true at rk
      change c 1 3=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 4)=true ∧ val (negative 1) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 5)=true ∧ val (negative 1) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 6)=true ∧ val (negative 1) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 7)=true ∧ val (negative 1) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 8)=true ∧ val (negative 1) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 9)=true ∧ val (negative 1) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 10)=true ∧ val (negative 1) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 11)=true ∧ val (negative 1) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 12)=true ∧ val (negative 1) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 13)=true ∧ val (negative 1) (raw 13)=false)) hit)
    · change r 2 14=true at rk
      change c 1 14=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 15)=true ∧ val (negative 1) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 2 6
    have hit:=valid 2 6 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 0)=true ∧ val (negative 6) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 1)=true ∧ val (negative 6) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 2)=true ∧ val (negative 6) (raw 2)=false)) hit)
    · change r 2 3=true at rk
      change c 6 3=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 4)=true ∧ val (negative 6) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 5)=true ∧ val (negative 6) (raw 5)=false)) hit)
    · change r 2 6=true at rk
      change c 6 6=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 7)=true ∧ val (negative 6) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 8)=true ∧ val (negative 6) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 9)=true ∧ val (negative 6) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 10)=true ∧ val (negative 6) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 11)=true ∧ val (negative 6) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 12)=true ∧ val (negative 6) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 13)=true ∧ val (negative 6) (raw 13)=false)) hit)
    · change r 2 14=true at rk
      change c 6 14=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 2) (raw 15)=true ∧ val (negative 6) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 3 0
    have hit:=valid 3 0 k rk ck
    fin_cases k
    · change r 3 0=true at rk
      change c 0 0=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 1)=true ∧ val (negative 0) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 2)=true ∧ val (negative 0) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 3)=true ∧ val (negative 0) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 4)=true ∧ val (negative 0) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 5)=true ∧ val (negative 0) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 6)=true ∧ val (negative 0) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 7)=true ∧ val (negative 0) (raw 7)=false)) hit)
    · change r 3 8=true at rk
      change c 0 8=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 9)=true ∧ val (negative 0) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 10)=true ∧ val (negative 0) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 11)=true ∧ val (negative 0) (raw 11)=false)) hit)
    · change r 3 12=true at rk
      change c 0 12=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 13)=true ∧ val (negative 0) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 14)=true ∧ val (negative 0) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 15)=true ∧ val (negative 0) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 3 2
    have hit:=valid 3 2 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 0)=true ∧ val (negative 2) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 1)=true ∧ val (negative 2) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 2)=true ∧ val (negative 2) (raw 2)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 3)=true ∧ val (negative 2) (raw 3)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 4)=true ∧ val (negative 2) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 5)=true ∧ val (negative 2) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 6)=true ∧ val (negative 2) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 7)=true ∧ val (negative 2) (raw 7)=false)) hit)
    · change r 3 8=true at rk
      change c 2 8=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 9)=true ∧ val (negative 2) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 10)=true ∧ val (negative 2) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 11)=true ∧ val (negative 2) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 12)=true ∧ val (negative 2) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 13)=true ∧ val (negative 2) (raw 13)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 14)=true ∧ val (negative 2) (raw 14)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 15)=true ∧ val (negative 2) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 3 5
    have hit:=valid 3 5 k rk ck
    fin_cases k
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 0)=true ∧ val (negative 5) (raw 0)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 1)=true ∧ val (negative 5) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 2)=true ∧ val (negative 5) (raw 2)=false)) hit)
    · change r 3 3=true at rk
      change c 5 3=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 4)=true ∧ val (negative 5) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 5)=true ∧ val (negative 5) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 6)=true ∧ val (negative 5) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 7)=true ∧ val (negative 5) (raw 7)=false)) hit)
    · change r 3 8=true at rk
      change c 5 8=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 9)=true ∧ val (negative 5) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 10)=true ∧ val (negative 5) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 11)=true ∧ val (negative 5) (raw 11)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 12)=true ∧ val (negative 5) (raw 12)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 13)=true ∧ val (negative 5) (raw 13)=false)) hit)
    · change r 3 14=true at rk
      change c 5 14=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 15)=true ∧ val (negative 5) (raw 15)=false)) hit)
  · obtain ⟨k,rk,ck⟩:=play 3 6
    have hit:=valid 3 6 k rk ck
    fin_cases k
    · change r 3 0=true at rk
      change c 6 0=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 1)=true ∧ val (negative 6) (raw 1)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 2)=true ∧ val (negative 6) (raw 2)=false)) hit)
    · change r 3 3=true at rk
      change c 6 3=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 4)=true ∧ val (negative 6) (raw 4)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 5)=true ∧ val (negative 6) (raw 5)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 6)=true ∧ val (negative 6) (raw 6)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 7)=true ∧ val (negative 6) (raw 7)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 8)=true ∧ val (negative 6) (raw 8)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 9)=true ∧ val (negative 6) (raw 9)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 10)=true ∧ val (negative 6) (raw 10)=false)) hit)
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 11)=true ∧ val (negative 6) (raw 11)=false)) hit)
    · change r 3 12=true at rk
      change c 6 12=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 13)=true ∧ val (negative 6) (raw 13)=false)) hit)
    · change r 3 14=true at rk
      change c 6 14=true at ck
      simp [rk,ck]
    · exact False.elim ((by decide +kernel : ¬(val (positive 3) (raw 15)=true ∧ val (negative 6) (raw 15)=false)) hit)
end Choice805.FourIsolates
