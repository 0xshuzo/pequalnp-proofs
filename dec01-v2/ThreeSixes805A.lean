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
namespace Choice805.ExtraCut
open Choice805.SlotRelabel
abbrev Atom := Fin 24
abbrev V := Fin 12
abbrev Name := Sum V (Fin 5)
def neg (i : V) : Atom := ⟨i.val,by omega⟩
def raw (e : Fin 5 → Atom) : Name → Atom := Sum.elim neg e
def sees (n : Nat) (a : Atom) : Bool := if a.val<12 then !n.testBit a.val else n.testBit (a.val-12)
structure Cut where
  p : Nat
  r : Nat
  q : Nat
  n : Nat
  ql : Nat
  qr : Nat
  i : V
  j : V
  extras : List Atom

def single (p n : Nat) (k : V) (avoid : List Atom) : Prop :=
  (∀ i : V, sees p (neg i)=true → sees n (neg i)=false → i=k) ∧
    (∀ a : Atom, sees p a=true → sees n a=false → a∈avoid)
private instance (p n : Nat) (k : V) (a : List Atom) : Decidable (single p n k a) := by unfold single;infer_instance
def valid (b : Cut) := b.i≠b.j ∧ single b.p b.n b.i b.extras ∧ single b.r b.n b.j b.extras ∧
    single b.q b.ql b.i b.extras ∧ single b.q b.qr b.j b.extras
private instance (b : Cut) : Decidable (valid b) := by unfold valid;infer_instance

theorem forced (t : Choice805.SlotRelabel.Tree Name) (nd : t.leaves.Nodup) (extra : Fin 5 → Atom)
    (b : Cut) (ok : valid b)
    (yp : t.eval (sees b.p ∘ raw extra)=true)
    (yr : t.eval (sees b.r ∘ raw extra)=true)
    (yq : t.eval (sees b.q ∘ raw extra)=true)
    (nn : t.eval (sees b.n ∘ raw extra)=false)
    (nl : t.eval (sees b.ql ∘ raw extra)=false)
    (nr : t.eval (sees b.qr ∘ raw extra)=false) :
    ∃ k : Fin 5, extra k∈b.extras := by
  by_contra! absent
  let pick := fun (p n : Nat) => answer (sees p ∘ raw extra) (sees n ∘ raw extra) t
  have get (p n : Nat) (i : V) (one : single p n i b.extras)
      (yp : t.eval (sees p ∘ raw extra)=true) (nn : t.eval (sees n ∘ raw extra)=false) :
      pick p n = Sum.inl i := by
    have diff : sees p (raw extra (pick p n))=true ∧ sees n (raw extra (pick p n))=false := success t _ _ yp nn
    cases eq : pick p n with
    | inl k =>
      rw [eq] at diff
      exact congrArg Sum.inl (one.1 k diff.1 diff.2)
    | inr k =>
      rw [eq] at diff
      exact (absent k (one.2 _ diff.1 diff.2)).elim
  obtain ⟨ij,ap,ar,aq,bq⟩:=ok
  have pn:=get _ _ _ ap yp nn
  have rn:=get _ _ _ ar yr nn
  have ql:=get _ _ _ aq yq nl
  have qr:=get _ _ _ bq yq nr
  have d1 : pick b.p b.n ≠ pick b.r b.n := by rw [pn,rn];simpa using ij
  have d2 : pick b.q b.ql ≠ pick b.q b.qr := by rw [ql,qr];simpa using ij
  have tru : meetAt t (pick b.q b.ql) (pick b.q b.qr)=true := row_meet t nd _ _ _ d2
  have fal : meetAt t (pick b.p b.n) (pick b.r b.n)=false := column_join t nd _ _ _ d1
  rw [ql,qr] at tru
  rw [pn,rn,tru] at fal
  contradiction

def blocks : Nat → List (List Atom) → Bool
  | _, [] => false
  | 0, _::_ => true
  | k+1, s::ss => s.all (fun a => blocks k (ss.filter (fun r => decide (a∉r))))

theorem blocks_sound (k : Nat) (ss : List (List Atom)) (x : Finset Atom) (cap : x.card≤k)
    (yes : blocks k ss=true) (hit : ∀ s∈ss,∃ a∈s,a∈x) : False := by
  induction k generalizing x ss with
  | zero =>
    cases ss with
    | nil => simp [blocks] at yes
    | cons s rest =>
      obtain ⟨a,_,hx⟩:=hit s (List.mem_cons_self ..)
      have cp:=Finset.card_pos.mpr ⟨a,hx⟩
      omega
  | succ k ih =>
    cases ss with
    | nil => simp [blocks] at yes
    | cons s ss =>
      obtain ⟨a,ha,hx⟩:=hit s (List.mem_cons_self ..)
      have next:=List.all_eq_true.mp yes a ha
      apply ih _ (x.erase a) (by rw [Finset.card_erase_of_mem hx];omega) next
      intro r hr
      obtain ⟨mem,occ⟩:=List.mem_filter.mp hr
      have absent : a∉r := of_decide_eq_true occ
      obtain ⟨b,br,bx⟩:=hit r (List.mem_cons_of_mem s mem)
      exact ⟨b,br,Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ br),bx⟩⟩

private def passed (b : Cut) (ps ns : List Nat) :=
  decide (valid b ∧ b.p∈ps ∧ b.r∈ps ∧ b.q∈ps ∧ b.n∈ns ∧ b.ql∈ns ∧ b.qr∈ns)
theorem apply_cuts (cs : List Cut) (ps ns : List Nat) (check : cs.all (fun c => passed c ps ns)=true)
    (expensive : blocks 5 (cs.map Cut.extras)=true)
    (t : Choice805.SlotRelabel.Tree Name) (nd : t.leaves.Nodup) (e : Fin 5 → Atom)
    (on : ∀ p∈ps,t.eval (sees p ∘ raw e)=true) (off : ∀ n∈ns,t.eval (sees n ∘ raw e)=false) : False := by
  let used := Finset.univ.image e
  have cap : used.card≤5 := by simpa [used] using Finset.card_image_le (s:=Finset.univ) (f:=e)
  apply blocks_sound 5 _ used cap expensive
  intro s hs
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hs
  obtain ⟨ok,p,r,q,n,l,h⟩:=of_decide_eq_true (List.all_eq_true.mp check b hb)
  obtain ⟨k,ak⟩:=forced t nd e b ok (on _ p) (on _ r) (on _ q) (off _ n) (off _ l) (off _ h)
  exact ⟨e k,ak,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩

namespace Pattern95
def positive : List Nat := [585, 673, 785, 1121, 1169, 2129]
def negative : List Nat := [105, 177, 401, 537, 593, 601, 609, 617, 649, 657, 681, 689, 713, 737, 793, 817, 841, 913, 1105, 1137, 1233, 1297, 1553, 1609, 1633, 1681, 1697, 2121, 2145, 2321, 2633, 2641, 2721, 3089, 3153]
private def cuts : List Cut := [
  ⟨585,673,785,649,913,793,7,3,[3, 7, 17, 18]⟩,
  ⟨1121,1169,673,1105,689,737,4,6,[4, 6, 17, 19]⟩,
  ⟨1169,2129,585,3089,2633,1609,11,10,[10, 11, 18, 19]⟩,
  ⟨673,785,585,657,601,713,4,7,[4, 7, 17, 20]⟩,
  ⟨585,785,673,537,689,681,4,3,[3, 4, 18, 20]⟩,
  ⟨785,1169,2129,1553,3153,2641,10,9,[9, 10, 19, 20]⟩,
  ⟨585,2129,673,2121,2721,681,11,3,[3, 11, 16, 21]⟩,
  ⟨785,2129,585,2321,2633,841,11,8,[8, 11, 18, 21]⟩,
  ⟨785,1169,585,1297,1609,841,10,8,[8, 10, 19, 21]⟩,
  ⟨1121,2129,585,2145,2633,617,11,5,[5, 11, 16, 22]⟩,
  ⟨673,1121,1169,609,1233,1681,6,9,[6, 9, 19, 22]⟩,
  ⟨585,1121,785,105,817,793,5,3,[3, 5, 21, 22]⟩,
  ⟨673,1169,585,177,601,617,4,5,[4, 5, 21, 22]⟩,
  ⟨785,1169,585,401,713,841,7,8,[7, 8, 21, 22]⟩,
  ⟨585,2129,1121,593,1137,1633,4,9,[4, 9, 15, 23]⟩,
  ⟨1169,2129,673,1105,737,1697,6,10,[6, 10, 19, 23]⟩,
  ⟨785,2129,1169,593,1233,1681,6,9,[6, 9, 20, 23]⟩]

private theorem local_valid : cuts.all (fun c=>passed c positive negative)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
private theorem needs_six : blocks 5 (cuts.map Cut.extras)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
theorem excluded (t : Choice805.SlotRelabel.Tree Name) (nd : t.leaves.Nodup) (extra : Fin 5 → Atom)
    (on : ∀ w∈positive, t.eval (sees w ∘ raw extra)=true)
    (off : ∀ w∈negative, t.eval (sees w ∘ raw extra)=false) : False :=
  apply_cuts cuts positive negative local_valid needs_six t nd extra on off
end Pattern95

namespace Pattern111
def positive : List Nat := [585, 673, 785, 1121, 1289, 2129]
def negative : List Nat := [113, 593, 601, 609, 617, 681, 689, 713, 737, 777, 793, 817, 841, 849, 929, 1065, 1097, 1105, 1137, 1185, 1321, 1353, 1377, 1609, 1633, 1697, 1801, 2121, 2321, 2633, 2721, 3137]
private def cuts : List Cut := [
  ⟨1121,2129,585,3137,2633,1609,11,10,[10, 11, 16, 17]⟩,
  ⟨585,785,673,777,929,681,8,3,[3, 8, 16, 18]⟩,
  ⟨585,673,785,609,817,849,5,6,[5, 6, 15, 19]⟩,
  ⟨585,785,673,593,689,737,4,6,[4, 6, 15, 20]⟩,
  ⟨1121,1289,673,1097,681,737,3,6,[3, 6, 17, 20]⟩,
  ⟨1121,1289,785,1065,793,817,3,5,[3, 5, 18, 20]⟩,
  ⟨585,2129,673,2121,2721,681,11,3,[3, 11, 16, 21]⟩,
  ⟨585,1121,673,1097,1697,681,10,3,[3, 10, 17, 21]⟩,
  ⟨673,1121,585,1185,1609,713,10,7,[7, 10, 18, 21]⟩,
  ⟨785,2129,585,2321,2633,841,11,8,[8, 11, 18, 21]⟩,
  ⟨585,1121,1289,609,1321,1801,5,9,[5, 9, 15, 22]⟩,
  ⟨585,1289,1121,777,1377,1633,8,9,[8, 9, 18, 22]⟩,
  ⟨673,1121,1289,609,1353,1801,6,9,[6, 9, 19, 22]⟩,
  ⟨585,2129,1121,593,1137,1633,4,9,[4, 9, 15, 23]⟩,
  ⟨1121,2129,585,1105,601,1609,4,10,[4, 10, 17, 23]⟩,
  ⟨785,2129,1289,593,1353,1801,6,9,[6, 9, 20, 23]⟩,
  ⟨1121,2129,585,113,601,617,4,5,[4, 5, 22, 23]⟩]

private theorem local_valid : cuts.all (fun c=>passed c positive negative)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
private theorem needs_six : blocks 5 (cuts.map Cut.extras)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
theorem excluded (t : Choice805.SlotRelabel.Tree Name) (nd : t.leaves.Nodup) (extra : Fin 5 → Atom)
    (on : ∀ w∈positive, t.eval (sees w ∘ raw extra)=true)
    (off : ∀ w∈negative, t.eval (sees w ∘ raw extra)=false) : False :=
  apply_cuts cuts positive negative local_valid needs_six t nd extra on off
end Pattern111

namespace Pattern238
def positive : List Nat := [673, 785, 1121, 1289, 2129, 2185]
def negative : List Nat := [169, 225, 281, 337, 593, 649, 657, 681, 689, 737, 777, 793, 801, 817, 849, 913, 929, 1105, 1129, 1137, 1161, 1249, 1297, 1313, 1353, 1569, 1633, 1697, 1801, 1809, 2145, 2161, 2209, 2313, 2321, 2385, 2641, 2721, 2833, 3081, 3153]
private def cuts : List Cut := [
  ⟨1121,1289,2129,1313,2385,2161,8,5,[5, 8, 15, 18]⟩,
  ⟨673,785,2129,801,2385,2161,8,5,[5, 8, 16, 19]⟩,
  ⟨673,1121,2129,1569,3153,2641,10,9,[9, 10, 18, 19]⟩,
  ⟨673,785,1121,657,1137,1249,4,7,[4, 7, 17, 20]⟩,
  ⟨1289,2185,673,3081,2721,1697,11,10,[10, 11, 19, 20]⟩,
  ⟨785,1289,673,1297,1697,689,10,4,[4, 10, 15, 21]⟩,
  ⟨673,2185,785,2209,2833,817,11,5,[5, 11, 15, 21]⟩,
  ⟨785,2129,673,2321,2721,929,11,8,[8, 11, 18, 21]⟩,
  ⟨785,1289,1121,777,1129,1633,3,9,[3, 9, 16, 22]⟩,
  ⟨1121,2129,785,2145,2833,817,11,5,[5, 11, 16, 22]⟩,
  ⟨1289,2185,673,2313,2721,929,11,8,[8, 11, 19, 22]⟩,
  ⟨785,1289,673,281,681,689,3,4,[3, 4, 21, 22]⟩,
  ⟨673,1121,785,225,849,913,6,7,[6, 7, 21, 22]⟩,
  ⟨673,2185,1121,649,1129,1633,3,9,[3, 9, 17, 23]⟩,
  ⟨1121,2129,673,1105,689,1697,4,10,[4, 10, 17, 23]⟩,
  ⟨785,2129,1289,593,1353,1801,6,9,[6, 9, 20, 23]⟩,
  ⟨1289,2185,785,1161,913,1809,7,10,[7, 10, 20, 23]⟩,
  ⟨673,2185,785,169,793,817,3,5,[3, 5, 21, 23]⟩,
  ⟨785,2129,673,337,737,929,6,8,[6, 8, 21, 23]⟩]

private theorem local_valid : cuts.all (fun c=>passed c positive negative)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
private theorem needs_six : blocks 5 (cuts.map Cut.extras)=true := by
  set_option maxRecDepth 16000 in set_option maxHeartbeats 0 in decide +kernel
theorem excluded (t : Choice805.SlotRelabel.Tree Name) (nd : t.leaves.Nodup) (extra : Fin 5 → Atom)
    (on : ∀ w∈positive, t.eval (sees w ∘ raw extra)=true)
    (off : ∀ w∈negative, t.eval (sees w ∘ raw extra)=false) : False :=
  apply_cuts cuts positive negative local_valid needs_six t nd extra on off
end Pattern238
end Choice805.ExtraCut
