import PEqualNP.Defs

namespace CommonEdges9743
variable {V : Type} [DecidableEq V]

def Linked (E : Finset (V×V)) (S : Finset V) := ∀ c : V→Bool,
  (∀ e∈E, e.1∈S → e.2∈S → c e.1=c e.2) → ∀ u∈S, ∀ v∈S,c u=c v

inductive UnionProgram (V : Type) [DecidableEq V] : List (Finset V) → Nat → Prop
  | start {xs} : (∀ S∈xs,∃ v,S={v}) → UnionProgram V xs 0
  | add {xs k A B} : UnionProgram V xs k → A∈xs → B∈xs → UnionProgram V ((A∪B)::xs) (k+1)

theorem survives {E F : Finset (V×V)} {S : Finset V} (inc : E⊆F) (ln : Linked E S) : Linked F S := by
  intro c good
  exact ln c (fun e he=>good e (inc he))

theorem joined {E : Finset (V×V)} {A B : Finset V} {a b : V} (ha : a∈A) (hb : b∈B)
    (ca : Linked E A) (cb : Linked E B) : Linked (insert (a,b) E) (A∪B) := by
  intro c agree u hu v hv
  have la := ca c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_left _ x) (Finset.mem_union_left _ y))
  have lb := cb c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_right _ x) (Finset.mem_union_right _ y))
  have eq : c a=c b := agree (a,b) (Finset.mem_insert_self _ _)
    (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
  rcases Finset.mem_union.mp hu with au|bu <;> rcases Finset.mem_union.mp hv with av|bv
  · exact la _ au _ av
  · exact (la _ au _ ha).trans (eq.trans (lb _ hb _ bv))
  · exact (lb _ bu _ hb).trans (eq.symm.trans (la _ ha _ av))
  · exact lb _ bu _ bv

theorem common {xs : List (Finset V)} {k : Nat} (H : UnionProgram V xs k) :
    ∃ E : Finset (V×V), E.card≤k ∧ ∀ S∈xs, S.Nonempty ∧ Linked E S := by
  classical
  induction H with
  | start singles =>
    refine ⟨∅,by simp,?_⟩
    intro S h
    obtain ⟨v,rfl⟩:=singles S h
    refine ⟨⟨v,by simp⟩,?_⟩
    intro c _ u hu w hw
    rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hw]
  | @add xs k A B old ha hb ih =>
    obtain ⟨E,sz,ln⟩:=ih
    obtain ⟨⟨a,am⟩,ca⟩:=ln A ha
    obtain ⟨⟨b,bm⟩,cb⟩:=ln B hb
    refine ⟨insert (a,b) E,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right sz 1)
    · intro S mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨⟨a,Finset.mem_union_left _ am⟩,joined am bm ca cb⟩
      · exact ⟨(ln _ m).1,survives (Finset.subset_insert _ _) (ln _ m).2⟩

theorem separates {E : Finset (V×V)} {S : Finset V} (ln : Linked E S) (c : V→Bool)
    {u v : V} (hu : u∈S) (hv : v∈S) (diff : c u≠c v) :
    ∃ e∈E,e.1∈S ∧ e.2∈S ∧ c e.1≠c e.2 := by
  classical
  by_contra! no
  exact diff (ln c (fun e m a b=>no e m a b) _ hu _ hv)
end CommonEdges9743
namespace CommonEdges9743
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

theorem singleLink (E : Finset (Nat×Nat)) (i : Nat) : Linked E {i} := by
  intro c _ u hu v hv
  rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hv]
theorem emptyLink (E : Finset (Nat×Nat)) : Linked E (∅ : Finset Nat) := by
  intro _ _ u h
  exact False.elim (Finset.notMem_empty _ h)

def readPort (ws : List (Finset Nat)) (a : Nat) : Finset Nat := ws.getD a {0}
def operands (ws : List (Finset Nat)) : List Nat→Finset Nat
  | [] => ∅
  | a::l => readPort ws a ∪ operands ws l
def portStep (pick : Gate→Bool) (ws : List (Finset Nat)) (g : Gate) :=
  ws ++ [if pick g then operands ws g.inputs else {ws.length+1}]
def footprints (pick : Gate→Bool) (n : Nat) (C : Circuit) :=
  C.gates.foldl (portStep pick) ((List.range n).map fun a=>({a+1} : Finset Nat))

theorem portLink {E : Finset (Nat×Nat)} (ws : List (Finset Nat)) (h : ∀S∈ws,Linked E S)
    (i : Nat) : Linked E (readPort ws i) := by
  induction ws generalizing i with
  | nil => exact singleLink _ _
  | cons a as ih =>
    cases i with
    | zero => exact h _ List.mem_cons_self
    | succ k => exact ih (fun S m=>h S (List.mem_cons_of_mem _ m)) k

theorem payUnion (E : Finset (Nat×Nat)) (A B : Finset Nat) (hA : Linked E A) (hB : Linked E B) :
    ∃ F : Finset (Nat×Nat), E⊆F ∧ F.card≤E.card+1 ∧ Linked F (A∪B) := by
  classical
  by_cases aa : A.Nonempty
  · by_cases bb : B.Nonempty
    · obtain ⟨a,am⟩:=aa
      obtain ⟨b,bm⟩:=bb
      exact ⟨insert (a,b) E,Finset.subset_insert _ _,Finset.card_insert_le _ _,joined am bm hA hB⟩
    · have z : B=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v m=>bb ⟨v,m⟩)
      exact ⟨E,fun _ m=>m,by omega,by simpa [z] using hA⟩
  · have z : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v m=>aa ⟨v,m⟩)
    exact ⟨E,fun _ m=>m,by omega,by simpa [z] using hB⟩

theorem stepLedger (pick : Gate→Bool) (g : Gate) (ws : List (Finset Nat)) (E : Finset (Nat×Nat))
    (old : ∀S∈ws,Linked E S) (arity : g.inputs.length≤2) :
    ∃ F : Finset (Nat×Nat), E⊆F ∧ F.card≤E.card+(if pick g then 1 else 0) ∧
      ∀S∈portStep pick ws g,Linked F S := by
  classical
  have put (F : Finset (Nat×Nat)) (sub : E⊆F)
      (head : Linked F (if pick g then operands ws g.inputs else {ws.length+1})) :
      ∀S∈portStep pick ws g,Linked F S := by
    intro S sm
    rcases List.mem_append.mp sm with prev|now
    · exact survives sub (old S prev)
    · have eq : S=(if pick g then operands ws g.inputs else {ws.length+1}) := List.mem_singleton.mp now
      simpa [eq] using head
  cases select : pick g with
  | false =>
    exact ⟨E,fun _ m=>m,by simp [select],put E (fun _ m=>m) (by simp [select,singleLink])⟩
  | true =>
    cases hc : g.inputs with
    | nil =>
      exact ⟨E,fun _ m=>m,by simp [select],put E (fun _ m=>m) (by simpa [select,hc,operands] using emptyLink E)⟩
    | cons a tl =>
      cases tl with
      | nil =>
        exact ⟨E,fun _ m=>m,by simp [select],put E (fun _ m=>m) (by simpa [select,hc,operands] using portLink ws old a)⟩
      | cons b rem =>
        have eq : rem=[] := by cases rem <;> simp_all
        subst rem
        obtain ⟨F,sub,lim,yes⟩:=payUnion E _ _ (portLink ws old a) (portLink ws old b)
        exact ⟨F,sub,by simpa [select] using lim,put F sub (by simpa [select,hc,operands] using yes)⟩

theorem physicalLedger (pick : Gate→Bool) (C : Circuit) (arity : Monotone2 C) (n : Nat) :
    ∃ E : Finset (Nat×Nat), E.card≤(C.gates.filter pick).length ∧
      ∀ S∈footprints pick n C,Linked E S := by
  classical
  have loop (gs : List Gate) (ws : List (Finset Nat)) (E : Finset (Nat×Nat))
      (good : ∀g∈gs,g.inputs.length≤2) (old : ∀S∈ws,Linked E S) :
      ∃ F : Finset (Nat×Nat), F.card≤E.card+(gs.filter pick).length ∧
        ∀ S∈gs.foldl (portStep pick) ws,Linked F S := by
    induction gs generalizing ws E with
    | nil => exact ⟨E,by simp,old⟩
    | cons g gs ih =>
      obtain ⟨M,_,sz,valid⟩:=stepLedger pick g ws E old (good g List.mem_cons_self)
      obtain ⟨F,sz',ok⟩:=ih (portStep pick ws g) M (fun h m=>good h (List.mem_cons_of_mem _ m)) valid
      refine ⟨F,?_,ok⟩
      cases e : pick g <;> simp [e] at sz ⊢ <;> omega
  obtain ⟨F,sz,ok⟩:=loop C.gates ((List.range n).map fun a=>({a+1} : Finset Nat)) ∅
    (fun g gm=>(arity _ gm).2) (by
      intro S sm
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp sm
      exact singleLink _ _)
  exact ⟨F,by simpa using sz,ok⟩
end CommonEdges9743
