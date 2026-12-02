import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds
abbrev V (n m : ℕ) := Fin n ⊕ Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Flags {n m : ℕ} (E : Finset (Edge n m)) := {e : Edge n m // e∈E}

def rel {n m} (E : Finset (Edge n m)) : V n m → V n m → Prop
  | .inl p,.inr l => (p,l)∈E
  | .inr l,.inl p => (p,l)∈E
  | _,_ => False
instance {n m} (E : Finset (Edge n m)) (p q : V n m) : Decidable (rel E p q) := by
  cases p <;> cases q <;> unfold rel <;> infer_instance
def squareFree {n m} (E : Finset (Edge n m)) :=
  ∀a b : Fin n, ∀c d : Fin m, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)
def neighborhood {n m} (E : Finset (Edge n m)) (v : V n m) := Finset.univ.filter (rel E v)
theorem flipRel {n m} {E : Finset (Edge n m)} (a b : V n m) : rel E a b ↔ rel E b a := by
  cases a <;> cases b <;> rfl
theorem noLoop {n m} (E : Finset (Edge n m)) (a : V n m) : ¬rel E a a := by
  cases a <;> simp [rel]
theorem codegree {n m} {E : Finset (Edge n m)} (sq : squareFree E)
    (a b : V n m) (ab : a≠b) : (neighborhood E a ∩ neighborhood E b).card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨ac,bc⟩:=Finset.mem_inter.mp hc
  obtain ⟨ad,bd⟩:=Finset.mem_inter.mp hd
  have h₁:=(Finset.mem_filter.mp ac).2
  have h₂:=(Finset.mem_filter.mp ad).2
  have h₃:=(Finset.mem_filter.mp bc).2
  have h₄:=(Finset.mem_filter.mp bd).2
  by_contra cd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [rel, ne_eq, Sum.inl.injEq,Sum.inr.injEq, not_false_eq_true]
  · exact sq _ _ _ _ ab cd ⟨h₁,h₂,h₃,h₄⟩
  · exact sq _ _ _ _ cd ab ⟨h₁,h₃,h₂,h₄⟩

def leftEnd {n m} (e : Edge n m) : V n m := .inl e.1
def rightEnd {n m} (e : Edge n m) : V n m := .inr e.2
def flag {n m} (e : Edge n m) (q : V n m) := decide (q=leftEnd e ∨ q=rightEnd e)
def pick {n m} : V n m →Bool | .inl _=>true | .inr _=>false
def key {n m} (b:Bool) (e:Edge n m) := if b then leftEnd e else rightEnd e
def value {n m} (b:Bool) (e:Edge n m) := if b then rightEnd e else leftEnd e
theorem recover {n m} (b:Bool) (e f:Edge n m) (hk:key b e=key b f) (hv:value b e=value b f) : e=f := by
  cases b <;> apply Prod.ext <;> simp_all [key,value,leftEnd,rightEnd]
theorem own {n m} {E : Finset (Edge n m)} {c j : V n m} {e : Edge n m}
    (cj : rel E c j) (ce : flag e c=true) (je : flag e j=true) :
    key (pick c) e=c ∧ value (pick c) e=j := by
  have ne : c≠j := fun h=>noLoop E j (h ▸ cj)
  simp only [flag,decide_eq_true_eq] at ce je
  rcases ce with rfl|rfl <;> rcases je with rfl|rfl <;> simp_all [pick,key,value,leftEnd,rightEnd]

theorem narrow {n m} {E : Finset (Edge n m)} (sq : squareFree E) (A B : Finset (V n m))
    (ok : ∀a∈A,∀b∈B,rel E a b) : A.card≤1 ∨ B.card≤1 := by
  by_cases small : A.card≤1
  · exact Or.inl small
  obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
  right
  apply (Finset.card_le_card (t:=neighborhood E a ∩ neighborhood E b) _).trans (codegree sq a b ab)
  intro x hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok a ha x hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok b hb x hx⟩⟩
end PEqualNP.Outside.L_meta_17681.Generation
namespace PEqualNP.Outside.L_meta_17681.Generation
inductive GateView (α : Type) (w : ℕ) where
  | zero
  | input (q : α)
  | meet (a b : ℕ) (ha:a<w) (hb:b<w)
  | join (a b : ℕ) (ha:a<w) (hb:b<w)
structure Tape (α : Type) where
  view : ∀w,GateView α w
  ors : Finset ℕ
  ands : Finset ℕ
  orMem : ∀w a b ha hb, view w=.join a b ha hb → w∈ors
  andMem : ∀w a b ha hb, view w=.meet a b ha hb → w∈ands
namespace Tape
variable {α : Type} [DecidableEq α]
def eval (D : Tape α) (x : α→Bool) (w : ℕ) : Bool :=
  match D.view w with
  | .zero => false
  | .input q => x q
  | .meet a b _ _ => D.eval x a && D.eval x b
  | .join a b _ _ => D.eval x a || D.eval x b
termination_by w
def raw (D : Tape α) (w : ℕ) : Finset α :=
  match D.view w with
  | .zero => ∅
  | .input q => {q}
  | .meet .. => ∅
  | .join a b _ _ => D.raw a ∪ D.raw b
termination_by w
def Meet (D : Tape α) (w : ℕ) := ∃a b, ∃ha:a<w,∃hb:b<w,D.view w=.meet a b ha hb
theorem firstRead (D : Tape α) (x : α→Bool) (k : ℕ) (quiet : ∀j,D.Meet j → j<k → D.eval x j=false) :
    ∀w,w<k → D.eval x w=true → ∃j∈D.raw w,x j=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro wk hit
    rw [raw]
    cases h:D.view w with
    | zero => rw [eval,h] at hit; contradiction
    | input q => exact ⟨q,by simp,by simpa only [eval,h] using hit⟩
    | meet a b ha hb => exact (by have z:=quiet w ⟨a,b,ha,hb,h⟩ wk; simp_all : False).elim
    | join a b ha hb =>
      rw [eval,h,Bool.or_eq_true] at hit
      rcases hit with x|y
      · obtain ⟨j,hj,t⟩:=ih a ha (lt_trans ha wk) x
        exact ⟨j,Finset.mem_union_left _ hj,t⟩
      · obtain ⟨j,hj,t⟩:=ih b hb (lt_trans hb wk) y
        exact ⟨j,Finset.mem_union_right _ hj,t⟩
theorem fires (D : Tape α) (x:α→Bool) (w:ℕ) : ∀q∈D.raw w, x q=true → D.eval x w=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [raw,eval]
    cases h:D.view w with
    | zero => simp
    | input q => simp
    | meet a b ha hb => simp
    | join a b ha hb =>
      intro q hq hqv
      rcases Finset.mem_union.mp hq with l|r
      · exact Bool.or_eq_true.mpr (Or.inl (ih a ha q l hqv))
      · exact Bool.or_eq_true.mpr (Or.inr (ih b hb q r hqv))
end Tape
end PEqualNP.Outside.L_meta_17681.Generation
