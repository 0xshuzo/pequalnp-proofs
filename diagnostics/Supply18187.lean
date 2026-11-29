import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187
namespace Paid17719

inductive Reach {α : Type} (op : Bool → α → α → α) (goal : α) : Nat → Set α → Prop
  | out {k S} (h : goal ∈ S) : Reach op goal k S
  | gate {k S a b} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
      (h : Reach op goal k (insert (op d a b) S)) : Reach op goal (k+1) S

end Paid17719
end PEqualNP.Outside.L_meta_18187
namespace PEqualNP.Outside.L_meta_18187.Prep
open Paid17719
def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
theorem prod_conj (d a b : Nat) : produce d a b=conj (decide (d=0)) a b := by
  by_cases h : d=0 <;> simp [produce,conj,h]
inductive Builds (roots : List Nat) : Nat → List Nat → Prop
  | start : Builds roots 0 roots
  | put {k B a b} (d : Bool) : Builds roots k B → a∈B → b∈B → Builds roots (k+1) (conj d a b :: B)

theorem append_run {raw m B} (prep : Builds raw m B) {g k} (tail : Reach conj g k {w | w∈B}) :
    Reach conj g (m+k) {w | w∈raw} := by
  induction prep generalizing k with
  | start => simpa using tail
  | @put m B a b d built ha hb ih =>
    have rr : Reach conj g k (insert (conj d a b) {w | w∈B}) := by
      convert tail using 1
      ext w; simp
    have c := ih (.gate d ha hb rr)
    simpa only [Nat.succ_add,Nat.add_succ] using c

def update (bank : List Nat) (mask d : Nat) (p : Bool × List Nat) (item : Nat × Nat) :=
  let (c,i) := item
  if mask.testBit i then
    let a := bank.getD (c%32) 0 &&& d
    let b := bank.getD (c/32%32) 0 &&& d
    (p.1 && p.2.contains a && p.2.contains b,produce (c/1024) a b :: p.2)
  else p
theorem ok_initial (bank : List Nat) (mask d : Nat) (cs : List (Nat × Nat)) (p : Bool × List Nat)
    (h : (cs.foldl (update bank mask d) p).1=true) : p.1=true := by
  induction cs generalizing p with
  | nil => exact h
  | cons a cs ih =>
    have e := ih (update bank mask d p a) h
    cases sel : mask.testBit a.2 <;> simp [update,sel] at e <;> tauto

theorem make (bank raw : List Nat) (mask d : Nat) (cs : List (Nat × Nat)) {p : Bool × List Nat} {k}
    (start : Builds raw k p.2) (h : (cs.foldl (update bank mask d) p).1=true) :
    Builds raw (k+cs.countP (fun (x : Nat × Nat) => mask.testBit x.2)) (cs.foldl (update bank mask d) p).2 := by
  induction cs generalizing k p with
  | nil => simpa using start
  | cons item cs ih =>
    rcases item with ⟨c,i⟩
    let next := update bank mask d p (c,i)
    have hn : next.1=true := ok_initial bank mask d cs next h
    cases sel : mask.testBit i with
    | false =>
      have eq : next=p := by simp [next,update,sel]
      have later := ih (p:=next) (k:=k) (eq.symm ▸ start) h
      simpa only [List.countP_cons,sel,Bool.false_eq_true,if_false,List.foldl_cons] using later
    | true =>
      let a := bank.getD (c%32) 0 &&& d
      let b := bank.getD (c/32%32) 0 &&& d
      have m : (p.1 && p.2.contains a && p.2.contains b)=true := by simpa [a,b,next,update,sel] using hn
      have A : a∈p.2 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp m).1).2
      have B : b∈p.2 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp m).2
      have step : Builds raw (k+1) next.2 := by
        change Builds raw (k+1) (update bank mask d p (c,i)).2
        simp only [update,sel,if_true]
        rw [prod_conj]
        exact .put _ start A B
      have later := ih (p:=next) step h
      simpa [List.countP_cons,sel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later
end PEqualNP.Outside.L_meta_18187.Prep
