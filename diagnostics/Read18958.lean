import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18958.Read
abbrev I := Fin 4
def raw (i : I) := ([11,28,49,38] : List Nat)[i.val]?.getD 0
def code (S : Finset I) : Nat :=
  (if 0∈S then 1 else 0)+(if 1∈S then 2 else 0)+(if 2∈S then 4 else 0)+(if 3∈S then 8 else 0)
def data : Array (List Nat) := #[[0, 63],[0, 11, 63],[0, 28, 63],[0, 8, 11, 28, 31, 63],[0, 49, 63],[0, 1, 11, 49, 59, 63],[0, 16, 28, 49, 61, 63],[0, 1, 8, 9, 11, 16, 17, 24, 27, 28, 29, 31, 49, 57, 59, 61, 63],[0, 38, 63],[0, 2, 11, 38, 47, 63],[0, 4, 28, 38, 62, 63],[0, 2, 4, 6, 8, 10, 11, 12, 15, 28, 30, 31, 38, 46, 47, 62, 63],[0, 32, 38, 49, 55, 63],[0, 1, 2, 3, 11, 32, 33, 34, 38, 39, 43, 47, 49, 51, 55, 59, 63],[0, 4, 16, 20, 28, 32, 36, 38, 48, 49, 53, 54, 55, 60, 61, 62, 63],[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 43, 45, 46, 47, 48, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]]
def vals (S : Finset I) := data[code S]?.getD []
def tested (d : Nat) := (List.finRange 6).any fun (k : Fin 6) => d.testBit k.val != (7 : Nat).testBit k.val
theorem leafTable : 0∈vals ∅ ∧ 63∈vals ∅ ∧ ∀i : I, raw i∈vals {i} := by decide +kernel
theorem exitTable : ∀ S : Finset I, (vals S).all tested = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem joinTable : ∀ S U : Finset I, Disjoint S U →
  (vals S).all (fun a => (vals U).all (fun b =>
    decide ((a &&& b)∈vals (S∪U) ∧ (a ||| b)∈vals (S∪U)))) = true := by decide +kernel
inductive Form where
  | zero | one | var (i : I) | conj (p q : Form) | disj (p q : Form)
def vars : Form → List I
  | .zero | .one => []
  | .var i => [i]
  | .conj p q | .disj p q => vars p ++ vars q
def eval (x : I → Bool) : Form → Bool
  | .zero => false
  | .one => true
  | .var i => x i
  | .conj p q => eval x p && eval x q
  | .disj p q => eval x p || eval x q
def sig : Form → Nat
  | .zero => 0
  | .one => 63
  | .var i => raw i
  | .conj p q => sig p &&& sig q
  | .disj p q => sig p ||| sig q
def input (k : Fin 6) (i : I) := (raw i).testBit k.val
theorem bit (F : Form) (k : Fin 6) : (sig F).testBit k.val=eval (input k) F := by
  induction F with
  | zero => simp [sig,eval]
  | one => exact (by decide +kernel : ∀ j : Fin 6, (63 : Nat).testBit j.val=true) k
  | var i => rfl
  | conj p q a b => simp only [sig,eval,Nat.testBit_and,a,b]
  | disj p q a b => simp only [sig,eval,Nat.testBit_or,a,b]
theorem combine {p q : Form} (n : (vars p++vars q).Nodup)
    (a : (vars p).Nodup → sig p∈vals (vars p).toFinset)
    (b : (vars q).Nodup → sig q∈vals (vars q).toFinset) :
    (sig p &&& sig q)∈vals ((vars p++vars q).toFinset) ∧
    (sig p ||| sig q)∈vals ((vars p++vars q).toFinset) := by
  obtain ⟨np,nq,h⟩ := List.nodup_append.mp n
  have dj : Disjoint (vars p).toFinset (vars q).toFinset := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact h i (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp hj) rfl
  have c := List.all_eq_true.mp (joinTable _ _ dj) _ (a np)
  have e := of_decide_eq_true (List.all_eq_true.mp c _ (b nq))
  simpa using e
theorem sound (F : Form) (nd : (vars F).Nodup) : sig F∈vals (vars F).toFinset := by
  induction F with
  | zero => simpa [sig,vars] using leafTable.1
  | one => simpa [sig,vars] using leafTable.2.1
  | var i => simpa [sig,vars] using leafTable.2.2 i
  | conj p q a b => exact (combine nd a b).1
  | disj p q a b => exact (combine nd a b).2
theorem noReadOnce (F : Form) (nd : (vars F).Nodup) :
    ∃ k : Fin 6, eval (input k) F ≠ (7 : Nat).testBit k.val := by
  have h := List.all_eq_true.mp (exitTable _) _ (sound F nd)
  obtain ⟨k,_,bad⟩ := List.any_eq_true.mp h
  exact ⟨k,by simpa [bit] using bad⟩
end PEqualNP.Outside.L_meta_18958.Read
