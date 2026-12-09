import Mathlib

namespace ExplicitIndex

/-- Positions of literals can repeat a variable. Each sign gives its
satisfying value. Empty clauses are allowed. -/
structure CNF (n k : Nat) where
  width : Fin k → Nat
  variableAt : (c : Fin k) → Fin (width c) → Fin n
  sign : (c : Fin k) → Fin (width c) → Bool

variable {n k m : Nat}

def value (F : CNF n k) (c : Fin k) (x : Fin (F.width c) → Bool) : Bool :=
  (List.finRange (F.width c)).any fun j => x j == F.sign c j

def Unsat (F : CNF n k) := ∀ x : Fin n → Bool,
  ∃ c : Fin k, value F c (fun j => x (F.variableAt c j)) = false

abbrev Alice (n m : Nat) := Fin n → Fin m
abbrev Bob (n m : Nat) := Fin n → Fin m → Bool
abbrev Pin (F : CNF n k) (m : Nat) := (Σ c : Fin k, Fin (F.width c) → Fin m)

def select (F : CNF n k) (a : Alice n m) (c : Fin k) : Fin (F.width c) → Fin m :=
  fun j => a (F.variableAt c j)

/-- Explicit DNF. A consistent global selector supplies one input pin in every
clause block. -/
def hExp (F : CNF n k) (m : Nat) (z : Pin F m → Bool) : Bool :=
  decide (∃ a : Alice n m, ∀ c : Fin k, z ⟨c,select F a c⟩ = true)

theorem hExp_mono (F : CNF n k) (z w : Pin F m → Bool)
    (cover : ∀ p, z p = true → w p = true) : hExp F m z = true → hExp F m w = true := by
  simp only [hExp,decide_eq_true_eq]
  rintro ⟨a,hit⟩
  exact ⟨a,fun c => cover _ (hit c)⟩

def pos (F : CNF n k) (a : Alice n m) (p : Pin F m) : Bool :=
  decide (p.2 = select F a p.1)

def neg (F : CNF n k) (b : Bob n m) (p : Pin F m) : Bool :=
  value F p.1 (fun j => b (F.variableAt p.1 j) (p.2 j))

def composed (a : Alice n m) (b : Bob n m) (i : Fin n) := b i (a i)

def Solves (F : CNF n k) (a : Alice n m) (b : Bob n m) (c : Fin k) : Prop :=
  value F c (fun j => composed a b (F.variableAt c j)) = false

theorem hitPos (F : CNF n k) (a : Alice n m) : hExp F m (pos F a) = true := by
  simp only [hExp,decide_eq_true_eq]
  exact ⟨a,fun c => by simp [pos]⟩

theorem missNeg (F : CNF n k) (unsat : Unsat F) (b : Bob n m) :
    hExp F m (neg F b) = false := by
  apply decide_eq_false (p:=∃ a : Alice n m, ∀ c : Fin k, neg F b ⟨c,select F a c⟩ = true)
  rintro ⟨a,ha⟩
  obtain ⟨c,hc⟩ := unsat (composed a b)
  have yes := ha c
  change value F c (fun j => composed a b (F.variableAt c j)) = true at yes
  rw [hc] at yes
  contradiction

theorem decode (F : CNF n k) (a : Alice n m) (b : Bob n m) (p : Pin F m)
    (hp : pos F a p = true) (hn : neg F b p = false) : Solves F a b p.1 := by
  obtain ⟨c,t⟩ := p
  have et : t = select F a c := of_decide_eq_true hp
  subst t
  exact hn

inductive Expr (P : Type)
  | var (p : P) | const (b : Bool)
  | conj (s t : Expr P) | disj (s t : Expr P)

def Expr.eval {P : Type} (z : P → Bool) : Expr P → Bool
  | .var p => z p | .const b => b
  | .conj s t => s.eval z && t.eval z
  | .disj s t => s.eval z || t.eval z

def Expr.depth {P : Type} : Expr P → Nat
  | .var _ | .const _ => 0
  | .conj s t | .disj s t => 1+max s.depth t.depth

inductive Protocol (A B Out : Type)
  | leaf (o : Out)
  | alice (test : A → Bool) (yes no : Protocol A B Out)
  | bob (test : B → Bool) (yes no : Protocol A B Out)

def Protocol.run {A B O : Type} (a : A) (b : B) : Protocol A B O → O
  | .leaf o => o
  | .alice f s t => if f a then s.run a b else t.run a b
  | .bob f s t => if f b then s.run a b else t.run a b

def Protocol.cost {A B O : Type} : Protocol A B O → Nat
  | .leaf _ => 0
  | .alice _ s t | .bob _ s t => 1+max s.cost t.cost

/-- Pull the monotone KW protocol directly back to the composed search inputs.
The arbitrary output at a constant leaf is unreachable on opposite values. -/
def protocol (F : CNF n k) (fallback : Fin k) : Expr (Pin F m) → Protocol (Alice n m) (Bob n m) (Fin k)
  | .var p => .leaf p.1
  | .const _ => .leaf fallback
  | .conj s t => .bob (fun b => s.eval (neg F b)) (protocol F fallback t) (protocol F fallback s)
  | .disj s t => .alice (fun a => s.eval (pos F a)) (protocol F fallback s) (protocol F fallback t)

theorem protocol_cost (F : CNF n k) (fallback : Fin k) (e : Expr (Pin F m)) :
    (protocol F fallback e).cost = e.depth := by
  induction e <;> simp [protocol,Protocol.cost,Expr.depth,*,Nat.max_comm]

theorem protocol_correct (F : CNF n k) (fallback : Fin k) (a : Alice n m) (b : Bob n m)
    (e : Expr (Pin F m)) (one : e.eval (pos F a) = true) (zero : e.eval (neg F b) = false) :
    Solves F a b ((protocol F fallback e).run a b) := by
  induction e with
  | var p => exact decode F a b p one zero
  | const v => cases v <;> simp [Expr.eval] at *
  | conj s t ih jh =>
    change s.eval (pos F a) && t.eval (pos F a) = true at one
    change s.eval (neg F b) && t.eval (neg F b) = false at zero
    rcases Bool.and_eq_true_iff.mp one with ⟨sp,tp⟩
    cases bit : s.eval (neg F b) with
    | false => simpa [protocol,Protocol.run,bit] using ih sp bit
    | true =>
      have tn : t.eval (neg F b) = false := by simpa only [bit,Bool.true_and] using zero
      simpa [protocol,Protocol.run,bit] using jh tp tn
  | disj s t ih jh =>
    change s.eval (pos F a) || t.eval (pos F a) = true at one
    change s.eval (neg F b) || t.eval (neg F b) = false at zero
    have sn : s.eval (neg F b) = false := by cases b₁ : s.eval (neg F b) <;> simp_all
    have tn : t.eval (neg F b) = false := by cases b₁ : t.eval (neg F b) <;> simp_all
    cases bit : s.eval (pos F a) with
    | true => simpa [protocol,Protocol.run,bit] using ih bit sn
    | false =>
      have tp : t.eval (pos F a) = true := by simpa only [bit,Bool.false_or] using one
      simpa [protocol,Protocol.run,bit] using jh tp tn

/-- Topologically indexed physical DAG. Distinct consumers may name the same
earlier gate. Unfolding duplicates shared subformulas but preserves depth. -/
inductive Rule (P W : Type)
  | var (p : P) | const (b : Bool) | conj (a b : W) | disj (a b : W)

structure Circuit (P : Type) (s : Nat) where
  gate : (i : Fin s) → Rule P (Fin i.val)
  out : Fin s

def Circuit.tree {P : Type} {s : Nat} (D : Circuit P s) (i : Fin s) : Expr P :=
  match D.gate i with
  | .var p => .var p
  | .const b => .const b
  | .conj a b => .conj (D.tree ⟨a.val,a.isLt.trans i.isLt⟩) (D.tree ⟨b.val,b.isLt.trans i.isLt⟩)
  | .disj a b => .disj (D.tree ⟨a.val,a.isLt.trans i.isLt⟩) (D.tree ⟨b.val,b.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

def Circuit.depth {P : Type} {s : Nat} (D : Circuit P s) := (D.tree D.out).depth
def Circuit.eval {P : Type} {s : Nat} (D : Circuit P s) (z : P → Bool) := (D.tree D.out).eval z

def SearchFloor (F : CNF n k) (m L : Nat) := ∀ P : Protocol (Alice n m) (Bob n m) (Fin k),
  (∀ a b, Solves F a b (P.run a b)) → L ≤ P.cost

theorem depth_floor (F : CNF n k) (unsat : Unsat F) (lifted : SearchFloor F m L)
    (D : Circuit (Pin F m) size) (computes : ∀ z, D.eval z = hExp F m z) : L ≤ D.depth := by
  let c := (unsat (fun _ => false)).choose
  let e := D.tree D.out
  rw [show D.depth = (protocol F c e).cost from (protocol_cost _ _ _).symm]
  apply lifted
  intro a b
  exact protocol_correct F c a b e ((computes _).trans (hitPos F a)) ((computes _).trans (missNeg F unsat b))

end ExplicitIndex
