import PEqualNP.Defs

namespace MiddleBand.Dominant

open PEqualNP.ReadOnceFormula

variable {n : Nat}

def total (a : List (Fin n × Nat)) : Nat := (a.map Prod.snd).sum

def value (x : Fin n → Bool) : List (Fin n × Nat) → Nat
  | [] => 0
  | (i,w) :: a => (if x i then w else 0) + value x a

def ordered : List (Fin n × Nat) → Prop
  | [] => True
  | (_,w) :: a => total a ≤ w ∧ ordered a

theorem value_le (x : Fin n → Bool) (a : List (Fin n × Nat)) :
    value x a ≤ total a := by
  induction a with
  | nil => simp [value,total]
  | cons iw a ih =>
    rcases iw with ⟨i,w⟩
    cases hx : x i <;> simp [value,total,hx] at * <;> omega

def oe (f : Option (Formula n)) (x : Fin n → Bool) : Bool :=
  match f with
  | none => false
  | some g => g.eval x

def count : Option (Formula n) → Nat
  | none => 0
  | some g => g.leaves.length

def parse : List (Fin n × Nat) → Nat → Option (Formula n)
  | [], _ => none
  | (i,w)::a, t =>
    if t ≤ w then
      some (match parse a t with
        | none => .leaf i
        | some g => .node .or (.leaf i) g)
    else
      (parse a (t-w)).map (fun g => .node .and (.leaf i) g)

theorem budget (a : List (Fin n × Nat)) (t : Nat) :
    count (parse a t) ≤ a.length := by
  induction a generalizing t with
  | nil => simp [parse,count]
  | cons iw a ih =>
    rcases iw with ⟨i,w⟩
    by_cases h : t ≤ w
    · have hi := ih t
      cases he : parse a t <;> simp [parse,h,he,count,Formula.leaves] at * <;> omega
    · have hi := ih (t-w)
      cases he : parse a (t-w) <;> simp [parse,h,he,count,Formula.leaves] at * <;> omega

theorem correct (a : List (Fin n × Nat)) (t : Nat) (ho : ordered a) (ht : 0 < t)
    (x : Fin n → Bool) : oe (parse a t) x = decide (t ≤ value x a) := by
  induction a generalizing t with
  | nil => simp [parse, oe, value, Nat.not_le.mpr ht]
  | cons iw a ih =>
    rcases iw with ⟨i,w⟩
    obtain ⟨hw,ha⟩ := ho
    by_cases h : t ≤ w
    · have hi := ih t ha ht
      cases he : parse a t <;> cases hx : x i <;>
        simp [parse,h,he,oe,Formula.eval,hx,value] at hi ⊢ <;>
        first | assumption | omega | simpa [Nat.add_comm] using hi
    · have hi := ih (t-w) ha (by omega)
      have hl := value_le x a
      cases he : parse a (t-w) <;> cases hx : x i <;>
        simp [parse,h,he,oe,Formula.eval,hx,value] at hi ⊢ <;>
        first | assumption | omega | simpa [Nat.add_comm] using hi

theorem dominantFormula (a : List (Fin n × Nat)) (t : Nat) (ho : ordered a)
    (ht : 0 < t) (hpossible : ∃ x, t ≤ value x a) :
    ∃ f : Formula n, f.leaves.length ≤ a.length ∧
      ∀ x, f.eval x = decide (t ≤ value x a) := by
  cases he : parse a t with
  | none =>
    obtain ⟨x,hx⟩ := hpossible
    have hf := correct a t ho ht x
    simp [he,oe,hx] at hf
  | some f =>
    exact ⟨f,by simpa [he,count] using budget a t,
      fun x => by simpa [he,oe] using correct a t ho ht x⟩

end MiddleBand.Dominant
