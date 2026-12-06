import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_553_aux.Dominant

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

end PEqualNP.Outside.L_clb_553_aux.Dominant
namespace PEqualNP.Outside.L_clb_553_aux.Dominant
open PEqualNP.ReadOnceFormula
variable {n : Nat}

def mergeOr : Option (Formula n) → Option (Formula n) → Option (Formula n)
  | none,b => b
  | a,none => a
  | some a,some b => some (.node .or a b)
def guardLeaf (i : Fin n) (t w : ℕ) (b : Option (Formula n)) : Option (Formula n) :=
  if t≤w then some (.leaf i) else b.map (fun f=>.node .and (.leaf i) f)
def extend (rest : ℕ → Option (Formula n)) : List (Fin n × ℕ) → ℕ → Option (Formula n)
  | [], t=>rest t
  | (i,w)::es, t=>mergeOr (extend rest es t) (guardLeaf i t w (extend rest es (t-w)))

theorem evalOr (a b : Option (Formula n)) (x) : oe (mergeOr a b) x=(oe a x || oe b x) := by
  cases a <;> cases b <;> simp [oe,mergeOr,Formula.eval]
theorem evalGuard (i : Fin n) (t w : ℕ) (b : Option (Formula n)) (x) :
    oe (guardLeaf i t w b) x = (x i && if t≤w then true else oe b x) := by
  by_cases h : t≤w <;> cases b <;> simp [guardLeaf,oe,Formula.eval,h]
theorem costOr (a b : Option (Formula n)) : count (mergeOr a b)=count a+count b := by
  cases a <;> cases b <;> simp [count,mergeOr,Formula.leaves]
theorem costGuard (i : Fin n) (t w : ℕ) (b : Option (Formula n)) :
    count (guardLeaf i t w b) ≤ 1+count b := by
  by_cases h:t≤w <;> cases b <;> simp [guardLeaf,count,Formula.leaves,h] <;> omega

theorem exactExt (r es : List (Fin n × ℕ)) (hr : ordered r) (t : ℕ) (hp : 0<t) (x) :
    oe (extend (parse r) es t) x = decide (t ≤ value x es + value x r) := by
  induction es generalizing t with
  | nil => simpa [extend,value] using correct r t hr hp x
  | cons iw a ih =>
    obtain ⟨i,w⟩:=iw
    rw [extend,evalOr,evalGuard,ih t hp]
    by_cases dominates : t≤w
    · cases hx : x i with
      | false => simp [value,dominates,hx]
      | true =>
        have accepts : t ≤ (w + value x a) + value x r := by omega
        simp [value,dominates,hx,accepts]
    · have recursive := ih (t-w) (by omega)
      rw [recursive]
      cases hx : x i with
      | false => simp [value,dominates,hx]
      | true =>
        by_cases accepts : t ≤ (w + value x a) + value x r
        · have tailTest : t-w ≤ value x a + value x r := by omega
          simp [value,dominates,hx,accepts,tailTest]
        · have tailTest : ¬ t-w ≤ value x a + value x r := by omega
          have baseTest : ¬ t ≤ value x a + value x r := by omega
          simp [value,dominates,hx,accepts,tailTest,baseTest]

theorem extensionCost (r es : List (Fin n × ℕ)) (t : ℕ) :
    count (extend (parse r) es t)+1 ≤ 2^es.length*(r.length+1) := by
  induction es generalizing t with
  | nil => simpa [extend] using Nat.add_le_add_right (budget r t) 1
  | cons iw a ih =>
    obtain ⟨i,w⟩:=iw
    rw [extend,costOr]
    have h:=costGuard i t w (extend (parse r) a (t-w))
    have l:=ih t
    have b:=ih (t-w)
    simp only [List.length_cons,pow_succ]
    nlinarith

theorem exceptionalFormula (r es : List (Fin n × ℕ)) (hr : ordered r) (t : ℕ)
    (ht : 0<t) (possible : ∃x,t≤value x es + value x r) :
    ∃f : Formula n, f.leaves.length+1 ≤ 2^es.length*(r.length+1) ∧
      ∀ x, f.eval x=decide (t≤value x es + value x r) := by
  cases eqn : extend (parse r) es t with
  | none =>
    obtain ⟨x,hx⟩:=possible
    have h:=exactExt r es hr t ht x
    simp [eqn,oe,hx] at h
  | some f =>
    refine ⟨f,by simpa [eqn,count] using extensionCost r es t,?_⟩
    intro x
    simpa [eqn,oe] using exactExt r es hr t ht x

theorem smallExceptional {n : Nat} (r es : List (Fin n × ℕ)) (hr : ordered r) (t : ℕ)
    (ht : 0<t) (hn : 0<n) (logarithmic : es.length≤Nat.log 2 n) (size : r.length≤n)
    (possible : ∃x,t≤value x es + value x r) :
    ∃f : Formula n, f.leaves.length < n*(n+1) ∧
      ∀ x, f.eval x=decide (t≤value x es + value x r) := by
  obtain ⟨f,cost,ok⟩:=exceptionalFormula r es hr t ht possible
  have p : 2^es.length≤2^(Nat.log 2 n) := Nat.pow_le_pow_right (by decide) logarithmic
  have q : 2^(Nat.log 2 n)≤n := Nat.pow_log_le_self 2 (by omega)
  have inside:=Nat.mul_le_mul (p.trans q) (Nat.add_le_add_right size 1)
  exact ⟨f,by omega,ok⟩
end PEqualNP.Outside.L_clb_553_aux.Dominant
