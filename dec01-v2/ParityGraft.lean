import Mathlib

/- The signed-tree declarations below reproduce the constructors, leaf convention and
evaluation of PEqualNP.Defs.DeMorganFormula so this adoption question can be read
with Mathlib alone. -/
namespace AndreevFloor

inductive DMFormula (n : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | and (l r : DMFormula n)
  | or (l r : DMFormula n)

def DMFormula.eval : DMFormula n → (Fin n → Bool) → Bool
  | .lit i b, x => if b then x i else !x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def DMFormula.leaves : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and l r | .or l r => l.leaves + r.leaves

inductive Atom (n : ℕ) where
  | fixed (b : Bool)
  | wire (i : Fin n) (sign : Bool)

def atomValue : Atom n → (Fin n → Bool) → Bool
  | .fixed b, _ => b
  | .wire i sign, y => if sign then y i else !y i

inductive Output (n : ℕ) where
  | fixed (b : Bool)
  | form (f : DMFormula n)

def value : Output n → (Fin n → Bool) → Bool
  | .fixed b, _ => b
  | .form f, y => f.eval y

def price : Output n → ℕ
  | .fixed _ => 0
  | .form f => f.leaves

def meet : Output n → Output n → Output n
  | .fixed true, r => r
  | .fixed false, _ => .fixed false
  | l, .fixed true => l
  | _, .fixed false => .fixed false
  | .form l, .form r => .form (.and l r)

def join : Output n → Output n → Output n
  | .fixed false, r => r
  | .fixed true, _ => .fixed true
  | l, .fixed false => l
  | _, .fixed true => .fixed true
  | .form l, .form r => .form (.or l r)

theorem meet_spec (l r : Output n) (y : Fin n → Bool) :
    value (meet l r) y = (value l y && value r y) ∧ price (meet l r) ≤ price l + price r := by
  cases l with
  | fixed b => cases b <;> simp [meet, value, price]
  | form t =>
    cases r with
    | fixed b => cases b <;> simp [meet, value, price]
    | form q => simp [meet, value, price, DMFormula.eval, DMFormula.leaves]

theorem join_spec (l r : Output n) (y : Fin n → Bool) :
    value (join l r) y = (value l y || value r y) ∧ price (join l r) ≤ price l + price r := by
  cases l with
  | fixed b => cases b <;> simp [join, value, price]
  | form t =>
    cases r with
    | fixed b => cases b <;> simp [join, value, price]
    | form q => simp [join, value, price, DMFormula.eval, DMFormula.leaves]

def negate : DMFormula n → DMFormula n
  | .lit i s => .lit i (!s)
  | .and l r => .or (negate l) (negate r)
  | .or l r => .and (negate l) (negate r)

theorem negate_eval (f : DMFormula n) (x : Fin n → Bool) : (negate f).eval x = !(f.eval x) := by
  induction f with
  | lit i s => cases s <;> simp [negate,DMFormula.eval]
  | and l r il ir => cases el : l.eval x <;> cases er : r.eval x <;> simp [negate,DMFormula.eval,il,ir,el,er]
  | or l r il ir => cases el : l.eval x <;> cases er : r.eval x <;> simp [negate,DMFormula.eval,il,ir,el,er]

theorem negate_leaves (f : DMFormula n) : (negate f).leaves = f.leaves := by
  induction f <;> simp_all [negate,DMFormula.leaves]

def graft (inputs : Fin n → DMFormula m) : DMFormula n → DMFormula m
  | .lit i true => inputs i
  | .lit i false => negate (inputs i)
  | .and l r => .and (graft inputs l) (graft inputs r)
  | .or l r => .or (graft inputs l) (graft inputs r)

theorem graft_eval (inputs : Fin n → DMFormula m) (t : DMFormula n) (x : Fin m → Bool) :
    (graft inputs t).eval x = t.eval (fun i => (inputs i).eval x) := by
  induction t with
  | lit i s => cases s <;> simp [graft,DMFormula.eval,negate_eval]
  | and l r il ir => exact congrArg₂ Bool.and il ir
  | or l r il ir => exact congrArg₂ Bool.or il ir

theorem graft_leaves (inputs : Fin n → DMFormula m) (q : ℕ) (cap : ∀ i, (inputs i).leaves ≤ q)
    (t : DMFormula n) : (graft inputs t).leaves ≤ q*t.leaves := by
  induction t with
  | lit i s => cases s <;> simpa [graft,DMFormula.leaves,negate_leaves] using cap i
  | and l r il ir =>
    change (graft inputs l).leaves + (graft inputs r).leaves ≤ q*(l.leaves+r.leaves)
    rw [Nat.mul_add]
    exact Nat.add_le_add il ir
  | or l r il ir =>
    change (graft inputs l).leaves + (graft inputs r).leaves ≤ q*(l.leaves+r.leaves)
    rw [Nat.mul_add]
    exact Nat.add_le_add il ir

def invOut : Output n → Output n
  | .fixed b => .fixed (!b)
  | .form f => .form (negate f)

theorem invOut_eval (t : Output n) (x : Fin n → Bool) :
    value (invOut t) x = !(value t x) := by
  cases t <;> simp [invOut,value,negate_eval]

theorem invOut_price (t : Output n) : price (invOut t) = price t := by
  cases t <;> simp [invOut,price,negate_leaves]

def xorOut (l r : Output n) := join (meet l (invOut r)) (meet (invOut l) r)

theorem xorOut_eval (l r : Output n) (x : Fin n → Bool) :
    value (xorOut l r) x = Bool.xor (value l x) (value r x) := by
  unfold xorOut
  rw [(join_spec _ _ _).1, (meet_spec _ _ _).1, (meet_spec _ _ _).1, invOut_eval, invOut_eval]
  cases value l x <;> cases value r x <;> rfl

theorem xorOut_price (l r : Output n) : price (xorOut l r) ≤ 2*(price l + price r) := by
  have x : Fin n → Bool := fun _ => false
  have ha := (meet_spec l (invOut r) x).2
  have hb := (meet_spec (invOut l) r x).2
  have h := (join_spec (meet l (invOut r)) (meet (invOut l) r) x).2
  rw [invOut_price] at ha hb
  unfold xorOut
  omega

def parityTree : ℕ → (ℕ → Output n) → Output n
  | 0, xs => xs 0
  | h+1, xs => xorOut (parityTree h xs) (parityTree h (fun i => xs (2^h+i)))

def parityBits : ℕ → (ℕ → Bool) → Bool
  | 0, xs => xs 0
  | h+1, xs => Bool.xor (parityBits h xs) (parityBits h (fun i => xs (2^h+i)))

theorem parityTree_eval (h : ℕ) (xs : ℕ → Output n) (x : Fin n → Bool) :
    value (parityTree h xs) x = parityBits h (fun i => value (xs i) x) := by
  induction h generalizing xs with
  | zero => rfl
  | succ h ih =>
    change value (xorOut _ _) x = Bool.xor _ _
    rw [xorOut_eval, ih, ih]

theorem parityTree_price (h : ℕ) (xs : ℕ → Output n) (cap : ∀ i, price (xs i) ≤ 1) :
    price (parityTree h xs) ≤ 4^h := by
  induction h generalizing xs with
  | zero => simpa [parityTree] using cap 0
  | succ h ih =>
    have a := ih xs cap
    have b := ih (fun i => xs (2^h+i)) (fun i => cap (2^h+i))
    have c := xorOut_price (parityTree h xs) (parityTree h (fun i => xs (2^h+i)))
    change price (xorOut _ _) ≤ 4^(h+1)
    rw [pow_succ]
    omega

end AndreevFloor
