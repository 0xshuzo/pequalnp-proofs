import PEqualNP.Defs

namespace MiddleBand.Erase
open PEqualNP.ReadOnceFormula

variable {n : Nat}

-- The extended syntax permits hardwired inputs during recursive restrictions.
inductive Expr (n : Nat) where
  | const (v : Bool)
  | var (i : Fin n)
  | node (op : Op) (l r : Expr n)

def Expr.val : Expr n → (Fin n → Bool) → Bool
  | .const v, _ => v
  | .var i, x => x i
  | .node .or l r, x => l.val x || r.val x
  | .node .and l r, x => l.val x && r.val x

def Expr.cost : Expr n → Nat
  | .const _ => 0
  | .var _ => 1
  | .node _ l r => l.cost + r.cost

def zeroAt (i : Fin n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j=i then false else x j

def Expr.kill (i : Fin n) : Expr n → Expr n
  | .const v => .const v
  | .var j => if j=i then .const false else .var j
  | .node op l r => .node op (l.kill i) (r.kill i)

theorem kill_val (a : Expr n) (i : Fin n) (x : Fin n → Bool) :
    (a.kill i).val x = a.val (zeroAt i x) := by
  induction a with
  | const => rfl
  | var j => by_cases h : j=i <;> simp [Expr.kill,Expr.val,zeroAt,h]
  | node op l r hl hr => cases op <;> simp [Expr.kill,Expr.val,hl,hr]

theorem kill_cost (a : Expr n) (i : Fin n) : (a.kill i).cost ≤ a.cost := by
  induction a with
  | const => rfl
  | var j => by_cases h : j=i <;> simp [Expr.kill,Expr.cost,h]
  | node op l r hl hr => exact Nat.add_le_add hl hr

inductive Signed (n : Nat) where
  | lit (positive : Bool) (i : Fin n)
  | node (op : Op) (l r : Signed n)

def Signed.eval : Signed n → (Fin n → Bool) → Bool
  | .lit true i, x => x i
  | .lit false i, x => !(x i)
  | .node .or l r, x => l.eval x || r.eval x
  | .node .and l r, x => l.eval x && r.eval x

def Signed.count (b : Bool) : Signed n → Nat
  | .lit s _ => if s=b then 1 else 0
  | .node _ l r => l.count b + r.count b

def Signed.fill (g : Expr n) : Signed n → Expr n
  | .lit true i => .var i
  | .lit false i => g.kill i
  | .node op l r => .node op (l.fill g) (r.fill g)

theorem fill_cost (a : Signed n) (g : Expr n) :
    (a.fill g).cost ≤ a.count true + a.count false * g.cost := by
  induction a with
  | lit s i => cases s <;> simp [Signed.fill,Expr.cost,Signed.count,kill_cost]
  | node op l r hl hr => simp only [Signed.fill,Expr.cost,Signed.count,Nat.add_mul]; omega

theorem fill_pos (a : Signed n) (g : Expr n) (x : Fin n → Bool)
    (hx : ∀ i, x i=false → g.val (zeroAt i x)=true) :
    a.eval x=true → (a.fill g).val x=true := by
  induction a with
  | lit s i =>
    cases s
    · cases e : x i <;> simp [Signed.eval,Signed.fill,kill_val,e,hx]
    · exact id
  | node op l r hl hr =>
    cases op <;> cases el : l.eval x <;> cases er : r.eval x <;>
      simp_all [Signed.eval,Signed.fill,Expr.val]

theorem fill_neg (a : Signed n) (g : Expr n) (y : Fin n → Bool)
    (hy : ∀ i, y i=true → g.val (zeroAt i y)=false) :
    a.eval y=false → (a.fill g).val y=false := by
  induction a with
  | lit s i =>
    cases s
    · cases e : y i <;> simp [Signed.eval,Signed.fill,kill_val,e,hy]
    · exact id
  | node op l r hl hr =>
    cases op <;> cases el : l.eval y <;> cases er : r.eval y <;>
      simp_all [Signed.eval,Signed.fill,Expr.val]

def ones (x : Fin n → Bool) := Finset.univ.filter (fun i => x i=true)

theorem zero_ones (i : Fin n) (x : Fin n → Bool) :
    ones (zeroAt i x) = (ones x).erase i := by
  ext j
  by_cases h : j=i <;> simp [ones,zeroAt,h]

def Sep (f : (Fin n → Bool) → Bool) (p q : Nat) (e : Expr n) : Prop :=
  (∀x, (ones x).card=p → f x=true → e.val x=true) ∧
  (∀y, (ones y).card=q → f y=false → e.val y=false)

theorem eraseStep (a : Signed n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, a.eval x=f x)
    (down : ∀ y i, f y=false → f (zeroAt i y)=false)
    (p q : Nat) (g : Expr n) (hg : Sep f p q g) : Sep f p (q+1) (a.fill g) := by
  constructor
  · intro x hw h
    apply fill_pos _ _ _ _ ((hf x).trans h)
    intro i hi
    have same : zeroAt i x=x := by
      funext j; by_cases hj : j=i <;> simp [zeroAt,hj,hi]
    rw [same]
    exact hg.1 x hw h
  · intro y hw h
    apply fill_neg _ _ _ _ ((hf y).trans h)
    intro i hi
    apply hg.2 _ _ (down y i h)
    rw [zero_ones,Finset.card_erase_of_mem (by simpa [ones] using hi),hw]
    omega

end MiddleBand.Erase
