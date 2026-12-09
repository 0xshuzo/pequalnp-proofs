import Mathlib

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

def substitute (σ : Fin n → Atom m) : DMFormula n → Output m
  | .lit i s => match σ i with
    | .fixed b => .fixed (if s then b else !b)
    | .wire j t => .form (.lit j (if s then t else !t))
  | .and l r => meet (substitute σ l) (substitute σ r)
  | .or l r => join (substitute σ l) (substitute σ r)

theorem substitute_spec (σ : Fin n → Atom m) (f : DMFormula n) (y : Fin m → Bool) :
    value (substitute σ f) y = f.eval (fun j => atomValue (σ j) y) ∧
    price (substitute σ f) ≤ f.leaves := by
  induction f with
  | lit i s =>
    cases e : σ i with
    | fixed b => cases s <;> cases b <;> simp [e,substitute,price,value,atomValue,DMFormula.eval,DMFormula.leaves]
    | wire j t => cases s <;> cases t <;> simp [e,substitute,price,value,atomValue,DMFormula.eval,DMFormula.leaves]
  | and l r il ir =>
    obtain ⟨eq,le⟩ := meet_spec (substitute σ l) (substitute σ r) y
    exact ⟨eq.trans (congrArg₂ Bool.and il.1 ir.1),le.trans (Nat.add_le_add il.2 ir.2)⟩
  | or l r il ir =>
    obtain ⟨eq,le⟩ := join_spec (substitute σ l) (substitute σ r) y
    exact ⟨eq.trans (congrArg₂ Bool.or il.1 ir.1),le.trans (Nat.add_le_add il.2 ir.2)⟩

end AndreevFloor

namespace AndreevFloor


variable {D I G : Type*} [Fintype D] [DecidableEq D] [DecidableEq I] [AddCommGroup G]

def fiber (block : D → I) (i : I) : Finset D :=
  Finset.univ.filter (fun d => block d = i)

def address (block : D → I) (x : D → G) (i : I) : G :=
  ∑ d ∈ fiber block i, x d

/-- Only the chosen free coordinate of its own block receives an adjustment. -/
def sectionInput (block : D → I) (pick : I → D) (base : D → G) (target : I → G) (d : D) : G :=
  base d + if d = pick (block d) then target (block d) - address block base (block d) else 0

theorem address_section (block : D → I) (pick : I → D) (hp : ∀ i, block (pick i) = i)
    (base : D → G) (target : I → G) (i : I) :
    address block (sectionInput block pick base target) i = target i := by
  unfold address
  simp only [sectionInput, Finset.sum_add_distrib]
  have delta :
      (∑ d ∈ fiber block i, if d = pick (block d) then
          target (block d) - address block base (block d) else 0) =
        target i - address block base i := by
    calc
      _ = ∑ d ∈ fiber block i, if d = pick i then target i - address block base i else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by simp [fiber, hp]
  rw [delta]
  change address block base i + (target i - address block base i) = target i
  abel

theorem section_preserves_fixed (block : D → I) (pick : I → D)
    (live : D → Prop) (h : ∀ i, live (pick i)) (base : D → G) (target : I → G)
    {d : D} (fixed : ¬live d) :
    sectionInput block pick base target d = base d := by
  have ne : d ≠ pick (block d) := fun eq => fixed (eq.symm ▸ h (block d))
  simp [sectionInput, ne]

end AndreevFloor

namespace AndreevFloor

def encodeBit (b : Bool) : ZMod 2 := if b then 1 else 0
def decodeBit (z : ZMod 2) : Bool := decide (z = 1)

theorem encode_decode : ∀ z : ZMod 2, encodeBit (decodeBit z) = z := by
  unfold encodeBit decodeBit
  decide

theorem decode_encode : ∀ x : Bool, decodeBit (encodeBit x) = x := by
  unfold encodeBit decodeBit
  decide

theorem sign_identity : ∀ (x y : ZMod 2) (b : Bool),
    encodeBit (if x-y=0 then b else !b) = x + (encodeBit b - y) := by
  unfold encodeBit
  decide

def sectionAtom (block : Fin n → Fin m) (pick : Fin m → Fin n) (base : Fin n → ZMod 2)
    (j : Fin n) : Atom m :=
  if j = pick (block j) then .wire (block j) (decide (base j - address block base (block j) = 0))
  else .fixed (decodeBit (base j))

theorem section_atom_eval (block : Fin n → Fin m) (pick : Fin m → Fin n) (base : Fin n → ZMod 2)
    (target : Fin m → Bool) (j : Fin n) :
    encodeBit (atomValue (sectionAtom block pick base j) target) =
    sectionInput block pick base (fun i => encodeBit (target i)) j := by
  by_cases e : j = pick (block j)
  · simp only [sectionAtom,sectionInput,if_pos e,atomValue,decide_eq_true_eq]
    exact sign_identity _ _ _
  · simp only [sectionAtom,sectionInput,if_neg e,atomValue,encode_decode,add_zero]

/-- Every formula correct under this hitting restriction costs at least the hard table. -/
theorem hit_preserves_hardness (block : Fin n → Fin m) (pick : Fin m → Fin n)
    (hp : ∀ i, block (pick i) = i) (live : Fin n → Prop) (hl : ∀ i, live (pick i))
    (base : Fin n → ZMod 2) (target : (Fin m → Bool) → Bool) (K : ℕ)
    (nonconstant : ∃ y z, target y ≠ target z)
    (hard : ∀ t : DMFormula m, (∀ y, t.eval y = target y) → K ≤ t.leaves)
    (f : DMFormula n)
    (fits : ∀ x : Fin n → Bool, (∀ j, ¬live j → x j = decodeBit (base j)) →
      f.eval x = target (fun i => decodeBit (address block (fun j => encodeBit (x j)) i))) :
    K ≤ f.leaves := by
  let σ := sectionAtom block pick base
  have compute (y : Fin m → Bool) :
      f.eval (fun j => atomValue (σ j) y) = target y := by
    have rows : (fun j => encodeBit (atomValue (σ j) y)) =
        sectionInput block pick base (fun i => encodeBit (y i)) := by
      funext j
      exact section_atom_eval block pick base y j
    have fixedBits (j : Fin n) (hj : ¬live j) : atomValue (σ j) y = decodeBit (base j) := by
      have e := (congrFun rows j).trans (section_preserves_fixed block pick live hl base _ hj)
      simpa only [decode_encode] using congrArg decodeBit e
    rw [fits _ fixedBits]
    apply congrArg target
    funext i
    rw [rows,address_section block pick hp,decode_encode]
  have truth (y : Fin m → Bool) : value (substitute σ f) y = target y :=
    (substitute_spec σ f y).1.trans (compute y)
  have size := (substitute_spec σ f (fun _ => false)).2
  cases h : substitute σ f with
  | fixed b =>
    obtain ⟨y,z,ne⟩ := nonconstant
    have a := truth y
    have c := truth z
    rw [h] at a c
    exact (ne (a.symm.trans c)).elim
  | form t =>
    have right (y : Fin m → Bool) : t.eval y = target y := by
      simpa only [h, value] using truth y
    rw [h] at size
    exact (hard t right).trans size

end AndreevFloor

namespace AndreevFloor


def clamp (r : Fin n → Option Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (r i).getD (x i)

def pinAtom (r : Fin n → Option Bool) (i : Fin n) : Atom n :=
  match r i with
  | none => .wire i true
  | some b => .fixed b

theorem pin_eval (r : Fin n → Option Bool) (x : Fin n → Bool) :
    (fun i => atomValue (pinAtom r i) x) = clamp r x := by
  funext i
  cases h : r i <;> simp [h,pinAtom,atomValue,clamp]

theorem clamp_agrees {r : Fin n → Option Bool} {x : Fin n → Bool}
    (h : ∀ i, r i ≠ none → x i = (r i).getD false) : clamp r x = x := by
  funext i
  cases e : r i with
  | none => simp [clamp,e]
  | some b =>
    have v := h i (by simp [e])
    simpa [clamp,e] using v.symm

def representsCost (f : DMFormula n) (r : Fin n → Option Bool) (k : ℕ) : Prop :=
  ∃ t : Output n, price t = k ∧ ∀ x, value t x = f.eval (clamp r x)

theorem cost_exists (f : DMFormula n) (r : Fin n → Option Bool) :
    ∃ k, representsCost f r k := by
  let t := substitute (pinAtom r) f
  refine ⟨price t,t,rfl,?_⟩
  intro x
  simpa only [t,pin_eval] using (substitute_spec (pinAtom r) f x).1

noncomputable def leastResidual (f : DMFormula n) (r : Fin n → Option Bool) : ℕ := by
  classical
  exact Nat.find (cost_exists f r)

theorem least_attained (f : DMFormula n) (r : Fin n → Option Bool) :
    representsCost f r (leastResidual f r) := by
  classical
  exact Nat.find_spec (cost_exists f r)

theorem least_optimal (f : DMFormula n) (r : Fin n → Option Bool) (k : ℕ)
    (hk : representsCost f r k) : leastResidual f r ≤ k := by
  classical
  exact Nat.find_min' (cost_exists f r) hk

/-- Constants have cost zero in the minimum over residual trees. -/
theorem least_constant (f : DMFormula n) (r : Fin n → Option Bool) (b : Bool)
    (h : ∀ x, f.eval (clamp r x) = b) : leastResidual f r = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply least_optimal f r 0
  exact ⟨.fixed b,rfl,fun x => (h x).symm⟩


end AndreevFloor
namespace AndreevFloor

def reindex (e : Fin a → Fin b) : DMFormula a → DMFormula b
  | .lit j s => .lit (e j) s
  | .and u v => .and (reindex e u) (reindex e v)
  | .or u v => .or (reindex e u) (reindex e v)

theorem reindex_eval (e : Fin a → Fin b) (t : DMFormula a) (x : Fin b → Bool) :
    (reindex e t).eval x = t.eval (fun j => x (e j)) := by
  induction t with
  | lit i s => rfl
  | and u v h₁ h₂ | or u v h₁ h₂ => simp only [reindex,DMFormula.eval,h₁,h₂]

theorem reindex_leaves (e : Fin a → Fin b) (t : DMFormula a) :
    (reindex e t).leaves = t.leaves := by
  induction t with
  | lit i s => rfl
  | and u v h₁ h₂ | or u v h₁ h₂ => simp only [reindex,DMFormula.leaves,h₁,h₂]

def substituteOutput (a : Fin n → Atom k) : Output n → Output k
  | .fixed b => .fixed b
  | .form f => substitute a f

theorem substituteOutput_spec (a : Fin n → Atom k) (t : Output n) (y : Fin k → Bool) :
    value (substituteOutput a t) y = value t (fun j => atomValue (a j) y) ∧
    price (substituteOutput a t) ≤ price t := by
  cases t with
  | fixed b => exact ⟨rfl,le_rfl⟩
  | form f => exact substitute_spec a f y

/-- Precisely the two equivalent pricing conventions: the clamped function on
the full n-cube, or the restricted function on just the live k-cube. -/
theorem live_price_iff (e : Fin k → Fin n) (extend : Fin n → Atom k)
    (f : DMFormula n) (ρ : Fin n → Option Bool)
    (cover : ∀ x j, atomValue (extend j) (fun i => x (e i)) = clamp ρ x j)
    (valid : ∀ y, clamp ρ (fun j => atomValue (extend j) y) = (fun j => atomValue (extend j) y))
    (budget : ℕ) :
    leastResidual f ρ ≤ budget ↔ ∃ t : Output k, price t ≤ budget ∧
      ∀ y, value t y = f.eval (fun j => atomValue (extend j) y) := by
  constructor
  · intro le
    obtain ⟨t,cost,eval⟩ := least_attained f ρ
    refine ⟨substituteOutput extend t,?_,?_⟩
    · exact (substituteOutput_spec extend t (fun _ => false)).2.trans (cost.le.trans le)
    · intro y
      rw [(substituteOutput_spec extend t y).1,eval,valid]
  · rintro ⟨t,price_t,eval⟩
    have eq (x : Fin n → Bool) : (fun j => atomValue (extend j) (fun i => x (e i))) = clamp ρ x :=
      funext (cover x)
    cases t with
    | fixed b =>
      have vl (x : Fin n → Bool) := eval (fun i => x (e i))
      simp only [value,eq] at vl
      have z := least_constant f ρ b (fun x => (vl x).symm)
      omega
    | form v =>
      have can : representsCost f ρ v.leaves := by
        refine ⟨.form (reindex e v),reindex_leaves e v,?_⟩
        intro x
        change (reindex e v).eval x = _
        rw [reindex_eval,←eq x]
        exact eval (fun i => x (e i))
      exact (least_optimal f ρ _ can).trans price_t

end AndreevFloor
