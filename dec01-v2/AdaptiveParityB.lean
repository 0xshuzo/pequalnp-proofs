import Mathlib

namespace ParityTree

inductive Prot (X Y O : Type) where
  | leaf (o : O)
  | alice (q : X → Bool) (no yes : Prot X Y O)
  | bob (q : Y → Bool) (no yes : Prot X Y O)

namespace Prot

def run (t : Prot X Y O) (x : X) (y : Y) : O :=
  match t with
  | .leaf o => o
  | .alice q a b => if q x then b.run x y else a.run x y
  | .bob q a b => if q y then b.run x y else a.run x y

def leaves (t : Prot X Y O) : ℕ :=
  match t with
  | .leaf _ => 1
  | .alice _ a b | .bob _ a b => a.leaves + b.leaves

end Prot

private lemma splitCard {V : Type} (s : Finset V) (q : V → Bool) :
    (s.filter (fun v => q v = false)).card + (s.filter (fun v => q v = true)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    cases h : q x <;> simp [Finset.filter_insert, h, hx] <;> omega

private lemma combine {u v l r a b z : ℕ}
    (hu : u ^ 2 ≤ l * a * z) (hv : v ^ 2 ≤ r * b * z) :
    (u+v)^2 ≤ (l+r)*(a+b)*z := by
  have hp := Nat.mul_le_mul hu hv
  have hcross : 2*u*v ≤ l*b*z + r*a*z := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*u*v)
    have hw := Nat.mul_le_mul_right (l*b*z+r*a*z) (Nat.le_of_lt h)
    have hd := sq_nonneg ((l:ℤ)*b*z-(r:ℤ)*a*z)
    zify at hp hh hw ⊢
    nlinarith only [hp, hh, hw, hd]
  nlinarith only [hu,hv,hcross]

/-- Every edge has a unique prescribed answer. For any one answer,
    its edges must have pairwise distinct left and right endpoints. -/
theorem mass {I X Y O : Type} (left : I → X) (right : I → Y) (label : I → O)
    (t : Prot X Y O) (S : Finset I) (A : Finset X) (B : Finset Y)
    (coverL : ∀ i ∈ S, left i ∈ A) (coverR : ∀ i ∈ S, right i ∈ B)
    (correct : ∀ i ∈ S, t.run (left i) (right i) = label i)
    (uniqueL : ∀ i ∈ S, ∀ j ∈ S, left i = left j → label i = label j → i = j)
    (uniqueR : ∀ i ∈ S, ∀ j ∈ S, right i = right j → label i = label j → i = j) :
    S.card ^ 2 ≤ t.leaves * A.card * B.card := by
  classical
  induction t generalizing S A B with
  | leaf o =>
    have h₁ : S.card ≤ A.card := Finset.card_le_card_of_injOn left coverL
      (fun i hi j hj h => uniqueL i hi j hj h ((correct i hi).symm.trans (correct j hj)))
    have h₂ : S.card ≤ B.card := Finset.card_le_card_of_injOn right coverR
      (fun i hi j hj h => uniqueR i hi j hj h ((correct i hi).symm.trans (correct j hj)))
    simpa [Prot.leaves, pow_two] using Nat.mul_le_mul h₁ h₂
  | alice q t₀ t₁ ih₀ ih₁ =>
    let S' := fun c : Bool => S.filter (fun i => q (left i) = c)
    let A' := fun c : Bool => A.filter (fun x => q x = c)
    have step (c : Bool) (t : Prot X Y O)
        (ih : ∀ (T : Finset I) (U : Finset X) (V : Finset Y),
          (∀ i ∈ T, left i ∈ U) → (∀ i ∈ T, right i ∈ V) →
          (∀ i ∈ T, t.run (left i) (right i) = label i) →
          (∀ i ∈ T, ∀ j ∈ T, left i = left j → label i = label j → i = j) →
          (∀ i ∈ T, ∀ j ∈ T, right i = right j → label i = label j → i = j) →
          T.card^2 ≤ t.leaves*U.card*V.card)
        (hc : ∀ i ∈ S' c, t.run (left i) (right i) = label i) :
        (S' c).card^2 ≤ t.leaves * (A' c).card * B.card := by
      refine ih _ _ _ ?_ ?_ hc ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨coverL i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      · exact fun i hi => coverR i (Finset.mem_filter.mp hi).1
      · exact fun i hi j hj => uniqueL i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      · exact fun i hi j hj => uniqueR i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have h₀ := step false t₀ ih₀ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h₁ := step true t₁ ih₁ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h := combine h₀ h₁
    dsimp [S', A'] at h
    rw [splitCard S (fun i => q (left i)), splitCard A q] at h
    exact h
  | bob q t₀ t₁ ih₀ ih₁ =>
    let S' := fun c : Bool => S.filter (fun i => q (right i) = c)
    let B' := fun c : Bool => B.filter (fun y => q y = c)
    have step (c : Bool) (t : Prot X Y O)
        (ih : ∀ (T : Finset I) (U : Finset X) (V : Finset Y),
          (∀ i ∈ T, left i ∈ U) → (∀ i ∈ T, right i ∈ V) →
          (∀ i ∈ T, t.run (left i) (right i) = label i) →
          (∀ i ∈ T, ∀ j ∈ T, left i = left j → label i = label j → i = j) →
          (∀ i ∈ T, ∀ j ∈ T, right i = right j → label i = label j → i = j) →
          T.card^2 ≤ t.leaves*U.card*V.card)
        (hc : ∀ i ∈ S' c, t.run (left i) (right i) = label i) :
        (S' c).card^2 ≤ t.leaves * (B' c).card * A.card := by
      rw [mul_right_comm]
      refine ih _ _ _ ?_ ?_ hc ?_ ?_
      · exact fun i hi => coverL i (Finset.mem_filter.mp hi).1
      · intro i hi
        exact Finset.mem_filter.mpr ⟨coverR i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      · exact fun i hi j hj => uniqueL i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      · exact fun i hi j hj => uniqueR i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have h₀ := step false t₀ ih₀ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h₁ := step true t₁ ih₁ (fun i hi => by
      simpa [Prot.run, (Finset.mem_filter.mp hi).2] using correct i (Finset.mem_filter.mp hi).1)
    have h := combine h₀ h₁
    dsimp [S', B'] at h
    rw [splitCard S (fun i => q (right i)), splitCard B q, mul_right_comm] at h
    exact h

end ParityTree

namespace ParityTree

abbrev Word (k : ℕ) := Fin k → Bool

def par {k : ℕ} (x : Word k) : Bool :=
  decide (((Finset.univ : Finset (Fin k)).filter (fun j => x j = true)).card % 2 = 1)

def KW {k : ℕ} (f : Word k → Bool) (x y : Word k) (i : Fin k) : Prop :=
  f x = true ∧ f y = false ∧ x i ≠ y i

def Solves (P : Prot X Y O) (R : X → Y → O → Prop) : Prop :=
  ∀ x y, (∃ o, R x y o) → R x y (P.run x y)

private def flip {k : ℕ} (x : Word k) (i : Fin k) : Word k :=
  fun j => if j = i then !(x j) else x j

private theorem flip_twice {k : ℕ} (x : Word k) (i : Fin k) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem par_flip {k : ℕ} (x : Word k) (i : Fin k) :
    par (flip x i) = !(par x) := by
  classical
  let T := (Finset.univ : Finset (Fin k)).filter (fun j => x j = true)
  let U := (Finset.univ : Finset (Fin k)).filter (fun j => flip x i j = true)
  have changeBit : (if x i then insert i U = T else insert i T = U) := by
    cases hx : x i
    · simp only [Bool.false_eq_true, if_false]
      ext j
      by_cases hj : j = i <;> simp [U, T, flip, hj, hx]
    · simp only [if_true]
      ext j
      by_cases hj : j = i <;> simp [U, T, flip, hj, hx]
  change decide (U.card % 2 = 1) = !(decide (T.card % 2 = 1))
  cases hx : x i with
  | false =>
    have hn : i ∉ T := by simp [T, hx]
    have hc : T.card + 1 = U.card := by
      simpa [hx, Finset.card_insert_of_notMem hn] using congrArg Finset.card (show insert i T = U from by simpa [hx] using changeBit)
    by_cases h : T.card % 2 = 1
    · have h' : U.card % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : U.card % 2 = 1 := by omega
      simp [h,h']
  | true =>
    have hn : i ∉ U := by simp [U, flip, hx]
    have hc : U.card + 1 = T.card := by
      simpa [Finset.card_insert_of_notMem hn] using congrArg Finset.card (show insert i U = T from by simpa [hx] using changeBit)
    by_cases h : T.card % 2 = 1
    · have h' : U.card % 2 ≠ 1 := by omega
      simp [h,h']
    · have h' : U.card % 2 = 1 := by omega
      simp [h,h']

theorem khrap (k : ℕ) (P : Prot (Word k) (Word k) (Fin k))
    (hP : Solves P (KW par)) : k ^ 2 ≤ P.leaves := by
  classical
  by_cases hk : k = 0
  · subst k
    simp
  let i₀ : Fin k := ⟨0, by omega⟩
  let A := (Finset.univ : Finset (Word k)).filter (fun x => par x = true)
  let B := (Finset.univ : Finset (Word k)).filter (fun x => par x = false)
  let E := A ×ˢ (Finset.univ : Finset (Fin k))
  let left := fun p : Word k × Fin k => p.1
  let right := fun p : Word k × Fin k => flip p.1 p.2
  let label := fun p : Word k × Fin k => p.2
  have ha (p) (hp : p ∈ E) : par p.1 = true :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have hb (p) (hp : p ∈ E) : par (right p) = false := by simp [right, par_flip, ha p hp]
  have tariff := mass left right label P E A B (fun _ hp => (Finset.mem_product.mp hp).1)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb p hp⟩)
    (fun p hp => by
      have hw : KW par (left p) (right p) p.2 :=
        ⟨ha p hp, hb p hp, by simp [left,right,flip]⟩
      have hh := (hP (left p) (right p) ⟨p.2, hw⟩).2.2
      by_contra hn
      change P.run (left p) (right p) ≠ p.2 at hn
      apply hh
      change p.1 (P.run (left p) (right p)) = flip p.1 p.2 (P.run (left p) (right p))
      simp only [flip, if_neg hn])
    (fun _ _ _ _ h₁ h₂ => Prod.ext h₁ h₂)
    (fun p _ s _ h₁ h₂ => by
      apply Prod.ext _ h₂
      change flip p.1 p.2 = flip s.1 s.2 at h₁
      change p.2 = s.2 at h₂
      rw [← h₂] at h₁
      simpa only [flip_twice] using congrArg (fun x => flip x p.2) h₁)
  have hcard : B.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun x => flip x i₀)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [par_flip,(Finset.mem_filter.mp hx).2]⟩
    · intro x hx y hy h
      simpa only [flip_twice] using congrArg (fun u => flip u i₀) h
  have zeroParity : par (fun _ : Fin k => false) = false := by simp [par]
  have pos : 0 < A.card := Finset.card_pos.mpr
    ⟨flip (fun _ => false) i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [par_flip,zeroParity]⟩⟩
  have ht : (A.card * k)^2 ≤ P.leaves * A.card * B.card := by
    simpa [E] using tariff
  by_contra! h
  have hp := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos pos pos)
  have hm := Nat.mul_le_mul_left (P.leaves * A.card) hcard
  nlinarith only [ht,hp,hm]

end ParityTree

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


namespace ParityTree

private def dmTree (f : AndreevFloor.DMFormula n) : Prot (Word n) (Word n) (Fin n) :=
  match f with
  | .lit i _ => .leaf i
  | .and l r => .bob l.eval (dmTree l) (dmTree r)
  | .or l r => .alice (fun x => !(l.eval x)) (dmTree l) (dmTree r)

private theorem dm_cost (f : AndreevFloor.DMFormula n) : (dmTree f).leaves = f.leaves := by
  induction f <;> simp_all [dmTree,Prot.leaves,AndreevFloor.DMFormula.leaves]

private theorem dm_correct (f : AndreevFloor.DMFormula n) (x y : Word n)
    (hx : f.eval x = true) (hy : f.eval y = false) :
    x ((dmTree f).run x y) ≠ y ((dmTree f).run x y) := by
  induction f with
  | lit i s =>
    change x i ≠ y i
    intro eq
    simp only [AndreevFloor.DMFormula.eval,eq] at hx hy
    rw [hx] at hy
    contradiction
  | and l r il ir =>
    cases h : l.eval y with
    | false =>
      simpa [dmTree,Prot.run,h] using il (Bool.and_eq_true_iff.mp hx).1 h
    | true =>
      have hr : r.eval y = false := by simpa [AndreevFloor.DMFormula.eval,h] using hy
      simpa [dmTree,Prot.run,h] using ir (Bool.and_eq_true_iff.mp hx).2 hr
  | or l r il ir =>
    cases h : l.eval x with
    | true =>
      simpa [dmTree,Prot.run,h] using il h (Bool.or_eq_false_iff.mp hy).1
    | false =>
      have hr : r.eval x = true := by simpa [AndreevFloor.DMFormula.eval,h] using hx
      simpa [dmTree,Prot.run,h] using ir hr (Bool.or_eq_false_iff.mp hy).2

private def remap (t : Prot X Y O) (f : U → X) (g : V → Y) (label : O → J) : Prot U V J :=
  match t with
  | .leaf o => .leaf (label o)
  | .alice q a b => .alice (q ∘ f) (remap a f g label) (remap b f g label)
  | .bob q a b => .bob (q ∘ g) (remap a f g label) (remap b f g label)

private theorem remap_run (t : Prot X Y O) (f : U → X) (g : V → Y) (label : O → J) (u : U) (v : V) :
    (remap t f g label).run u v = label (t.run (f u) (g v)) := by
  induction t with
  | leaf => rfl
  | alice q a d ia id => cases h : q (f u) <;> simp [remap,Prot.run,h,ia,id]
  | bob q a d ia id => cases h : q (g v) <;> simp [remap,Prot.run,h,ia,id]

private theorem remap_cost (t : Prot X Y O) (f : U → X) (g : V → Y) (label : O → J) :
    (remap t f g label).leaves = t.leaves := by induction t <;> simp_all [remap,Prot.leaves]

private def dual (f : AndreevFloor.DMFormula n) : AndreevFloor.DMFormula n :=
  match f with
  | .lit i s => .lit i (!s)
  | .and a b => .or (dual a) (dual b)
  | .or a b => .and (dual a) (dual b)

private theorem dual_eval (f : AndreevFloor.DMFormula n) (x : Word n) :
    (dual f).eval x = !(f.eval x) := by
  induction f with
  | lit i s => cases s <;> simp [dual,AndreevFloor.DMFormula.eval]
  | and a b ha hb => simp [dual,AndreevFloor.DMFormula.eval,ha,hb]
  | or a b ha hb => simp [dual,AndreevFloor.DMFormula.eval,ha,hb]

private theorem dual_cost (f : AndreevFloor.DMFormula n) : (dual f).leaves = f.leaves := by
  induction f <;> simp_all [dual,AndreevFloor.DMFormula.leaves]

def fillFree (whereAt : Fin n → Option (Fin k)) (fixed : Word n) (x : Word k) : Word n :=
  fun i => match whereAt i with | none => fixed i | some j => x j

/-- A signed formula on n inputs, required to equal either parity polarity only on a
    restriction with k freely assigned variables, must still have at least k² leaves. -/
theorem residual_parity {n k : ℕ} (f : AndreevFloor.DMFormula n)
    (whereAt : Fin n → Option (Fin k)) (fixed : Word n) (sign : Bool)
    (computes : ∀ x : Word k, f.eval (fillFree whereAt fixed x) =
      if sign then par x else !(par x)) :
    k^2 ≤ f.leaves := by
  by_cases hk : k = 0
  · subst k
    simp
  let fallback : Fin k := ⟨0,by omega⟩
  let sectionF := fillFree whereAt fixed
  let label := fun i : Fin n => (whereAt i).getD fallback
  let F : AndreevFloor.DMFormula n := if sign then f else dual f
  have hc (x : Word k) : F.eval (sectionF x) = par x := by
    cases hs : sign <;> simp [F,sectionF,dual_eval,computes,hs]
  have cost : F.leaves = f.leaves := by cases hs : sign <;> simp [F,dual_cost,hs]
  let T := remap (dmTree F) sectionF sectionF label
  have result := khrap k T (by
    intro x y witness
    obtain ⟨i,hx,hy,_⟩ := witness
    have d := dm_correct F (sectionF x) (sectionF y) ((hc x).trans hx) ((hc y).trans hy)
    refine ⟨hx,hy,?_⟩
    rw [show T.run x y = label ((dmTree F).run (sectionF x) (sectionF y)) from remap_run _ _ _ _ _ _]
    cases hw : whereAt ((dmTree F).run (sectionF x) (sectionF y)) with
    | none =>
      exfalso
      apply d
      change fillFree whereAt fixed x _ = fillFree whereAt fixed y _
      simp only [fillFree,hw]
    | some j =>
      simpa only [label,hw,Option.getD_some] using
        (show x j ≠ y j from by
          intro eq
          apply d
          change fillFree whereAt fixed x _ = fillFree whereAt fixed y _
          simp only [fillFree,hw,eq]))
  simpa only [T,remap_cost,dm_cost,cost] using result

end ParityTree

namespace AndreevFloor.BlockHit

noncomputable def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

noncomputable def dead (p : ℝ) (r : Option Bool) : ℝ := if r = none then 0 else atom p r

theorem atom_total (p : ℝ) : ∑ r : Option Bool, atom p r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [atom] <;> ring

theorem dead_total (p : ℝ) : ∑ r : Option Bool, dead p r = 1-p := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [dead, atom] <;> ring

noncomputable def allWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, atom p (x j)

end AndreevFloor.BlockHit

namespace AndreevFloor

open BlockHit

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


end AndreevFloor

namespace ParityTree
private def partParity (S : Finset (Fin n)) (x : Word n) : Bool :=
  decide (((S.filter (fun i => x i = true)).card % 2) = 1)

/-- A signed formula of exactly 4^m leaves computes parity of any set of 2^m
distinct inputs. Each XOR is expanded into four disjoint subtree occurrences. -/
theorem balanced_parity (m : ℕ) (S : Finset (Fin n)) (size : S.card = 2^m) :
    ∃ F : AndreevFloor.DMFormula n,
      F.leaves = (2^m)^2 ∧ ∀ x, F.eval x = partParity S x := by
  classical
  induction m generalizing S with
  | zero =>
    have h : S.card = 1 := by simpa using size
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨.lit i true, by rfl, ?_⟩
    intro x
    cases h : x i <;> simp [AndreevFloor.DMFormula.eval,partParity,Finset.filter_singleton,h]
  | succ m ih =>
    rw [pow_succ] at size
    obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq (s:=S) (n:=2^m) (by omega)
    let B := S \ A
    have hB : B.card = 2^m := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset hAS, size, hA]
      omega
    obtain ⟨F,hF,vF⟩ := ih A hA
    obtain ⟨G,hG,vG⟩ := ih B hB
    refine ⟨.or (.and F (dual G)) (.and (dual F) G), ?_, ?_⟩
    · simp only [AndreevFloor.DMFormula.leaves,dual_cost,hF,hG,pow_succ (2:ℕ) m]
      ring
    intro x
    let P := fun i : Fin n => x i = true
    have union : (A.filter P) ∪ (B.filter P) = S.filter P := by
      ext i
      by_cases ha : i ∈ A
      · simp [ha,hAS ha,B]
      · simp [ha,B]
    have disj : Disjoint (A.filter P) (B.filter P) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
    have sum := Finset.card_union_of_disjoint disj
    rw [union] at sum
    simp only [AndreevFloor.DMFormula.eval,dual_eval,vF,vG,partParity]
    change ((decide ((A.filter P).card % 2 = 1) && !(decide ((B.filter P).card % 2 = 1))) ||
      (!(decide ((A.filter P).card % 2 = 1)) && decide ((B.filter P).card % 2 = 1))) =
      decide ((S.filter P).card % 2 = 1)
    by_cases ha : (A.filter P).card % 2 = 1 <;> by_cases hb : (B.filter P).card % 2 = 1
    all_goals first
      | have hs : (S.filter P).card % 2 = 1 := by omega
        simp [ha,hb,hs]
      | have hs : (S.filter P).card % 2 ≠ 1 := by omega
        simp [ha,hb,hs]

end ParityTree

namespace ParityTree

/-- A pointwise squared-live lower bound passes to the square of the mean live count. -/
theorem square_mean {I : Type} [Fintype I] (w k charge : I → ℝ)
    (positive : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (localBound : ∀ i, (k i)^2 ≤ charge i) :
    (∑ i, w i * k i)^2 ≤ ∑ i, w i * charge i := by
  let μ := ∑ i, w i * k i
  have v := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => mul_nonneg (positive i) (sq_nonneg (k i - μ)))
  have expand (i : I) : w i * (k i-μ)^2 =
      w i * (k i)^2 - (w i * k i)*(2*μ) + w i * μ^2 := by ring
  simp_rw [expand] at v
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,unit] at v
  have hm : μ^2 ≤ ∑ i, w i * (k i)^2 := by
    change 0 ≤ (∑ i, w i*(k i)^2) - μ*(2*μ)+1*μ^2 at v
    nlinarith only [v]
  exact hm.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (localBound i) (positive i)))

/-- A necessary scalar condition from balanced parity witnesses of size 4^m:
if the quadratic-live lower bound and a uniform G-shrinkage upper both hold at every
power-of-two width and every fixed p, the exponent is at most two. -/
theorem max_shrink_exponent (c G : ℝ)
    (tests : ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      (p*(2:ℝ)^m)^2 ≤ c*(p^G*((2:ℝ)^m)^2+1)) :
    G ≤ 2 := by
  have rate (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : p^2 ≤ c*p^G := by
    by_contra! h
    let δ := p^2-c*p^G
    have hδ : 0 < δ := sub_pos.mpr h
    obtain ⟨m,hm⟩ := exists_nat_gt (c/δ)
    have hmc := (div_lt_iff₀ hδ).mp hm
    have growth : ∀ j : ℕ, (j:ℝ)+1 ≤ (2:ℝ)^j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [pow_succ,Nat.cast_succ]
        linarith
    have one : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have size : (m:ℝ) ≤ ((2:ℝ)^m)^2 := by
      nlinarith only [growth m,one,sq_nonneg ((2:ℝ)^m-1)]
    have expensive := mul_le_mul_of_nonneg_right size hδ.le
    have assumption := tests m p hp hp1
    dsimp [δ] at hmc expensive
    nlinarith only [hmc,expensive,assumption]
  by_contra! bad
  let δ := G-2
  have hd : 0 < δ := sub_pos.mpr bad
  let M := max 1 c + 1
  have Mpos : 0 < M := by dsimp [M]; linarith [le_max_left (1:ℝ) c]
  have Mone : 1 ≤ M := by dsimp [M]; linarith [le_max_left (1:ℝ) c]
  let p := (1/M)^(1/δ)
  have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  have hp1 : p ≤ 1 := Real.rpow_le_one (by positivity) (by exact (div_le_one Mpos).mpr Mone) (by positivity)
  have ident : p^δ = 1/M := by
    dsimp only [p]
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hd),Real.rpow_one]
  have factor : p^G = p^2 * (1/M) := by
    calc
      p^G = p^((2:ℝ)+δ) := by rw [show (2:ℝ)+δ = G by dsimp [δ]; ring]
      _ = p^(2:ℝ)*p^δ := Real.rpow_add hp _ _
      _ = _ := by rw [ident]; norm_cast
  have cost := rate p hp hp1
  rw [factor] at cost
  have impossible : p^2*M ≤ p^2*c := by
    calc
      p^2*M ≤ (c*(p^2*(1/M)))*M := mul_le_mul_of_nonneg_right cost Mpos.le
      _ = p^2*c := by field_simp
  have less : c < M := by dsimp [M]; linarith [le_max_right (1:ℝ) c]
  exact (not_le_of_gt (mul_lt_mul_of_pos_left less (by positivity : 0 < p^2))) impossible

end ParityTree

namespace ParityTree
open AndreevFloor

/-- On a physical partial assignment, any signed residual output (including the
free constant case) computing clamped full parity costs at least live bits squared. -/
theorem clamp_cost (r : Fin n → Option Bool) (out : AndreevFloor.Output n)
    (computes : ∀ x, value out x = par (clamp r x)) :
    ((Finset.univ.filter (fun i => r i = none)).card)^2 ≤ price out := by
  classical
  let L := Finset.univ.filter (fun i => r i = none)
  let T := Finset.univ.filter (fun i => r i = some true)
  let e : L ≃ Fin L.card := Finset.equivFinOfCardEq rfl
  let emb : Fin L.card ↪ Fin n := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let loc (i : Fin n) : Option (Fin L.card) := if h : i ∈ L then some (e ⟨i,h⟩) else none
  let fixed (i : Fin n) := (r i).getD false
  let lift := fillFree loc fixed
  let sign := decide (T.card % 2 = 0)
  have parity (x : Word L.card) :
      par (clamp r (lift x)) = if sign then par x else !(par x) := by
    let A := (Finset.univ.filter (fun i => x i = true)).map emb
    have memA (i : Fin n) : i ∈ A ↔ ∃ h : i ∈ L, x (e ⟨i,h⟩) = true := by
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        have hval : emb j ∈ L := (e.symm j).property
        refine ⟨hval, ?_⟩
        have eq : (⟨emb j,hval⟩ : L) = e.symm j := rfl
        simpa [eq] using (Finset.mem_filter.mp hj).2
      · rintro ⟨hi,hx⟩
        exact Finset.mem_map.mpr ⟨e ⟨i,hi⟩,by simp [hx],by simp [emb]⟩
    have split : Finset.univ.filter (fun i => clamp r (lift x) i = true) = T ∪ A := by
      ext i
      rw [Finset.mem_filter,Finset.mem_union,memA]
      simp only [Finset.mem_univ,true_and]
      cases hi : r i with
      | none =>
        have hl : i ∈ L := by simp [L,hi]
        simp [T,clamp,lift,fillFree,loc,hi,hl]
      | some b =>
        have hl : i ∉ L := by simp [L,hi]
        cases b <;> simp [T,clamp,hi,hl]
    have disj : Disjoint T A := Finset.disjoint_left.mpr (by
      intro i hi hj
      obtain ⟨hl,_⟩ := (memA i).mp hj
      have t := (Finset.mem_filter.mp hi).2
      have l := (Finset.mem_filter.mp hl).2
      rw [l] at t
      contradiction)
    have count := congrArg Finset.card split
    rw [Finset.card_union_of_disjoint disj] at count
    simp only [A,Finset.card_map] at count
    unfold par
    by_cases h : T.card % 2 = 0 <;> by_cases v : (Finset.univ.filter (fun i => x i = true)).card % 2 = 1
    all_goals first
      | have w : (Finset.univ.filter (fun i => clamp r (lift x) i = true)).card % 2 = 1 := by omega
        simp [h,v,w,sign]
      | have w : (Finset.univ.filter (fun i => clamp r (lift x) i = true)).card % 2 ≠ 1 := by omega
        simp [h,v,w,sign]
  have ok (x : Word L.card) := (computes (lift x)).trans (parity x)
  cases out with
  | form f => exact residual_parity f loc fixed sign ok
  | fixed b =>
    by_cases h : L.card = 0
    · change L.card^2 ≤ 0
      simp [h]
    let i : Fin L.card := ⟨0,by omega⟩
    let x : Word L.card := fun _ => false
    have v := ok x
    have w := ok (flip x i)
    simp only [value,par_flip] at v w
    have opposite (s t : Bool) : (if s then t else !t) ≠ (if s then !t else t) := by
      cases s <;> cases t <;> decide
    simp only [Bool.not_not] at w
    exact False.elim (opposite sign (par x) (v.symm.trans w))
end ParityTree

namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

private theorem live_mean (p : ℝ) (n : ℕ) :
    (∑ r : Fin n → Option Bool, allWeight p r *
      ((Finset.univ.filter (fun i => r i = none)).card : ℝ)) = p*n := by
  classical
  have one (i : Fin n) : (∑ r : Fin n → Option Bool,
      allWeight p r * (if r i = none then (1:ℝ) else 0)) = p := by
    let mark (j : Fin n) (t : Option Bool) : ℝ :=
      if j = i then if t = none then 1 else 0 else 1
    have hr (r : Fin n → Option Bool) :
        (∏ j, atom p (r j) * mark j (r j)) =
        allWeight p r * (if r i = none then (1:ℝ) else 0) := by
      rw [Finset.prod_mul_distrib]
      dsimp only [allWeight]
      congr 1
      dsimp only [mark]
      rw [Finset.prod_ite_eq']
      simp
    simp_rw [←hr]
    let factor (j : Fin n) (t : Option Bool) := atom p t * mark j t
    change (∑ x : Fin n → Option Bool, ∏ j, factor j (x j)) = p
    rw [← Fintype.prod_sum]
    have split (j : Fin n) : (∑ t : Option Bool, atom p t * mark j t) =
        if j = i then p else 1 := by
      by_cases hj : j = i
      · simp [hj,mark,Fintype.sum_option,atom]
      · simp only [mark,if_neg hj,mul_one]
        exact atom_total p
    dsimp only [factor]
    simp_rw [split]
    simp
  have card (r : Fin n → Option Bool) :
      ((Finset.univ.filter (fun i => r i = none)).card : ℝ) =
      ∑ i : Fin n, if r i = none then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp
  simp_rw [card,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [one]
  simp [mul_comm]

/-- A uniform real shrinkage exponent for the least-cost signed residual, with
zero-cost constants and IID restrictions, cannot exceed two. It is enough to
assume the shrinkage inequality at power-of-two widths. -/
theorem signed_shrink_exponent (c G : ℝ)
    (shrink : ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      ∀ F : DMFormula (2^m), (∑ r : Fin (2^m) → Option Bool,
        allWeight p r * (leastResidual F r : ℝ)) ≤ c*(p^G*F.leaves+1)) :
    G ≤ 2 := by
  apply max_shrink_exponent c G
  intro m p hp hp1
  let n : ℕ := 2^m
  obtain ⟨F,sz,ev⟩ := balanced_parity m (Finset.univ : Finset (Fin n)) (by simp [n])
  have parityF (x : Word n) : F.eval x = par x := ev x
  let k := fun r : Fin n → Option Bool => ((Finset.univ.filter (fun i => r i = none)).card : ℝ)
  let w := fun r : Fin n → Option Bool => allWeight p r
  have norm : ∑ r, w r = 1 := by
    dsimp [w,allWeight]
    rw [←Fintype.prod_sum]
    simp only [atom_total,Finset.prod_const_one]
  have nonneg (r : Fin n → Option Bool) : 0 ≤ w r := Finset.prod_nonneg (fun i _ => by
    cases t : r i <;> simp only [atom] <;> linarith)
  have lower (r : Fin n → Option Bool) : (k r)^2 ≤ (leastResidual F r : ℝ) := by
    obtain ⟨out,cost,h⟩ := least_attained F r
    have b := clamp_cost r out (fun x => (h x).trans (parityF _))
    rw [cost] at b
    dsimp only [k]
    exact_mod_cast b
  have floor := square_mean w k (fun r => (leastResidual F r : ℝ)) nonneg norm lower
  have mean : ∑ r, w r * k r = p*n := live_mean p n
  rw [mean] at floor
  have ceiling := shrink m p hp hp1 F
  rw [sz] at ceiling
  simpa only [n,Nat.cast_pow,Nat.cast_ofNat] using floor.trans ceiling

end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

private def liveBit (x : Option Bool) : ℝ := if x = none then 1 else 0

/-- The probability that all coordinates of a specified set remain free. -/
theorem live_moment (p : ℝ) (S : Finset (Fin n)) :
    (∑ r : Fin n → Option Bool, allWeight p r * ∏ j ∈ S, liveBit (r j)) = p^S.card := by
  classical
  let factor (j : Fin n) (x : Option Bool) := atom p x * if j ∈ S then liveBit x else 1
  have localEq (r : Fin n → Option Bool) :
      (∏ j, factor j (r j)) = allWeight p r * ∏ j ∈ S, liveBit (r j) := by
    dsimp only [factor,allWeight]
    rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]
  simp_rw [←localEq]
  rw [←Fintype.prod_sum]
  have sums (j : Fin n) : (∑ t, factor j t) = if j ∈ S then p else 1 := by
    by_cases h : j ∈ S
    · simp [factor,h,liveBit,atom]
    · simp only [factor,if_neg h,mul_one]
      exact atom_total p
  simp_rw [sums]
  rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]

/-- Exact independent-restriction second moment of the number of free coordinates. -/
theorem second_live_moment (p : ℝ) (n : ℕ) :
    (∑ r : Fin n → Option Bool, allWeight p r *
      (((Finset.univ.filter (fun i => r i = none)).card : ℝ)^2)) =
      (p*n)^2+(p*n)*(1-p) := by
  classical
  let indicator (r : Fin n → Option Bool) (i : Fin n) := liveBit (r i)
  have pair (i j : Fin n) : (∑ r : Fin n → Option Bool,
      allWeight p r * (indicator r i * indicator r j)) = if i=j then p else p^2 := by
    by_cases eq : i=j
    · subst j
      have square (r : Fin n → Option Bool) : indicator r i * indicator r i = indicator r i := by
        cases e : r i <;> simp [indicator,liveBit,e]
      simp_rw [square]
      simpa only [Finset.prod_singleton,Finset.card_singleton,pow_one,if_pos rfl,ite_true,indicator] using
        live_moment p ({i} : Finset (Fin n))
    · simpa [eq,indicator,Finset.prod_insert,Finset.card_insert_of_notMem] using
        live_moment p ({i,j} : Finset (Fin n))
  have card (r : Fin n → Option Bool) :
      ((Finset.univ.filter (fun i => r i = none)).card : ℝ) = ∑ i, indicator r i := by
    dsimp only [indicator,liveBit]
    rw [←Finset.sum_filter]
    simp
  have expand (r : Fin n → Option Bool) :
      allWeight p r * (∑ i, indicator r i)^2 =
      ∑ i, ∑ j, allWeight p r * (indicator r i * indicator r j) := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [card,expand]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n → Option Bool, allWeight p r * (indicator r i * indicator r j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, ((if j=i then p-p^2 else 0)+p^2) := by
      simp_rw [pair]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j <;> simp [h,eq_comm]
    _ = _ := by
      simp [Finset.sum_add_distrib]
      ring

end ParityTree
namespace ParityTree

/-- A necessary constant for a quadratic shrinkage upper bound, given its finite
balanced parity tests. The supremum over fixed mean-live rates is attained in the
limit at mean 1 + √2. -/
theorem sharp_coefficient (c : ℝ)
    (test : ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      (p*(2:ℝ)^m)^2 + (p*(2:ℝ)^m)*(1-p) ≤ c*(p^2*((2:ℝ)^m)^2+1)) :
    (1+Real.sqrt 2)/2 ≤ c := by
  have limit (t : ℝ) (positive : 0 < t) : t^2+t ≤ c*(t^2+1) := by
    by_contra! h
    let δ := t^2+t-c*(t^2+1)
    have hδ : 0 < δ := sub_pos.mpr h
    obtain ⟨m, hm⟩ := exists_nat_gt (max t (t^2/δ))
    have growth : ∀ i : ℕ, (i:ℝ)+1 ≤ (2:ℝ)^i := by
      intro i
      induction i with
      | zero => norm_num
      | succ i ih => rw [pow_succ,Nat.cast_succ]; linarith
    let N := (2:ℝ)^m
    have big : max t (t^2/δ) < N := by
      dsimp [N]
      linarith [growth m]
    have hN : 0 < N := by dsimp [N]; positivity
    have tN : t < N := (le_max_left _ _).trans_lt big
    have bad : t^2 < N*δ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt big)
    have ht := test m (t/N) (div_pos positive hN) ((div_le_one hN).mpr tN.le)
    change ((t/N)*N)^2 + ((t/N)*N)*(1-t/N) ≤ c*((t/N)^2*N^2+1) at ht
    have cancel : (t/N)*N = t := by field_simp
    rw [← mul_pow,cancel] at ht
    have scaled := mul_le_mul_of_nonneg_right ht hN.le
    have eqL : (t^2+t*(1-t/N))*N = (t^2+t)*N-t^2 := by field_simp; ring
    rw [eqL] at scaled
    dsimp [δ] at bad
    nlinarith only [bad,scaled]
  let a := Real.sqrt 2
  have two : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have th := limit (1+a) (by dsimp [a]; positivity)
  have denominator : 0 < (1+a)^2+1 := by positivity
  apply (mul_le_mul_iff_left₀ denominator).mp
  change ((1+a)/2)*((1+a)^2+1) ≤ c*((1+a)^2+1)
  have three : a^3 = 2*a := by rw [pow_succ,two]
  nlinarith only [two,three,th]

end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

/-- A necessary leading constant in uniform quadratic shrinkage of signed
binary formulas under IID restrictions, with their least residual cost. -/
theorem signed_shrink_coefficient (c : ℝ)
    (shrink : ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      ∀ F : DMFormula (2^m), (∑ r : Fin (2^m) → Option Bool,
        allWeight p r * (leastResidual F r : ℝ)) ≤ c*(p^2*F.leaves+1)) :
    (1+Real.sqrt 2)/2 ≤ c := by
  apply sharp_coefficient
  intro m p hp hp1
  let n : ℕ := 2^m
  obtain ⟨F,sz,ev⟩ := balanced_parity m (Finset.univ : Finset (Fin n)) (by simp [n])
  have parityF (x : Word n) : F.eval x = par x := ev x
  have bound (r : Fin n → Option Bool) :
      (((Finset.univ.filter (fun i => r i = none)).card : ℝ)^2) ≤ (leastResidual F r : ℝ) := by
    obtain ⟨out,cost,h⟩ := least_attained F r
    have b := clamp_cost r out (fun x => (h x).trans (parityF _))
    rw [cost] at b
    exact_mod_cast b
  have w (r : Fin n → Option Bool) : 0 ≤ allWeight p r := Finset.prod_nonneg (fun i _ => by
    cases t : r i <;> simp only [atom] <;> linarith)
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (bound r) (w r))
  rw [second_live_moment] at lower
  have ceiling := shrink m p hp hp1 F
  rw [sz] at ceiling
  simpa only [n,Nat.cast_pow,Nat.cast_ofNat] using lower.trans ceiling

end ParityTree
namespace ParityTree
open AndreevFloor

/-- With d=2^m and d≤k≤2d, this binary signed parity formula has exactly 3dk−2d² leaves. -/
theorem near_parity (m : ℕ) (S : Finset (Fin n)) (lo : 2^m ≤ S.card) (hi : S.card ≤ 2*2^m) :
    ∃ f : DMFormula n, f.leaves + 2*(2^m)^2 = 3*(2^m)*S.card ∧ ∀ x, f.eval x = partParity S x := by
  classical
  induction m generalizing S with
  | zero =>
    have card : S.card = 1 ∨ S.card = 2 := by
      change 1 ≤ S.card at lo
      change S.card ≤ 2 at hi
      omega
    rcases card with one | two
    · obtain ⟨f,sz,ev⟩ := balanced_parity 0 S (by simpa using one)
      exact ⟨f,by norm_num [sz,one],ev⟩
    · obtain ⟨f,sz,ev⟩ := balanced_parity 1 S (by simpa using two)
      exact ⟨f,by norm_num [sz,two],ev⟩
  | succ m ih =>
    rw [pow_succ] at lo hi
    obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq (s:=S) (n:=S.card/2) (by omega)
    let B := S \ A
    have sumAB : A.card+B.card = S.card := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset hAS]
      omega
    obtain ⟨F,hF,vF⟩ := ih A (by omega) (by omega)
    obtain ⟨G,hG,vG⟩ := ih B (by omega) (by omega)
    refine ⟨.or (.and F (dual G)) (.and (dual F) G),?_,?_⟩
    · simp only [DMFormula.leaves,dual_cost,pow_succ (2:ℕ) m]
      rw [←sumAB]
      nlinarith only [hF,hG]
    intro x
    let P := fun i : Fin n => x i = true
    have union : (A.filter P) ∪ (B.filter P) = S.filter P := by
      ext i
      by_cases ha : i ∈ A
      · simp [ha,hAS ha,B]
      · simp [ha,B]
    have disj : Disjoint (A.filter P) (B.filter P) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
    have sum := Finset.card_union_of_disjoint disj
    rw [union] at sum
    simp only [AndreevFloor.DMFormula.eval,dual_eval,vF,vG,partParity]
    change ((decide ((A.filter P).card % 2 = 1) && !(decide ((B.filter P).card % 2 = 1))) ||
      (!(decide ((A.filter P).card % 2 = 1)) && decide ((B.filter P).card % 2 = 1))) =
      decide ((S.filter P).card % 2 = 1)
    by_cases ha : (A.filter P).card % 2 = 1 <;> by_cases hb : (B.filter P).card % 2 = 1
    all_goals first
      | have hs : (S.filter P).card % 2 = 1 := by omega
        simp [ha,hb,hs]
      | have hs : (S.filter P).card % 2 ≠ 1 := by omega
        simp [ha,hb,hs]

private theorem dyadic_interval (k : ℕ) (positive : 0 < k) : ∃ m : ℕ, 2^m ≤ k ∧ k ≤ 2*2^m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      exact ⟨0,by decide,by decide⟩
    obtain ⟨m,lo,hi⟩ := ih (by omega)
    by_cases continues : k+1 ≤ 2*2^m
    · exact ⟨m,by omega,continues⟩
    · refine ⟨m+1,?_,?_⟩ <;> rw [pow_succ] <;> omega

/-- A residual parity on k positive live inputs has a formula costing at most 9k²/8. -/
theorem parity_upper (S : Finset (Fin n)) (h : 0 < S.card) :
    ∃ f : DMFormula n, 8*f.leaves ≤ 9*S.card^2 ∧ ∀ x, f.eval x = partParity S x := by
  obtain ⟨m,lo,hi⟩ := dyadic_interval _ h
  obtain ⟨f,price,ev⟩ := near_parity m S lo hi
  refine ⟨f,?_,ev⟩
  let d : ℕ := 2^m
  change f.leaves + 2*d^2 = 3*d*S.card at price
  zify at price ⊢
  nlinarith only [price, sq_nonneg (3*(S.card:ℤ)-4*(d:ℤ))]
end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

private theorem clamped_parts (r : Fin n → Option Bool) :
    ∃ b : Bool, ∀ x, par (clamp r x) = if b then partParity (Finset.univ.filter (fun i => r i = none)) x
      else !(partParity (Finset.univ.filter (fun i => r i = none)) x) := by
  classical
  let L := Finset.univ.filter (fun i => r i = none)
  let T := Finset.univ.filter (fun i => r i = some true)
  refine ⟨decide (T.card % 2 = 0),?_⟩
  intro x
  let A := L.filter (fun i => x i = true)
  let P := Finset.univ.filter (fun i => clamp r x i = true)
  have split : P = T ∪ A := by
    apply Finset.ext
    intro i
    change i ∈ (Finset.univ.filter (fun j : Fin n => clamp r x j = true)) ↔ i ∈ T ∪ A
    rw [Finset.mem_filter,Finset.mem_union]
    have tm : i ∈ T ↔ r i = some true := by
      change i ∈ (Finset.univ.filter (fun j : Fin n => r j = some true)) ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ,true_and]
    have lm : i ∈ L ↔ r i = none := by
      change i ∈ (Finset.univ.filter (fun j : Fin n => r j = none)) ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ,true_and]
    have am : i ∈ A ↔ r i = none ∧ x i = true := by
      change i ∈ L.filter (fun j => x j = true) ↔ _
      rw [Finset.mem_filter,lm]
    rw [tm,am]
    simp only [Finset.mem_univ,true_and,clamp]
    cases z : r i with
    | none => simp
    | some b => cases b <;> simp
  have disj : Disjoint T A := Finset.disjoint_left.mpr (by
    intro i hi hj
    have n := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have t := (Finset.mem_filter.mp hi).2
    change r i = none at n
    change r i = some true at t
    rw [n] at t
    contradiction)
  have count : P.card = T.card + A.card := by rw [split,Finset.card_union_of_disjoint disj]
  change decide (P.card % 2 = 1) = if decide (T.card % 2 = 0) then decide (A.card % 2 = 1) else !(decide (A.card % 2 = 1))
  by_cases t : T.card % 2 = 0 <;> by_cases a : A.card % 2 = 1
  all_goals first
    | have h : P.card % 2 = 1 := by omega
      simp [t,a,h]
    | have h : P.card % 2 ≠ 1 := by omega
      simp [t,a,h]

private theorem least_upper (f : DMFormula n) (sign : Bool)
    (ev : ∀ x, f.eval x = if sign then par x else !(par x)) (r : Fin n → Option Bool) :
    8*leastResidual f r ≤ 9*((Finset.univ.filter (fun i => r i = none)).card)^2 := by
  classical
  let L := Finset.univ.filter (fun i => r i = none)
  obtain ⟨b,h⟩ := clamped_parts r
  let s := (sign == b)
  have wh (x : Word n) : f.eval (clamp r x) = if s then partParity L x else !(partParity L x) := by
    rw [ev,h]
    cases sign <;> cases b <;> simp [s,L]
  by_cases empty : L = ∅
  · have rep : representsCost f r 0 := by
      refine ⟨.fixed (!s),rfl,?_⟩
      intro x
      rw [wh,empty]
      cases s <;> simp [value,partParity]
    have le : leastResidual f r ≤ 0 := Nat.find_min' (cost_exists f r) rep
    omega
  · obtain ⟨G,cost,good⟩ := parity_upper L (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty))
    let out := if s then G else dual G
    have outCost : out.leaves = G.leaves := by cases a : s <;> simp [out,a,dual_cost]
    have rep : representsCost f r out.leaves := by
      refine ⟨.form out,rfl,?_⟩
      intro x
      rw [wh]
      cases a : s <;> simp [out,a,value,good,dual_eval]
    have le : leastResidual f r ≤ out.leaves := Nat.find_min' (cost_exists f r) rep
    change 8*leastResidual f r ≤ 9*L.card^2
    rw [outCost] at le
    omega

private theorem quadratic_ceiling (t : ℝ) : (9/8:ℝ)*(t^2+t) ≤ (9*(1+Real.sqrt 2)/16)*(t^2+1) := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 0 ≤ s-1 := by nlinarith only [hs,hpos,sq_nonneg (s-1)]
  have product := mul_nonneg hs1 (sq_nonneg (t-1-s))
  have eq : (1+s)*(t^2+1)-2*(t^2+t) = (s-1)*(t-1-s)^2 := by
    linear_combination -(s-2*t+1)*hs
  change (9/8:ℝ)*(t^2+t) ≤ (9*(1+s)/16)*(t^2+1)
  linarith only [eq,product]

/-- Every signed formula computing either parity polarity obeys a uniform quadratic
least-residual bound with coefficient 9(1+√2)/16. -/
theorem parity_sufficient (f : DMFormula n) (sign : Bool)
    (ev : ∀ x, f.eval x = if sign then par x else !(par x)) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ r : Fin n → Option Bool, allWeight p r * (leastResidual f r : ℝ)) ≤
      (9*(1+Real.sqrt 2)/16)*(p^2*f.leaves+1) := by
  have localPrice (r : Fin n → Option Bool) : (leastResidual f r : ℝ) ≤
      (9/8:ℝ)*((Finset.univ.filter (fun i => r i = none)).card : ℝ)^2 := by
    have q := least_upper f sign ev r
    have z : (8:ℝ)*leastResidual f r ≤ 9*((Finset.univ.filter (fun i => r i = none)).card:ℝ)^2 := by exact_mod_cast q
    linarith only [z]
  have w (r : Fin n → Option Bool) : 0 ≤ allWeight p r := Finset.prod_nonneg (fun i _ => by
    cases h : r i <;> simp only [atom] <;> linarith)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (localPrice r) (w r))
  have swap (a x : ℝ) : a*((9/8:ℝ)*x)=(9/8:ℝ)*(a*x) := by ring
  simp_rw [swap] at upper
  rw [←Finset.mul_sum, second_live_moment] at upper
  have nonneg : 0 ≤ p*(n:ℝ) := by positivity
  have loss := mul_nonneg nonneg hp
  have relax : (9/8:ℝ)*((p*n)^2+(p*n)*(1-p)) ≤ (9/8:ℝ)*((p*n)^2+p*n) := by nlinarith only [loss]
  have q := residual_parity f (fun i : Fin n => some i) (fun _ => false) sign (by
    intro x
    exact ev x)
  have width : (n:ℝ)^2 ≤ f.leaves := by exact_mod_cast q
  have window : (p*n)^2+1 ≤ p^2*f.leaves+1 := by nlinarith only [mul_le_mul_of_nonneg_left width (sq_nonneg p)]
  exact upper.trans (relax.trans ((quadratic_ceiling (p*n)).trans (mul_le_mul_of_nonneg_left window (by positivity))))
end ParityTree

namespace DyadicEnvelope

abbrev Poly := List ℤ

def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c+x*eval cs x

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times (c : ℤ) (p : Poly) : Poly := p.map (c*·)
def line (a b : ℤ) (p : Poly) := plus (times a p) (0::times b p)

theorem eval_plus (p q : Poly) (x : ℝ) : eval (plus p q) x=eval p x+eval q x := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons c p ih => cases q with
    | nil => simp [plus,eval]
    | cons d q => simp only [plus,eval,ih,Int.cast_add]; ring

theorem eval_times (a : ℤ) (p : Poly) (x : ℝ) : eval (times a p) x=a*eval p x := by
  induction p with
  | nil => simp [times,eval]
  | cons c p ih => change (↑(a*c) : ℝ)+x*eval (times a p) x = a*(c+x*eval p x)
                   rw [ih,Int.cast_mul]; ring

theorem eval_line (a b : ℤ) (p : Poly) (x : ℝ) :
    eval (line a b p) x=((a:ℝ)+b*x)*eval p x := by
  simp only [line,eval_plus,eval_times,eval,Int.cast_zero,zero_add]
  ring

/-- Scale and translate an interval using only exact integer arithmetic. -/

def linearPass (a b : ℤ) (carry : ℤ) : Poly → Poly
  | [] => [carry]
  | x::p => (a*x+carry)::linearPass a b (b*x) p

def shiftFast (a b d : ℤ) : Poly → Poly
  | [] => []
  | c::p => linearPass a b (c*d^(p.length+1)) (shiftFast a b d p)

private theorem eval_linearPass (a b : ℤ) (carry : ℤ) (p : Poly) (t : ℝ) :
    eval (linearPass a b carry p) t=carry+((a:ℝ)+b*t)*eval p t := by
  induction p generalizing carry with
  | nil => simp [linearPass,eval]
  | cons c p ih =>
    simp only [linearPass,eval,ih,Int.cast_add,Int.cast_mul]
    ring
private theorem eval_shiftFast (a b d : ℤ) (p : Poly) (x t : ℝ) (h : (a:ℝ)+b*x=d*t) :
    eval (shiftFast a b d p) x=(d:ℝ)^p.length*eval p t := by
  induction p with
  | nil => simp [shiftFast,eval]
  | cons c p ih =>
    simp only [shiftFast,eval_linearPass,h,ih,List.length_cons,eval,Int.cast_mul,Int.cast_pow,pow_succ]
    ring
def lower : Poly → ℤ
  | [] => 0
  | c::p => c+min 0 (lower p)

theorem lower_sound (p : Poly) (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : (lower p:ℝ)≤eval p x := by
  induction p with
  | nil => simp [lower,eval]
  | cons c p ih =>
    simp only [lower,eval,Int.cast_add,add_le_add_iff_left]
    by_cases z : 0≤lower p
    · rw [min_eq_left z,Int.cast_zero]
      exact mul_nonneg x0 ((by exact_mod_cast z : (0:ℝ)≤lower p).trans ih)
    · rw [min_eq_right (by omega : lower p≤0)]
      have a : (lower p:ℝ)≤0 := by exact_mod_cast (show lower p≤0 by omega)
      nlinarith only [mul_nonneg x0 (sub_nonneg.mpr ih),mul_nonneg (sub_nonneg.mpr x1) (neg_nonneg.mpr a)]

inductive Cover where
  | leaf
  | fork (left right : Cover)
deriving Repr

def check (p : Poly) (start denom : ℕ) : Cover → Bool
  | .leaf => decide (0≤lower (shiftFast (6*start) 6 denom p))
  | .fork l r => check p (2*start) (2*denom) l && check p (2*start+1) (2*denom) r

theorem check_sound (p : Poly) (c : Cover) (a d : ℕ) (d0 : 0<d) (checked : check p a d c=true)
    (t x : ℝ) (x0 : 0≤x) (x1 : x≤1) (location : 6*(a:ℝ)+6*x=d*t) : 0≤eval p t := by
  induction c generalizing a d x with
  | leaf =>
    have pos : 0≤lower (shiftFast (6*a) 6 d p) := of_decide_eq_true checked
    have zero : (0:ℝ)≤(lower (shiftFast (6*a) 6 d p):ℝ) := by exact_mod_cast pos
    have res := zero.trans (lower_sound _ x x0 x1)
    rw [eval_shiftFast _ _ _ p x t (by push_cast; exact location)] at res
    exact nonneg_of_mul_nonneg_right res (pow_pos (by exact_mod_cast d0 : (0:ℝ)<d) _)
  | fork l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : 2*x≤1
    · exact il (2*a) (2*d) (by omega) cl (2*x) (by linarith) h (by push_cast; linarith only [location])
    · exact ir (2*a+1) (2*d) (by omega) cr (2*x-1) (by linarith) (by linarith) (by push_cast; linarith only [location])

theorem interval (p : Poly) (tree : Cover) (ok : check p 0 1 tree=true)
    (t : ℝ) (lo : 0≤t) (hi : t≤6) : 0≤eval p t := by
  exact check_sound p tree 0 1 (by decide) ok t (t/6) (by linarith) (by linarith) (by push_cast; ring)


def formalDiff : Poly → Poly
  | [] => []
  | c::p => plus p (0::formalDiff p)

def prod : Poly → Poly → Poly
  | [], _ => []
  | c::p, q => plus (times c q) (0::prod p q)

def dyadPrice : Array ℕ := #[0,1,4,10,16,28,40,52,64,88,112,136,160,184,208,232,256,304,352,400,448,496,544,592,640,688,736,784,832,880,928,976,1024,1120,1216,1312,1408,1504,1600,1696,1792,1888,1984]
def gap (k : ℕ) : ℤ := 9*(k:ℤ)^2-8*(dyadPrice[k]! : ℤ)
def fact : ℤ := 2432902008176640000
def coeff (j : ℕ) : ℤ := fact/(Nat.factorial j:ℤ)
def taylor : Poly := (List.range 20).map (fun j => (-1:ℤ)^j*coeff j)
def gaps (k : ℕ) : Poly := (List.range (21-k)).map (fun i => coeff i*gap (k+i))
def scale : ℤ := 8*fact^2
def base (k : ℕ) : Poly := [9*(fact:ℤ)^2*k^2,9*fact^2*(2*k+1),9*fact^2]
def pot (k : ℕ) := if k<21 then plus (base k) (times (-1) (prod taylor (gaps k))) else base k
def curve (k : ℕ) := formalDiff (formalDiff (pot k))
def forward (k : ℕ) := plus (formalDiff (pot k)) (plus (pot k) (times (-1) (pot (k+1))))
def margin : Poly := plus [1285304631*scale,0,1285304631*scale] (times (-1000000000) (pot 0))
def cvTree (k : ℕ) : Cover :=
  match k with
  | 0 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 1 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 2 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 3 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 4 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 5 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 6 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 7 => (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf))
  | 8 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 9 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 10 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 11 => (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)
  | 12 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 13 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 14 => (.fork (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf))
  | 15 => (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf .leaf))
  | 16 => (.fork (.fork .leaf .leaf) .leaf)
  | 17 => (.fork (.fork .leaf .leaf) .leaf)
  | 18 => (.fork (.fork .leaf .leaf) .leaf)
  | 19 => (.fork (.fork .leaf .leaf) .leaf)
  | 20 => (.fork (.fork .leaf .leaf) .leaf)
  | _ => .leaf
def fwTree (k : ℕ) : Cover :=
  match k with
  | 0 => .leaf
  | 1 => .leaf
  | 2 => .leaf
  | 3 => .leaf
  | 4 => .leaf
  | 5 => .leaf
  | 6 => .leaf
  | 7 => .leaf
  | 8 => .leaf
  | 9 => .leaf
  | 10 => .leaf
  | 11 => .leaf
  | 12 => .leaf
  | 13 => .leaf
  | 14 => .leaf
  | 15 => .leaf
  | 16 => .leaf
  | 17 => .leaf
  | 18 => .leaf
  | 19 => .leaf
  | 20 => .leaf
  | _ => .leaf
def marginTree : Cover := (.fork (.fork (.fork .leaf .leaf) (.fork (.fork .leaf .leaf) (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) (.fork (.fork .leaf .leaf) .leaf)) .leaf))) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private theorem cur0 : check (curve 0) 0 1 (cvTree 0)=true := by decide +kernel
private theorem cur1 : check (curve 1) 0 1 (cvTree 1)=true := by decide +kernel
private theorem cur2 : check (curve 2) 0 1 (cvTree 2)=true := by decide +kernel
private theorem cur3 : check (curve 3) 0 1 (cvTree 3)=true := by decide +kernel
private theorem cur4 : check (curve 4) 0 1 (cvTree 4)=true := by decide +kernel
private theorem cur5 : check (curve 5) 0 1 (cvTree 5)=true := by decide +kernel
private theorem cur6 : check (curve 6) 0 1 (cvTree 6)=true := by decide +kernel
private theorem cur7 : check (curve 7) 0 1 (cvTree 7)=true := by decide +kernel
private theorem cur8 : check (curve 8) 0 1 (cvTree 8)=true := by decide +kernel
private theorem cur9 : check (curve 9) 0 1 (cvTree 9)=true := by decide +kernel
private theorem cur10 : check (curve 10) 0 1 (cvTree 10)=true := by decide +kernel
private theorem cur11 : check (curve 11) 0 1 (cvTree 11)=true := by decide +kernel
private theorem cur12 : check (curve 12) 0 1 (cvTree 12)=true := by decide +kernel
private theorem cur13 : check (curve 13) 0 1 (cvTree 13)=true := by decide +kernel
private theorem cur14 : check (curve 14) 0 1 (cvTree 14)=true := by decide +kernel
private theorem cur15 : check (curve 15) 0 1 (cvTree 15)=true := by decide +kernel
private theorem cur16 : check (curve 16) 0 1 (cvTree 16)=true := by decide +kernel
private theorem cur17 : check (curve 17) 0 1 (cvTree 17)=true := by decide +kernel
private theorem cur18 : check (curve 18) 0 1 (cvTree 18)=true := by decide +kernel
private theorem cur19 : check (curve 19) 0 1 (cvTree 19)=true := by decide +kernel
private theorem cur20 : check (curve 20) 0 1 (cvTree 20)=true := by decide +kernel
private theorem curAll : ∀ k : Fin 21, check (curve k.val) 0 1 (cvTree k.val)=true := by
  intro k
  fin_cases k
  · exact cur0
  · exact cur1
  · exact cur2
  · exact cur3
  · exact cur4
  · exact cur5
  · exact cur6
  · exact cur7
  · exact cur8
  · exact cur9
  · exact cur10
  · exact cur11
  · exact cur12
  · exact cur13
  · exact cur14
  · exact cur15
  · exact cur16
  · exact cur17
  · exact cur18
  · exact cur19
  · exact cur20
private theorem fwd0 : check (forward 0) 0 1 (fwTree 0)=true := by decide +kernel
private theorem fwd1 : check (forward 1) 0 1 (fwTree 1)=true := by decide +kernel
private theorem fwd2 : check (forward 2) 0 1 (fwTree 2)=true := by decide +kernel
private theorem fwd3 : check (forward 3) 0 1 (fwTree 3)=true := by decide +kernel
private theorem fwd4 : check (forward 4) 0 1 (fwTree 4)=true := by decide +kernel
private theorem fwd5 : check (forward 5) 0 1 (fwTree 5)=true := by decide +kernel
private theorem fwd6 : check (forward 6) 0 1 (fwTree 6)=true := by decide +kernel
private theorem fwd7 : check (forward 7) 0 1 (fwTree 7)=true := by decide +kernel
private theorem fwd8 : check (forward 8) 0 1 (fwTree 8)=true := by decide +kernel
private theorem fwd9 : check (forward 9) 0 1 (fwTree 9)=true := by decide +kernel
private theorem fwd10 : check (forward 10) 0 1 (fwTree 10)=true := by decide +kernel
private theorem fwd11 : check (forward 11) 0 1 (fwTree 11)=true := by decide +kernel
private theorem fwd12 : check (forward 12) 0 1 (fwTree 12)=true := by decide +kernel
private theorem fwd13 : check (forward 13) 0 1 (fwTree 13)=true := by decide +kernel
private theorem fwd14 : check (forward 14) 0 1 (fwTree 14)=true := by decide +kernel
private theorem fwd15 : check (forward 15) 0 1 (fwTree 15)=true := by decide +kernel
private theorem fwd16 : check (forward 16) 0 1 (fwTree 16)=true := by decide +kernel
private theorem fwd17 : check (forward 17) 0 1 (fwTree 17)=true := by decide +kernel
private theorem fwd18 : check (forward 18) 0 1 (fwTree 18)=true := by decide +kernel
private theorem fwd19 : check (forward 19) 0 1 (fwTree 19)=true := by decide +kernel
private theorem fwd20 : check (forward 20) 0 1 (fwTree 20)=true := by decide +kernel
private theorem fwdAll : ∀ k : Fin 21, check (forward k.val) 0 1 (fwTree k.val)=true := by
  intro k
  fin_cases k
  · exact fwd0
  · exact fwd1
  · exact fwd2
  · exact fwd3
  · exact fwd4
  · exact fwd5
  · exact fwd6
  · exact fwd7
  · exact fwd8
  · exact fwd9
  · exact fwd10
  · exact fwd11
  · exact fwd12
  · exact fwd13
  · exact fwd14
  · exact fwd15
  · exact fwd16
  · exact fwd17
  · exact fwd18
  · exact fwd19
  · exact fwd20
private theorem marginAll : check margin 0 1 marginTree=true := by decide +kernel
end DyadicEnvelope
namespace DyadicEnvelope

private theorem polyDeriv (v : Poly) (t : ℝ) : HasDerivAt (eval v) (eval (formalDiff v) t) t := by
  induction v with
  | nil => simpa only [eval,formalDiff] using hasDerivAt_const t (0:ℝ)
  | cons c p ih =>
    have h := (hasDerivAt_const t (c:ℝ)).add ((hasDerivAt_id t).mul ih)
    convert h using 1
    · rfl
    · simp only [formalDiff,eval_plus,eval,Int.cast_zero,zero_add,id_eq,one_mul]

private theorem polyCont (p : Poly) : Continuous (eval p) :=
  continuous_iff_continuousAt.mpr (fun t => (polyDeriv p t).continuousAt)

theorem poly_step (P Q : Poly) (a b z : ℝ) (a0 : 0≤a) (ab : a≤b) (b6 : b≤6)
    (curve : ∀ t∈Set.Icc (0:ℝ) 6, 0≤eval (formalDiff (formalDiff P)) t)
    (forward : z+eval Q a-eval P a ≤ eval (formalDiff P) a) :
    eval P a + (b-a)*(z+eval Q a-eval P a) ≤ eval P b := by
  have mon : MonotoneOn (eval (formalDiff P)) (Set.Icc (0:ℝ) 6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (polyCont _).continuousOn
      (fun t _ => (polyDeriv _ t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(polyDeriv _ t).deriv]
    exact curve t (interior_subset ht)
  let d := z+eval Q a-eval P a
  have mono : MonotoneOn (fun t : ℝ => eval P t - t*d) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((polyCont P).sub (continuous_id.mul continuous_const)).continuousOn
      (fun t _ => ((polyDeriv P t).sub ((hasDerivAt_id t).mul_const d)).differentiableAt.differentiableWithinAt)
    intro t ht
    have mem := interior_subset ht
    have ed := (polyDeriv P t).sub ((hasDerivAt_id t).mul_const d)
    change 0 ≤ deriv (fun x : ℝ => eval P x - x*d) t
    rw [show deriv (fun x : ℝ => eval P x - x*d) t = eval (formalDiff P) t-1*d from ed.deriv]
    have h := mon (show a∈Set.Icc (0:ℝ) 6 from ⟨a0,ab.trans b6⟩)
      (show t∈Set.Icc (0:ℝ) 6 from ⟨a0.trans mem.1,mem.2.trans b6⟩) mem.1
    dsimp [d]
    linarith
  have atEnd := mono (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  dsimp [d] at atEnd
  linarith

end DyadicEnvelope
namespace DyadicEnvelope

theorem tail_value (k : ℕ) (hk : 21≤k) (t : ℝ) :
    eval (pot k) t=9*(fact:ℝ)^2*(((k:ℝ)+t)^2+t) := by
  rw [pot,if_neg (by omega : ¬k<21)]
  simp [base,eval]; ring

theorem tail_curve (k : ℕ) (hk : 21≤k) (t : ℝ) : 0≤eval (curve k) t := by
  have g : eval (curve k) t=18*(fact:ℝ)^2 := by
    simp [curve,pot,if_neg (by omega : ¬k<21),base,formalDiff,plus,eval]
    ring
  rw [g]; positivity

theorem tail_forward (k : ℕ) (hk : 21≤k) (t : ℝ) : eval (forward k) t=0 := by
  have a : ¬k<21 := by omega
  have b : ¬k+1<21 := by omega
  simp [forward,pot,a,b,base,formalDiff,plus,times,eval]
  ring

theorem continuous_step
    (hc : ∀ k : Fin 21, check (curve k.val) 0 1 (cvTree k.val)=true)
    (hf : ∀ k : Fin 21, check (forward k.val) 0 1 (fwTree k.val)=true)
    (k : ℕ) (t p : ℝ) (t0 : 0≤t) (p0 : 0≤p) (s6 : t+p≤6) :
    (1-p)*eval (pot k) t +p*eval (pot (k+1)) t ≤ eval (pot k) (t+p) := by
  have cur (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 6) : 0≤eval (curve k) x := by
    by_cases small : k<21
    · exact interval _ _ (hc ⟨k,small⟩) x hx.1 hx.2
    · exact tail_curve _ (by omega) x
  have forw : 0≤eval (forward k) t := by
    by_cases small : k<21
    · exact interval _ _ (hf ⟨k,small⟩) t t0 (by linarith)
    · rw [tail_forward _ (by omega)]
  rw [forward,eval_plus,eval_plus,eval_times] at forw
  have usable := poly_step (pot k) (pot (k+1)) t (t+p) 0 t0 (by linarith) s6 cur (by push_cast at forw; linarith)
  linarith

private theorem scaled_zero : ∀ k : Fin 21,
    eval (pot k.val) 0=(fact:ℝ)^2*(8*dyadPrice[k.val]!) := by
  intro k
  have h : ∀ j : Fin 21, (pot j.val).head! = fact^2*(8*(dyadPrice[j.val]! : ℤ)) := by decide +kernel
  have nz : ∀ j : Fin 21, (pot j.val).isEmpty=false := by decide +kernel
  have hd : ∀ v : Poly, v.isEmpty=false → eval v 0=(v.head! : ℝ) := by
    intro v hv
    cases v <;> simp_all [eval]
  rw [hd _ (nz k),h]
  push_cast; ring

theorem pot_at_zero (k : ℕ) :
    eval (pot k) 0=(fact:ℝ)^2*(if k<21 then 8*(dyadPrice[k]! : ℝ) else 9*(k:ℝ)^2) := by
  by_cases s : k<21
  · simpa only [if_pos s] using scaled_zero ⟨k,s⟩
  · rw [if_neg s,tail_value _ (by omega)]
    ring

theorem margin_cost (h : check margin 0 1 marginTree=true) (t : ℝ) (t0 : 0≤t) (t6 : t≤6) :
    eval (pot 0) t ≤ (1285304631/1000000000:ℝ)*(scale:ℝ)*(1+t^2) := by
  have f := interval _ _ h t t0 t6
  simp only [margin,eval_plus,eval,eval_times] at f
  push_cast at f
  nlinarith only [f]
end DyadicEnvelope
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

private def charge8 (k : ℕ) := if k<21 then 8*DyadicEnvelope.dyadPrice[k]! else 9*k^2
private theorem selection : ∀ k m : Fin 21, 2^m.val≤k.val → k.val≤2*2^m.val →
    DyadicEnvelope.dyadPrice[k.val]! + 2*(2^m.val)^2 =3*(2^m.val)*k.val := by decide +kernel

private theorem m_small (m : ℕ) : m<2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem make_tariff (S : Finset (Fin n)) (pos : 0<S.card) :
    ∃ G : DMFormula n, 8*G.leaves≤charge8 S.card ∧ ∀ x, G.eval x=partParity S x := by
  by_cases k : S.card<21
  · obtain ⟨m,a,b⟩ := dyadic_interval _ pos
    obtain ⟨G,p,h⟩ := near_parity m S a b
    have lim := m_small m
    have spec := selection ⟨S.card,k⟩ ⟨m, by omega⟩ a b
    change DyadicEnvelope.dyadPrice[S.card]!+2*(2^m)^2=3*(2^m)*S.card at spec
    refine ⟨G,?_,h⟩
    simp only [charge8,if_pos k]
    omega
  · obtain ⟨G,a,b⟩ := parity_upper S pos
    exact ⟨G,by simpa only [charge8,if_neg k] using a,b⟩

private theorem residual_tariff (f : DMFormula n) (sign : Bool)
    (ev : ∀ x, f.eval x = if sign then par x else !(par x)) (r : Fin n → Option Bool) :
    8*leastResidual f r ≤ charge8 ((Finset.univ.filter (fun i => r i=none)).card) := by
  classical
  let L := Finset.univ.filter (fun i => r i = none)
  obtain ⟨b,h⟩ := clamped_parts r
  let s := (sign == b)
  have wh (x : Word n) : f.eval (clamp r x) = if s then partParity L x else !(partParity L x) := by
    rw [ev,h]
    cases sign <;> cases b <;> simp [s,L]
  by_cases empty : L = ∅
  · have rep : representsCost f r 0 := by
      refine ⟨.fixed (!s),rfl,?_⟩
      intro x
      rw [wh,empty]
      cases s <;> simp [value,partParity]
    have le : leastResidual f r ≤ 0 := Nat.find_min' (cost_exists f r) rep
    exact Nat.le_trans (Nat.mul_le_mul_left 8 le) (Nat.zero_le _)
  · obtain ⟨G,cost,good⟩ := make_tariff L (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty))
    let out := if s then G else dual G
    have outCost : out.leaves = G.leaves := by cases a : s <;> simp [out,a,dual_cost]
    have rep : representsCost f r out.leaves := by
      refine ⟨.form out,rfl,?_⟩
      intro x
      rw [wh]
      cases a : s <;> simp [out,a,value,good,dual_eval]
    have le : leastResidual f r ≤ out.leaves := Nat.find_min' (cost_exists f r) rep
    change 8*leastResidual f r ≤ charge8 L.card
    rw [outCost] at le
    omega

end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit
private def actCount (r : Fin n → Option Bool) : ℕ :=
  ∑ i, if r i=none then 1 else 0
private theorem act_card (r : Fin n → Option Bool) :
    actCount r = (Finset.univ.filter (fun i => r i=none)).card := by
  simp [actCount,Finset.sum_boole]

private theorem consWeight (p : ℝ) (a : Option Bool) (r : Fin n → Option Bool) :
    allWeight p (Fin.cons a r)=atom p a*allWeight p r := by
  simp only [allWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
private theorem consCount (a : Option Bool) (r : Fin n → Option Bool) :
    actCount (Fin.cons a r)=(if a=none then 1 else 0)+actCount r := by
  simp only [actCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private noncomputable def binAvg (u : ℕ → ℝ) (p : ℝ) (n k : ℕ) :=
  ∑ r : Fin n → Option Bool, allWeight p r*u (k+actCount r)

private theorem bin_next (u : ℕ → ℝ) (p : ℝ) (n k : ℕ) :
    binAvg u p (n+1) k=(1-p)*binAvg u p n k +p*binAvg u p n (k+1) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Option Bool)
  let body := fun r : Fin (n+1) → Option Bool => allWeight p r*u (k+actCount r)
  change (∑ r, body r) = _
  rw [←e.sum_comp body,Fintype.sum_prod_type]
  have summand (a : Option Bool) : (∑ r, body (e (a,r))) =
      atom p a*binAvg u p n (k+(if a=none then 1 else 0)) := by
    rw [binAvg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change allWeight p (Fin.cons a r)*u (k+actCount (Fin.cons a r)) = _
    rw [consWeight,consCount,Nat.add_assoc]
    ring
  simp_rw [summand]
  simp [Fintype.sum_option,Fintype.sum_bool,atom]
  ring

theorem bin_super (G : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (base : ∀ k, u k≤G k 0)
    (step : ∀ k t : ℕ, (t:ℝ)*p+p≤6 →
      (1-p)*G k (t*p)+p*G (k+1) (t*p)≤G k (t*p+p)) (n k : ℕ)
    (small : (n:ℝ)*p≤6) : binAvg u p n k≤G k (n*p) := by
  induction n generalizing k with
  | zero => simpa [binAvg,allWeight,actCount] using base k
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at small ⊢
    rw [bin_next]
    have left := mul_le_mul_of_nonneg_left (ih k (by linarith)) (sub_nonneg.mpr p1)
    have right := mul_le_mul_of_nonneg_left (ih (k+1) (by linarith)) p0
    exact (add_le_add left right).trans (step k n small)
end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit DyadicEnvelope
private noncomputable def rateC : ℝ := 1285304631 / 1000000000

private theorem large_mean (f : DMFormula n) (sign : Bool)
    (ev : ∀ x, f.eval x=if sign then par x else !(par x))
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (big : 6≤p*n) :
    (∑ r : Fin n → Option Bool, allWeight p r*(leastResidual f r : ℝ)) ≤ rateC*((p*n)^2+1) := by
  have localPrice (r : Fin n → Option Bool) : (leastResidual f r : ℝ) ≤
      (9/8:ℝ)*((Finset.univ.filter (fun i => r i = none)).card : ℝ)^2 := by
    have q := least_upper f sign ev r
    have z : (8:ℝ)*leastResidual f r ≤ 9*((Finset.univ.filter (fun i => r i = none)).card:ℝ)^2 := by exact_mod_cast q
    linarith only [z]
  have w (r : Fin n → Option Bool) : 0≤allWeight p r := Finset.prod_nonneg (fun i _ => by
    cases t : r i <;> simp only [atom] <;> linarith)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (localPrice r) (w r))
  have swap (a x : ℝ) : a*((9/8:ℝ)*x)=(9/8:ℝ)*(a*x) := by ring
  simp_rw [swap] at upper
  rw [←Finset.mul_sum,second_live_moment] at upper
  have t0 : 0≤p*(n:ℝ) := by positivity
  have adjust := mul_nonneg t0 hp
  have margin : ∀ t : ℝ, 6≤t → (9/8)*(t^2+t) ≤ rateC*(t^2+1) := by
    intro t h
    unfold rateC
    nlinarith only [sq_nonneg (t-6),h]
  exact upper.trans ((show (9/8:ℝ)*((p*n)^2+p*n*(1-p)) ≤ (9/8:ℝ)*((p*n)^2+p*n) by nlinarith only [adjust]).trans (margin _ big))

theorem uniform_from_certificate
    (hc : ∀ k : Fin 21, check (curve k.val) 0 1 (cvTree k.val)=true)
    (hf : ∀ k : Fin 21, check (forward k.val) 0 1 (fwTree k.val)=true)
    (hm : check margin 0 1 marginTree=true)
    (f : DMFormula n) (sign : Bool) (ev : ∀ x, f.eval x=if sign then par x else !(par x))
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    (∑ r : Fin n → Option Bool, allWeight p r*(leastResidual f r : ℝ)) ≤
      (1285304631/1000000000:ℝ)*(p^2*f.leaves+1) := by
  let E := ∑ r : Fin n → Option Bool, allWeight p r*(leastResidual f r : ℝ)
  have price : E≤rateC*((p*n)^2+1) := by
    by_cases big : 6≤p*(n:ℝ)
    · exact large_mean f sign ev p hp hp1 big
    let G := fun k : ℕ => eval (pot k)
    let u := fun k : ℕ => G k 0
    have fpos : (0:ℝ)<(fact:ℝ)^2 := by norm_num [fact]
    have spos : (0:ℝ)<(scale:ℝ) := by norm_num [scale,fact]
    have lead (r : Fin n → Option Bool) : (scale:ℝ)*(leastResidual f r : ℝ) ≤ u (actCount r) := by
      have hh := residual_tariff f sign ev r
      rw [←act_card] at hh
      have realh : (8:ℝ)*leastResidual f r ≤ (charge8 (actCount r) : ℕ) := by exact_mod_cast hh
      dsimp [u,G]
      rw [pot_at_zero]
      have bound : ((charge8 (actCount r):ℕ):ℝ) = if actCount r<21 then 8*(dyadPrice[actCount r]!:ℝ) else 9*(actCount r:ℝ)^2 := by
        split_ifs with s <;> simp [charge8,s]
      rw [←bound]
      have rateEq : (scale:ℝ)=8*(fact:ℝ)^2 := by simp [scale]
      rw [rateEq]
      nlinarith only [mul_le_mul_of_nonneg_left realh fpos.le]
    have w (r : Fin n → Option Bool) : 0≤allWeight p r := Finset.prod_nonneg (fun i _ => by
      cases t : r i <;> simp only [atom] <;> linarith)
    have ecomp : (scale:ℝ)*E ≤ binAvg u p n 0 := by
      dsimp only [E,binAvg,zero_add]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      calc
        _ = allWeight p r*((scale:ℝ)*leastResidual f r) := by ring
        _ ≤ _ := by simpa only [Nat.zero_add] using mul_le_mul_of_nonneg_left (lead r) (w r)
    have mp : (n:ℝ)*p≤6 := by rw [mul_comm]; linarith
    have ave := bin_super G u p hp hp1 (fun _ => le_rfl) (fun k t ht =>
      continuous_step hc hf k (t*p) p (by positivity) hp ht) n 0 mp
    have small := margin_cost hm ((n:ℝ)*p) (by positivity) mp
    have bound := (ecomp.trans ave).trans small
    unfold rateC
    rw [mul_comm (n:ℝ) p] at bound
    exact (le_of_mul_le_mul_left (by nlinarith only [bound] : (scale:ℝ)*E≤(scale:ℝ)*((1285304631/1000000000)*((p*n)^2+1))) spos)
  have raw := residual_parity f (fun i : Fin n => some i) (fun _ => false) sign (by
    intro x;exact ev x)
  have width : (n:ℝ)^2≤f.leaves := by exact_mod_cast raw
  have grow : (p*n)^2+1≤p^2*f.leaves+1 := by nlinarith only [mul_le_mul_of_nonneg_left width (sq_nonneg p)]
  exact price.trans (mul_le_mul_of_nonneg_left grow (by norm_num [rateC]))
end ParityTree

namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit
theorem parity_uniform_1285304631 (f : DMFormula n) (s : Bool)
    (ev : ∀ x, f.eval x = if s then par x else !(par x))
    (p : ℝ) (h0 : 0≤p) (h1 : p≤1) :
    (∑ r : Fin n → Option Bool, allWeight p r*(leastResidual f r:ℝ)) ≤
      (1285304631/1000000000:ℝ)*(p^2*f.leaves+1) :=
  uniform_from_certificate DyadicEnvelope.curAll DyadicEnvelope.fwdAll DyadicEnvelope.marginAll f s ev p h0 h1
end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit DyadicEnvelope

/-- A finite adaptive probability tree with arbitrary fixed values at the leaves. -/
inductive LiveProcess (n : Nat) where
  | stop (r : Fin n → Option Bool)
  | expose (p : ℝ) (dead live : LiveProcess n)
  | mix (q : ℝ) (left right : LiveProcess n)

namespace LiveProcess
noncomputable def avg (w : (Fin n → Option Bool) → ℝ) : LiveProcess n → ℝ
  | .stop r => w r
  | .expose p d l => (1-p)*avg w d + p*avg w l
  | .mix p d l => (1-p)*avg w d + p*avg w l

/-- On each path charge the conditional chance of every live trial. A live trial
    pays for one surviving coordinate. Mixtures may depend on the history for free. -/
def budget (k : Nat) (t : ℝ) : LiveProcess n → Prop
  | .stop r => actCount r ≤ k
  | .expose p d l => 0≤p ∧ p≤1 ∧ p≤t ∧ budget k (t-p) d ∧ budget (k+1) (t-p) l
  | .mix q d l => 0≤q ∧ q≤1 ∧ budget k t d ∧ budget k t l

private theorem avgScale (P : LiveProcess n) (w : (Fin n → Option Bool) → ℝ) (a : ℝ) :
    avg (fun r => a*w r) P = a * avg w P := by
  induction P with
  | stop r => rfl
  | expose p d l ih jh => simp only [avg,ih,jh]; ring
  | mix p d l ih jh => simp only [avg,ih,jh]; ring

private theorem bound (w : (Fin n → Option Bool) → ℝ) (G : ℕ → ℝ → ℝ) (boundT : ℝ)
    (leaf : ∀ r k t, actCount r≤k → 0≤t → t≤boundT → w r≤G k t)
    (trial : ∀ p k t, 0≤p → p≤1 → p≤t → t≤boundT →
      (1-p)*G k (t-p)+p*G (k+1) (t-p) ≤ G k t)
    (P : LiveProcess n) (k : ℕ) (t : ℝ) (h : budget k t P) (t0 : 0≤t) (tB : t≤boundT) : avg w P≤G k t := by
  induction P generalizing k t with
  | stop r => exact leaf r k t h t0 tB
  | expose p d l i j =>
    obtain ⟨p0,p1,pt,hd,hl⟩ := h
    have a := i k (t-p) hd (by linarith) (by linarith)
    have b := j (k+1) (t-p) hl (by linarith) (by linarith)
    exact (add_le_add (mul_le_mul_of_nonneg_left a (by linarith : 0≤1-p))
      (mul_le_mul_of_nonneg_left b p0)).trans (trial p k t p0 p1 pt tB)
  | mix p d l i j =>
    obtain ⟨p0,p1,hd,hl⟩ := h
    have a := i k t hd t0 tB
    have b := j k t hl t0 tB
    have w := add_le_add (mul_le_mul_of_nonneg_left a (by linarith : 0≤1-p))
      (mul_le_mul_of_nonneg_left b p0)
    dsimp only [avg]; linarith only [w]

private theorem taxMono : Monotone charge8 := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases s : k<21
  · have b : ∀ i : Fin 21, charge8 i.val≤charge8 (i.val+1) := by decide +kernel
    exact b ⟨k,s⟩
  · have s' : ¬ k+1<21 := by omega
    simp only [charge8,if_neg s,if_neg s']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem initialPotential (k : Nat) : eval (pot k) 0=(fact:ℝ)^2*(charge8 k:ℝ) := by
  rw [pot_at_zero]
  by_cases s : k<21 <;> simp [charge8,s]

private theorem unusedBudget (j k : Nat) (jk : j≤k) (t : ℝ) (t0 : 0≤t) (t6 : t≤6) :
    eval (pot j) 0≤eval (pot k) t := by
  have mon : Monotone (fun i => eval (pot i) 0) := by
    intro a b h
    simp only [initialPotential]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast taxMono h) (sq_nonneg _)
  have s := continuous_step curAll fwdAll k 0 t (by norm_num) t0 (by simpa using t6)
  simp only [zero_add] at s
  exact (mon jk).trans (by nlinarith only [s,mul_nonneg t0 (sub_nonneg.mpr (mon (Nat.le_succ k)))])

/-- Uniform adaptive bound. The budget is required on every realized path of
    the finite exposure tree; the identity of a fixed bit can be arbitrary. -/
theorem adaptive_uniform (f : DMFormula n) (sign : Bool)
    (ev : ∀ x, f.eval x=if sign then par x else !(par x))
    (P : LiveProcess n) (B : ℝ) (B0 : 0≤B) (h : budget 0 B P) :
    avg (fun r => (leastResidual f r : ℝ)) P ≤ (1285304631/1000000000:ℝ)*(1+B^2) := by
  by_cases big : 6≤B
  · let G (k : Nat) (t : ℝ) := (9/8:ℝ)*(((k:ℝ)+t)^2+t)
    have lf (r : Fin n → Option Bool) (k : Nat) (t : ℝ) (kr : actCount r≤k) (ht : 0≤t) (_ : t≤B) :
        (leastResidual f r : ℝ)≤G k t := by
      have v := least_upper f sign ev r
      rw [←act_card] at v
      have vr : (8:ℝ)*leastResidual f r≤9*(actCount r:ℝ)^2 := by exact_mod_cast v
      have le : (actCount r:ℝ)≤(k:ℝ)+t := by
        have h1 : (actCount r:ℝ)≤k := by exact_mod_cast kr
        exact h1.trans (le_add_of_nonneg_right ht)
      have sq := pow_le_pow_left₀ (show 0≤(actCount r:ℝ) by positivity) le 2
      dsimp only [G]; nlinarith only [vr,sq,ht]
    have trial (p : ℝ) (k : Nat) (t : ℝ) (_ : 0≤p) (_ : p≤1) (_ : p≤t) (_ : t≤B) :
        (1-p)*G k (t-p)+p*G (k+1) (t-p)≤G k t := by
      dsimp only [G]; push_cast; nlinarith only [sq_nonneg p]
    have u := bound _ G B lf trial P 0 B h B0 le_rfl
    simp only [G,Nat.cast_zero,zero_add] at u
    nlinarith only [u,sq_nonneg (B-6),big]
  · have B6 : B≤6 := by linarith
    let G (k : Nat) (t : ℝ) := eval (pot k) t
    have sc : (0:ℝ)<(scale:ℝ) := by norm_num [scale,fact]
    have lf (r : Fin n → Option Bool) (k : Nat) (t : ℝ) (kr : actCount r≤k) (ht : 0≤t) (t6 : t≤6) :
        (scale:ℝ)*(leastResidual f r:ℝ)≤G k t := by
      have v := residual_tariff f sign ev r
      rw [←act_card] at v
      have vr : (8:ℝ)*leastResidual f r≤(charge8 (actCount r):ℝ) := by exact_mod_cast v
      refine le_trans ?_ (unusedBudget (actCount r) k kr t ht t6)
      rw [initialPotential]
      have s : (scale:ℝ)=8*(fact:ℝ)^2 := by simp [scale]
      rw [s]
      nlinarith only [mul_le_mul_of_nonneg_left vr (sq_nonneg (fact:ℝ))]
    have trial (p : ℝ) (k : Nat) (t : ℝ) (p0 : 0≤p) (_ : p≤1) (pt : p≤t) (t6 : t≤6) :
        (1-p)*G k (t-p)+p*G (k+1) (t-p)≤G k t := by
      have s := continuous_step curAll fwdAll k (t-p) p (by linarith) p0 (by linarith)
      simpa only [sub_add_cancel] using s
    have u := bound _ G 6 lf trial P 0 B h B0 B6
    rw [avgScale] at u
    have v := margin_cost marginAll B B0 B6
    dsimp only [G] at u
    refine le_of_mul_le_mul_left ?_ sc
    nlinarith only [u,v]
end LiveProcess
end ParityTree
