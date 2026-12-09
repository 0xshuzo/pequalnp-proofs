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

private def odd3 (i : Fin 4) (j : Fin 3) : Bool :=
  decide (i.val = j.val ∨ i.val = 3)
private def even3 (i : Fin 4) (j : Fin 3) : Bool := !(odd3 i j)
private def missingBit (i j : Fin 4) : Fin 3 :=
  if odd3 i 0 ≠ even3 j 0 then 0 else if odd3 i 1 ≠ even3 j 1 then 1 else 2
private def crossing (A B : Finset (Fin 4)) :=
  (A ×ˢ B).filter (fun e => e.1 ≠ e.2)

private theorem smallMass (t : Prot (Fin 4) (Fin 4) (Fin 3)) (A B : Finset (Fin 4))
    (ok : ∀ i ∈ A, ∀ j ∈ B, i ≠ j → t.run i j = missingBit i j) :
    (crossing A B).card^2 ≤ t.leaves*A.card*B.card := by
  have lu : ∀ i j k : Fin 4, i≠j → i≠k → missingBit i j = missingBit i k → j=k := by decide
  have ru : ∀ i j k : Fin 4, i≠k → j≠k → missingBit i k = missingBit j k → i=j := by decide
  apply mass Prod.fst Prod.snd (fun e => missingBit e.1 e.2) t
  · intro e he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  · intro e he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
  · intro e he
    obtain ⟨p,h⟩ := Finset.mem_filter.mp he
    obtain ⟨i,j⟩ := Finset.mem_product.mp p
    exact ok _ i _ j h
  · rintro ⟨i,j⟩ h₁ ⟨i',k⟩ h₂ rfl h
    exact Prod.ext rfl (lu _ _ _ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h)
  · rintro ⟨i,k⟩ h₁ ⟨j,k'⟩ h₂ rfl h
    exact Prod.ext (ru _ _ _ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h) rfl

private theorem roundSplit (a b l r : ℕ) (ab : a+b=4) (p : 0<l) (q : 0<r)
    (left : (3*a)^2 ≤ l*a*4) (right : (3*b)^2 ≤ r*b*4) : 10 ≤ l+r := by
  have ha : a≤4 := by omega
  have hb : b≤4 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

private theorem treePos (t : Prot X Y O) : 0 < t.leaves := by
  induction t <;> simp_all [Prot.leaves] <;> omega

private theorem threeTree (t : Prot (Fin 4) (Fin 4) (Fin 3))
    (h : ∀ i j, i ≠ j → t.run i j = missingBit i j) : 10 ≤ t.leaves := by
  let U := (Finset.univ : Finset (Fin 4))
  have cu : U.card = 4 := by decide
  have count : ∀ (A : Finset (Fin 4)), (crossing A U).card=3*A.card ∧
      (crossing U A).card=3*A.card := by decide
  cases t with
  | leaf o =>
    have diff : ∀ o : Fin 3, ∃ i j, i≠j ∧ missingBit i j ≠ o := by decide
    obtain ⟨i,j,ne,bad⟩ := diff o
    exact False.elim (bad (h i j ne).symm)
  | alice q l r =>
    let A := U.filter (fun i => q i=false)
    let B := U.filter (fun i => q i=true)
    have h₀ := smallMass l A U (fun i hi j _ ne => by
      simpa only [Prot.run,(Finset.mem_filter.mp hi).2,Bool.false_eq_true,if_false] using h i j ne)
    have h₁ := smallMass r B U (fun i hi j _ ne => by
      simpa only [Prot.run,(Finset.mem_filter.mp hi).2,if_true] using h i j ne)
    rw [(count A).1,cu] at h₀
    rw [(count B).1,cu] at h₁
    exact roundSplit _ _ _ _ ((splitCard U q).trans cu) (treePos l) (treePos r) h₀ h₁
  | bob q l r =>
    let A := U.filter (fun i => q i=false)
    let B := U.filter (fun i => q i=true)
    have h₀ := smallMass l U A (fun i _ j hj ne => by
      simpa only [Prot.run,(Finset.mem_filter.mp hj).2,Bool.false_eq_true,if_false] using h i j ne)
    have h₁ := smallMass r U B (fun i _ j hj ne => by
      simpa only [Prot.run,(Finset.mem_filter.mp hj).2,if_true] using h i j ne)
    rw [(count A).2,cu,mul_right_comm] at h₀
    rw [(count B).2,cu,mul_right_comm] at h₁
    exact roundSplit _ _ _ _ ((splitCard U q).trans cu) (treePos l) (treePos r) h₀ h₁

/-- Rounding the two first-message edge-mass bounds rules out a nine-leaf
protocol for the three-bit parity relation. -/
theorem khrap_three (P : Prot (Word 3) (Word 3) (Fin 3)) (h : Solves P (KW par)) :
    10 ≤ P.leaves := by
  have unique : ∀ (i j : Fin 4) (k : Fin 3), i≠j → odd3 i k ≠ even3 j k → k=missingBit i j := by decide
  have good : ∀ i j : Fin 4, i≠j → KW par (odd3 i) (even3 j) (missingBit i j) := by
    unfold KW
    decide
  let Q := remap P odd3 even3 id
  have q := threeTree Q (fun i j ne => by
    have answer := (h (odd3 i) (even3 j) ⟨_,good i j ne⟩).2.2
    simpa only [Q,remap_run,id_eq] using unique i j _ ne answer)
  simpa only [Q,remap_cost] using q

end ParityTree
namespace ParityTree
open AndreevFloor.BlockHit

private def aliveSet (r : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => r i = none)

/-- Exact probability of a prescribed set of free bits. -/
theorem live_set_mass (p : ℝ) (S : Finset (Fin n)) :
    (∑ r : Fin n → Option Bool, if aliveSet r = S then allWeight p r else 0) =
      p^S.card * (1-p)^(n-S.card) := by
  classical
  let allowed (i : Fin n) (t : Option Bool) := (i ∈ S ↔ t = none)
  let factor (i : Fin n) (t : Option Bool) : ℝ := if allowed i t then atom p t else 0
  have product (r : Fin n → Option Bool) : (∏ i, factor i (r i)) =
      if aliveSet r = S then allWeight p r else 0 := by
    by_cases ok : aliveSet r = S
    · have h (i : Fin n) : allowed i (r i) := by
        dsimp only [allowed]
        rw [←ok]
        simp [aliveSet]
      simp only [factor,h,ite_true,ok,allWeight]
    · have wrong : ∃ i, ¬allowed i (r i) := by
        by_contra! h
        apply ok
        ext i
        simpa [aliveSet] using (h i).symm
      obtain ⟨i,hi⟩ := wrong
      rw [if_neg ok]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor,hi])
  simp_rw [←product]
  rw [←Fintype.prod_sum]
  have sums (i : Fin n) : (∑ t, factor i t) = if i ∈ S then p else 1-p := by
    by_cases h : i ∈ S <;> simp [factor,allowed,h,atom] <;> ring
  simp_rw [sums]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have l : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have r : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [l,r,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp

/-- Exact probability that k of the n independently restricted coordinates survive. -/
theorem live_count_mass (p : ℝ) (n k : ℕ) :
    (∑ r : Fin n → Option Bool, if (aliveSet r).card = k then allWeight p r else 0) =
      (n.choose k : ℝ)*p^k*(1-p)^(n-k) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  have choices (r : Fin n → Option Bool) :
      (if (aliveSet r).card = k then allWeight p r else 0) =
      ∑ S ∈ A, if aliveSet r = S then allWeight p r else 0 := by
    by_cases h : (aliveSet r).card = k <;> simp [A,h,Finset.mem_powersetCard]
  simp_rw [choices]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _S ∈ A, p^k*(1-p)^(n-k) := by
      apply Finset.sum_congr rfl
      intro S h
      rw [live_set_mass, (Finset.mem_powersetCard.mp h).2]
    _ = _ := by simp [A,Finset.card_powersetCard,mul_assoc]
end ParityTree

namespace ParityTree
open AndreevFloor
private theorem residual_strict {n k : ℕ} (f : AndreevFloor.DMFormula n)
    (whereAt : Fin n → Option (Fin k)) (fixed : Word n) (sign : Bool)
    (computes : ∀ x : Word k, f.eval (fillFree whereAt fixed x) =
      if sign then par x else !(par x)) :
    k^2 + (if k=3 then 1 else 0) ≤ f.leaves := by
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
  have good : Solves T (KW par) := by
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
          simp only [fillFree,hw,eq])
  have general (m : ℕ) (Q : Prot (Word m) (Word m) (Fin m)) (hq : Solves Q (KW par)) :
      m^2 + (if m=3 then 1 else 0) ≤ Q.leaves := by
    by_cases hm : m=3
    · subst m
      simpa using khrap_three Q hq
    · simpa [hm] using khrap m Q hq
  simpa only [T,remap_cost,dm_cost,cost] using general k T good

private theorem clamp_strict (r : Fin n → Option Bool) (out : AndreevFloor.Output n)
    (computes : ∀ x, value out x = par (clamp r x)) :
    ((Finset.univ.filter (fun i => r i = none)).card)^2 + (if (Finset.univ.filter (fun i => r i = none)).card=3 then 1 else 0) ≤ price out := by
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
  | form f => exact residual_strict f loc fixed sign ok
  | fixed b =>
    by_cases h : L.card = 0
    · change L.card^2 + (if L.card=3 then 1 else 0) ≤ 0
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

set_option maxRecDepth 4096

/-- The expected least signed formula cost at width 32. -/
@[irreducible] noncomputable def expected32 (p : ℝ) (F : DMFormula 32) : ℝ :=
  ∑ r : Fin 32 → Option Bool, allWeight p r * (leastResidual F r : ℝ)

private theorem expected32_eq (p : ℝ) (F : DMFormula 32) :
    expected32 p F = ∑ r : Fin 32 → Option Bool, allWeight p r * (leastResidual F r : ℝ) := by
  unfold expected32 <;> rfl

private theorem joinBound (a b c : ℝ) (ab : a < b) (bc : b ≤ c) : a < c := lt_of_lt_of_le ab bc

private theorem decreaseCoefficient (t z : ℝ) (positive : 0 < t)
    (bound : (121/100:ℝ)*t < z) : ((1+Real.sqrt 2)/2)*t < z := by
  have co : (1+Real.sqrt 2)/2 < (121/100:ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 71/50)]
  exact lt_trans (mul_lt_mul_of_pos_right co positive) bound

/-- At width 32 and live probability 1/16, the balanced parity formula disproves
even the larger constant 121/100 in the quadratic shrinkage inequality. -/
theorem finite_counterexample :
    ∃ F : DMFormula 32, F.leaves = 1024 ∧
      (121/100:ℝ)*((1/16:ℝ)^2*F.leaves+1) <
      expected32 (1/16) F := by
  classical
  obtain ⟨F,sz,ev⟩ := balanced_parity 5 (Finset.univ : Finset (Fin 32)) (by simp)
  have size : F.leaves = 1024 := sz
  refine ⟨F,size,?_⟩
  let p : ℝ := 1/16
  have within (r : Fin 32 → Option Bool) :
      ((aliveSet r).card : ℝ)^2 + (if (aliveSet r).card = 3 then 1 else 0) ≤
          (leastResidual F r : ℝ) := by
    obtain ⟨out,cost,h⟩ := least_attained F r
    have wh := clamp_strict r out (fun x => (h x).trans (ev _))
    rw [cost] at wh
    change (aliveSet r).card^2 + (if (aliveSet r).card=3 then 1 else 0) ≤ leastResidual F r at wh
    by_cases three : (aliveSet r).card=3 <;> simp only [three,ite_true,ite_false,reduceCtorEq] at wh ⊢ <;> exact_mod_cast wh
  have pos (r : Fin 32 → Option Bool) : 0 ≤ allWeight p r :=
    Finset.prod_nonneg (fun i _ => by cases h : r i <;> norm_num [atom,p])
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (within r) (pos r))
  have split (r : Fin 32 → Option Bool) :
      allWeight p r * ((if (aliveSet r).card=3 then 1 else 0):ℝ) =
      if (aliveSet r).card=3 then allWeight p r else 0 := by split <;> simp_all
  simp_rw [mul_add,split] at lower
  rw [Finset.sum_add_distrib,live_count_mass] at lower
  have moment := second_live_moment p 32
  change (∑ r : Fin 32 → Option Bool, allWeight p r * (((aliveSet r).card : ℝ)^2)) = _ at moment
  rw [moment] at lower
  let bound : ℝ := (p*32)^2+(p*32)*(1-p)+(Nat.choose 32 3 : ℝ)*p^3*(1-p)^(32-3:ℕ)
  rw [←expected32_eq p F] at lower
  change bound ≤ expected32 p F at lower
  have comparison : (121/100:ℝ)*(p^2*F.leaves+1) < bound := by
    have count : Nat.choose 32 3 = 4960 := by decide
    rw [size]
    norm_num [bound,p,count]
  change (121/100:ℝ)*(p^2*F.leaves+1) < expected32 p F
  exact joinBound ((121/100:ℝ)*(p^2*F.leaves+1)) bound (expected32 p F) comparison lower

theorem earlier_coefficient_fails :
    ∃ F : DMFormula 32, F.leaves = 1024 ∧
      ((1+Real.sqrt 2)/2)*((1/16:ℝ)^2*F.leaves+1) <
      expected32 (1/16) F := by
  obtain ⟨F,h,c⟩ := finite_counterexample
  have factor : 0 < (1/16:ℝ)^2*F.leaves+1 := by positivity
  exact ⟨F,h,decreaseCoefficient ((1/16:ℝ)^2*F.leaves+1) (expected32 (1/16) F) factor c⟩

end ParityTree
namespace ParityTree

private theorem oddCancel (m d : ℕ) (oddD : d % 2 = 1) (a l : ℕ) (eq : a*d = l*2^m) : 2^m ∣ a := by
  induction m generalizing a l with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,←Nat.mul_assoc] at eq
    have even : (a*d)%2=0 := by rw [eq]; simp
    rw [Nat.mul_mod,oddD] at even
    have ae : a = (a/2)*2 := by omega
    have small : (a/2)*d=l*2^m := by rw [ae] at eq; nlinarith only [eq]
    obtain ⟨b,hb⟩ := ih _ _ small
    refine ⟨b,?_⟩
    calc
      a = (a/2)*2 := ae
      _ = 2^(m+1)*b := by rw [hb,pow_succ]; ring

private theorem oddRound (m k a b l r : ℕ) (oddK : k%2=1) (ab : a+b=2^m)
    (lp : 0<l) (rp : 0<r) (left : (a*k)^2≤l*a*(2^m)) (right : (b*k)^2≤r*b*(2^m)) : k^2+1≤l+r := by
  let H : ℕ := 2^m
  have pos : 0<H := by dsimp [H]; positivity
  have cancel (u v : ℕ) (bound : (u*k)^2≤v*u*H) : u*k^2 ≤ v*H := by
    by_cases z : u=0
    · simp [z]
    by_contra! bad
    have mult := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<u)
    nlinarith only [mult,bound]
  have x := cancel _ _ left
  have y := cancel _ _ right
  change a+b=H at ab
  by_contra! bad
  have eq : l+r ≤ k^2 := by omega
  have bound := Nat.mul_le_mul_right H eq
  have mass : a*k^2+b*k^2 = H*k^2 := by rw [←Nat.add_mul,ab]
  have ea : a*k^2=l*H := by nlinarith only [x,y,bound,mass]
  have eb : b*k^2=r*H := by nlinarith only [x,y,bound,mass]
  have odd : k^2%2=1 := by rw [pow_two,Nat.mul_mod,oddK]
  have dv := oddCancel m (k^2) odd a l ea
  have pa : 0<a := by
    by_contra! za
    have az : a=0 := by omega
    simp [az] at ea
    rcases ea with h|h <;> omega
  have pb : 0<b := by
    by_contra! zb
    have bz : b=0 := by omega
    simp [bz] at eb
    rcases eb with h|h <;> omega
  have big : H ≤ a := Nat.le_of_dvd pa dv
  omega

private def shore (k : ℕ) (s : Bool) := (Finset.univ : Finset (Word k)).filter (fun x => par x = s)

private theorem shoreCard (m : ℕ) (s : Bool) : (shore (m+1) s).card = 2^m := by
  let i : Fin (m+1) := 0
  have cross (b : Bool) : (shore (m+1) b).card ≤ (shore (m+1) (!b)).card := by
    apply Finset.card_le_card_of_injOn (fun x => flip x i)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [par_flip,(Finset.mem_filter.mp hx).2]⟩
    · intro x hx y hy h
      simpa only [flip_twice] using congrArg (fun u => flip u i) h
  have eq : (shore (m+1) false).card = (shore (m+1) true).card := Nat.le_antisymm (cross false) (cross true)
  have total := splitCard (Finset.univ : Finset (Word (m+1))) par
  change (shore (m+1) false).card + (shore (m+1) true).card = Finset.univ.card at total
  have width : (Finset.univ : Finset (Word (m+1))).card = 2^(m+1) := by simp [Word,Fintype.card_pi_const]
  rw [width,pow_succ] at total
  cases s <;> omega

private theorem sliceBound {k : ℕ} (s : Bool) (S : Finset (Word k)) (q : Prot (Word k) (Word k) (Fin k))
    (members : ∀ x∈S, par x = s) (answers : ∀ x∈S, ∀ j, q.run x (flip x j)=j) :
    (S.card*k)^2 ≤ q.leaves*S.card*(shore k (!s)).card := by
  let E := S ×ˢ (Finset.univ : Finset (Fin k))
  have h := mass (fun e : Word k × Fin k => e.1) (fun e => flip e.1 e.2) Prod.snd q E S (shore k (!s))
    (fun _ hi => (Finset.mem_product.mp hi).1)
    (fun e hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [par_flip,members _ (Finset.mem_product.mp hi).1]⟩)
    (fun e hi => answers _ (Finset.mem_product.mp hi).1 _)
    (fun _ _ _ _ h₁ h₂ => Prod.ext h₁ h₂)
    (fun p _ t _ h₁ h₂ => by
      apply Prod.ext _ h₂
      change flip p.1 p.2 = flip t.1 t.2 at h₁
      change p.2 = t.2 at h₂
      rw [←h₂] at h₁
      simpa only [flip_twice] using congrArg (fun x => flip x p.2) h₁)
  simpa [E] using h

private theorem firstPrice (m : ℕ) (s : Bool) (q : Word (m+1) → Bool)
    (L R : Prot (Word (m+1)) (Word (m+1)) (Fin (m+1)))
    (valid : ∀ x, par x=s → ∀ j, (if q x then R.run x (flip x j) else L.run x (flip x j))=j)
    (odd : (m+1)%2=1) : (m+1)^2+1 ≤ L.leaves+R.leaves := by
  let D := shore (m+1) s
  have sub (b : Bool) (t : Prot (Word (m+1)) (Word (m+1)) (Fin (m+1)))
      (v : ∀ x, par x=s → q x=b → ∀ j, t.run x (flip x j)=j) :=
    sliceBound s (D.filter (fun x => q x=b)) t
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
      (fun x hx => v x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2)
  have l := sub false L (fun x hx b j => by simpa [b] using valid x hx j)
  have r := sub true R (fun x hx b j => by simpa [b] using valid x hx j)
  rw [shoreCard] at l r
  exact oddRound _ _ _ _ _ _ odd ((splitCard D q).trans (shoreCard m s)) (treePos L) (treePos R) l r

private def mirror {X Y O} : Prot X Y O → Prot Y X O
  | .leaf o => .leaf o
  | .alice q l r => .bob q (mirror l) (mirror r)
  | .bob q l r => .alice q (mirror l) (mirror r)
private theorem mirrorRun (t : Prot X Y O) (x : X) (y : Y) : (mirror t).run y x=t.run x y := by
  induction t <;> simp_all [mirror,Prot.run]
private theorem mirrorCost (t : Prot X Y O) : (mirror t).leaves=t.leaves := by
  induction t <;> simp_all [mirror,Prot.leaves]

/-- Every protocol solving the k-bit parity relation for odd k≥3 needs at least k²+1 leaves. -/
theorem odd_parity_price (k : ℕ) (odd : k%2=1) (atleast : 3≤k)
    (P : Prot (Word k) (Word k) (Fin k)) (h : Solves P (KW par)) : k^2+1≤P.leaves := by
  cases k with
  | zero => omega
  | succ m =>
    have answered (x : Word (m+1)) (hx : par x=true) (i : Fin (m+1)) : P.run x (flip x i)=i := by
      have hw : KW par x (flip x i) i := ⟨hx,by simp [par_flip,hx],by simp [flip]⟩
      have hh := (h x (flip x i) ⟨i,hw⟩).2.2
      by_contra hn
      apply hh
      simp only [flip,if_neg hn]
    cases P with
    | leaf o =>
      have impossible := khrap (m+1) (.leaf o) h
      change (m+1)^2 ≤ 1 at impossible
      nlinarith
    | alice q l r => exact firstPrice m true q l r answered odd
    | bob q l r =>
      have b := firstPrice m false q (mirror l) (mirror r) (fun x hx i => by
        have p := answered (flip x i) (by simp [par_flip,hx]) i
        simpa only [flip_twice,Prot.run,mirrorRun] using p) odd
      simpa only [mirrorCost,Prot.leaves] using b
end ParityTree
namespace ParityTree
open AndreevFloor.BlockHit

private theorem signOfCount (k : ℕ) : (-1:ℝ)^k = if k%2=1 then -1 else 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,ih]
    by_cases a : k%2=1
    · have b : (k+1)%2≠1 := by omega
      simp [a,b]
    · have b : (k+1)%2=1 := by omega
      simp [a,b]

/-- Exact probability that the live count is odd, excluding the one-live event. -/
theorem odd_live_mass (p : ℝ) (n : ℕ) :
    (∑ r : Fin n → Option Bool, if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then allWeight p r else 0) =
      (1-(1-2*p)^n)/2 - (n:ℝ)*p*(1-p)^(n-1) := by
  classical
  let sig (o : Option Bool) : ℝ := if o=none then -1 else 1
  have sgn (r : Fin n → Option Bool) : (∏ i, sig (r i)) = if (aliveSet r).card%2=1 then -1 else 1 := by
    dsimp only [sig]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,mul_one]
    exact signOfCount _
  have one : (∑ r : Fin n → Option Bool, allWeight p r)=1 := by
    dsimp [allWeight]
    rw [←Fintype.prod_sum]
    simp only [atom_total,Finset.prod_const_one]
  have single : (∑ o : Option Bool, atom p o * sig o)=1-2*p := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp [atom,sig] <;> ring
  have total : (∑ r : Fin n → Option Bool, allWeight p r*(∏ i, sig (r i))) = (1-2*p)^n := by
    simp only [allWeight,←Finset.prod_mul_distrib]
    let factor (_ : Fin n) (o : Option Bool) : ℝ := atom p o * sig o
    change (∑ r : Fin n → Option Bool, ∏ i, factor i (r i)) = _
    rw [←Fintype.prod_sum]
    have loc (i : Fin n) : (∑ o, factor i o) = 1-2*p := single
    simp_rw [loc]
    simp
  have point (r : Fin n → Option Bool) :
      allWeight p r - allWeight p r * (∏ i, sig (r i)) =
        2*((if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then allWeight p r else 0)+
           (if (aliveSet r).card=1 then allWeight p r else 0)) := by
    rw [sgn]
    by_cases o : (aliveSet r).card%2=1 <;> by_cases b : 3≤(aliveSet r).card <;> by_cases e : (aliveSet r).card=1
    all_goals first | omega | simp [o,b,e] <;> ring
  have sum : (∑ r : Fin n → Option Bool, (allWeight p r - allWeight p r*(∏ i, sig (r i)))) =
      ∑ r : Fin n → Option Bool, 2*((if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then allWeight p r else 0)+
        (if (aliveSet r).card=1 then allWeight p r else 0)) :=
    Finset.sum_congr rfl (fun r _ => point r)
  rw [Finset.sum_sub_distrib,one,total,←Finset.mul_sum,Finset.sum_add_distrib,live_count_mass] at sum
  simp only [Nat.choose_one_right,pow_one] at sum
  linarith only [sum]
end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit
private theorem residual_odd {n k : ℕ} (f : AndreevFloor.DMFormula n)
    (whereAt : Fin n → Option (Fin k)) (fixed : Word n) (sign : Bool)
    (computes : ∀ x : Word k, f.eval (fillFree whereAt fixed x) =
      if sign then par x else !(par x)) :
    k^2 + (if k%2=1 ∧ 3 ≤ k then 1 else 0) ≤ f.leaves := by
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
  have good : Solves T (KW par) := by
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
          simp only [fillFree,hw,eq])
  have general (m : ℕ) (Q : Prot (Word m) (Word m) (Fin m)) (hq : Solves Q (KW par)) :
      m^2 + (if m%2=1 ∧ 3 ≤ m then 1 else 0) ≤ Q.leaves := by
    by_cases hm : m%2=1 ∧ 3 ≤ m
    · simpa [hm] using odd_parity_price m hm.1 hm.2 Q hq
    · simpa [hm] using khrap m Q hq
  simpa only [T,remap_cost,dm_cost,cost] using general k T good

private theorem clamp_odd (r : Fin n → Option Bool) (out : AndreevFloor.Output n)
    (computes : ∀ x, value out x = par (clamp r x)) :
    ((Finset.univ.filter (fun i => r i = none)).card)^2 + (if (Finset.univ.filter (fun i => r i = none)).card%2=1 ∧ 3≤(Finset.univ.filter (fun i => r i = none)).card then 1 else 0) ≤ price out := by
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
  | form f => exact residual_odd f loc fixed sign ok
  | fixed b =>
    by_cases h : L.card = 0
    · change L.card^2 + (if L.card%2=1 ∧ 3≤L.card then 1 else 0) ≤ 0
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

/-- Explicit lower bound on expected least residual cost for every width of full parity. -/
theorem parity_odd_expected (F : DMFormula n) (ev : ∀ x, F.eval x = par x) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (p*n)^2+(p*n)*(1-p) + ((1-(1-2*p)^n)/2 - (n:ℝ)*p*(1-p)^(n-1)) ≤
      ∑ r : Fin n → Option Bool, allWeight p r*(leastResidual F r : ℝ) := by
  classical
  have within (r : Fin n → Option Bool) :
      ((aliveSet r).card : ℝ)^2 + (if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then 1 else 0) ≤
          (leastResidual F r : ℝ) := by
    obtain ⟨out,cost,h⟩ := least_attained F r
    have wh := clamp_odd r out (fun x => (h x).trans (ev _))
    rw [cost] at wh
    change (aliveSet r).card^2 + (if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then 1 else 0) ≤ leastResidual F r at wh
    by_cases three : (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card <;> simp only [three,ite_true,ite_false,reduceCtorEq] at wh ⊢ <;> exact_mod_cast wh
  have pos (r : Fin n → Option Bool) : 0 ≤ allWeight p r :=
    Finset.prod_nonneg (fun i _ => by cases h : r i <;> simp only [atom] <;> linarith)
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (within r) (pos r))
  have split (r : Fin n → Option Bool) :
      allWeight p r * ((if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then 1 else 0):ℝ) =
      if (aliveSet r).card%2=1 ∧ 3≤(aliveSet r).card then allWeight p r else 0 := by split <;> simp_all
  simp_rw [mul_add,split] at lower
  rw [Finset.sum_add_distrib,odd_live_mass] at lower
  have moment := second_live_moment p n
  change (∑ r : Fin n → Option Bool, allWeight p r * (((aliveSet r).card : ℝ)^2)) = _ at moment
  rw [moment] at lower
  exact lower
end ParityTree
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

/-- The bound applies to an actual balanced formula of exact leaf size for every chosen width and live probability. -/
theorem balanced_odd_lower (m : ℕ) (p : ℝ) (h0 : 0≤p) (h1 : p≤1) :
    ∃ F : DMFormula (2^m), F.leaves = (2^m)^2 ∧
      (p*(2^m:ℕ))^2+(p*(2^m:ℕ))*(1-p) + ((1-(1-2*p)^(2^m:ℕ))/2 -
        ((2^m:ℕ):ℝ)*p*(1-p)^((2^m:ℕ)-1)) ≤
      ∑ r : Fin (2^m) → Option Bool, allWeight p r*(leastResidual F r : ℝ) := by
  obtain ⟨F,sz,ev⟩ := balanced_parity m (Finset.univ : Finset (Fin (2^m))) (by simp)
  exact ⟨F,sz,parity_odd_expected F ev p h0 h1⟩
end ParityTree

namespace ParityTree
open scoped BigOperators

private abbrev Dir (k : ℕ) := Fin k × Bool
private def edges {k : ℕ} (A B : Finset (Word k)) (g : Dir k) :=
  A.filter (fun x => x g.1 = g.2 ∧ flip x g.1 ∈ B)
private def bagSum (s : List ℕ) := s.sum
private def area (s : List ℕ) := (s.map fun e => e^2).sum
private def bagLeaves {G : Type} [Fintype G] (v : G → List ℕ) := ∑ i, (v i).length
private def GA {G : Type} [Fintype G] (v : G → List ℕ) := ∑ i, area (v i)

private theorem splitEdges {k : ℕ} (A B : Finset (Word k)) (g : Dir k)
    (q : Word k → Bool) :
    (edges (A.filter (fun x => q x = false)) B g).card +
       (edges (A.filter (fun x => q x = true)) B g).card = (edges A B g).card ∧
    (edges A (B.filter (fun x => q x = false)) g).card +
       (edges A (B.filter (fun x => q x = true)) g).card = (edges A B g).card := by
  classical
  have hl (c : Bool) : edges (A.filter (fun x => q x = c)) B g =
      (edges A B g).filter (fun x => q x = c) := by
    ext x
    simp [edges, and_assoc, and_comm, and_left_comm]
  have hr (c : Bool) : edges A (B.filter (fun x => q x = c)) g =
      (edges A B g).filter (fun x => q (flip x g.1) = c) := by
    ext x
    simp [edges, and_assoc, and_comm, and_left_comm]
  constructor
  · simpa only [hl] using (splitCard (edges A B g) q)
  · simpa only [hr] using (splitCard (edges A B g) (fun x => q (flip x g.1)))

private theorem mergeBags {G : Type} [Fintype G] (u v : G → List ℕ) :
    bagLeaves (fun g => u g ++ v g) = bagLeaves u + bagLeaves v ∧
    GA (fun g => u g ++ v g) = GA u + GA v := by
  simp [bagLeaves, GA, area, List.map_append, List.sum_append, Finset.sum_add_distrib]

private theorem leafBags {k : ℕ} (A B : Finset (Word k)) (o : Fin k)
    (answer : ∀ x∈A, ∀ y∈B, x o ≠ y o) :
    ∃ bins : Dir k → List ℕ, bagLeaves bins ≤ 1 ∧ GA bins ≤ A.card*B.card ∧
      ∀ g, (bins g).sum = (edges A B g).card := by
  classical
  by_cases ex : ∃ g, (edges A B g).Nonempty
  · obtain ⟨h, z, hz⟩ := ex
    have only (g : Dir k) (x : Word k) (hx : x∈edges A B g) : g.1=o := by
      obtain ⟨ha, _, hb⟩ := Finset.mem_filter.mp hx
      by_contra ne
      exact (answer x ha _ hb) (by simp [flip, Ne.symm ne])
    have unique (g : Dir k) (hg : (edges A B g).Nonempty) : g=h := by
      obtain ⟨x, hx⟩ := hg
      have e₁ := only g x hx
      have e₂ := only h z hz
      obtain ⟨ha, xb, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, zb, hb⟩ := Finset.mem_filter.mp hz
      have same := answer x ha _ hb
      have hz' : (flip z h.1) o = !(z o) := by simp [flip,e₂]
      rw [hz'] at same
      apply Prod.ext (e₁.trans e₂.symm)
      rw [←xb, ←zb, e₁, e₂]
      cases p : x o <;> cases q : z o <;> simp [p,q] at same ⊢
    let bins : Dir k → List ℕ := fun g => if g=h then [(edges A B h).card] else []
    refine ⟨bins, ?_, ?_, ?_⟩
    · unfold bagLeaves
      calc
        _ = ∑ g : Dir k, if g=h then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          by_cases eq : g=h <;> simp [bins,eq]
        _ ≤ 1 := by simp
    · have l : (edges A B h).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      have r : (edges A B h).card ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun x => flip x h.1)
        · exact fun _ hx => (Finset.mem_filter.mp hx).2.2
        · intro x _ y _ eq
          simpa only [flip_twice] using congrArg (fun v => flip v h.1) eq
      have ar : GA bins = (edges A B h).card^2 := by
        classical
        unfold GA
        calc
          _ = ∑ g : Dir k, if g=h then (edges A B h).card^2 else 0 := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases eq : g=h <;> simp [bins,area,eq]
          _ = _ := by simp
      rw [ar,pow_two]
      exact Nat.mul_le_mul l r
    · intro g
      by_cases eq : g=h
      · simp [bins,eq]
      · have emp : edges A B g = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hg => eq (unique g hg))
        simp [bins,eq,emp]
  · refine ⟨fun _ => [], ?_, ?_, ?_⟩
    · simp [bagLeaves]
    · simp [GA,area]
    · intro g
      have emp : edges A B g = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hg => ex ⟨g,hg⟩)
      simp [emp]

/-- The leaves are charged to directed output coordinates. Each label receives all its
    sensitive edges and the total squared multiplicity fits in the original rectangle. -/
private theorem directedBags {k : ℕ} (P : Prot (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) :
    ∃ bins : Dir k → List ℕ, bagLeaves bins ≤ P.leaves ∧ GA bins ≤ A.card*B.card ∧
      ∀ g, (bins g).sum = (edges A B g).card := by
  classical
  induction P generalizing A B with
  | leaf o => exact leafBags A B o answer

  | alice q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => A.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us⟩ := ih₀ (S false) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    obtain ⟨v, vl, va, vs⟩ := ih₁ (S true) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ (S false).card*B.card + (S true).card*B.card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.add_mul]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).1

  | bob q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => B.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us⟩ := ih₀ (A) (S false) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    obtain ⟨v, vl, va, vs⟩ := ih₁ (A) (S true) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ A.card*(S false).card + A.card*(S true).card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.mul_add]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).2

private theorem sameHalf (k : ℕ) (hk : 2≤k) (g : Dir k) :
    2*(edges (shore k true) (shore k false) g).card = (shore k true).card := by
  classical
  let D := shore k true
  let U := fun b : Bool => D.filter (fun x => x g.1 = b)
  have same : edges (shore k true) (shore k false) g = U g.2 := by
    ext x
    simp only [edges, U, D, shore, Finset.mem_filter, Finset.mem_univ, true_and, par_flip]
    cases h : par x <;> simp [h]
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ g.1 := by
    let z : Fin k := ⟨0,by omega⟩
    by_cases h : z=g.1
    · exact ⟨⟨1,by omega⟩, by rw [←h]; intro e; have := congrArg Fin.val e; simp [z] at this⟩
    · exact ⟨z,h⟩
  let tw := fun x : Word k => flip (flip x g.1) j
  have cross (b : Bool) : (U b).card ≤ (U (!b)).card := by
    apply Finset.card_le_card_of_injOn tw
    · intro x hx
      obtain ⟨ha,bit⟩ := Finset.mem_filter.mp hx
      have pa := (Finset.mem_filter.mp ha).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [tw,par_flip,Bool.not_not] using pa
      · simp [tw,flip,Ne.symm hj,bit]
    · intro x _ y _ eq
      have h₁ := congrArg (fun w => flip w j) eq
      have h₂ : flip x g.1 = flip y g.1 := by simpa only [tw,flip_twice] using h₁
      simpa only [flip_twice] using congrArg (fun w => flip w g.1) h₂
  have eq : (U false).card = (U true).card := Nat.le_antisymm (cross false) (cross true)
  have total : (U false).card + (U true).card = D.card := splitCard D (fun x => x g.1)
  rw [same]
  cases h : g.2 <;> change 2*_ = D.card <;> omega

theorem directed_parity_area (m : ℕ) (P : Prot (Word (m+2)) (Word (m+2)) (Fin (m+2)))
    (hp : Solves P (KW par)) :
    ∃ bins : (Fin (m+2) × Bool) → List ℕ,
      (∑ g, (bins g).length) ≤ P.leaves ∧
      (∑ g, ((bins g).map fun e => e^2).sum) ≤ 2^(m+1)*2^(m+1) ∧
      ∀ g, (bins g).sum = 2^m := by
  classical
  obtain ⟨u,ul,ua,us⟩ := directedBags P (shore _ true) (shore _ false) (fun x hx y hy => by
    have px := (Finset.mem_filter.mp hx).2
    have py := (Finset.mem_filter.mp hy).2
    have neq : x≠y := by intro e; subst y; rw [px] at py; contradiction
    have existsBit : ∃ j, x j ≠ y j := by
      by_contra! h
      exact neq (funext h)
    obtain ⟨j,hj⟩ := existsBit
    exact (hp x y ⟨j,px,py,hj⟩).2.2)
  refine ⟨u,ul, ?_, ?_⟩
  · simpa only [GA,area,shoreCard] using ua
  · intro g
    rw [us]
    have h := sameHalf (m+2) (by omega) g
    rw [shoreCard, pow_succ] at h
    omega


private theorem areaSupport (s : List ℕ) (a : ℕ) :
    (2*a+1)*s.sum ≤ area s + (a*(a+1))*s.length := by
  induction s with
  | nil => simp [area]
  | cons v tail ih =>
    have line : (2*a+1)*v ≤ v^2 + a*(a+1) := by
      have calcZ : (2*(a:ℤ)+1)*v ≤ (v:ℤ)^2+(a:ℤ)*(a+1) := by
        rcases le_or_gt v a with h|h
        · have z := mul_nonneg (show (0:ℤ) ≤ (a:ℤ)-v by omega)
              (show (0:ℤ) ≤ (a:ℤ)+1-v by omega)
          nlinarith only [z]
        · have z := mul_nonneg (show (0:ℤ) ≤ (v:ℤ)-a by omega)
              (show (0:ℤ) ≤ (v:ℤ)-a-1 by omega)
          nlinarith only [z]
      exact_mod_cast calcZ
    change (2*a+1)*(v+tail.sum) ≤ v^2+area tail+(a*(a+1))*(tail.length+1)
    nlinarith only [line,ih]


end ParityTree
namespace ParityTree
open AndreevFloor

private def xorF (A B : DMFormula n) : DMFormula n :=
  .or (.and A (dual B)) (.and (dual A) B)

def five_witness : DMFormula 5 :=
  xorF (xorF (.lit 0 true) (.lit 1 true))
    (xorF (xorF (.lit 2 true) (.lit 3 true)) (.lit 4 true))

theorem five_witness_correct : five_witness.leaves=28 ∧ ∀ x, five_witness.eval x=par x := by
  constructor
  · rfl
  · intro x
    have table : ∀ a b c d e : Bool,
        five_witness.eval ![a,b,c,d,e] = par ![a,b,c,d,e] := by decide +kernel
    have describe : x = ![x 0,x 1,x 2,x 3,x 4] := by
      funext i
      fin_cases i <;> rfl
    calc
      five_witness.eval x = five_witness.eval ![x 0,x 1,x 2,x 3,x 4] := congrArg _ describe
      _ = par ![x 0,x 1,x 2,x 3,x 4] := table _ _ _ _ _
      _ = par x := congrArg _ describe.symm

private abbrev Board (k : ℕ) := Finset (Word k)
private def SoundAt {k : ℕ} (A B : Board k) (n : ℕ) :=
  ∀ P : Prot (Word k) (Word k) (Fin k),
    (∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) → n≤P.leaves

/-- One message may be spoken by either player. Zero-mass halves remain admissible. -/
private def EverySplit {k : ℕ} (price : Board k → Board k → ℕ) (A B : Board k) (c : ℕ) : Prop :=
  (∀ o : Fin k, (∀ x∈A, ∀ y∈B, x o≠y o) → c≤1) ∧
  (∀ q : Word k → Bool, c ≤ price (A.filter (fun x => q x=false)) B + price (A.filter (fun x => q x=true)) B) ∧
  (∀ q : Word k → Bool, c ≤ price A (B.filter (fun y => q y=false)) + price A (B.filter (fun y => q y=true)))

private theorem liftMessage {k : ℕ} (price : Board k → Board k → ℕ)
    (sound : ∀ A B, SoundAt A B (price A B)) (A B : Board k) (c : ℕ)
    (w : EverySplit price A B c) : SoundAt A B c := by
  intro P h
  cases P with
  | leaf o => exact w.1 o h
  | alice q t u =>
    apply (w.2.1 q).trans
    apply Nat.add_le_add
    · exact sound _ _ t (fun x hx y hy => by
        simpa [Prot.run,(Finset.mem_filter.mp hx).2] using h x (Finset.mem_filter.mp hx).1 y hy)
    · exact sound _ _ u (fun x hx y hy => by
        simpa [Prot.run,(Finset.mem_filter.mp hx).2] using h x (Finset.mem_filter.mp hx).1 y hy)
  | bob q t u =>
    apply (w.2.2 q).trans
    apply Nat.add_le_add
    · exact sound _ _ t (fun x hx y hy => by
        simpa [Prot.run,(Finset.mem_filter.mp hy).2] using h x hx y (Finset.mem_filter.mp hy).1)
    · exact sound _ _ u (fun x hx y hy => by
        simpa [Prot.run,(Finset.mem_filter.mp hy).2] using h x hx y (Finset.mem_filter.mp hy).1)

def FiveCost : Prop := ∀ P : Prot (Word 5) (Word 5) (Fin 5), Solves P (KW par) → 28≤P.leaves

/-- The purely finite hypotheses concern rectangle edge counts and all single-shore
    partitions. They suffice for an unrestricted protocol, including mixed speakers. -/
theorem two_cut_certificate (raw next : Board 5 → Board 5 → ℕ)
    (rawOK : ∀ A B (bins : Dir 5 → List ℕ), GA bins ≤ A.card*B.card →
      (∀ g, (bins g).sum=(edges A B g).card) → raw A B ≤ max 1 (bagLeaves bins))
    (nextOK : ∀ A B, EverySplit raw A B (next A B))
    (rootOK : EverySplit next (shore 5 true) (shore 5 false) 28) : FiveCost := by
  have rawSound (A B : Board 5) : SoundAt A B (raw A B) := by
    intro P sol
    obtain ⟨u,l,a,hs⟩ := directedBags P A B sol
    exact (rawOK A B u a hs).trans (max_le (treePos P) l)
  have nextSound (A B : Board 5) := liftMessage raw rawSound A B _ (nextOK A B)
  intro P good
  apply liftMessage next nextSound _ _ _ rootOK P
  intro x hx y hy
  have px := (Finset.mem_filter.mp hx).2
  have py := (Finset.mem_filter.mp hy).2
  have neq : x≠y := by intro e; subst y; rw [px] at py; contradiction
  have existsBit : ∃ j, x j ≠ y j := by
    by_contra! h
    exact neq (funext h)
  obtain ⟨j,hj⟩ := existsBit
  exact (good x y ⟨j,px,py,hj⟩).2.2

end ParityTree
namespace ParityTree
open scoped BigOperators
end ParityTree
namespace ParityTree
abbrev CutMask := BitVec 16
abbrev CutIndex := Fin 16

def memberBit (m : CutMask) (x : CutIndex) : Bool := m.toNat.testBit x.val
private theorem cut_injective : Function.Injective (fun m : CutMask => memberBit m) := by
  intro a b h
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<16
  · exact congrFun h ⟨j,hj⟩
  · have le : 2^16≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt le)).symm

private theorem cut_surjective (q : CutIndex → Bool) : ∃ m : CutMask, memberBit m=q := by
  classical
  let e : (CutIndex → Bool) ≃ CutMask := Fintype.equivOfCardEq (by
    calc
      _ = 65536 := by simp [CutIndex,Fintype.card_pi_const]
      _ = Fintype.card (Fin 65536) := by simp
      _ = _ := Fintype.card_congr (Equiv.symm (show CutMask ≃ Fin 65536 from
        {toFun := fun m => m.toFin, invFun := fun j => ⟨j⟩, left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl})))
  have inj : Function.Injective (fun m : CutMask => e (memberBit m)) :=
    e.injective.comp cut_injective
  obtain ⟨m,h⟩ := (Finite.surjective_of_injective inj) (e q)
  exact ⟨m,e.injective h⟩

private def charts (s : Bool) : Array ℕ :=
  if s then #[1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] else
    #[0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]
private def chart (s : Bool) (i : CutIndex) : Word 5 := fun j => (charts s)[i.val]!.testBit j.val
private theorem chart_inj : ∀ b, Function.Injective (chart b) := by
  change ∀ (b : Bool) (i j : Fin 16), chart b i=chart b j → i=j
  decide +kernel
private theorem chart_parity : ∀ b i, par (chart b i) = b := by decide +kernel
private def chartEmb (s : Bool) : CutIndex ↪ Word 5 := ⟨chart s,chart_inj s⟩
private def chartSet (s : Bool) (m : CutMask) : Finset (Word 5) :=
  (Finset.univ.filter (fun i => memberBit m i=true)).map (chartEmb s)
private theorem chart_part (s : Bool) (m : CutMask) (q : Word 5 → Bool) :
    ∃ v : CutMask, (chartSet s m).filter (fun x => q x=false)=chartSet s (m &&& ~~~v) ∧
      (chartSet s m).filter (fun x => q x=true)=chartSet s (m &&& v) := by
  classical
  obtain ⟨v,h⟩ := cut_surjective (fun i => q (chart s i))
  have split (v' : CutMask) (c : Bool) (test : ∀ i, memberBit v' i = decide (q (chart s i)=c)) :
      (chartSet s m).filter (fun x => q x=c)=chartSet s (m &&& v') := by
    ext x
    simp only [chartSet,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
    have prod (i : CutIndex) : memberBit (m &&& v') i = (memberBit m i && memberBit v' i) := by
      simp [memberBit,BitVec.toNat_and,Nat.testBit_and]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hc⟩
      exact ⟨i,by rw [prod,test]; simpa [hi,chartEmb] using hc,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rw [prod,test,Bool.and_eq_true] at hi
      exact ⟨⟨i,hi.1,rfl⟩,of_decide_eq_true hi.2⟩
  refine ⟨v, split _ false ?_, split _ true ?_⟩
  · intro i
    have hq := congrFun h i
    have comp : memberBit (~~~v) i = !(memberBit v i) := by
      change ((~~~v).getLsbD i.val) = !(v.getLsbD i.val)
      simp [i.isLt]
    rw [comp,hq]
    cases q (chart s i) <;> decide
  · intro i
    rw [show memberBit v i=q (chart s i) from congrFun h i]
    simp

private def cutCount (m : CutMask) := (Finset.univ.filter (fun i => memberBit m i=true)).card
private theorem chart_card (s : Bool) (m : CutMask) : (chartSet s m).card = cutCount m := by
  simp [chartSet,cutCount]

private theorem chart_root
    (bound : SoundAt (chartSet true 65535) (chartSet false 65535) 28) : FiveCost := by
  intro P good
  apply bound P
  intro x hx y hy
  have px : par x=true := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact chart_parity _ _
  have py : par y=false := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact chart_parity _ _
  have neq : x≠y := by intro e; subst y; rw [px] at py; contradiction
  have existsBit : ∃ j,x j≠y j := by by_contra! h; exact neq (funext h)
  obtain ⟨j,hj⟩ := existsBit
  exact (good x y ⟨j,px,py,hj⟩).2.2
end ParityTree

namespace ParityTree
private def cutFees : Array ℕ := #[2,4,6,8,10,12,18,24,32,64]
private def cutTable : Array ℕ := #[0,3,6,9,12,15,18,21,24,0,5,8,13,16,21,24,29,32,0,7,10,15,20,25,30,35,40,0,9,12,17,24,29,34,41,46,0,11,14,19,26,33,38,45,52,0,13,16,21,28,37,42,49,56,0,19,22,27,34,43,54,61,68,0,25,28,33,40,49,60,73,80,0,33,36,41,48,57,68,81,96,0,65,68,73,80,89,100,113,128]

private abbrev Fee := Fin 10
private def weight (f : Fee) (v : ℕ) : ℕ := cutTable[9*f.val+v]!
private def fee (f : Fee) := cutFees[f.val]!
private theorem weight_base : ∀ f : Fee, weight f 0=0 := by decide +kernel
private theorem weight_step : ∀ (f : Fee) (i j : Fin 9), i.val+j.val≤8 →
    weight f (i.val+j.val) ≤ i.val^2+fee f+weight f j.val := by decide +kernel
private theorem fee_pos (f : Fee) : 0<fee f := by fin_cases f <;> decide

private theorem weightSum (f : Fee) (l : List ℕ) (h : l.sum≤8) :
    weight f l.sum ≤ area l + fee f*l.length := by
  induction l with
  | nil => simp [weight_base,area]
  | cons i l ih =>
    change i+l.sum≤8 at h
    have p := weight_step f ⟨i,by omega⟩ ⟨l.sum,by omega⟩ h
    change weight f (i+l.sum) ≤ i^2+fee f+weight f l.sum at p
    have q := ih (by omega)
    change weight f (i+l.sum) ≤ i^2+area l+fee f*(l.length+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega

private def dirOf (j : Fin 10) : Dir 5 :=
  (⟨j.val/2,by omega⟩,decide (j.val%2=1))

private noncomputable def dirEquiv : Fin 10 ≃ Dir 5 :=
  Equiv.ofBijective dirOf (by
    constructor
    · change ∀ a b : Fin 10, dirOf a = dirOf b → a=b
      decide +kernel
    · change ∀ g : Dir 5, ∃ a : Fin 10, dirOf a=g
      decide +kernel)

-- Ceil((sum of per-orientation charges − rectangular area)/fee).
private def onePrice (a : ℕ) (e : Fin 10 → ℕ) (f : Fee) :=
  ((∑ j, weight f (e j))+fee f-1-a)/fee f

private def allPrices (a : ℕ) (e : Fin 10 → ℕ) :=
  max 1 (Finset.univ.sup (onePrice a e))

private theorem onePrice_ok (a : ℕ) (bins : Dir 5 → List ℕ) (f : Fee)
    (small : ∀ g, (bins g).sum≤8) (ha : GA bins ≤ a) :
    onePrice a (fun j => (bins (dirOf j)).sum) f ≤ bagLeaves bins := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => weightSum f (bins g) (small g))
  rw [Finset.sum_add_distrib, ←Finset.mul_sum] at bound
  have equiv : (∑ j : Fin 10, weight f (bins (dirOf j)).sum) =
      ∑ g, weight f (bins g).sum := by
    exact Equiv.sum_comp dirEquiv (fun g => weight f (bins g).sum)
  have limit : (∑ j : Fin 10, weight f (bins (dirOf j)).sum) ≤ a+fee f*bagLeaves bins := by
    rw [equiv]
    exact bound.trans (Nat.add_le_add_right ha _)
  have hf := fee_pos f
  unfold onePrice
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hf).2
  rw [Nat.succ_mul,Nat.mul_comm (bagLeaves bins)]
  change ((∑ j, weight f (bins (dirOf j)).sum)+fee f-1-a) < fee f*bagLeaves bins+fee f
  omega

private theorem allPrices_ok (a : ℕ) (bins : Dir 5 → List ℕ)
    (small : ∀ g, (bins g).sum≤8) (ha : GA bins ≤ a) :
    allPrices a (fun j => (bins (dirOf j)).sum) ≤ max 1 (bagLeaves bins) := by
  apply max_le_max (Nat.le_refl _)
  exact Finset.sup_le (fun f _ => onePrice_ok a bins f small ha)

end ParityTree

namespace ParityTree
private def data (id : Fin 15) (col : Bool) : Fin 10 → CutMask :=
  match id.val,col with
  | 0, true => ![22,41,42,21,204,3,240,3,16128,0]
  | 0, false => ![22,41,21,42,51,12,15,48,63,0]
  | 1, true => ![262,105,650,21,1164,19,4336,6,28416,1]
  | 1, false => ![262,105,325,42,291,76,271,96,111,256]
  | 2, true => ![26754,37953,43138,21569,49164,13104,49200,3852,49920,252]
  | 2, false => ![26754,37953,21569,43138,12291,52416,3075,61632,195,64512]
  | 3, true => ![26756,37921,43018,21584,49284,13089,49232,3850,42240,252]
  | 3, false => ![26756,37921,21509,43168,12321,52356,3077,61600,165,64512]
  | 4, true => ![26752,37921,43010,21584,49284,13088,49168,3850,41216,252]
  | 4, false => ![26752,37921,21505,43168,12321,52352,3073,61600,161,64512]
  | 5, true => ![26754,37889,43010,21569,49164,13088,49200,3848,33536,252]
  | 5, false => ![26754,37889,21505,43138,12291,52352,3075,61568,131,64512]
  | 6, true => ![386,577,642,321,3084,48,12336,12,49920,3]
  | 6, false => ![386,577,321,642,771,192,771,192,195,768]
  | 7, true => ![388,577,650,320,3076,49,12368,12,50432,3]
  | 7, false => ![388,577,325,640,769,196,773,192,197,768]
  | 8, true => ![390,577,650,321,3084,49,12400,12,50944,3]
  | 8, false => ![390,577,325,642,771,196,775,192,199,768]
  | 9, true => ![404,576,680,320,3136,49,12352,13,54272,3]
  | 9, false => ![404,576,340,640,784,196,772,208,212,768]
  | 10, true => ![404,577,682,320,3140,49,12368,13,54528,3]
  | 10, false => ![404,577,341,640,785,196,773,208,213,768]
  | 11, true => ![400,585,674,324,3140,50,12432,13,55552,3]
  | 11, false => ![400,585,337,648,785,200,777,208,217,768]
  | 12, true => ![404,584,680,324,3136,51,12480,13,56320,3]
  | 12, false => ![404,584,340,648,784,204,780,208,220,768]
  | 13, true => ![26752,36865,40962,21568,49156,12832,32784,3848,33024,248]
  | 13, false => ![26752,36865,20481,43136,12289,51328,2049,61568,129,63488]
  | 14, true => ![400,1569,2594,336,3268,288,28688,11,45312,7]
  | 14, false => ![400,1569,1297,672,817,1152,1793,176,177,1792]
  | _,_ => fun _ => 0
private def rootMask : Fin 15 → CutMask := ![63,367,828,858,862,892,963,965,967,980,981,985,988,1918,1969]
private def leftBudget : Fin 15 → CutMask := ![10,12,10,10,12,12,10,10,12,10,12,12,12,15,12]
private def hardRows : Fin 15 → CutMask := ![63,367,64707,64677,64673,64643,963,965,967,980,981,985,988,63617,1969]
private def hardCap : Fin 15 → CutMask := ![10,12,17,17,15,15,10,10,12,10,12,12,12,12,12]
private def swapSide : Fin 15 → Bool := ![false,false,true,true,true,true,false,false,false,false,false,false,false,true,false]
private def hardSize : Fin 15 → CutMask := ![6,7,10,10,9,9,6,6,7,6,7,7,7,7,7]
private def fullDirs : Fin 10 → CutMask := ![27030,38505,21845,43690,13107,52428,3855,61680,255,65280]

private def bvCount (m : CutMask) : CutMask :=
  let a := m-((m >>> 1) &&& 21845)
  let b := (a &&& 13107)+((a >>> 2) &&& 13107)
  let c := (b+(b >>> 4)) &&& 3855
  (c+(c >>> 8)) &&& 31
private def t0 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 3 else if v=2 then 6 else if v=3 then 9 else if v=4 then 12 else if v=5 then 15 else if v=6 then 18 else if v=7 then 21 else 24
private def t1 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 5 else if v=2 then 8 else if v=3 then 13 else if v=4 then 16 else if v=5 then 21 else if v=6 then 24 else if v=7 then 29 else 32
private def t2 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 7 else if v=2 then 10 else if v=3 then 15 else if v=4 then 20 else if v=5 then 25 else if v=6 then 30 else if v=7 then 35 else 40
private def t3 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 9 else if v=2 then 12 else if v=3 then 17 else if v=4 then 24 else if v=5 then 29 else if v=6 then 34 else if v=7 then 41 else 46
private def t4 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 11 else if v=2 then 14 else if v=3 then 19 else if v=4 then 26 else if v=5 then 33 else if v=6 then 38 else if v=7 then 45 else 52
private def t5 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 13 else if v=2 then 16 else if v=3 then 21 else if v=4 then 28 else if v=5 then 37 else if v=6 then 42 else if v=7 then 49 else 56
private def t6 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 19 else if v=2 then 22 else if v=3 then 27 else if v=4 then 34 else if v=5 then 43 else if v=6 then 54 else if v=7 then 61 else 68
private def t7 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 25 else if v=2 then 28 else if v=3 then 33 else if v=4 then 40 else if v=5 then 49 else if v=6 then 60 else if v=7 then 73 else 80
private def t8 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 33 else if v=2 then 36 else if v=3 then 41 else if v=4 then 48 else if v=5 then 57 else if v=6 then 68 else if v=7 then 81 else 96
private def t9 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 65 else if v=2 then 68 else if v=3 then 73 else if v=4 then 80 else if v=5 then 89 else if v=6 then 100 else if v=7 then 113 else 128
private def bvWeight (i : Fin 10) : CutMask → CutMask :=
  match i.val with
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 7 => t7
  | 8 => t8
  | _ => t9
private def rate : Fin 10 → CutMask := ![2,4,6,8,10,12,18,24,32,64]
private def addTen (v : Fin 10 → CutMask) : CutMask := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def orTen (v : Fin 10 → Bool) : Bool := v 0 || v 1 || v 2 || v 3 || v 4 || v 5 || v 6 || v 7 || v 8 || v 9

private def violations (v : Fin 10 → CutMask) (a l : CutMask) (f : Fin 10) : Bool :=
  decide (rate f*l+a < addTen (fun j => bvWeight f (v j)))
private def passes (dirs : Fin 10 → CutMask) (packet factor cap m l : CutMask) : Bool :=
  let b := bvCount (m &&& packet)
  let u := fun j => bvCount (m &&& dirs j)
  let v := fun j => bvCount (dirs j) - u j
  (l==0) || decide (cap≤l) || orTen (fun f =>
    violations u (factor*b) l f || violations v (factor*(bvCount packet-b)) (cap-l) f)
private def hardTest (id : Fin 15) (col : Bool) (m l : CutMask) :=
  passes (data id col) (if col then 65535 else hardRows id)
    (if col then hardSize id else 16) (hardCap id) m l
private def move0 (m : CutMask) := (m &&& 16385) ||| ((m &&& 10) <<< 2) ||| ((m &&& 36) <<< 4) ||| ((m &&& 80) <<< 6) ||| ((m &&& 128) <<< 8) ||| ((m &&& 1280) >>> 6) ||| ((m &&& 512) >>> 8) ||| ((m &&& 6144) >>> 4) ||| ((m &&& 40960) >>> 2)
private def move1 (m : CutMask) := ((m &&& 2113) <<< 1) ||| ((m &&& 4226) >>> 1) ||| ((m &&& 12) <<< 2) ||| ((m &&& 48) >>> 2) ||| (m &&& 49920) ||| ((m &&& 1024) <<< 3) ||| ((m &&& 8192) >>> 3)
private def move2 (m : CutMask) := (m &&& 6273) ||| ((m &&& 8194) <<< 2) ||| ((m &&& 49164) >>> 1) ||| ((m &&& 816) <<< 1) ||| ((m &&& 1088) >>> 2)
private def move3 (m : CutMask) := ((m &&& 21845) <<< 1) ||| ((m &&& 43690) >>> 1)
private def move4 (m : CutMask) := ((m &&& 257) <<< 7) ||| ((m &&& 514) <<< 5) ||| ((m &&& 5140) <<< 1) ||| ((m &&& 10280) >>> 1) ||| ((m &&& 16448) >>> 5) ||| ((m &&& 32896) >>> 7)
private def move5 (m : CutMask) := (m &&& 15555) ||| ((m &&& 16660) <<< 1) ||| ((m &&& 33320) >>> 1)
private def move6 (m : CutMask) := ((m &&& 4161) <<< 3) ||| ((m &&& 8322) <<< 1) ||| ((m &&& 49932) >>> 2) ||| ((m &&& 48) <<< 6) ||| ((m &&& 1024) >>> 5) ||| ((m &&& 2048) >>> 7)
private def move7 (m : CutMask) := (m &&& 39321) ||| ((m &&& 8738) <<< 1) ||| ((m &&& 17476) >>> 1)
private def move8 (m : CutMask) := (m &&& 50115) ||| ((m &&& 3084) <<< 2) ||| ((m &&& 12336) >>> 2)
private def move9 (m : CutMask) := ((m &&& 17) <<< 11) ||| ((m &&& 34) <<< 9) ||| ((m &&& 68) <<< 7) ||| ((m &&& 136) <<< 5) ||| ((m &&& 4352) >>> 5) ||| ((m &&& 8704) >>> 7) ||| ((m &&& 17408) >>> 9) ||| ((m &&& 34816) >>> 11)
private def move10 (m : CutMask) := ((m &&& 9) <<< 9) ||| ((m &&& 2) <<< 12) ||| ((m &&& 4) <<< 6) ||| ((m &&& 144) <<< 7) ||| ((m &&& 32) <<< 10) ||| ((m &&& 64) <<< 4) ||| ((m &&& 2304) >>> 7) ||| ((m &&& 512) >>> 4) ||| ((m &&& 1024) >>> 10) ||| ((m &&& 36864) >>> 9) ||| ((m &&& 8192) >>> 6) ||| ((m &&& 16384) >>> 12)
private def move11 (m : CutMask) := (m &&& 33825) ||| ((m &&& 2114) <<< 3) ||| ((m &&& 132) <<< 6) ||| ((m &&& 8) <<< 9) ||| ((m &&& 16912) >>> 3) ||| ((m &&& 8448) >>> 6) ||| ((m &&& 4096) >>> 9)
private def move12 (m : CutMask) := ((m &&& 129) <<< 8) ||| ((m &&& 2) <<< 11) ||| ((m &&& 4) <<< 12) ||| ((m &&& 8) <<< 7) ||| ((m &&& 16) <<< 9) ||| ((m &&& 32) <<< 4) ||| ((m &&& 64) <<< 5) ||| ((m &&& 256) >>> 4) ||| ((m &&& 512) >>> 9) ||| ((m &&& 9216) >>> 8) ||| ((m &&& 2048) >>> 5) ||| ((m &&& 4096) >>> 11) ||| ((m &&& 16384) >>> 7) ||| ((m &&& 32768) >>> 12)
private def move13 (m : CutMask) := ((m &&& 20485) <<< 1) ||| ((m &&& 40970) >>> 1) ||| ((m &&& 80) <<< 5) ||| ((m &&& 160) <<< 3) ||| ((m &&& 1280) >>> 3) ||| ((m &&& 2560) >>> 5)
private def move14 (m : CutMask) := ((m &&& 18761) <<< 1) ||| ((m &&& 37522) >>> 1) ||| ((m &&& 1028) <<< 3) ||| ((m &&& 8224) >>> 3)
private def move15 (m : CutMask) := (m &&& 36873) ||| ((m &&& 8194) <<< 1) ||| ((m &&& 16388) >>> 1) ||| ((m &&& 144) <<< 4) ||| ((m &&& 32) <<< 5) ||| ((m &&& 64) <<< 3) ||| ((m &&& 2304) >>> 4) ||| ((m &&& 512) >>> 3) ||| ((m &&& 1024) >>> 5)
private def move16 (m : CutMask) := ((m &&& 1) <<< 13) ||| ((m &&& 2) <<< 8) ||| ((m &&& 4) <<< 10) ||| ((m &&& 8) <<< 5) ||| ((m &&& 16) <<< 1) ||| ((m &&& 32) >>> 4) ||| ((m &&& 64) >>> 2) ||| ((m &&& 128) >>> 7) ||| ((m &&& 256) <<< 7) ||| ((m &&& 512) <<< 2) ||| ((m &&& 1024) <<< 4) ||| ((m &&& 2048) >>> 1) ||| ((m &&& 4096) >>> 5) ||| ((m &&& 8192) >>> 10) ||| ((m &&& 16384) >>> 8) ||| ((m &&& 32768) >>> 13)
private def moves (j : Fin 17) : CutMask → CutMask :=
  match j.val with
  | 0 => move0
  | 1 => move1
  | 2 => move2
  | 3 => move3
  | 4 => move4
  | 5 => move5
  | 6 => move6
  | 7 => move7
  | 8 => move8
  | 9 => move9
  | 10 => move10
  | 11 => move11
  | 12 => move12
  | 13 => move13
  | 14 => move14
  | 15 => move15
  | _ => move16
private def can (m : CutMask) : Bool := decide (m≤~~~m) &&
  (decide (m≤ move0 m) && decide (m≤~~~(move0 m))) &&
  (decide (m≤ move1 m) && decide (m≤~~~(move1 m))) &&
  (decide (m≤ move2 m) && decide (m≤~~~(move2 m))) &&
  (decide (m≤ move3 m) && decide (m≤~~~(move3 m))) &&
  (decide (m≤ move4 m) && decide (m≤~~~(move4 m))) &&
  (decide (m≤ move5 m) && decide (m≤~~~(move5 m))) &&
  (decide (m≤ move6 m) && decide (m≤~~~(move6 m))) &&
  (decide (m≤ move7 m) && decide (m≤~~~(move7 m))) &&
  (decide (m≤ move8 m) && decide (m≤~~~(move8 m))) &&
  (decide (m≤ move9 m) && decide (m≤~~~(move9 m))) &&
  (decide (m≤ move10 m) && decide (m≤~~~(move10 m))) &&
  (decide (m≤ move11 m) && decide (m≤~~~(move11 m))) &&
  (decide (m≤ move12 m) && decide (m≤~~~(move12 m))) &&
  (decide (m≤ move13 m) && decide (m≤~~~(move13 m))) &&
  (decide (m≤ move14 m) && decide (m≤~~~(move14 m))) &&
  (decide (m≤ move15 m) && decide (m≤~~~(move15 m))) &&
  (decide (m≤ move16 m) && decide (m≤~~~(move16 m)))
private def caseFound (m l : CutMask) : Bool :=
  ((m==63) && (l==10)) ||
  ((m==367) && (l==12)) ||
  ((m==828) && (l==10)) ||
  ((m==858) && (l==10)) ||
  ((m==862) && (l==12)) ||
  ((m==892) && (l==12)) ||
  ((m==963) && (l==10)) ||
  ((m==965) && (l==10)) ||
  ((m==967) && (l==12)) ||
  ((m==980) && (l==10)) ||
  ((m==981) && (l==12)) ||
  ((m==985) && (l==12)) ||
  ((m==988) && (l==12)) ||
  ((m==1918) && (l==15)) ||
  ((m==1969) && (l==12))
end ParityTree
namespace ParityTree

private def bvUL (v : CutMask) := v.toNat
private def bitList (m : CutMask) := (Finset.univ : Finset CutIndex).filter (fun i => memberBit m i=true)

private theorem count_physical (m : CutMask) : (bvCount m).toNat = cutCount m := by
  let lit (i : CutIndex) : ℕ := if memberBit m i then 1 else 0
  have sum : cutCount m = ∑ i : CutIndex, lit i := by
    simp [cutCount,lit,Finset.sum_boole]
  let indicator (i : CutIndex) : CutMask := if m.getLsbD i.val then 1 else 0
  have encode : BitVec.ofNat 16 (∑ i : CutIndex, lit i) = ∑ i : CutIndex, indicator i := by
    change ((∑ i : CutIndex, lit i : ℕ) : CutMask) = _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : memberBit m i=true <;> simp [lit,indicator,memberBit,BitVec.getLsbD] at b ⊢ <;> simp [b]
  have popword : bvCount m = ∑ i : CutIndex, indicator i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, indicator, bvCount]
    bv_decide
  have bound : cutCount m < 65536 := by
    have b := Finset.card_le_card (Finset.filter_subset (s:=Finset.univ) (fun i : CutIndex => memberBit m i=true))
    change cutCount m ≤ _ at b
    have bound : cutCount m≤16 := by simpa [CutIndex] using b
    omega
  have clean : bvCount m = BitVec.ofNat 16 (cutCount m) := by rw [sum,encode,popword]
  rw [clean]
  exact Nat.mod_eq_of_lt bound

private theorem member_image (s : Bool) (m : CutMask) (i : CutIndex) :
    chart s i ∈ chartSet s m ↔ memberBit m i=true := by
  change (chartEmb s) i ∈ (bitList m).map (chartEmb s) ↔ _
  simp [bitList]

private theorem asBits (s : Bool) (m : CutMask) (p : Word 5 → Prop) [DecidablePred p]
    (sig : CutMask) (spec : ∀ i, memberBit sig i = decide (p (chart s i))) :
      ((chartSet s m).filter p) = chartSet s (m &&& sig) := by
  ext x
  simp only [chartSet,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  have prod (i : CutIndex) : memberBit (m &&& sig) i =
      (memberBit m i && memberBit sig i) := by simp [memberBit,BitVec.toNat_and,Nat.testBit_and]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hp⟩
    exact ⟨i,by rw [prod,spec]; simpa [hi,chartEmb] using hp, rfl⟩
  · rintro ⟨i,hi,rfl⟩
    rw [prod,spec,Bool.and_eq_true] at hi
    exact ⟨⟨i,hi.1,rfl⟩,of_decide_eq_true hi.2⟩

private def neighbor (i j : CutIndex) : CutIndex := ⟨(i.val ^^^ j.val)%16, Nat.mod_lt _ (by decide)⟩
private def nearCode (i : CutIndex) (j : Fin 5) : CutIndex :=
  neighbor i (![0,1,2,4,8] j)
private theorem near_chart : ∀ s i j, flip (chart s i) j=chart (!s) (nearCode i j) := by decide +kernel

private theorem rowSpec : ∀ j i, memberBit (fullDirs j) i =
    decide ((chart true i) (dirOf j).1=(dirOf j).2) := by decide +kernel
private theorem inFull : ∀ i : CutIndex, memberBit 65535 i=true := by decide +kernel

private theorem row_counts (m : CutMask) (j : Fin 10) :
  (edges (chartSet true m) (chartSet false 65535) (dirOf j)).card =
    (bvCount (m &&& fullDirs j)).toNat := by
  rw [count_physical, ←chart_card true]
  apply congrArg Finset.card
  apply asBits
  intro i
  simp only [near_chart,Bool.not_true,Bool.not_false,member_image]
  simpa only [Bool.not_true,inFull,and_true] using rowSpec j i

private def flipEmb (j : Fin 5) : Word 5 ↪ Word 5 :=
  ⟨fun x => flip x j,fun x y h => by simpa only [flip_twice] using congrArg (fun w => flip w j) h⟩
private theorem flipEdges (A B : Finset (Word 5)) (g : Dir 5) :
    (edges A B g).map (flipEmb g.1) =
      B.filter (fun y => (flip y g.1) g.1=g.2 ∧ flip y g.1∈A) := by
  ext y
  simp only [Finset.mem_map,Finset.mem_filter,edges]
  constructor
  · rintro ⟨x,⟨a,xb,hy⟩,rfl⟩
    change flip x g.1 ∈ B ∧ (flip (flip x g.1) g.1) g.1 = _ ∧ flip (flip x g.1) g.1∈A
    simpa only [flip_twice] using And.intro hy (And.intro xb a)
  · rintro ⟨hy,bit,ha⟩
    exact ⟨flip y g.1,⟨ha,bit,by simpa only [flip_twice] using hy⟩,flip_twice _ _⟩

private theorem colSpec : ∀ t j i, memberBit (data t true j) i =
    decide ((chart true (nearCode i (dirOf j).1)) (dirOf j).1 = (dirOf j).2 ∧
      memberBit (hardRows t) (nearCode i (dirOf j).1)=true) := by decide +kernel

private theorem col_counts (t : Fin 15) (m : CutMask) (j : Fin 10) :
    (edges (chartSet true (hardRows t)) (chartSet false m) (dirOf j)).card =
      (bvCount (m &&& data t true j)).toNat := by
  have c := congrArg Finset.card (flipEdges (chartSet true (hardRows t)) (chartSet false m) (dirOf j))
  rw [Finset.card_map] at c
  rw [c,count_physical,←chart_card false]
  apply congrArg Finset.card
  apply asBits
  intro i
  simp only [near_chart,Bool.not_true,Bool.not_false,member_image]
  exact colSpec t j i

private theorem data_row : ∀ t j, data t false j = hardRows t &&& fullDirs j := by decide +kernel
end ParityTree
namespace ParityTree

private theorem bvWeight_tab : ∀ (f : Fin 10) (j : Fin 9),
    (bvWeight f (BitVec.ofNat 16 j.val)).toNat ≤ weight f j.val := by decide +kernel
private theorem rates : ∀ f, (rate f).toNat = fee f ∧ fee f≤64 := by decide +kernel
private theorem addBound (a b : CutMask) : (a+b).toNat ≤ a.toNat+b.toNat := by
  change (a.toNat+b.toNat)%65536 ≤ _
  exact Nat.mod_le _ _

private theorem addTenBound (v : Fin 10 → CutMask) : (addTen v).toNat ≤ ∑ j, (v j).toNat := by
  unfold addTen
  have h1 := addBound (v 0) (v 1)
  have h2 := addBound (v 0+v 1) (v 2)
  have h3 := addBound (v 0+v 1+v 2) (v 3)
  have h4 := addBound (v 0+v 1+v 2+v 3) (v 4)
  have h5 := addBound (v 0+v 1+v 2+v 3+v 4) (v 5)
  have h6 := addBound (v 0+v 1+v 2+v 3+v 4+v 5) (v 6)
  have h7 := addBound (v 0+v 1+v 2+v 3+v 4+v 5+v 6) (v 7)
  have h8 := addBound (v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7) (v 8)
  have h9 := addBound (v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8) (v 9)

  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [←Nat.add_assoc]
  change _ ≤ (v 0).toNat+(v 1).toNat+(v 2).toNat+(v 3).toNat+(v 4).toNat+(v 5).toNat+(v 6).toNat+(v 7).toNat+(v 8).toNat+(v 9).toNat
  omega

set_option maxHeartbeats 6000000 in
private theorem violation_false (f : Fin 10) (v : Fin 10 → CutMask) (a l : CutMask)
    (small : ∀ j, (v j).toNat≤8) (smallA : a.toNat≤256) (smallL : l.toNat≤27)
    (budget : (∑ j, weight f (v j).toNat) ≤ fee f*l.toNat+a.toNat) :
    violations v a l f=false := by
  have w (j : Fin 10) : (bvWeight f (v j)).toNat ≤ weight f (v j).toNat := by
    have hh := bvWeight_tab f ⟨(v j).toNat,by have := small j; omega⟩
    simpa using hh
  have hi := (addTenBound (fun j => bvWeight f (v j))).trans (Finset.sum_le_sum (fun j _ => w j))
  have pr := Nat.mul_le_mul (rates f).2 smallL
  have lim : fee f*l.toNat+a.toNat < 65536 := by omega
  have lm : (rate f*l+a).toNat=fee f*l.toNat+a.toNat := by
    change (((rate f).toNat*l.toNat)%65536+a.toNat)%65536 = _
    rw [(rates f).1,Nat.mod_eq_of_lt (show fee f*l.toNat<65536 by omega),Nat.mod_eq_of_lt lim]
  unfold violations
  apply decide_eq_false
  change ¬(rate f*l+a).toNat < (addTen (fun j => bvWeight f (v j))).toNat
  rw [lm]
  exact Nat.not_lt_of_ge (hi.trans budget)

set_option maxHeartbeats 1600000 in
private theorem rect_budget
    (A B : Finset (Word 5)) (P : Prot (Word 5) (Word 5) (Fin 5))
    (sol : ∀ x∈A,∀ y∈B,x (P.run x y)≠y (P.run x y))
    (a l : CutMask) (v : Fin 10 → CutMask)
    (sz : A.card*B.card=a.toNat) (len : P.leaves≤l.toNat)
    (cnt : ∀ j, (edges A B (dirOf j)).card=(v j).toNat)
    (small : ∀ j, (v j).toNat≤8) (smallA : a.toNat≤256) (smallL : l.toNat≤27) :
    ∀ f, violations v a l f=false := by
  obtain ⟨u,ul,ua,us⟩ := directedBags P A B sol
  intro f
  apply violation_false f v a l small smallA smallL
  have su (g : Dir 5) : (u g).sum≤8 := by
    obtain ⟨j,hj⟩ := dirEquiv.surjective g
    change dirOf j = g at hj
    rw [←hj,us,cnt]
    exact small j
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => weightSum f (u g) (su g))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have eq : (∑ j, weight f (v j).toNat) = ∑ g, weight f (u g).sum := by
    calc
      _ = ∑ j, weight f (u (dirOf j)).sum := by simp only [us,cnt]
      _ = _ := Equiv.sum_comp dirEquiv (fun g => weight f (u g).sum)
  rw [eq, Nat.add_comm]
  exact h.trans (Nat.add_le_add (by simpa [GA,sz] using ua)
    (Nat.mul_le_mul_left _ (by simpa [bagLeaves] using ul.trans len)))

private theorem orTen_false (v : Fin 10 → Bool) (h : ∀ j, v j=false) : orTen v=false := by
  simp [orTen,h]

end ParityTree
namespace ParityTree

private theorem pop_complement (b m : CutMask) :
    bvCount b-bvCount (m &&& b) = bvCount ((~~~m) &&& b) := by
  unfold bvCount
  bv_decide

private theorem chart_small (s : Bool) (m : CutMask) : (chartSet s m).card ≤ 16 := by
  rw [chart_card]
  change (Finset.univ.filter _).card ≤ 16
  have h := Finset.card_le_card (Finset.filter_subset (s:=Finset.univ) (fun i : CutIndex => memberBit m i=true))
  simpa [CutIndex] using h

private theorem count16 (m : CutMask) : (bvCount m).toNat≤16 := by
  rw [count_physical,←chart_card true]
  exact chart_small _ _

private theorem mul16 {x y : CutMask} (h : x.toNat≤16) (s : y.toNat≤16) :
    (x*y).toNat = x.toNat*y.toNat := by
  change (x.toNat*y.toNat)%65536 = _
  apply Nat.mod_eq_of_lt
  have := Nat.mul_le_mul h s
  omega

private def Profile (r c : CutMask) (a : CutMask) (v : Fin 10 → CutMask) :=
  (chartSet true r).card*(chartSet false c).card=a.toNat ∧
  ∀ j, (edges (chartSet true r) (chartSet false c) (dirOf j)).card=(v j).toNat

private theorem subEdges (r c : CutMask) (g : Dir 5) :
    (edges (chartSet true r) (chartSet false c) g).card≤8 := by
  have sub (s : Bool) (m : CutMask) : chartSet s m ⊆ shore 5 s := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chart_parity _ _⟩
  have incl : edges (chartSet true r) (chartSet false c) g ⊆ edges (shore 5 true) (shore 5 false) g := by
    intro x hx
    obtain ⟨ha,bit,hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨sub _ _ ha,bit,sub _ _ hb⟩
  have half := sameHalf 5 (by decide) g
  have total : (shore 5 true).card=16 := shoreCard 4 true
  rw [total] at half
  exact (Finset.card_le_card incl).trans (by omega)

abbrev FiveTree := Prot (Word 5) (Word 5) (Fin 5)
private def Working (P : FiveTree) (r c : CutMask) :=
  ∀ x∈chartSet true r, ∀ y∈chartSet false c, x (P.run x y)≠y (P.run x y)

private theorem profile_bounds (P : FiveTree) (r c a l : CutMask) (v : Fin 10 → CutMask)
    (work : Working P r c) (profile : Profile r c a v)
    (hh : P.leaves≤l.toNat) (small : l.toNat≤27) : ∀ f, violations v a l f=false := by
  exact rect_budget _ _ P work a l v profile.1 hh profile.2
    (fun j => (profile.2 j) ▸ subEdges r c (dirOf j))
    (profile.1 ▸ Nat.mul_le_mul (chart_small true r) (chart_small false c)) small

private theorem row_profile (packet m : CutMask) :
    Profile (packet &&& m) 65535 (16*bvCount (m &&& packet))
      (fun j => bvCount (m &&& (packet &&& fullDirs j))) := by
  constructor
  · rw [chart_card,chart_card,←count_physical,←count_physical,mul16 (by decide) (count16 _)]
    have c : bvCount 65535=16 := by decide
    rw [c,BitVec.and_comm packet m]
    change _*16=16*_
    omega
  · intro j
    rw [row_counts]
    congr 1
    congr 1
    bv_decide

private theorem hard_size : ∀ t, bvCount (hardRows t)=hardSize t := by decide +kernel
private theorem col_profile (id : Fin 15) (m : CutMask) :
    Profile (hardRows id) m (hardSize id*bvCount (m &&& 65535))
      (fun j => bvCount (m &&& data id true j)) := by
  constructor
  · have allBits : m &&& 65535=m := by bv_decide
    rw [allBits,chart_card,chart_card,←count_physical,←count_physical,←hard_size,
      mul16 (count16 _) (count16 _)]
  · exact col_counts id m

private theorem passes_cannot (dirs : Fin 10 → CutMask) (packet factor cap m : CutMask)
    (r c r' c' : CutMask) (P Q : FiveTree)
    (left : Profile r c (factor*bvCount (m &&& packet)) (fun j => bvCount (m &&& dirs j)))
    (right : Profile r' c' (factor*bvCount ((~~~m) &&& packet)) (fun j => bvCount ((~~~m) &&& dirs j)))
    (p : Working P r c) (q : Working Q r' c') (sum : P.leaves+Q.leaves ≤ cap.toNat) (small : cap.toNat≤27) :
    passes dirs packet factor cap m (BitVec.ofNat 16 P.leaves)=false := by
  let l := BitVec.ofNat 16 P.leaves
  have ppos := treePos P
  have qpos := treePos Q
  have plen : l.toNat=P.leaves := Nat.mod_eq_of_lt (by omega)
  have lp : P.leaves≤l.toNat := by omega
  have ls : l.toNat≤27 := by omega
  have rem : (cap-l).toNat=cap.toNat-l.toNat := by
    rw [BitVec.toNat_sub]
    omega
  have rq : Q.leaves≤(cap-l).toNat := by omega
  have rs : (cap-l).toNat≤27 := by omega
  have u := profile_bounds P r c _ l _ p left lp ls
  have v := profile_bounds Q r' c' _ (cap-l) _ q right rq rs
  have nz : (l==0)=false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have z := congrArg BitVec.toNat e
    change l.toNat=0 at z
    omega
  have below : decide (cap≤l)=false := by
    apply decide_eq_false
    change ¬cap.toNat≤l.toNat
    omega
  change passes dirs packet factor cap m l=false
  unfold passes
  simp only [nz,below,Bool.false_or]
  apply orTen_false
  intro f
  simp only [pop_complement,u,v,Bool.false_or]

end ParityTree
namespace ParityTree
private def coordinate (g : Fin 17) : Fin 5 → Fin 5 :=
  match g.val with
  | 0 => ![2,1,3,4,0]
  | 1 => ![1,0,3,2,4]
  | 2 => ![1,2,0,3,4]
  | 3 => ![0,1,2,3,4]
  | 4 => ![0,1,3,2,4]
  | 5 => ![1,0,2,3,4]
  | 6 => ![1,0,2,4,3]
  | 7 => ![0,2,1,3,4]
  | 8 => ![0,1,3,2,4]
  | 9 => ![0,1,2,3,4]
  | 10 => ![0,3,1,2,4]
  | 11 => ![0,3,4,1,2]
  | 12 => ![3,0,2,1,4]
  | 13 => ![0,1,2,4,3]
  | 14 => ![0,1,3,2,4]
  | 15 => ![0,2,1,4,3]
  | _ => ![0,3,1,4,2]
private def preRow (g : Fin 17) (b : Bool) : CutIndex → CutIndex :=
  match g.val with
  | 0 => if b then ![0,9,8,1,10,3,2,11,12,5,4,13,6,15,14,7] else ![8,1,0,9,2,11,10,3,4,13,12,5,14,7,6,15]
  | 1 => if b then ![1,0,4,5,2,3,7,6,8,9,13,12,11,10,14,15] else ![0,1,5,4,3,2,6,7,9,8,12,13,10,11,15,14]
  | 2 => if b then ![0,2,3,1,6,4,5,7,10,8,9,11,12,14,15,13] else ![2,0,1,3,4,6,7,5,8,10,11,9,14,12,13,15]
  | 3 => if b then ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14] else ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14]
  | 4 => if b then ![7,6,3,2,5,4,1,0,15,14,11,10,13,12,9,8] else ![7,6,3,2,5,4,1,0,15,14,11,10,13,12,9,8]
  | 5 => if b then ![0,1,3,2,5,4,6,7,9,8,10,11,12,13,15,14] else ![1,0,2,3,4,5,7,6,8,9,11,10,13,12,14,15]
  | 6 => if b then ![2,3,1,0,11,10,8,9,7,6,4,5,14,15,13,12] else ![3,2,0,1,10,11,9,8,6,7,5,4,15,14,12,13]
  | 7 => if b then ![0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15] else ![0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15]
  | 8 => if b then ![0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15] else ![0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15]
  | 9 => if b then ![11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4] else ![11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4]
  | 10 => if b then ![10,8,14,12,11,9,15,13,2,0,6,4,3,1,7,5] else ![10,8,14,12,11,9,15,13,2,0,6,4,3,1,7,5]
  | 11 => if b then ![0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15] else ![0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15]
  | 12 => if b then ![9,12,10,15,8,13,11,14,0,5,3,6,1,4,2,7] else ![8,13,11,14,9,12,10,15,1,4,2,7,0,5,3,6]
  | 13 => if b then ![1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14] else ![1,0,3,2,9,8,11,10,5,4,7,6,13,12,15,14]
  | 14 => if b then ![1,0,5,4,3,2,7,6,9,8,13,12,11,10,15,14] else ![1,0,5,4,3,2,7,6,9,8,13,12,11,10,15,14]
  | 15 => if b then ![0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15] else ![0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15]
  | _ => if b then ![7,5,15,13,6,4,14,12,3,1,11,9,2,0,10,8] else ![7,5,15,13,6,4,14,12,3,1,11,9,2,0,10,8]
private def changeBits (g : Fin 17) : ℕ :=
  match g.val with
  | 0 => 5
  | 1 => 0
  | 2 => 3
  | 3 => 3
  | 4 => 15
  | 5 => 3
  | 6 => 5
  | 7 => 0
  | 8 => 0
  | 9 => 23
  | 10 => 18
  | 11 => 0
  | 12 => 24
  | 13 => 3
  | 14 => 3
  | 15 => 0
  | _ => 27

private def pull (g : Fin 17) (x : Word 5) : Word 5 := fun j =>
  if (changeBits g).testBit (coordinate g j).val then !(x (coordinate g j)) else x (coordinate g j)
private theorem chartIso : ∀ g b i, pull g (chart b i)=chart b (preRow g b i) := by decide +kernel
private theorem masks0 (m : CutMask) :
  (move0 m).getLsbD 0 = m.getLsbD 0 ∧
  (move0 m).getLsbD 1 = m.getLsbD 9 ∧
  (move0 m).getLsbD 2 = m.getLsbD 8 ∧
  (move0 m).getLsbD 3 = m.getLsbD 1 ∧
  (move0 m).getLsbD 4 = m.getLsbD 10 ∧
  (move0 m).getLsbD 5 = m.getLsbD 3 ∧
  (move0 m).getLsbD 6 = m.getLsbD 2 ∧
  (move0 m).getLsbD 7 = m.getLsbD 11 ∧
  (move0 m).getLsbD 8 = m.getLsbD 12 ∧
  (move0 m).getLsbD 9 = m.getLsbD 5 ∧
  (move0 m).getLsbD 10 = m.getLsbD 4 ∧
  (move0 m).getLsbD 11 = m.getLsbD 13 ∧
  (move0 m).getLsbD 12 = m.getLsbD 6 ∧
  (move0 m).getLsbD 13 = m.getLsbD 15 ∧
  (move0 m).getLsbD 14 = m.getLsbD 14 ∧
  (move0 m).getLsbD 15 = m.getLsbD 7 := by
  unfold move0
  bv_decide
private theorem masks1 (m : CutMask) :
  (move1 m).getLsbD 0 = m.getLsbD 1 ∧
  (move1 m).getLsbD 1 = m.getLsbD 0 ∧
  (move1 m).getLsbD 2 = m.getLsbD 4 ∧
  (move1 m).getLsbD 3 = m.getLsbD 5 ∧
  (move1 m).getLsbD 4 = m.getLsbD 2 ∧
  (move1 m).getLsbD 5 = m.getLsbD 3 ∧
  (move1 m).getLsbD 6 = m.getLsbD 7 ∧
  (move1 m).getLsbD 7 = m.getLsbD 6 ∧
  (move1 m).getLsbD 8 = m.getLsbD 8 ∧
  (move1 m).getLsbD 9 = m.getLsbD 9 ∧
  (move1 m).getLsbD 10 = m.getLsbD 13 ∧
  (move1 m).getLsbD 11 = m.getLsbD 12 ∧
  (move1 m).getLsbD 12 = m.getLsbD 11 ∧
  (move1 m).getLsbD 13 = m.getLsbD 10 ∧
  (move1 m).getLsbD 14 = m.getLsbD 14 ∧
  (move1 m).getLsbD 15 = m.getLsbD 15 := by
  unfold move1
  bv_decide
private theorem masks2 (m : CutMask) :
  (move2 m).getLsbD 0 = m.getLsbD 0 ∧
  (move2 m).getLsbD 1 = m.getLsbD 2 ∧
  (move2 m).getLsbD 2 = m.getLsbD 3 ∧
  (move2 m).getLsbD 3 = m.getLsbD 1 ∧
  (move2 m).getLsbD 4 = m.getLsbD 6 ∧
  (move2 m).getLsbD 5 = m.getLsbD 4 ∧
  (move2 m).getLsbD 6 = m.getLsbD 5 ∧
  (move2 m).getLsbD 7 = m.getLsbD 7 ∧
  (move2 m).getLsbD 8 = m.getLsbD 10 ∧
  (move2 m).getLsbD 9 = m.getLsbD 8 ∧
  (move2 m).getLsbD 10 = m.getLsbD 9 ∧
  (move2 m).getLsbD 11 = m.getLsbD 11 ∧
  (move2 m).getLsbD 12 = m.getLsbD 12 ∧
  (move2 m).getLsbD 13 = m.getLsbD 14 ∧
  (move2 m).getLsbD 14 = m.getLsbD 15 ∧
  (move2 m).getLsbD 15 = m.getLsbD 13 := by
  unfold move2
  bv_decide
private theorem masks3 (m : CutMask) :
  (move3 m).getLsbD 0 = m.getLsbD 1 ∧
  (move3 m).getLsbD 1 = m.getLsbD 0 ∧
  (move3 m).getLsbD 2 = m.getLsbD 3 ∧
  (move3 m).getLsbD 3 = m.getLsbD 2 ∧
  (move3 m).getLsbD 4 = m.getLsbD 5 ∧
  (move3 m).getLsbD 5 = m.getLsbD 4 ∧
  (move3 m).getLsbD 6 = m.getLsbD 7 ∧
  (move3 m).getLsbD 7 = m.getLsbD 6 ∧
  (move3 m).getLsbD 8 = m.getLsbD 9 ∧
  (move3 m).getLsbD 9 = m.getLsbD 8 ∧
  (move3 m).getLsbD 10 = m.getLsbD 11 ∧
  (move3 m).getLsbD 11 = m.getLsbD 10 ∧
  (move3 m).getLsbD 12 = m.getLsbD 13 ∧
  (move3 m).getLsbD 13 = m.getLsbD 12 ∧
  (move3 m).getLsbD 14 = m.getLsbD 15 ∧
  (move3 m).getLsbD 15 = m.getLsbD 14 := by
  unfold move3
  bv_decide
private theorem masks4 (m : CutMask) :
  (move4 m).getLsbD 0 = m.getLsbD 7 ∧
  (move4 m).getLsbD 1 = m.getLsbD 6 ∧
  (move4 m).getLsbD 2 = m.getLsbD 3 ∧
  (move4 m).getLsbD 3 = m.getLsbD 2 ∧
  (move4 m).getLsbD 4 = m.getLsbD 5 ∧
  (move4 m).getLsbD 5 = m.getLsbD 4 ∧
  (move4 m).getLsbD 6 = m.getLsbD 1 ∧
  (move4 m).getLsbD 7 = m.getLsbD 0 ∧
  (move4 m).getLsbD 8 = m.getLsbD 15 ∧
  (move4 m).getLsbD 9 = m.getLsbD 14 ∧
  (move4 m).getLsbD 10 = m.getLsbD 11 ∧
  (move4 m).getLsbD 11 = m.getLsbD 10 ∧
  (move4 m).getLsbD 12 = m.getLsbD 13 ∧
  (move4 m).getLsbD 13 = m.getLsbD 12 ∧
  (move4 m).getLsbD 14 = m.getLsbD 9 ∧
  (move4 m).getLsbD 15 = m.getLsbD 8 := by
  unfold move4
  bv_decide
private theorem masks5 (m : CutMask) :
  (move5 m).getLsbD 0 = m.getLsbD 0 ∧
  (move5 m).getLsbD 1 = m.getLsbD 1 ∧
  (move5 m).getLsbD 2 = m.getLsbD 3 ∧
  (move5 m).getLsbD 3 = m.getLsbD 2 ∧
  (move5 m).getLsbD 4 = m.getLsbD 5 ∧
  (move5 m).getLsbD 5 = m.getLsbD 4 ∧
  (move5 m).getLsbD 6 = m.getLsbD 6 ∧
  (move5 m).getLsbD 7 = m.getLsbD 7 ∧
  (move5 m).getLsbD 8 = m.getLsbD 9 ∧
  (move5 m).getLsbD 9 = m.getLsbD 8 ∧
  (move5 m).getLsbD 10 = m.getLsbD 10 ∧
  (move5 m).getLsbD 11 = m.getLsbD 11 ∧
  (move5 m).getLsbD 12 = m.getLsbD 12 ∧
  (move5 m).getLsbD 13 = m.getLsbD 13 ∧
  (move5 m).getLsbD 14 = m.getLsbD 15 ∧
  (move5 m).getLsbD 15 = m.getLsbD 14 := by
  unfold move5
  bv_decide
private theorem masks6 (m : CutMask) :
  (move6 m).getLsbD 0 = m.getLsbD 2 ∧
  (move6 m).getLsbD 1 = m.getLsbD 3 ∧
  (move6 m).getLsbD 2 = m.getLsbD 1 ∧
  (move6 m).getLsbD 3 = m.getLsbD 0 ∧
  (move6 m).getLsbD 4 = m.getLsbD 11 ∧
  (move6 m).getLsbD 5 = m.getLsbD 10 ∧
  (move6 m).getLsbD 6 = m.getLsbD 8 ∧
  (move6 m).getLsbD 7 = m.getLsbD 9 ∧
  (move6 m).getLsbD 8 = m.getLsbD 7 ∧
  (move6 m).getLsbD 9 = m.getLsbD 6 ∧
  (move6 m).getLsbD 10 = m.getLsbD 4 ∧
  (move6 m).getLsbD 11 = m.getLsbD 5 ∧
  (move6 m).getLsbD 12 = m.getLsbD 14 ∧
  (move6 m).getLsbD 13 = m.getLsbD 15 ∧
  (move6 m).getLsbD 14 = m.getLsbD 13 ∧
  (move6 m).getLsbD 15 = m.getLsbD 12 := by
  unfold move6
  bv_decide
private theorem masks7 (m : CutMask) :
  (move7 m).getLsbD 0 = m.getLsbD 0 ∧
  (move7 m).getLsbD 1 = m.getLsbD 2 ∧
  (move7 m).getLsbD 2 = m.getLsbD 1 ∧
  (move7 m).getLsbD 3 = m.getLsbD 3 ∧
  (move7 m).getLsbD 4 = m.getLsbD 4 ∧
  (move7 m).getLsbD 5 = m.getLsbD 6 ∧
  (move7 m).getLsbD 6 = m.getLsbD 5 ∧
  (move7 m).getLsbD 7 = m.getLsbD 7 ∧
  (move7 m).getLsbD 8 = m.getLsbD 8 ∧
  (move7 m).getLsbD 9 = m.getLsbD 10 ∧
  (move7 m).getLsbD 10 = m.getLsbD 9 ∧
  (move7 m).getLsbD 11 = m.getLsbD 11 ∧
  (move7 m).getLsbD 12 = m.getLsbD 12 ∧
  (move7 m).getLsbD 13 = m.getLsbD 14 ∧
  (move7 m).getLsbD 14 = m.getLsbD 13 ∧
  (move7 m).getLsbD 15 = m.getLsbD 15 := by
  unfold move7
  bv_decide
private theorem masks8 (m : CutMask) :
  (move8 m).getLsbD 0 = m.getLsbD 0 ∧
  (move8 m).getLsbD 1 = m.getLsbD 1 ∧
  (move8 m).getLsbD 2 = m.getLsbD 4 ∧
  (move8 m).getLsbD 3 = m.getLsbD 5 ∧
  (move8 m).getLsbD 4 = m.getLsbD 2 ∧
  (move8 m).getLsbD 5 = m.getLsbD 3 ∧
  (move8 m).getLsbD 6 = m.getLsbD 6 ∧
  (move8 m).getLsbD 7 = m.getLsbD 7 ∧
  (move8 m).getLsbD 8 = m.getLsbD 8 ∧
  (move8 m).getLsbD 9 = m.getLsbD 9 ∧
  (move8 m).getLsbD 10 = m.getLsbD 12 ∧
  (move8 m).getLsbD 11 = m.getLsbD 13 ∧
  (move8 m).getLsbD 12 = m.getLsbD 10 ∧
  (move8 m).getLsbD 13 = m.getLsbD 11 ∧
  (move8 m).getLsbD 14 = m.getLsbD 14 ∧
  (move8 m).getLsbD 15 = m.getLsbD 15 := by
  unfold move8
  bv_decide
private theorem masks9 (m : CutMask) :
  (move9 m).getLsbD 0 = m.getLsbD 11 ∧
  (move9 m).getLsbD 1 = m.getLsbD 10 ∧
  (move9 m).getLsbD 2 = m.getLsbD 9 ∧
  (move9 m).getLsbD 3 = m.getLsbD 8 ∧
  (move9 m).getLsbD 4 = m.getLsbD 15 ∧
  (move9 m).getLsbD 5 = m.getLsbD 14 ∧
  (move9 m).getLsbD 6 = m.getLsbD 13 ∧
  (move9 m).getLsbD 7 = m.getLsbD 12 ∧
  (move9 m).getLsbD 8 = m.getLsbD 3 ∧
  (move9 m).getLsbD 9 = m.getLsbD 2 ∧
  (move9 m).getLsbD 10 = m.getLsbD 1 ∧
  (move9 m).getLsbD 11 = m.getLsbD 0 ∧
  (move9 m).getLsbD 12 = m.getLsbD 7 ∧
  (move9 m).getLsbD 13 = m.getLsbD 6 ∧
  (move9 m).getLsbD 14 = m.getLsbD 5 ∧
  (move9 m).getLsbD 15 = m.getLsbD 4 := by
  unfold move9
  bv_decide
private theorem masks10 (m : CutMask) :
  (move10 m).getLsbD 0 = m.getLsbD 10 ∧
  (move10 m).getLsbD 1 = m.getLsbD 8 ∧
  (move10 m).getLsbD 2 = m.getLsbD 14 ∧
  (move10 m).getLsbD 3 = m.getLsbD 12 ∧
  (move10 m).getLsbD 4 = m.getLsbD 11 ∧
  (move10 m).getLsbD 5 = m.getLsbD 9 ∧
  (move10 m).getLsbD 6 = m.getLsbD 15 ∧
  (move10 m).getLsbD 7 = m.getLsbD 13 ∧
  (move10 m).getLsbD 8 = m.getLsbD 2 ∧
  (move10 m).getLsbD 9 = m.getLsbD 0 ∧
  (move10 m).getLsbD 10 = m.getLsbD 6 ∧
  (move10 m).getLsbD 11 = m.getLsbD 4 ∧
  (move10 m).getLsbD 12 = m.getLsbD 3 ∧
  (move10 m).getLsbD 13 = m.getLsbD 1 ∧
  (move10 m).getLsbD 14 = m.getLsbD 7 ∧
  (move10 m).getLsbD 15 = m.getLsbD 5 := by
  unfold move10
  bv_decide
private theorem masks11 (m : CutMask) :
  (move11 m).getLsbD 0 = m.getLsbD 0 ∧
  (move11 m).getLsbD 1 = m.getLsbD 4 ∧
  (move11 m).getLsbD 2 = m.getLsbD 8 ∧
  (move11 m).getLsbD 3 = m.getLsbD 12 ∧
  (move11 m).getLsbD 4 = m.getLsbD 1 ∧
  (move11 m).getLsbD 5 = m.getLsbD 5 ∧
  (move11 m).getLsbD 6 = m.getLsbD 9 ∧
  (move11 m).getLsbD 7 = m.getLsbD 13 ∧
  (move11 m).getLsbD 8 = m.getLsbD 2 ∧
  (move11 m).getLsbD 9 = m.getLsbD 6 ∧
  (move11 m).getLsbD 10 = m.getLsbD 10 ∧
  (move11 m).getLsbD 11 = m.getLsbD 14 ∧
  (move11 m).getLsbD 12 = m.getLsbD 3 ∧
  (move11 m).getLsbD 13 = m.getLsbD 7 ∧
  (move11 m).getLsbD 14 = m.getLsbD 11 ∧
  (move11 m).getLsbD 15 = m.getLsbD 15 := by
  unfold move11
  bv_decide
private theorem masks12 (m : CutMask) :
  (move12 m).getLsbD 0 = m.getLsbD 9 ∧
  (move12 m).getLsbD 1 = m.getLsbD 12 ∧
  (move12 m).getLsbD 2 = m.getLsbD 10 ∧
  (move12 m).getLsbD 3 = m.getLsbD 15 ∧
  (move12 m).getLsbD 4 = m.getLsbD 8 ∧
  (move12 m).getLsbD 5 = m.getLsbD 13 ∧
  (move12 m).getLsbD 6 = m.getLsbD 11 ∧
  (move12 m).getLsbD 7 = m.getLsbD 14 ∧
  (move12 m).getLsbD 8 = m.getLsbD 0 ∧
  (move12 m).getLsbD 9 = m.getLsbD 5 ∧
  (move12 m).getLsbD 10 = m.getLsbD 3 ∧
  (move12 m).getLsbD 11 = m.getLsbD 6 ∧
  (move12 m).getLsbD 12 = m.getLsbD 1 ∧
  (move12 m).getLsbD 13 = m.getLsbD 4 ∧
  (move12 m).getLsbD 14 = m.getLsbD 2 ∧
  (move12 m).getLsbD 15 = m.getLsbD 7 := by
  unfold move12
  bv_decide
private theorem masks13 (m : CutMask) :
  (move13 m).getLsbD 0 = m.getLsbD 1 ∧
  (move13 m).getLsbD 1 = m.getLsbD 0 ∧
  (move13 m).getLsbD 2 = m.getLsbD 3 ∧
  (move13 m).getLsbD 3 = m.getLsbD 2 ∧
  (move13 m).getLsbD 4 = m.getLsbD 9 ∧
  (move13 m).getLsbD 5 = m.getLsbD 8 ∧
  (move13 m).getLsbD 6 = m.getLsbD 11 ∧
  (move13 m).getLsbD 7 = m.getLsbD 10 ∧
  (move13 m).getLsbD 8 = m.getLsbD 5 ∧
  (move13 m).getLsbD 9 = m.getLsbD 4 ∧
  (move13 m).getLsbD 10 = m.getLsbD 7 ∧
  (move13 m).getLsbD 11 = m.getLsbD 6 ∧
  (move13 m).getLsbD 12 = m.getLsbD 13 ∧
  (move13 m).getLsbD 13 = m.getLsbD 12 ∧
  (move13 m).getLsbD 14 = m.getLsbD 15 ∧
  (move13 m).getLsbD 15 = m.getLsbD 14 := by
  unfold move13
  bv_decide
private theorem masks14 (m : CutMask) :
  (move14 m).getLsbD 0 = m.getLsbD 1 ∧
  (move14 m).getLsbD 1 = m.getLsbD 0 ∧
  (move14 m).getLsbD 2 = m.getLsbD 5 ∧
  (move14 m).getLsbD 3 = m.getLsbD 4 ∧
  (move14 m).getLsbD 4 = m.getLsbD 3 ∧
  (move14 m).getLsbD 5 = m.getLsbD 2 ∧
  (move14 m).getLsbD 6 = m.getLsbD 7 ∧
  (move14 m).getLsbD 7 = m.getLsbD 6 ∧
  (move14 m).getLsbD 8 = m.getLsbD 9 ∧
  (move14 m).getLsbD 9 = m.getLsbD 8 ∧
  (move14 m).getLsbD 10 = m.getLsbD 13 ∧
  (move14 m).getLsbD 11 = m.getLsbD 12 ∧
  (move14 m).getLsbD 12 = m.getLsbD 11 ∧
  (move14 m).getLsbD 13 = m.getLsbD 10 ∧
  (move14 m).getLsbD 14 = m.getLsbD 15 ∧
  (move14 m).getLsbD 15 = m.getLsbD 14 := by
  unfold move14
  bv_decide
private theorem masks15 (m : CutMask) :
  (move15 m).getLsbD 0 = m.getLsbD 0 ∧
  (move15 m).getLsbD 1 = m.getLsbD 2 ∧
  (move15 m).getLsbD 2 = m.getLsbD 1 ∧
  (move15 m).getLsbD 3 = m.getLsbD 3 ∧
  (move15 m).getLsbD 4 = m.getLsbD 8 ∧
  (move15 m).getLsbD 5 = m.getLsbD 10 ∧
  (move15 m).getLsbD 6 = m.getLsbD 9 ∧
  (move15 m).getLsbD 7 = m.getLsbD 11 ∧
  (move15 m).getLsbD 8 = m.getLsbD 4 ∧
  (move15 m).getLsbD 9 = m.getLsbD 6 ∧
  (move15 m).getLsbD 10 = m.getLsbD 5 ∧
  (move15 m).getLsbD 11 = m.getLsbD 7 ∧
  (move15 m).getLsbD 12 = m.getLsbD 12 ∧
  (move15 m).getLsbD 13 = m.getLsbD 14 ∧
  (move15 m).getLsbD 14 = m.getLsbD 13 ∧
  (move15 m).getLsbD 15 = m.getLsbD 15 := by
  unfold move15
  bv_decide
private theorem masks16 (m : CutMask) :
  (move16 m).getLsbD 0 = m.getLsbD 7 ∧
  (move16 m).getLsbD 1 = m.getLsbD 5 ∧
  (move16 m).getLsbD 2 = m.getLsbD 15 ∧
  (move16 m).getLsbD 3 = m.getLsbD 13 ∧
  (move16 m).getLsbD 4 = m.getLsbD 6 ∧
  (move16 m).getLsbD 5 = m.getLsbD 4 ∧
  (move16 m).getLsbD 6 = m.getLsbD 14 ∧
  (move16 m).getLsbD 7 = m.getLsbD 12 ∧
  (move16 m).getLsbD 8 = m.getLsbD 3 ∧
  (move16 m).getLsbD 9 = m.getLsbD 1 ∧
  (move16 m).getLsbD 10 = m.getLsbD 11 ∧
  (move16 m).getLsbD 11 = m.getLsbD 9 ∧
  (move16 m).getLsbD 12 = m.getLsbD 2 ∧
  (move16 m).getLsbD 13 = m.getLsbD 0 ∧
  (move16 m).getLsbD 14 = m.getLsbD 10 ∧
  (move16 m).getLsbD 15 = m.getLsbD 8 := by
  unfold move16
  bv_decide
private theorem maskedIso (g : Fin 17) (m : CutMask) (i : Fin 16) :
    memberBit (moves g m) i = memberBit m (preRow g true i) := by
  fin_cases g
  · have h := masks0 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks1 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks2 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks3 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks4 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks5 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks6 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks7 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks8 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks9 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks10 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks11 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks12 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks13 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks14 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks15 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · have h := masks16 m
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private def BadSplit (m : CutMask) :=
  ∃ P Q : FiveTree, Working P m 65535 ∧ Working Q (~~~m) 65535 ∧ P.leaves+Q.leaves≤27

private theorem flip_bad (m : CutMask) (h : BadSplit m) : BadSplit (~~~m) := by
  obtain ⟨P,Q,p,q,b⟩ := h
  exact ⟨Q,P,q,by simpa using p, by omega⟩

private theorem move_bad (g : Fin 17) (m : CutMask) (h : BadSplit m) : BadSplit (moves g m) := by
  obtain ⟨P,Q,p,q,b⟩ := h
  let trans := fun t : FiveTree => remap t (pull g) (pull g) (coordinate g)
  have join (orig dest : CutMask) (t : FiveTree) (ok : Working t orig 65535)
      (carry : ∀ i, memberBit dest i=true → memberBit orig (preRow g true i)=true) :
      Working (trans t) dest 65535 := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have src : pull g (chart true i) ∈ chartSet true orig := by
      rw [chartIso, member_image]
      exact carry i (Finset.mem_filter.mp hi).2
    have dst : pull g (chart false j) ∈ chartSet false 65535 := by
      rw [chartIso,member_image]
      exact inFull _
    have diff := ok _ src _ dst
    let o := t.run (pull g (chart true i)) (pull g (chart false j))
    change (chart true i) ((trans t).run (chart true i) (chart false j)) ≠
      (chart false j) ((trans t).run (chart true i) (chart false j))
    rw [show (trans t).run (chart true i) (chart false j)=coordinate g o from remap_run _ _ _ _ _ _]
    change pull g (chart true i) o ≠ pull g (chart false j) o at diff
    intro eq
    exact diff (by unfold pull; rw [eq])
  have complement (u : CutMask) (i : CutIndex) : memberBit (~~~u) i= !(memberBit u i) := by
    change (~~~u).getLsbD i.val= !(u.getLsbD i.val)
    simp [i.isLt]
  refine ⟨trans P, trans Q,join _ _ _ p (fun i hi => by simpa only [maskedIso] using hi), ?_, ?_⟩
  · apply join _ _ Q q
    intro i hi
    simpa only [complement, maskedIso] using hi
  · simpa only [trans,remap_cost] using b

private theorem minimal_bad (ex : ∃ m, BadSplit m) : ∃ m, BadSplit m ∧ can m=true := by
  classical
  have existsNat : ∃ n : ℕ, ∃ m : CutMask, m.toNat=n ∧ BadSplit m := by
    obtain ⟨m,h⟩ := ex
    exact ⟨m.toNat,m,rfl,h⟩
  obtain ⟨m,eq,bad⟩ := Nat.find_spec existsNat
  have smallest (z : CutMask) (hz : BadSplit z) : m ≤ z := by
    change m.toNat ≤ z.toNat
    rw [eq]
    exact Nat.find_min' existsNat ⟨z,rfl,hz⟩
  have d (g : Fin 17) : decide (m≤ moves g m)=true := decide_eq_true (smallest _ (move_bad _ _ bad))
  have e (g : Fin 17) : decide (m≤~~~(moves g m))=true :=
    decide_eq_true (smallest _ (flip_bad _ (move_bad _ _ bad)))
  refine ⟨m,bad,?_⟩
  unfold can
  have first : decide (m≤~~~m)=true := decide_eq_true (smallest _ (flip_bad _ bad))
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first,⟨d 0,e 0⟩⟩,⟨d 1,e 1⟩⟩,⟨d 2,e 2⟩⟩,⟨d 3,e 3⟩⟩,⟨d 4,e 4⟩⟩,⟨d 5,e 5⟩⟩,⟨d 6,e 6⟩⟩,⟨d 7,e 7⟩⟩,⟨d 8,e 8⟩⟩,⟨d 9,e 9⟩⟩,⟨d 10,e 10⟩⟩,⟨d 11,e 11⟩⟩,⟨d 12,e 12⟩⟩,⟨d 13,e 13⟩⟩,⟨d 14,e 14⟩⟩,⟨d 15,e 15⟩⟩,⟨d 16,e 16⟩⟩
end ParityTree
namespace ParityTree
private theorem partAlice (r c : CutMask) (q : Word 5 → Bool) (t u : FiveTree)
    (h : Working (.alice q t u) r c) :
    ∃ m : CutMask, Working u (r &&& m) c ∧ Working t (r &&& ~~~m) c := by
  obtain ⟨m,hn,hy⟩ := chart_part true r q
  refine ⟨m,?_,?_⟩
  · intro x hx y yy
    rw [←hy] at hx
    simpa [Prot.run,(Finset.mem_filter.mp hx).2] using h x (Finset.mem_filter.mp hx).1 y yy
  · intro x hx y yy
    rw [←hn] at hx
    simpa [Prot.run,(Finset.mem_filter.mp hx).2] using h x (Finset.mem_filter.mp hx).1 y yy
private theorem partBob (r c : CutMask) (q : Word 5 → Bool) (t u : FiveTree)
    (h : Working (.bob q t u) r c) :
    ∃ m : CutMask, Working u r (c &&& m) ∧ Working t r (c &&& ~~~m) := by
  obtain ⟨m,hn,hy⟩ := chart_part false c q
  refine ⟨m,?_,?_⟩
  · intro x xx y hy'
    rw [←hy] at hy'
    simpa [Prot.run,(Finset.mem_filter.mp hy').2] using h x xx y (Finset.mem_filter.mp hy').1
  · intro x xx y hn'
    rw [←hn] at hn'
    simpa [Prot.run,(Finset.mem_filter.mp hn').2] using h x xx y (Finset.mem_filter.mp hn').1

private theorem full_and (m : CutMask) : 65535 &&& m=m := by bv_decide
private theorem noLeaf (r : CutMask) (hr : ∃ i, memberBit r i=true) (o : Fin 5) :
    ¬Working (.leaf o) r 65535 := by
  have faces : ∀ (i : CutIndex) (j : Fin 5), ∃ y : CutIndex, chart true i j=chart false y j := by decide +kernel
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := faces x o
  intro works
  exact (works _ ((member_image ..).mpr hx) _ ((member_image ..).mpr (inFull y))) hy

private theorem flipZero (b : Bool) (i : CutIndex) :
    flip (chart b i) 0 = chart (!b) i := by
  have all : ∀ j : CutIndex, nearCode j 0=j := by decide +kernel
  rw [near_chart,all]

private theorem swapWork (m : CutMask) (P : FiveTree) (p : Working P 65535 m) :
    ∃ Q : FiveTree, Working Q m 65535 ∧ Q.leaves=P.leaves := by
  let f := fun x : Word 5 => flip x 0
  let Q := remap (mirror P) f f id
  refine ⟨Q,?_, by simp [Q,remap_cost,mirrorCost]⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  have left : f (chart false j) ∈ chartSet true 65535 := by
    change flip (chart false j) 0 ∈ _
    rw [flipZero]
    exact (member_image _ _ _).mpr (inFull _)
  have right : f (chart true i) ∈ chartSet false m := by
    change flip (chart true i) 0 ∈ _
    rw [flipZero]
    exact (member_image _ _ _).mpr (Finset.mem_filter.mp hi).2
  let o := P.run (f (chart false j)) (f (chart true i))
  have diff := p _ left _ right
  change f (chart false j) o ≠ f (chart true i) o at diff
  have answer : Q.run (chart true i) (chart false j)=o := by simp [Q,o,remap_run,mirrorRun]
  change chart true i (Q.run (chart true i) (chart false j)) ≠ chart false j (Q.run (chart true i) (chart false j))
  rw [answer]
  intro eq
  exact diff (by by_cases z : o=0 <;> simp [f,flip,z] at eq ⊢ <;> simp_all)

private theorem startBad (P : FiveTree) (works : Working P 65535 65535) (small : P.leaves≤27) :
    ∃ m, BadSplit m := by
  cases P with
  | leaf o => exact False.elim (noLeaf _ ⟨0,inFull _⟩ o works)
  | alice q t u =>
    obtain ⟨m,p,r⟩ := partAlice _ _ _ _ _ works
    exact ⟨m,u,t,by simpa only [full_and] using p,by simpa only [full_and] using r,by simpa [Prot.leaves,Nat.add_comm] using small⟩
  | bob q t u =>
    obtain ⟨m,p,r⟩ := partBob _ _ _ _ _ works
    obtain ⟨U,Uok,Ul⟩ := swapWork m u (by simpa only [full_and] using p)
    obtain ⟨T,Tok,Tl⟩ := swapWork (~~~m) t (by simpa only [full_and] using r)
    exact ⟨m,U,T,Uok,Tok, by rw [Ul,Tl]; simpa [Prot.leaves,Nat.add_comm] using small⟩

private theorem hardCasesWork
    (checks : ∀ t col m l, hardTest t col m l=true)
    (id : Fin 15) (P : FiveTree) (works : Working P (hardRows id) 65535) : (hardCap id).toNat < P.leaves := by
  have bounded : ∀ t, (hardCap t).toNat≤27 := by decide +kernel
  have hw : ∀ t, ∃ i,memberBit (hardRows t) i=true := by decide +kernel
  by_contra! h
  cases P with
  | leaf o => exact noLeaf _ (hw id) o works
  | alice q t u =>
    obtain ⟨m,p,r⟩ := partAlice _ _ _ _ _ works
    have left := row_profile (hardRows id) m
    have right := row_profile (hardRows id) (~~~m)
    have bad := passes_cannot (data id false) (hardRows id) 16 (hardCap id) m _ _ _ _ u t
      (by simpa only [data_row] using left) (by simpa only [data_row] using right) p r
      (by simpa only [Prot.leaves,Nat.add_comm] using h) (bounded id)
    exact Bool.noConfusion (bad.symm.trans (checks id false m _))
  | bob q t u =>
    obtain ⟨m,p,r⟩ := partBob _ _ _ _ _ works
    have bad := passes_cannot (data id true) 65535 (hardSize id) (hardCap id) m _ _ _ _ u t
      (col_profile id m) (col_profile id (~~~m)) (by simpa only [full_and] using p)
      (by simpa only [full_and] using r) (by simpa only [Prot.leaves,Nat.add_comm] using h) (bounded id)
    exact Bool.noConfusion (bad.symm.trans (checks id true m _))

private theorem rootCase : ∀ m l, caseFound m l=true →
    ∃ t, m=rootMask t ∧ l=leftBudget t := by
  intro m l h
  unfold caseFound at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,or_assoc] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨0,a,b⟩
  · exact ⟨1,a,b⟩
  · exact ⟨2,a,b⟩
  · exact ⟨3,a,b⟩
  · exact ⟨4,a,b⟩
  · exact ⟨5,a,b⟩
  · exact ⟨6,a,b⟩
  · exact ⟨7,a,b⟩
  · exact ⟨8,a,b⟩
  · exact ⟨9,a,b⟩
  · exact ⟨10,a,b⟩
  · exact ⟨11,a,b⟩
  · exact ⟨12,a,b⟩
  · exact ⟨13,a,b⟩
  · exact ⟨14,a,b⟩

private theorem caseData : ∀ t, (if swapSide t then ~~~(rootMask t) else rootMask t)=hardRows t ∧
  (if swapSide t then 27-(leftBudget t).toNat else (leftBudget t).toNat)=(hardCap t).toNat := by decide +kernel

private theorem five_from_tables
    (root : ∀ m l, can m=true → passes fullDirs 65535 16 27 m l || caseFound m l)
    (hard : ∀ t col m l, hardTest t col m l=true) : FiveCost := by
  apply chart_root
  intro P h
  by_contra! small
  obtain ⟨m,bad,canon⟩ := minimal_bad (startBad P h (by omega))
  obtain ⟨p,q,pw,qw,total⟩ := bad
  have root_profile (x : CutMask) : Profile x 65535 (16*bvCount (x &&& 65535))
      (fun j => bvCount (x &&& fullDirs j)) := by
    simpa only [full_and] using row_profile 65535 x
  let l := BitVec.ofNat 16 p.leaves
  have posP := treePos p
  have posQ := treePos q
  have sizeL : l.toNat=p.leaves := Nat.mod_eq_of_lt (by omega)
  have nm := passes_cannot fullDirs 65535 16 27 m _ _ _ _ p q (root_profile m) (root_profile (~~~m))
    pw qw total (by decide)
  have yes := root m l canon
  change passes fullDirs 65535 16 27 m l=false at nm
  have found : caseFound m l=true := by
    change (passes fullDirs 65535 16 27 m l || caseFound m l)=true at yes
    rw [nm] at yes
    exact yes
  obtain ⟨t,eq,eqL⟩ := rootCase m l found
  have mask := (caseData t).1
  have budget := (caseData t).2
  rw [←eq] at mask
  rw [←eqL,sizeL] at budget
  cases side : swapSide t
  · simp only [side,Bool.false_eq_true,ite_false] at mask budget
    have impossible := hardCasesWork hard t p (mask ▸ pw)
    omega
  · simp only [side,ite_true] at mask budget
    have impossible := hardCasesWork hard t q (mask ▸ qw)
    omega
end ParityTree

namespace ParityTree
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private def rootPoss (m : CutMask) : Bool :=
  (m==0) ||
  (m==1) ||
  (m==3) ||
  (m==7) ||
  (m==15) ||
  (m==23) ||
  (m==24) ||
  (m==25) ||
  (m==27) ||
  (m==30) ||
  (m==31) ||
  (m==60) ||
  (m==61) ||
  (m==63) ||
  (m==126) ||
  (m==127) ||
  (m==255) ||
  (m==279) ||
  (m==280) ||
  (m==281) ||
  (m==282) ||
  (m==283) ||
  (m==286) ||
  (m==287) ||
  (m==300) ||
  (m==301) ||
  (m==303) ||
  (m==316) ||
  (m==317) ||
  (m==319) ||
  (m==360) ||
  (m==361) ||
  (m==362) ||
  (m==363) ||
  (m==366) ||
  (m==367) ||
  (m==382) ||
  (m==383) ||
  (m==488) ||
  (m==489) ||
  (m==491) ||
  (m==494) ||
  (m==495) ||
  (m==828) ||
  (m==829) ||
  (m==831) ||
  (m==854) ||
  (m==855) ||
  (m==856) ||
  (m==857) ||
  (m==858) ||
  (m==859) ||
  (m==862) ||
  (m==863) ||
  (m==892) ||
  (m==893) ||
  (m==894) ||
  (m==895) ||
  (m==960) ||
  (m==961) ||
  (m==963) ||
  (m==965) ||
  (m==967) ||
  (m==975) ||
  (m==980) ||
  (m==981) ||
  (m==983) ||
  (m==984) ||
  (m==985) ||
  (m==987) ||
  (m==988) ||
  (m==989) ||
  (m==990) ||
  (m==1020) ||
  (m==1021) ||
  (m==1910) ||
  (m==1918) ||
  (m==1968) ||
  (m==1969) ||
  (m==1971) ||
  (m==1972) ||
  (m==1973) ||
  (m==1974) ||
  (m==1980) ||
  (m==2032) ||
  (m==2033) ||
  (m==2034) ||
  (m==4080) ||
  (m==6014) ||
  (m==6030) ||
  (m==6040) ||
  (m==6042) ||
  (m==6076) ||
  (m==6632) ||
  (m==6633) ||
  (m==7128) ||
  (m==15555)
private theorem canonKnown (m : CutMask) (c : can m=true) : rootPoss m=true := by
  unfold can move0 move1 move2 move3 move4 move5 move6 move7 move8 move9 move10 move11 move12 move13 move14 move15 move16 at c
  unfold rootPoss
  bv_decide (config := {timeout := 120})
private theorem firstCell0 : ∀ j : Fin 27, passes fullDirs 65535 16 27 0 (BitVec.ofNat 16 j.val) || caseFound 0 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell1 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1 (BitVec.ofNat 16 j.val) || caseFound 1 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell2 : ∀ j : Fin 27, passes fullDirs 65535 16 27 3 (BitVec.ofNat 16 j.val) || caseFound 3 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell3 : ∀ j : Fin 27, passes fullDirs 65535 16 27 7 (BitVec.ofNat 16 j.val) || caseFound 7 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell4 : ∀ j : Fin 27, passes fullDirs 65535 16 27 15 (BitVec.ofNat 16 j.val) || caseFound 15 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell5 : ∀ j : Fin 27, passes fullDirs 65535 16 27 23 (BitVec.ofNat 16 j.val) || caseFound 23 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell6 : ∀ j : Fin 27, passes fullDirs 65535 16 27 24 (BitVec.ofNat 16 j.val) || caseFound 24 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell7 : ∀ j : Fin 27, passes fullDirs 65535 16 27 25 (BitVec.ofNat 16 j.val) || caseFound 25 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell8 : ∀ j : Fin 27, passes fullDirs 65535 16 27 27 (BitVec.ofNat 16 j.val) || caseFound 27 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell9 : ∀ j : Fin 27, passes fullDirs 65535 16 27 30 (BitVec.ofNat 16 j.val) || caseFound 30 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell10 : ∀ j : Fin 27, passes fullDirs 65535 16 27 31 (BitVec.ofNat 16 j.val) || caseFound 31 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell11 : ∀ j : Fin 27, passes fullDirs 65535 16 27 60 (BitVec.ofNat 16 j.val) || caseFound 60 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell12 : ∀ j : Fin 27, passes fullDirs 65535 16 27 61 (BitVec.ofNat 16 j.val) || caseFound 61 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell13 : ∀ j : Fin 27, passes fullDirs 65535 16 27 63 (BitVec.ofNat 16 j.val) || caseFound 63 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell14 : ∀ j : Fin 27, passes fullDirs 65535 16 27 126 (BitVec.ofNat 16 j.val) || caseFound 126 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell15 : ∀ j : Fin 27, passes fullDirs 65535 16 27 127 (BitVec.ofNat 16 j.val) || caseFound 127 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell16 : ∀ j : Fin 27, passes fullDirs 65535 16 27 255 (BitVec.ofNat 16 j.val) || caseFound 255 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell17 : ∀ j : Fin 27, passes fullDirs 65535 16 27 279 (BitVec.ofNat 16 j.val) || caseFound 279 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell18 : ∀ j : Fin 27, passes fullDirs 65535 16 27 280 (BitVec.ofNat 16 j.val) || caseFound 280 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell19 : ∀ j : Fin 27, passes fullDirs 65535 16 27 281 (BitVec.ofNat 16 j.val) || caseFound 281 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell20 : ∀ j : Fin 27, passes fullDirs 65535 16 27 282 (BitVec.ofNat 16 j.val) || caseFound 282 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell21 : ∀ j : Fin 27, passes fullDirs 65535 16 27 283 (BitVec.ofNat 16 j.val) || caseFound 283 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell22 : ∀ j : Fin 27, passes fullDirs 65535 16 27 286 (BitVec.ofNat 16 j.val) || caseFound 286 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell23 : ∀ j : Fin 27, passes fullDirs 65535 16 27 287 (BitVec.ofNat 16 j.val) || caseFound 287 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell24 : ∀ j : Fin 27, passes fullDirs 65535 16 27 300 (BitVec.ofNat 16 j.val) || caseFound 300 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell25 : ∀ j : Fin 27, passes fullDirs 65535 16 27 301 (BitVec.ofNat 16 j.val) || caseFound 301 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell26 : ∀ j : Fin 27, passes fullDirs 65535 16 27 303 (BitVec.ofNat 16 j.val) || caseFound 303 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell27 : ∀ j : Fin 27, passes fullDirs 65535 16 27 316 (BitVec.ofNat 16 j.val) || caseFound 316 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell28 : ∀ j : Fin 27, passes fullDirs 65535 16 27 317 (BitVec.ofNat 16 j.val) || caseFound 317 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell29 : ∀ j : Fin 27, passes fullDirs 65535 16 27 319 (BitVec.ofNat 16 j.val) || caseFound 319 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell30 : ∀ j : Fin 27, passes fullDirs 65535 16 27 360 (BitVec.ofNat 16 j.val) || caseFound 360 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell31 : ∀ j : Fin 27, passes fullDirs 65535 16 27 361 (BitVec.ofNat 16 j.val) || caseFound 361 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell32 : ∀ j : Fin 27, passes fullDirs 65535 16 27 362 (BitVec.ofNat 16 j.val) || caseFound 362 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell33 : ∀ j : Fin 27, passes fullDirs 65535 16 27 363 (BitVec.ofNat 16 j.val) || caseFound 363 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell34 : ∀ j : Fin 27, passes fullDirs 65535 16 27 366 (BitVec.ofNat 16 j.val) || caseFound 366 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell35 : ∀ j : Fin 27, passes fullDirs 65535 16 27 367 (BitVec.ofNat 16 j.val) || caseFound 367 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell36 : ∀ j : Fin 27, passes fullDirs 65535 16 27 382 (BitVec.ofNat 16 j.val) || caseFound 382 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell37 : ∀ j : Fin 27, passes fullDirs 65535 16 27 383 (BitVec.ofNat 16 j.val) || caseFound 383 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell38 : ∀ j : Fin 27, passes fullDirs 65535 16 27 488 (BitVec.ofNat 16 j.val) || caseFound 488 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell39 : ∀ j : Fin 27, passes fullDirs 65535 16 27 489 (BitVec.ofNat 16 j.val) || caseFound 489 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell40 : ∀ j : Fin 27, passes fullDirs 65535 16 27 491 (BitVec.ofNat 16 j.val) || caseFound 491 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell41 : ∀ j : Fin 27, passes fullDirs 65535 16 27 494 (BitVec.ofNat 16 j.val) || caseFound 494 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell42 : ∀ j : Fin 27, passes fullDirs 65535 16 27 495 (BitVec.ofNat 16 j.val) || caseFound 495 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell43 : ∀ j : Fin 27, passes fullDirs 65535 16 27 828 (BitVec.ofNat 16 j.val) || caseFound 828 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell44 : ∀ j : Fin 27, passes fullDirs 65535 16 27 829 (BitVec.ofNat 16 j.val) || caseFound 829 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell45 : ∀ j : Fin 27, passes fullDirs 65535 16 27 831 (BitVec.ofNat 16 j.val) || caseFound 831 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell46 : ∀ j : Fin 27, passes fullDirs 65535 16 27 854 (BitVec.ofNat 16 j.val) || caseFound 854 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell47 : ∀ j : Fin 27, passes fullDirs 65535 16 27 855 (BitVec.ofNat 16 j.val) || caseFound 855 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell48 : ∀ j : Fin 27, passes fullDirs 65535 16 27 856 (BitVec.ofNat 16 j.val) || caseFound 856 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell49 : ∀ j : Fin 27, passes fullDirs 65535 16 27 857 (BitVec.ofNat 16 j.val) || caseFound 857 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell50 : ∀ j : Fin 27, passes fullDirs 65535 16 27 858 (BitVec.ofNat 16 j.val) || caseFound 858 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell51 : ∀ j : Fin 27, passes fullDirs 65535 16 27 859 (BitVec.ofNat 16 j.val) || caseFound 859 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell52 : ∀ j : Fin 27, passes fullDirs 65535 16 27 862 (BitVec.ofNat 16 j.val) || caseFound 862 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell53 : ∀ j : Fin 27, passes fullDirs 65535 16 27 863 (BitVec.ofNat 16 j.val) || caseFound 863 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell54 : ∀ j : Fin 27, passes fullDirs 65535 16 27 892 (BitVec.ofNat 16 j.val) || caseFound 892 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell55 : ∀ j : Fin 27, passes fullDirs 65535 16 27 893 (BitVec.ofNat 16 j.val) || caseFound 893 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell56 : ∀ j : Fin 27, passes fullDirs 65535 16 27 894 (BitVec.ofNat 16 j.val) || caseFound 894 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell57 : ∀ j : Fin 27, passes fullDirs 65535 16 27 895 (BitVec.ofNat 16 j.val) || caseFound 895 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell58 : ∀ j : Fin 27, passes fullDirs 65535 16 27 960 (BitVec.ofNat 16 j.val) || caseFound 960 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell59 : ∀ j : Fin 27, passes fullDirs 65535 16 27 961 (BitVec.ofNat 16 j.val) || caseFound 961 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell60 : ∀ j : Fin 27, passes fullDirs 65535 16 27 963 (BitVec.ofNat 16 j.val) || caseFound 963 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell61 : ∀ j : Fin 27, passes fullDirs 65535 16 27 965 (BitVec.ofNat 16 j.val) || caseFound 965 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell62 : ∀ j : Fin 27, passes fullDirs 65535 16 27 967 (BitVec.ofNat 16 j.val) || caseFound 967 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell63 : ∀ j : Fin 27, passes fullDirs 65535 16 27 975 (BitVec.ofNat 16 j.val) || caseFound 975 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell64 : ∀ j : Fin 27, passes fullDirs 65535 16 27 980 (BitVec.ofNat 16 j.val) || caseFound 980 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell65 : ∀ j : Fin 27, passes fullDirs 65535 16 27 981 (BitVec.ofNat 16 j.val) || caseFound 981 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell66 : ∀ j : Fin 27, passes fullDirs 65535 16 27 983 (BitVec.ofNat 16 j.val) || caseFound 983 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell67 : ∀ j : Fin 27, passes fullDirs 65535 16 27 984 (BitVec.ofNat 16 j.val) || caseFound 984 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell68 : ∀ j : Fin 27, passes fullDirs 65535 16 27 985 (BitVec.ofNat 16 j.val) || caseFound 985 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell69 : ∀ j : Fin 27, passes fullDirs 65535 16 27 987 (BitVec.ofNat 16 j.val) || caseFound 987 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell70 : ∀ j : Fin 27, passes fullDirs 65535 16 27 988 (BitVec.ofNat 16 j.val) || caseFound 988 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell71 : ∀ j : Fin 27, passes fullDirs 65535 16 27 989 (BitVec.ofNat 16 j.val) || caseFound 989 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell72 : ∀ j : Fin 27, passes fullDirs 65535 16 27 990 (BitVec.ofNat 16 j.val) || caseFound 990 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell73 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1020 (BitVec.ofNat 16 j.val) || caseFound 1020 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell74 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1021 (BitVec.ofNat 16 j.val) || caseFound 1021 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell75 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1910 (BitVec.ofNat 16 j.val) || caseFound 1910 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell76 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1918 (BitVec.ofNat 16 j.val) || caseFound 1918 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell77 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1968 (BitVec.ofNat 16 j.val) || caseFound 1968 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell78 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1969 (BitVec.ofNat 16 j.val) || caseFound 1969 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell79 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1971 (BitVec.ofNat 16 j.val) || caseFound 1971 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell80 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1972 (BitVec.ofNat 16 j.val) || caseFound 1972 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell81 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1973 (BitVec.ofNat 16 j.val) || caseFound 1973 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell82 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1974 (BitVec.ofNat 16 j.val) || caseFound 1974 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell83 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1980 (BitVec.ofNat 16 j.val) || caseFound 1980 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell84 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2032 (BitVec.ofNat 16 j.val) || caseFound 2032 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell85 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2033 (BitVec.ofNat 16 j.val) || caseFound 2033 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell86 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2034 (BitVec.ofNat 16 j.val) || caseFound 2034 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell87 : ∀ j : Fin 27, passes fullDirs 65535 16 27 4080 (BitVec.ofNat 16 j.val) || caseFound 4080 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell88 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6014 (BitVec.ofNat 16 j.val) || caseFound 6014 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell89 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6030 (BitVec.ofNat 16 j.val) || caseFound 6030 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell90 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6040 (BitVec.ofNat 16 j.val) || caseFound 6040 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell91 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6042 (BitVec.ofNat 16 j.val) || caseFound 6042 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell92 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6076 (BitVec.ofNat 16 j.val) || caseFound 6076 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell93 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6632 (BitVec.ofNat 16 j.val) || caseFound 6632 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell94 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6633 (BitVec.ofNat 16 j.val) || caseFound 6633 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell95 : ∀ j : Fin 27, passes fullDirs 65535 16 27 7128 (BitVec.ofNat 16 j.val) || caseFound 7128 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell96 : ∀ j : Fin 27, passes fullDirs 65535 16 27 15555 (BitVec.ofNat 16 j.val) || caseFound 15555 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem rootNum (m l : CutMask) (h : can m=true) : passes fullDirs 65535 16 27 m l || caseFound m l := by
  by_cases hi : (27 : CutMask)≤l
  · simp only [passes,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inr hi))
  have bound : l.toNat<27 := by change ¬27≤l.toNat at hi; omega
  let j : Fin 27 := ⟨l.toNat,bound⟩
  have eq : BitVec.ofNat 16 j.val=l := by simp [j]
  rw [←eq]
  have hk := canonKnown m h
  unfold rootPoss at hk
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at hk
  rcases hk with hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm
  · subst m; exact firstCell0 j
  · subst m; exact firstCell1 j
  · subst m; exact firstCell2 j
  · subst m; exact firstCell3 j
  · subst m; exact firstCell4 j
  · subst m; exact firstCell5 j
  · subst m; exact firstCell6 j
  · subst m; exact firstCell7 j
  · subst m; exact firstCell8 j
  · subst m; exact firstCell9 j
  · subst m; exact firstCell10 j
  · subst m; exact firstCell11 j
  · subst m; exact firstCell12 j
  · subst m; exact firstCell13 j
  · subst m; exact firstCell14 j
  · subst m; exact firstCell15 j
  · subst m; exact firstCell16 j
  · subst m; exact firstCell17 j
  · subst m; exact firstCell18 j
  · subst m; exact firstCell19 j
  · subst m; exact firstCell20 j
  · subst m; exact firstCell21 j
  · subst m; exact firstCell22 j
  · subst m; exact firstCell23 j
  · subst m; exact firstCell24 j
  · subst m; exact firstCell25 j
  · subst m; exact firstCell26 j
  · subst m; exact firstCell27 j
  · subst m; exact firstCell28 j
  · subst m; exact firstCell29 j
  · subst m; exact firstCell30 j
  · subst m; exact firstCell31 j
  · subst m; exact firstCell32 j
  · subst m; exact firstCell33 j
  · subst m; exact firstCell34 j
  · subst m; exact firstCell35 j
  · subst m; exact firstCell36 j
  · subst m; exact firstCell37 j
  · subst m; exact firstCell38 j
  · subst m; exact firstCell39 j
  · subst m; exact firstCell40 j
  · subst m; exact firstCell41 j
  · subst m; exact firstCell42 j
  · subst m; exact firstCell43 j
  · subst m; exact firstCell44 j
  · subst m; exact firstCell45 j
  · subst m; exact firstCell46 j
  · subst m; exact firstCell47 j
  · subst m; exact firstCell48 j
  · subst m; exact firstCell49 j
  · subst m; exact firstCell50 j
  · subst m; exact firstCell51 j
  · subst m; exact firstCell52 j
  · subst m; exact firstCell53 j
  · subst m; exact firstCell54 j
  · subst m; exact firstCell55 j
  · subst m; exact firstCell56 j
  · subst m; exact firstCell57 j
  · subst m; exact firstCell58 j
  · subst m; exact firstCell59 j
  · subst m; exact firstCell60 j
  · subst m; exact firstCell61 j
  · subst m; exact firstCell62 j
  · subst m; exact firstCell63 j
  · subst m; exact firstCell64 j
  · subst m; exact firstCell65 j
  · subst m; exact firstCell66 j
  · subst m; exact firstCell67 j
  · subst m; exact firstCell68 j
  · subst m; exact firstCell69 j
  · subst m; exact firstCell70 j
  · subst m; exact firstCell71 j
  · subst m; exact firstCell72 j
  · subst m; exact firstCell73 j
  · subst m; exact firstCell74 j
  · subst m; exact firstCell75 j
  · subst m; exact firstCell76 j
  · subst m; exact firstCell77 j
  · subst m; exact firstCell78 j
  · subst m; exact firstCell79 j
  · subst m; exact firstCell80 j
  · subst m; exact firstCell81 j
  · subst m; exact firstCell82 j
  · subst m; exact firstCell83 j
  · subst m; exact firstCell84 j
  · subst m; exact firstCell85 j
  · subst m; exact firstCell86 j
  · subst m; exact firstCell87 j
  · subst m; exact firstCell88 j
  · subst m; exact firstCell89 j
  · subst m; exact firstCell90 j
  · subst m; exact firstCell91 j
  · subst m; exact firstCell92 j
  · subst m; exact firstCell93 j
  · subst m; exact firstCell94 j
  · subst m; exact firstCell95 j
  · subst m; exact firstCell96 j
private theorem use0R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small0R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63)
  let bb := 16*(6-bvCount (m &&& 63))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 21)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 51)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 12)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 15)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 48)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 63)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked0R (m l : CutMask) : small0R m l=true := by
  unfold small0R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat0R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63)
  let bb := 16*(6-bvCount (m &&& 63))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 21)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 51)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 12)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 15)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 48)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 63)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_0_0 (m l : CutMask) : hardTest 0 false m l=true := by
  change flat0R m l=true
  unfold flat0R
  apply use0R
  exact checked0R m l
private theorem use0C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small0C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 42)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 204)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 3)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 240)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 16128)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked0C (m l : CutMask) : small0C m l=true := by
  unfold small0C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat0C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 42)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 204)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 3)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 240)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 16128)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_0_1 (m l : CutMask) : hardTest 0 true m l=true := by
  change flat0C m l=true
  unfold flat0C
  apply use0C
  exact checked0C m l
private theorem use1R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small1R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 367)
  let bb := 16*(7-bvCount (m &&& 367))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 76)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 271)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 96)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 111)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 256)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked1R (m l : CutMask) : small1R m l=true := by
  unfold small1R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat1R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 367)
  let bb := 16*(7-bvCount (m &&& 367))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 76)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 271)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 96)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 111)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 256)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_1_0 (m l : CutMask) : hardTest 1 false m l=true := by
  change flat1R m l=true
  unfold flat1R
  apply use1R
  exact checked1R m l
private theorem use1C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small1C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 1164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 19)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 4336)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 6)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 28416)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 1)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked1C (m l : CutMask) : small1C m l=true := by
  unfold small1C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat1C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 1164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 19)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 4336)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 6)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 28416)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 1)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_1_1 (m l : CutMask) : hardTest 1 true m l=true := by
  change flat1C m l=true
  unfold flat1C
  apply use1C
  exact checked1C m l
private theorem use2R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small2R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64707)
  let bb := 16*(10-bvCount (m &&& 64707))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21569)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52416)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61632)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked2R (m l : CutMask) : small2R m l=true := by
  unfold small2R bvCount t4
  bv_decide (config := {timeout := 180})
private def flat2R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64707)
  let bb := 16*(10-bvCount (m &&& 64707))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21569)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52416)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61632)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_2_0 (m l : CutMask) : hardTest 2 false m l=true := by
  change flat2R m l=true
  unfold flat2R
  apply use2R
  exact checked2R m l
private theorem use2C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p11))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small2C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43138)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13104)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3852)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9))
private theorem checked2C (m l : CutMask) : small2C m l=true := by
  unfold small2C bvCount t3 t5 t6
  bv_decide (config := {timeout := 180})
private def flat2C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43138)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13104)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3852)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_2_1 (m l : CutMask) : hardTest 2 true m l=true := by
  change flat2C m l=true
  unfold flat2C
  apply use2C
  exact checked2C m l
private theorem use3R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small3R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64677)
  let bb := 16*(10-bvCount (m &&& 64677))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21509)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52356)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3077)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 165)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked3R (m l : CutMask) : small3R m l=true := by
  unfold small3R bvCount t4
  bv_decide (config := {timeout := 180})
private def flat3R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64677)
  let bb := 16*(10-bvCount (m &&& 64677))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21509)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52356)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3077)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 165)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_3_0 (m l : CutMask) : hardTest 3 false m l=true := by
  change flat3R m l=true
  unfold flat3R
  apply use3R
  exact checked3R m l
private theorem use3C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p7 || p13))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small3C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43018)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13089)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49232)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 42240)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9))
private theorem checked3C (m l : CutMask) : small3C m l=true := by
  unfold small3C bvCount t3 t6
  bv_decide (config := {timeout := 180})
private def flat3C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43018)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13089)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49232)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 42240)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_3_1 (m l : CutMask) : hardTest 3 true m l=true := by
  change flat3C m l=true
  unfold flat3C
  apply use3C
  exact checked3C m l
private theorem use4R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small4R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64673)
  let bb := 16*(9-bvCount (m &&& 64673))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3073)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 161)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked4R (m l : CutMask) : small4R m l=true := by
  unfold small4R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat4R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64673)
  let bb := 16*(9-bvCount (m &&& 64673))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3073)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 161)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_4_0 (m l : CutMask) : hardTest 4 false m l=true := by
  change flat4R m l=true
  unfold flat4R
  apply use4R
  exact checked4R m l
private theorem use4C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p10 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small4C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49168)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 41216)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked4C (m l : CutMask) : small4C m l=true := by
  unfold small4C bvCount t3 t4 t5
  bv_decide (config := {timeout := 180})
private def flat4C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49168)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 41216)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_4_1 (m l : CutMask) : hardTest 4 true m l=true := by
  change flat4C m l=true
  unfold flat4C
  apply use4C
  exact checked4C m l
private theorem use5R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small5R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64643)
  let bb := 16*(9-bvCount (m &&& 64643))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 131)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked5R (m l : CutMask) : small5R m l=true := by
  unfold small5R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat5R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64643)
  let bb := 16*(9-bvCount (m &&& 64643))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 131)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_5_0 (m l : CutMask) : hardTest 5 false m l=true := by
  change flat5R m l=true
  unfold flat5R
  apply use5R
  exact checked5R m l
private theorem use5C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small5C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33536)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked5C (m l : CutMask) : small5C m l=true := by
  unfold small5C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat5C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33536)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_5_1 (m l : CutMask) : hardTest 5 true m l=true := by
  change flat5C m l=true
  unfold flat5C
  apply use5C
  exact checked5C m l
private theorem use6R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small6R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 963)
  let bb := 16*(6-bvCount (m &&& 963))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 321)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 192)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 771)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked6R (m l : CutMask) : small6R m l=true := by
  unfold small6R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat6R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 963)
  let bb := 16*(6-bvCount (m &&& 963))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 321)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 192)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 771)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_6_0 (m l : CutMask) : hardTest 6 false m l=true := by
  change flat6R m l=true
  unfold flat6R
  apply use6R
  exact checked6R m l
private theorem use6C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small6C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 642)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 48)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 12336)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked6C (m l : CutMask) : small6C m l=true := by
  unfold small6C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat6C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 642)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 48)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 12336)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_6_1 (m l : CutMask) : hardTest 6 true m l=true := by
  change flat6C m l=true
  unfold flat6C
  apply use6C
  exact checked6C m l
private theorem use7R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small7R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 965)
  let bb := 16*(6-bvCount (m &&& 965))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 769)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 197)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked7R (m l : CutMask) : small7R m l=true := by
  unfold small7R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat7R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 965)
  let bb := 16*(6-bvCount (m &&& 965))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 769)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 197)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_7_0 (m l : CutMask) : hardTest 7 false m l=true := by
  change flat7R m l=true
  unfold flat7R
  apply use7R
  exact checked7R m l
private theorem use7C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small7C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3076)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50432)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked7C (m l : CutMask) : small7C m l=true := by
  unfold small7C bvCount t3
  bv_decide (config := {timeout := 180})
private def flat7C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3076)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50432)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_7_1 (m l : CutMask) : hardTest 7 true m l=true := by
  change flat7C m l=true
  unfold flat7C
  apply use7C
  exact checked7C m l
private theorem use8R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small8R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 967)
  let bb := 16*(7-bvCount (m &&& 967))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 775)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 199)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked8R (m l : CutMask) : small8R m l=true := by
  unfold small8R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat8R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 967)
  let bb := 16*(7-bvCount (m &&& 967))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 775)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 199)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_8_0 (m l : CutMask) : hardTest 8 false m l=true := by
  change flat8R m l=true
  unfold flat8R
  apply use8R
  exact checked8R m l
private theorem use8C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small8C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12400)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50944)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked8C (m l : CutMask) : small8C m l=true := by
  unfold small8C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat8C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12400)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50944)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_8_1 (m l : CutMask) : hardTest 8 true m l=true := by
  change flat8C m l=true
  unfold flat8C
  apply use8C
  exact checked8C m l
private theorem use9R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small9R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 980)
  let bb := 16*(6-bvCount (m &&& 980))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 772)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 212)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked9R (m l : CutMask) : small9R m l=true := by
  unfold small9R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat9R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 980)
  let bb := 16*(6-bvCount (m &&& 980))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 772)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 212)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_9_0 (m l : CutMask) : hardTest 9 false m l=true := by
  change flat9R m l=true
  unfold flat9R
  apply use9R
  exact checked9R m l
private theorem use9C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small9C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12352)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54272)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked9C (m l : CutMask) : small9C m l=true := by
  unfold small9C bvCount t3
  bv_decide (config := {timeout := 180})
private def flat9C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12352)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54272)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_9_1 (m l : CutMask) : hardTest 9 true m l=true := by
  change flat9C m l=true
  unfold flat9C
  apply use9C
  exact checked9C m l
private theorem use10R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small10R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 981)
  let bb := 16*(7-bvCount (m &&& 981))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 341)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 213)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked10R (m l : CutMask) : small10R m l=true := by
  unfold small10R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat10R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 981)
  let bb := 16*(7-bvCount (m &&& 981))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 341)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 213)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_10_0 (m l : CutMask) : hardTest 10 false m l=true := by
  change flat10R m l=true
  unfold flat10R
  apply use10R
  exact checked10R m l
private theorem use10C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small10C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 682)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54528)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked10C (m l : CutMask) : small10C m l=true := by
  unfold small10C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat10C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 682)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54528)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_10_1 (m l : CutMask) : hardTest 10 true m l=true := by
  change flat10C m l=true
  unfold flat10C
  apply use10C
  exact checked10C m l
private theorem use11R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small11R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 985)
  let bb := 16*(7-bvCount (m &&& 985))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 337)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 200)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 777)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 217)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked11R (m l : CutMask) : small11R m l=true := by
  unfold small11R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat11R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 985)
  let bb := 16*(7-bvCount (m &&& 985))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 337)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 200)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 777)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 217)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_11_0 (m l : CutMask) : hardTest 11 false m l=true := by
  change flat11R m l=true
  unfold flat11R
  apply use11R
  exact checked11R m l
private theorem use11C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small11C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 674)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 50)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12432)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 55552)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked11C (m l : CutMask) : small11C m l=true := by
  unfold small11C bvCount t3 t4 t6
  bv_decide (config := {timeout := 180})
private def flat11C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 674)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 50)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12432)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 55552)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_11_1 (m l : CutMask) : hardTest 11 true m l=true := by
  change flat11C m l=true
  unfold flat11C
  apply use11C
  exact checked11C m l
private theorem use12R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small12R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 988)
  let bb := 16*(7-bvCount (m &&& 988))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 204)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 780)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 220)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked12R (m l : CutMask) : small12R m l=true := by
  unfold small12R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat12R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 988)
  let bb := 16*(7-bvCount (m &&& 988))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 204)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 780)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 220)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_12_0 (m l : CutMask) : hardTest 12 false m l=true := by
  change flat12R m l=true
  unfold flat12R
  apply use12R
  exact checked12R m l
private theorem use12C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small12C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 12480)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 56320)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked12C (m l : CutMask) : small12C m l=true := by
  unfold small12C bvCount t3 t4 t6
  bv_decide (config := {timeout := 180})
private def flat12C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 12480)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 56320)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_12_1 (m l : CutMask) : hardTest 12 true m l=true := by
  change flat12C m l=true
  unfold flat12C
  apply use12C
  exact checked12C m l
private theorem use13R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small13R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63617)
  let bb := 16*(7-bvCount (m &&& 63617))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 20481)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 43136)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 12289)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51328)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 2049)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 129)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 63488)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked13R (m l : CutMask) : small13R m l=true := by
  unfold small13R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat13R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63617)
  let bb := 16*(7-bvCount (m &&& 63617))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 20481)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 43136)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 12289)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51328)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 2049)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 129)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 63488)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_13_0 (m l : CutMask) : hardTest 13 false m l=true := by
  change flat13R m l=true
  unfold flat13R
  apply use13R
  exact checked13R m l
private theorem use13C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small13C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 40962)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21568)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 49156)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 12832)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 32784)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33024)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 248)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked13C (m l : CutMask) : small13C m l=true := by
  unfold small13C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat13C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 40962)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21568)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 49156)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 12832)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 32784)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33024)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 248)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_13_1 (m l : CutMask) : hardTest 13 true m l=true := by
  change flat13C m l=true
  unfold flat13C
  apply use13C
  exact checked13C m l
private theorem use14R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small14R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 1969)
  let bb := 16*(7-bvCount (m &&& 1969))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 1297)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 672)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 817)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 1152)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 1793)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 176)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 177)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 1792)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked14R (m l : CutMask) : small14R m l=true := by
  unfold small14R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat14R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 1969)
  let bb := 16*(7-bvCount (m &&& 1969))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 1297)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 672)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 817)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 1152)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 1793)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 176)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 177)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 1792)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_14_0 (m l : CutMask) : hardTest 14 false m l=true := by
  change flat14R m l=true
  unfold flat14R
  apply use14R
  exact checked14R m l
private theorem use14C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small14C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 2594)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 336)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3268)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 288)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 28688)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 11)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 45312)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 7)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked14C (m l : CutMask) : small14C m l=true := by
  unfold small14C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat14C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 2594)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 336)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3268)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 288)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 28688)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 11)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 45312)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 7)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_14_1 (m l : CutMask) : hardTest 14 true m l=true := by
  change flat14C m l=true
  unfold flat14C
  apply use14C
  exact checked14C m l
private theorem allHard : ∀ t col m l, hardTest t col m l=true := by
  intro t col
  fin_cases t <;> cases col
  · exact hard_0_0
  · exact hard_0_1
  · exact hard_1_0
  · exact hard_1_1
  · exact hard_2_0
  · exact hard_2_1
  · exact hard_3_0
  · exact hard_3_1
  · exact hard_4_0
  · exact hard_4_1
  · exact hard_5_0
  · exact hard_5_1
  · exact hard_6_0
  · exact hard_6_1
  · exact hard_7_0
  · exact hard_7_1
  · exact hard_8_0
  · exact hard_8_1
  · exact hard_9_0
  · exact hard_9_1
  · exact hard_10_0
  · exact hard_10_1
  · exact hard_11_0
  · exact hard_11_1
  · exact hard_12_0
  · exact hard_12_1
  · exact hard_13_0
  · exact hard_13_1
  · exact hard_14_0
  · exact hard_14_1
theorem five_leaf_lower : FiveCost := five_from_tables rootNum allHard
end ParityTree
namespace ParityTree.Elimination
open AndreevFloor

def op (g : Bool) (a b : Bool) := if g then a || b else a && b
def gate (g : Bool) (f k : DMFormula n) := if g then DMFormula.or f k else .and f k
def combine (g : Bool) (a b : Output n) := if g then join a b else meet a b
private theorem spec (g : Bool) (a b : Output n) (y : Word n) :
    value (combine g a b) y=op g (value a y) (value b y) ∧ price (combine g a b)≤price a+price b := by
  cases g <;> first | exact meet_spec a b y | exact join_spec a b y
private theorem gateEval (g : Bool) (f k : DMFormula n) (x : Word n) :
    (gate g f k).eval x=op g (f.eval x) (k.eval x) := by cases g <;> rfl
private theorem gateSize (g : Bool) (f k : DMFormula n) :
    (gate g f k).leaves=f.leaves+k.leaves := by cases g <;> rfl
private theorem swapOp (g a b : Bool) : op g a b=op g b a := by cases g <;> cases a <;> cases b <;> rfl

def occurs (i : Fin n) : DMFormula n → Nat
  | .lit j _ => if j=i then 1 else 0
  | .and a b | .or a b => occurs i a+occurs i b
private theorem occGate (i : Fin n) (g : Bool) (f k : DMFormula n) :
    occurs i (gate g f k)=occurs i f+occurs i k := by cases g <;> rfl
private def rootVar (i : Fin n) : DMFormula n → Nat
  | .lit j _ => if j=i then 1 else 0
  | .and _ _ | .or _ _ => 0
private theorem rootGate (i : Fin n) (g : Bool) (f k : DMFormula n) : rootVar i (gate g f k)=0 := by cases g <;> rfl

def pin (i : Fin n) (b : Bool) (f : DMFormula n) : Output n := substitute (fun j => if j=i then .fixed b else .wire j true) f
private theorem pinGate (i : Fin n) (b g : Bool) (f k : DMFormula n) :
    pin i b (gate g f k)=combine g (pin i b f) (pin i b k) := by cases g <;> rfl
private theorem pinEval (i : Fin n) (b : Bool) (f : DMFormula n) (x : Word n) :
    value (pin i b f) x=f.eval (fun j => if j=i then b else x j) := by
  rw [pin,(substitute_spec _ _ _).1]
  congr 1; funext j; by_cases h:j=i <;> simp [h,atomValue]
private theorem pinActivity (i : Fin n) (b : Bool) (f : DMFormula n) : price (pin i b f)+occurs i f≤f.leaves := by
  induction f with
  | lit j s => by_cases h:j=i <;> simp [pin,substitute,occurs,h,price,DMFormula.leaves]
  | and u v a c =>
    have h := (meet_spec (pin i b u) (pin i b v) (fun _ => false)).2
    change price (meet (pin i b u) (pin i b v))+(occurs i u+occurs i v)≤u.leaves+v.leaves; omega
  | or u v a c =>
    have h := (join_spec (pin i b u) (pin i b v) (fun _ => false)).2
    change price (join (pin i b u) (pin i b v))+(occurs i u+occurs i v)≤u.leaves+v.leaves; omega

/-- Minimality compares to simplified outputs, for which constants have price zero. -/
def minimal (f : DMFormula n) := ∀ t : Output n, (∀ x, value t x=f.eval x) → f.leaves≤price t
private theorem minimalLeft (g : Bool) (f k : DMFormula n) (h : minimal (gate g f k)) : minimal f := by
  intro t e
  have h1 := h (combine g t (.form k)) (fun x => by rw [(spec _ _ _ _).1,e,gateEval];rfl)
  have h2 := (spec g t (.form k) (fun _ => false)).2
  rw [gateSize] at h1; change _≤price t+k.leaves at h2; omega
private theorem minimalSwap (g : Bool) (f k : DMFormula n) (h : minimal (gate g f k)) : minimal (gate g k f) := by
  intro t e
  have h1 := h t (fun x => by rw [e,gateEval,gateEval,swapOp])
  rw [gateSize] at h1 ⊢; omega
private theorem leafSibling (i : Fin n) (s g : Bool) (k : DMFormula n)
    (h : minimal (gate g (.lit i s) k)) : occurs i k=0 := by
  let v : Bool := if s then !g else g
  let C := combine g (.form (.lit i s)) (pin i v k)
  have same (x : Word n) : value C x=(gate g (.lit i s) k).eval x := by
    change value (combine _ _ _) _=_
    rw [(spec _ _ _ _).1,pinEval,gateEval]
    by_cases hit : x i=v
    · have eq : (fun j => if j=i then v else x j)=x := by funext j; split <;> simp_all
      rw [eq];rfl
    · cases s <;> cases g <;> cases hv:x i <;> simp_all [v,op,value,DMFormula.eval]
  have h1 := h C same
  have h2 := (spec g (.form (.lit i s)) (pin i v k) (fun _ => false)).2
  have h3 := pinActivity i v k
  rw [gateSize] at h1
  change 1+k.leaves≤price C at h1
  change price C≤1+price (pin i v k) at h2
  omega
private theorem positive (k : DMFormula n) : 0<k.leaves := by
  induction k with
  | lit => exact Nat.zero_lt_succ 0
  | and u v a b => change 0<u.leaves+v.leaves; omega
  | or u v a b => change 0<u.leaves+v.leaves; omega

private theorem leafCosts (g s : Bool) (i : Fin n) (k : DMFormula n) :
    price (pin i false (gate g (.lit i s) k))+price (pin i true (gate g (.lit i s) k)) ≤ k.leaves := by
  have a := pinActivity i false k
  have b := pinActivity i true k
  have pp (b : Bool) : pin i b (.lit i s)=.fixed (if s then b else !b) := by simp [pin,substitute]
  rw [pinGate,pinGate,pp,pp]
  cases g <;> cases s <;> first
    | change price (pin i false k)+0≤k.leaves; omega
    | change 0+price (pin i true k)≤k.leaves; omega

private def charge (i : Fin n) (f : DMFormula n) := price (pin i false f)+price (pin i true f)+3*occurs i f
private theorem chargeGateSwap (i : Fin n) (g : Bool) (f k : DMFormula n) :
    charge i (gate g f k)=charge i (gate g k f) := by
  have symm (p q : Output n) : price (combine g p q)=price (combine g q p) := by
    cases g <;> cases p with
    | fixed b => cases b <;> cases q with
      | fixed c => cases c <;> rfl
      | form _ => rfl
    | form z => cases q with
      | fixed c => cases c <;> rfl
      | form _ => simp [combine,join,meet,price,DMFormula.leaves,Nat.add_comm]
  unfold charge; rw [pinGate,pinGate,pinGate,pinGate,occGate,occGate]
  rw [symm (pin i false f),symm (pin i true f),Nat.add_comm (occurs i f) (occurs i k)]
private theorem terminalGate (i : Fin n) (g s : Bool) (k : DMFormula n) (h : minimal (gate g (.lit i s) k)) :
    charge i (gate g (.lit i s) k)≤2*(gate g (.lit i s) k).leaves := by
  have a := leafCosts g s i k
  have b := positive k
  have z := leafSibling i s g k h
  unfold charge; rw [occGate,gateSize,z]; simp [occurs,DMFormula.leaves] <;> omega
private theorem rootOne (i : Fin n) (k : DMFormula n) (h : rootVar i k≠0) : ∃ s,k=.lit i s := by
  cases k with
  | and => simp [rootVar] at h
  | or => simp [rootVar] at h
  | lit j s => by_cases e:j=i <;> simp_all [rootVar]
private theorem joinCharges (i : Fin n) (g : Bool) (f k : DMFormula n)
    (a : charge i f≤2*f.leaves+rootVar i f) (b : charge i k≤2*k.leaves+rootVar i k)
    (h : minimal (gate g f k)) : charge i (gate g f k)≤2*(gate g f k).leaves+rootVar i (gate g f k) := by
  rw [rootGate,Nat.add_zero]
  by_cases e : rootVar i f=0
  · by_cases v : rootVar i k=0
    · have v0 := (spec g (pin i false f) (pin i false k) (fun _ => false)).2
      have v1 := (spec g (pin i true f) (pin i true k) (fun _ => false)).2
      unfold charge at *; rw [gateSize,pinGate,pinGate,occGate]; omega
    · obtain ⟨s,rfl⟩ := rootOne i k v
      have z := terminalGate i g s f (minimalSwap _ _ _ h)
      rw [chargeGateSwap,gateSize]; rw [gateSize] at z; omega
  · obtain ⟨s,rfl⟩ := rootOne i f e
    exact terminalGate i g s k h

theorem elimination (i : Fin n) (f : DMFormula n) (h : minimal f) :
    charge i f ≤ 2*f.leaves+rootVar i f := by
  induction f with
  | lit j s => by_cases e:j=i <;> simp [charge,pin,substitute,occurs,rootVar,e,DMFormula.leaves,price]
  | and f k a b => exact joinCharges i false f k (a (minimalLeft false f k h)) (b (minimalLeft false k f (minimalSwap false f k h))) h
  | or f k a b => exact joinCharges i true f k (a (minimalLeft true f k h)) (b (minimalLeft true k f (minimalSwap true f k h))) h
end ParityTree.Elimination
namespace ParityTree.Elimination
open AndreevFloor
private theorem countSum (f : DMFormula n) : (∑ i, occurs i f)=f.leaves := by
  induction f with
  | lit j s => simp [occurs,DMFormula.leaves,eq_comm]
  | and a b x y => simp [occurs,DMFormula.leaves,Finset.sum_add_distrib,x,y]
  | or a b x y => simp [occurs,DMFormula.leaves,Finset.sum_add_distrib,x,y]
private theorem multiplicities (f : DMFormula n) (h : minimal f) (M : Nat) (m2 : 2≤M)
    (hcost : ∀ i : Fin n, ∀ b, M≤price (pin i b f)) (i : Fin n) :
    2*M + 3*occurs i f≤2*f.leaves := by
  have e := elimination i f h
  have a := hcost i false
  have b := hcost i true
  have c := pinActivity i false f
  have root : rootVar i f=0 := by
    cases f with
    | lit j s => simp only [DMFormula.leaves] at c; omega
    | and | or => rfl
  unfold charge at e; rw [root] at e; omega
private theorem countCap (f : DMFormula n) (k : Nat) (h : ∀ i,occurs i f≤k) : f.leaves≤n*k := by
  rw [←countSum]
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa using z

theorem thirty_nine_from_twenty_eight (f : DMFormula 6) (h : minimal f)
    (cuts : ∀ i : Fin 6, ∀ b, 28≤price (pin i b f)) : 39≤f.leaves := by
  by_contra! small
  have r := multiplicities f h 28 (by decide) cuts
  have a := countCap f 6 (fun i => by have q := r i;omega)
  have b := countCap f 5 (fun i => by have q := r i;omega)
  have c := countCap f 2 (fun i => by have q := r i;omega)
  have d := r 0; omega

theorem fifty_two_from_forty (f : DMFormula 7) (h : minimal f)
    (cuts : ∀ i : Fin 7, ∀ b, 40≤price (pin i b f)) : 52≤f.leaves := by
  by_contra! small
  have r := multiplicities f h 40 (by decide) cuts
  have a := countCap f 7 (fun i => by have q := r i;omega)
  have b := countCap f 6 (fun i => by have q := r i;omega)
  have c := countCap f 1 (fun i => by have q := r i;omega)
  have d := r 0; omega
end ParityTree.Elimination

namespace ParityTree
private theorem projectionSix {n : ℕ} (six : ∀ p : Prot (Word 6) (Word 6) (Fin 6), Solves p (KW par) → 40≤p.leaves) (f : AndreevFloor.DMFormula n)
    (whereAt : Fin n → Option (Fin 6)) (fixed : Word n) (sign : Bool)
    (computes : ∀ x : Word 6, f.eval (fillFree whereAt fixed x) =
      if sign then par x else !(par x)) :
    40≤f.leaves := by
  let fallback : Fin 6 := 0
  let sectionF := fillFree whereAt fixed
  let label := fun i : Fin n => (whereAt i).getD fallback
  let F : AndreevFloor.DMFormula n := if sign then f else dual f
  have hc (x : Word 6) : F.eval (sectionF x) = par x := by
    cases hs : sign <;> simp [F,sectionF,dual_eval,computes,hs]
  have cost : F.leaves = f.leaves := by cases hs : sign <;> simp [F,dual_cost,hs]
  let T := remap (dmTree F) sectionF sectionF label
  have result := six T (by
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

namespace ParityTree.Elimination
open AndreevFloor

private def deleted (i j : Fin 7) : Option (Fin 6) :=
  if i=j then none else some ⟨(if j.val < i.val then j.val else j.val-1)%6,Nat.mod_lt _ (by decide)⟩
private theorem cutSign : ∀ (i : Fin 7) (b : Bool) (x : Word 6),
    par (fun j => if j=i then b else fillFree (deleted i) (fun _ => b) x j)=
      if !b then par x else !(par x) := by decide +kernel
private theorem cutLower (six : ∀ p : Prot (Word 6) (Word 6) (Fin 6), Solves p (KW par) → 40 ≤ p.leaves)
    (f : DMFormula 7) (ok : ∀ x,f.eval x=par x) (i : Fin 7) (b : Bool) : 40 ≤ price (pin i b f) := by
  have h (x : Word 6) : value (pin i b f) (fillFree (deleted i) (fun _ => b) x)=
      if !b then par x else !(par x) := by rw [pinEval,ok,cutSign]
  cases z : pin i b f with
  | fixed c =>
    have x := h (fun _ => false)
    have y := h (fun j => decide (j.val=0))
    have t : par (fun _ : Fin 6 => false)=false := by decide +kernel
    have u : par (fun j : Fin 6 => decide (j.val=0))=true := by decide +kernel
    simp only [z,value,t,u] at x y
    cases b <;> simp_all
  | form F =>
    apply projectionSix six F (deleted i) (fun _ => b) (!b)
    simpa only [z,value] using h

/-- If six-bit parity protocols require forty leaves, every seven-bit signed De Morgan
    formula for parity requires fifty-two literal occurrences. -/
theorem seven_from_six (six : ∀ p : Prot (Word 6) (Word 6) (Fin 6), Solves p (KW par) → 40 ≤ p.leaves)
    (f : DMFormula 7) (ok : ∀ x,f.eval x=par x) : 52 ≤ f.leaves := by
  classical
  let feasible (m : Nat) := ∃ F : DMFormula 7, F.leaves=m ∧ ∀ x,F.eval x=par x
  have existsF : ∃ m,feasible m := ⟨_,f,rfl,ok⟩
  obtain ⟨F,sz,ev⟩ := Nat.find_spec existsF
  have smallest : minimal F := by
    intro t eq
    cases t with
    | fixed b =>
      have a:= (eq (fun _ => false)).trans (ev _)
      have c:= (eq (fun j => decide (j.val=0))).trans (ev _)
      have e : par (fun _ : Fin 7 => false)=false := by decide +kernel
      have u : par (fun j : Fin 7 => decide (j.val=0))=true := by decide +kernel
      simp only [value,e,u] at a c
      have contradict : false=true := a.symm.trans c
      cases contradict
    | form g =>
      change F.leaves ≤ g.leaves
      rw [sz]
      exact Nat.find_min' existsF ⟨g,rfl,fun x => (eq x).trans (ev x)⟩
  have tariff := fifty_two_from_forty F smallest (cutLower six F ev)
  have cheaper := smallest (.form f) (fun x => (ok x).trans (ev x).symm)
  exact tariff.trans cheaper
end ParityTree.Elimination

namespace ParityTree
private def walk (p : Prot X Y O) (x : X) (y : Y) : List Bool :=
  match p with
  | .leaf _ => []
  | .alice q a b => q x :: (if q x then walk b x y else walk a x y)
  | .bob q a b => q y :: (if q y then walk b x y else walk a x y)

/-- A transcript defines a rectangle, with a single output throughout. -/
private theorem splice (p : Prot X Y O) (x u : X) (y v : Y)
    (same : walk p x y = walk p u v) :
    walk p x v = walk p x y ∧ p.run x v = p.run x y := by
  induction p with
  | leaf o => exact ⟨rfl,rfl⟩
  | alice q a b ha hb =>
    cases h : q x <;> cases h' : q u <;> simp [walk,h,h'] at same
    · simpa [walk,Prot.run,h] using ha same
    · simpa [walk,Prot.run,h] using hb same
  | bob q a b ha hb =>
    cases h : q y <;> cases h' : q v <;> simp [walk,h,h'] at same
    · simpa [walk,Prot.run,h,h'] using ha same
    · simpa [walk,Prot.run,h,h'] using hb same

private def pathAt {k : ℕ} (p : Prot (Word k) (Word k) (Fin k)) (g : Dir k) (x : Word k) :=
  walk p x (flip x g.1)

private def separates {k : ℕ} (p : Prot (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) (bins : Dir k → List ℕ) := ∀ g, ∀ x ∈ edges A B g,
    ∀ y ∈ edges A B g, pathAt p g x ≠ pathAt p g y → 2 ≤ (bins g).length

private theorem reach_length (L : List ℕ) {a : ℕ} (h : L.sum=a) (ha : 0<a) : 1≤L.length := by
  cases L with
  | nil => simp at h; omega
  | cons _ _ => simp

private theorem merge_separation {T : Type} (E E₀ E₁ : Finset T) (q : T → Bool)
    (f₀ f₁ : T → List Bool) (a b : List ℕ)
    (h₀ : ∀ x ∈ E, q x=false → x∈E₀) (h₁ : ∀ x ∈ E, q x=true → x∈E₁)
    (sa : a.sum=E₀.card) (sb : b.sum=E₁.card)
    (ta : ∀ x∈E₀, ∀ y∈E₀, f₀ x ≠ f₀ y → 2≤a.length)
    (tb : ∀ x∈E₁, ∀ y∈E₁, f₁ x ≠ f₁ y → 2≤b.length)
    (x : T) (hx : x∈E) (y : T) (hy : y∈E)
    (diff : (q x :: (if q x then f₁ x else f₀ x)) ≠
            (q y :: (if q y then f₁ y else f₀ y))) : 2≤(a++b).length := by
  rw [List.length_append]
  cases ex : q x <;> cases ey : q y
  · have := ta x (h₀ x hx ex) y (h₀ y hy ey) (by simpa [ex,ey] using diff)
    omega
  · have := reach_length a sa (Finset.card_pos.mpr ⟨x,h₀ x hx ex⟩)
    have := reach_length b sb (Finset.card_pos.mpr ⟨y,h₁ y hy ey⟩)
    omega
  · have := reach_length a sa (Finset.card_pos.mpr ⟨y,h₀ y hy ey⟩)
    have := reach_length b sb (Finset.card_pos.mpr ⟨x,h₁ x hx ex⟩)
    omega
  · have := tb x (h₁ x hx ex) y (h₁ y hy ey) (by simpa [ex,ey] using diff)
    omega

private theorem separatedBags {k : ℕ} (P : Prot (Word k) (Word k) (Fin k))
    (A B : Finset (Word k)) (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) :
    ∃ bins : Dir k → List ℕ, bagLeaves bins ≤ P.leaves ∧ GA bins ≤ A.card*B.card ∧
      (∀ g, (bins g).sum = (edges A B g).card) ∧ separates P A B bins := by
  classical
  induction P generalizing A B with
  | leaf o =>
    obtain ⟨bins, hl, ha, hs⟩ := leafBags A B o answer
    exact ⟨bins,hl,ha,hs,fun _ _ _ _ _ hn => (hn rfl).elim⟩

  | alice q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => A.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us, ut⟩ := ih₀ (S false) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    obtain ⟨v, vl, va, vs, vt⟩ := ih₁ (S true) (B) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hx).2] using answer x (Finset.mem_filter.mp hx).1 y hy)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ (S false).card*B.card + (S true).card*B.card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.add_mul]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).1
    · intro g x hx y hy hn
      exact merge_separation (edges A B g) _ _ q (pathAt t₀ g) (pathAt t₁ g) (u g) (v g)
        (fun z hz eq => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,eq⟩,(Finset.mem_filter.mp hz).2⟩)
        (fun z hz eq => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,eq⟩,(Finset.mem_filter.mp hz).2⟩)
        (us g) (vs g) (ut g) (vt g) x hx y hy hn

  | bob q t₀ t₁ ih₀ ih₁ =>
    let S := fun c : Bool => B.filter (fun z => q z = c)
    obtain ⟨u, ul, ua, us, ut⟩ := ih₀ (A) (S false) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    obtain ⟨v, vl, va, vs, vt⟩ := ih₁ (A) (S true) (fun x hx y hy => by
      simpa [Prot.run, (Finset.mem_filter.mp hy).2] using answer x hx y (Finset.mem_filter.mp hy).1)
    refine ⟨fun g => u g ++ v g, ?_, ?_, ?_, ?_⟩
    · rw [(mergeBags u v).1]
      exact Nat.add_le_add ul vl
    · rw [(mergeBags u v).2]
      calc
        _ ≤ A.card*(S false).card + A.card*(S true).card := Nat.add_le_add ua va
        _ = _ := by rw [← Nat.mul_add]; dsimp [S]; rw [splitCard]
    · intro g
      rw [List.sum_append, us, vs]
      exact (splitEdges A B g q).2
    · intro g x hx y hy hn
      exact merge_separation (edges A B g) _ _ (fun z => q (flip z g.1)) (pathAt t₀ g) (pathAt t₁ g) (u g) (v g)
        (fun z hz eq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2.2,eq⟩⟩)
        (fun z hz eq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2.2,eq⟩⟩)
        (us g) (vs g) (ut g) (vt g) x hx y hy hn


/-- A pair of forced leaf rectangles overlap if they share both a row and a column. -/
private def incompatible {k : ℕ} (A B : Finset (Word k)) (g h : Dir k) : Prop :=
  g.1 ≠ h.1 ∧ ∃ x u v, x∈edges A B g ∧ x∈edges A B h ∧
    u∈edges A B g ∧ v∈edges A B h ∧ flip u g.1=flip v h.1

private theorem edgeLabel (P : Prot (Word k) (Word k) (Fin k)) (A B : Finset (Word k))
    (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y))
    (g : Dir k) (x : Word k) (hx : x∈edges A B g) : P.run x (flip x g.1)=g.1 := by
  obtain ⟨ha,_,hb⟩ := Finset.mem_filter.mp hx
  by_contra ne
  exact answer x ha _ hb (by simp [flip,ne])

/-- One physical family of edge counts satisfies both the area inequalities and
    the unsplit-class constraints, for every rectangle and every tree. -/
theorem conflict_bags (P : Prot (Word k) (Word k) (Fin k)) (A B : Finset (Word k))
    (answer : ∀ x∈A, ∀ y∈B, x (P.run x y) ≠ y (P.run x y)) :
    ∃ bins : (Fin k × Bool) → List ℕ, (∑ g, (bins g).length) ≤ P.leaves ∧
      (∑ g, ((bins g).map fun e => e^2).sum) ≤ A.card*B.card ∧
      (∀ g, (bins g).sum = (edges A B g).card) ∧
      ∀ g h, incompatible A B g h → 2 ≤ (bins g).length ∨ 2 ≤ (bins h).length := by
  obtain ⟨bins,hl,ha,hs,ht⟩ := separatedBags P A B answer
  refine ⟨bins,hl,ha,hs,?_⟩
  intro g h ⟨ne,x,u,v,xg,xh,ug,vh,eq⟩
  by_contra! short
  have fg : pathAt P g x=pathAt P g u := by
    by_contra diff
    exact (Nat.not_le_of_lt short.1) (ht g x xg u ug diff)
  have fh : pathAt P h x=pathAt P h v := by
    by_contra diff
    exact (Nat.not_le_of_lt short.2) (ht h x xh v vh diff)
  have G := (splice P x u (flip x g.1) (flip u g.1) fg).2
  have H := (splice P x v (flip x h.1) (flip v h.1) fh).2
  rw [edgeLabel P A B answer g x xg,eq] at G
  rw [edgeLabel P A B answer h x xh] at H
  exact ne (G.symm.trans H)

end ParityTree


namespace ParityTree
namespace SixTariff
abbrev Group := Fin 6 × Bool
abbrev Bags := Group → List Nat
def entries (u : Bags) := ∑ g,(u g).sum
def slots (u : Bags) := ∑ g,(u g).length
def squares (u : Bags) := ∑ g,area (u g)
def balanced (u : Bags) := ∑ g, if (u g).sum=8 then 1 else 0

private theorem card12 : (∑ _ : Group, (1:Nat))=12 := by decide +kernel
private theorem simple (s : List Nat) : 11*s.sum  ≤  area s+30*s.length := by
  simpa using areaSupport s 5
private theorem over8 (s : List Nat) (h : 8 ≤  s.sum) : 9*s.sum+24 ≤ area s+32*s.length := by
  cases s with
  | nil => simp at h
  | cons v t =>
    cases t with
    | nil =>
      have line := areaSupport [v] 8
      simp only [List.sum_cons,List.sum_nil,add_zero,List.length_cons,List.length_nil] at line h ⊢
      omega
    | cons w z =>
      have line:=areaSupport (v::w::z) 4
      change 9*(v::w::z).sum+24 ≤ _ at ⊢
      have len : 2 ≤ (v::w::z).length := by simp
      omega

private theorem under8 (s : List Nat) (h : s.sum ≤ 8) : 15*s.sum ≤ area s+32*s.length+24 := by
  cases s with
  | nil => simp [area]
  | cons v t =>
    cases t with
    | nil =>
      simp at h
      simp [area,pow_two]
      interval_cases v <;> decide
    | cons w z =>
      have line:=areaSupport (v::w::z) 4
      have len : 2 ≤ (v::w::z).length := by simp
      omega

private theorem augmented (s : List Nat) : 11*s.sum+8*(if s.sum=8 then 1 else 0) ≤ area s+32*s.length := by
  by_cases h : s.sum=8
  · have H:=over8 s (by omega)
    simp only [h,if_true] at H ⊢
    omega
  · have H:=simple s
    simp only [h,if_false] at H ⊢
    omega

theorem area_budget (u : Bags) (r : Nat) (e : entries u=6*r) (sq : squares u ≤ 32*r) :
    17*r ≤ 15*slots u := by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun (g : Group) _ => simple (u g))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  change 11*entries u ≤ squares u+30*slots u at H
  omega

theorem price18 (u : Bags) (e : entries u=108) (sq : squares u ≤ 576)
    (g8 : ∀ g,8 ≤ (u g).sum) : 22 ≤ slots u := by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun (g : Group) _ => over8 (u g) (g8 g))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  have N : (∑ _ : Group,(24:Nat))=288 := by decide +kernel
  rw [N] at H
  change 9*entries u+288 ≤ squares u+32*slots u at H
  omega

theorem price15 (u : Bags) (e : entries u=90) (sq : squares u ≤ 480)
    (g8 : ∀ g,(u g).sum ≤ 8) : 19 ≤ slots u := by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun (g : Group) _ => under8 (u g) (g8 g))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  have N : (∑ _ : Group,(24:Nat))=288 := by decide +kernel
  rw [N] at H
  change 15*entries u ≤ squares u+32*slots u+288 at H
  omega

theorem price16 (u : Bags) (e : entries u=96) (sq : squares u ≤ 512) (even : 10 ≤ balanced u) :
    20 ≤ slots u := by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun (g : Group) _ => augmented (u g))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at H
  change 11*entries u+8*balanced u ≤ squares u+32*slots u at H
  omega
end SixTariff
end ParityTree
namespace ParityTree.Six
abbrev Mask := BitVec 32
def pop (m : Mask) : Mask :=
  let a := m-((m >>> 1) &&& 1431655765)
  let b := (a &&& 858993459)+((a >>> 2) &&& 858993459)
  let c := (b+(b >>> 4)) &&& 252645135
  let e := c+(c >>> 8)
  (e+(e >>> 16)) &&& 63

def sw0 (r : Mask) : Mask := ((r &&& 1431655765) <<< 1) ||| ((r &&& 2863311530) >>> 1)
def sw1 (r : Mask) : Mask := ((r &&& 858993459) <<< 2) ||| ((r &&& 3435973836) >>> 2)
def sw2 (r : Mask) : Mask := ((r &&& 252645135) <<< 4) ||| ((r &&& 4042322160) >>> 4)
def sw3 (r : Mask) : Mask := ((r &&& 16711935) <<< 8) ||| ((r &&& 4278255360) >>> 8)
def sw4 (r : Mask) : Mask := ((r &&& 65535) <<< 16) ||| ((r &&& 4294901760) >>> 16)

def splitFits (r s : Mask) : Bool :=
  let dual01 := r &&& (sw0 r)
  let dual02 := r &&& (sw1 r)
  let dual03 := r &&& (sw2 r)
  let dual04 := r &&& (sw3 r)
  let dual05 := r &&& (sw4 r)
  let dual12 := r &&& (sw1 (sw0 r))
  let dual13 := r &&& (sw2 (sw0 r))
  let dual14 := r &&& (sw3 (sw0 r))
  let dual15 := r &&& (sw4 (sw0 r))
  let dual23 := r &&& (sw2 (sw1 r))
  let dual24 := r &&& (sw3 (sw1 r))
  let dual25 := r &&& (sw4 (sw1 r))
  let dual34 := r &&& (sw3 (sw2 r))
  let dual35 := r &&& (sw4 (sw2 r))
  let dual45 := r &&& (sw4 (sw3 r))
  (((((((s &&& 5) != 0 || (r &&& 1091834945) == 0 || (dual01 &&& 679641640) == 0) && (((s &&& 9) != 0 || (r &&& 679641640) == 0 || (dual01 &&& 1091834945) == 0) && ((s &&& 6) != 0 || (r &&& 339820820) == 0 || (dual01 &&& 2183669890) == 0))) && ((((s &&& 10) != 0 || (r &&& 2183669890) == 0 || (dual01 &&& 339820820) == 0) && ((s &&& 17) != 0 || (r &&& 554832417) == 0 || (dual02 &&& 1216644168) == 0)) && (((s &&& 33) != 0 || (r &&& 1216644168) == 0 || (dual02 &&& 554832417) == 0) && ((s &&& 18) != 0 || (r &&& 304161042) == 0 || (dual02 &&& 2219329668) == 0)))) && (((((s &&& 34) != 0 || (r &&& 2219329668) == 0 || (dual02 &&& 304161042) == 0) && ((s &&& 65) != 0 || (r &&& 151389705) == 0 || (dual03 &&& 1620086880) == 0)) && (((s &&& 129) != 0 || (r &&& 1620086880) == 0 || (dual03 &&& 151389705) == 0) && ((s &&& 66) != 0 || (r &&& 101255430) == 0 || (dual03 &&& 2422235280) == 0))) && ((((s &&& 130) != 0 || (r &&& 2422235280) == 0 || (dual03 &&& 101255430) == 0) && ((s &&& 257) != 0 || (r &&& 9830505) == 0 || (dual04 &&& 1761646080) == 0)) && (((s &&& 513) != 0 || (r &&& 1761646080) == 0 || (dual04 &&& 9830505) == 0) && ((s &&& 258) != 0 || (r &&& 6881430) == 0 || (dual04 &&& 2516609280) == 0))))) && (((((s &&& 514) != 0 || (r &&& 2516609280) == 0 || (dual04 &&& 6881430) == 0) && (((s &&& 1025) != 0 || (r &&& 38505) == 0 || (dual05 &&& 1771438080) == 0) && ((s &&& 2049) != 0 || (r &&& 1771438080) == 0 || (dual05 &&& 38505) == 0))) && ((((s &&& 1026) != 0 || (r &&& 27030) == 0 || (dual05 &&& 2523463680) == 0) && ((s &&& 2050) != 0 || (r &&& 2523463680) == 0 || (dual05 &&& 27030) == 0)) && (((s &&& 20) != 0 || (r &&& 286331153) == 0 || (dual12 &&& 1145324612) == 0) && ((s &&& 36) != 0 || (r &&& 1145324612) == 0 || (dual12 &&& 286331153) == 0)))) && (((((s &&& 24) != 0 || (r &&& 572662306) == 0 || (dual12 &&& 2290649224) == 0) && ((s &&& 40) != 0 || (r &&& 2290649224) == 0 || (dual12 &&& 572662306) == 0)) && (((s &&& 68) != 0 || (r &&& 84215045) == 0 || (dual13 &&& 1347440720) == 0) && ((s &&& 132) != 0 || (r &&& 1347440720) == 0 || (dual13 &&& 84215045) == 0))) && ((((s &&& 72) != 0 || (r &&& 168430090) == 0 || (dual13 &&& 2694881440) == 0) && ((s &&& 136) != 0 || (r &&& 2694881440) == 0 || (dual13 &&& 168430090) == 0)) && (((s &&& 260) != 0 || (r &&& 5570645) == 0 || (dual14 &&& 1426085120) == 0) && ((s &&& 516) != 0 || (r &&& 1426085120) == 0 || (dual14 &&& 5570645) == 0)))))) && ((((((s &&& 264) != 0 || (r &&& 11141290) == 0 || (dual14 &&& 2852170240) == 0) && (((s &&& 520) != 0 || (r &&& 2852170240) == 0 || (dual14 &&& 11141290) == 0) && ((s &&& 1028) != 0 || (r &&& 21845) == 0 || (dual15 &&& 1431633920) == 0))) && ((((s &&& 2052) != 0 || (r &&& 1431633920) == 0 || (dual15 &&& 21845) == 0) && ((s &&& 1032) != 0 || (r &&& 43690) == 0 || (dual15 &&& 2863267840) == 0)) && (((s &&& 2056) != 0 || (r &&& 2863267840) == 0 || (dual15 &&& 43690) == 0) && ((s &&& 80) != 0 || (r &&& 50529027) == 0 || (dual23 &&& 808464432) == 0)))) && (((((s &&& 144) != 0 || (r &&& 808464432) == 0 || (dual23 &&& 50529027) == 0) && ((s &&& 96) != 0 || (r &&& 202116108) == 0 || (dual23 &&& 3233857728) == 0)) && (((s &&& 160) != 0 || (r &&& 3233857728) == 0 || (dual23 &&& 202116108) == 0) && ((s &&& 272) != 0 || (r &&& 3342387) == 0 || (dual24 &&& 855651072) == 0))) && ((((s &&& 528) != 0 || (r &&& 855651072) == 0 || (dual24 &&& 3342387) == 0) && ((s &&& 288) != 0 || (r &&& 13369548) == 0 || (dual24 &&& 3422604288) == 0)) && (((s &&& 544) != 0 || (r &&& 3422604288) == 0 || (dual24 &&& 13369548) == 0) && ((s &&& 1040) != 0 || (r &&& 13107) == 0 || (dual25 &&& 858980352) == 0))))) && (((((s &&& 2064) != 0 || (r &&& 858980352) == 0 || (dual25 &&& 13107) == 0) && (((s &&& 1056) != 0 || (r &&& 52428) == 0 || (dual25 &&& 3435921408) == 0) && ((s &&& 2080) != 0 || (r &&& 3435921408) == 0 || (dual25 &&& 52428) == 0))) && ((((s &&& 320) != 0 || (r &&& 983055) == 0 || (dual34 &&& 251662080) == 0) && ((s &&& 576) != 0 || (r &&& 251662080) == 0 || (dual34 &&& 983055) == 0)) && (((s &&& 384) != 0 || (r &&& 15728880) == 0 || (dual34 &&& 4026593280) == 0) && ((s &&& 640) != 0 || (r &&& 4026593280) == 0 || (dual34 &&& 15728880) == 0)))) && (((((s &&& 1088) != 0 || (r &&& 3855) == 0 || (dual35 &&& 252641280) == 0) && ((s &&& 2112) != 0 || (r &&& 252641280) == 0 || (dual35 &&& 3855) == 0)) && (((s &&& 1152) != 0 || (r &&& 61680) == 0 || (dual35 &&& 4042260480) == 0) && ((s &&& 2176) != 0 || (r &&& 4042260480) == 0 || (dual35 &&& 61680) == 0))) && ((((s &&& 1280) != 0 || (r &&& 255) == 0 || (dual45 &&& 16711680) == 0) && ((s &&& 2304) != 0 || (r &&& 16711680) == 0 || (dual45 &&& 255) == 0)) && (((s &&& 1536) != 0 || (r &&& 65280) == 0 || (dual45 &&& 4278190080) == 0) && ((s &&& 2560) != 0 || (r &&& 4278190080) == 0 || (dual45 &&& 65280) == 0)))))))

end ParityTree.Six

namespace ParityTree.Six

private abbrev Idx := Fin 32
private def seen (w : Mask) (i : Idx) := w.toNat.testBit i.val
private theorem bitAnd (w z : Mask) (i : Idx) :
    seen (w &&& z) i=(seen w i && seen z i) := by simp [seen,BitVec.toNat_and,Nat.testBit_and]
private theorem someBit (w : Mask) (hw : w≠0) : ∃ i, seen w i=true := by
  by_contra! none
  apply hw
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · simpa [seen] using none (⟨j,hj⟩ : Idx)
  · have pow : 2^32 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.isLt pow)
private theorem setBit (w z : Mask) (i : Idx) (u : seen w i=true) (v : seen z i=true) : w &&& z ≠ 0 := by
  intro e
  have h := bitAnd w z i
  rw [e,u,v] at h
  simp [seen] at h

private def evenAt (i : Idx) : Word 6 := fun j =>
  (#[0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30,33,34,36,39,40,43,45,46,48,51,53,54,57,58,60,63] : Array Nat)[i.val]!.testBit j.val
private def rows (m : Mask) : Finset (Word 6) :=
  ((Finset.univ : Finset Idx).filter (fun i => seen m i=true)).image evenAt
private def cols : Finset (Word 6) := Finset.univ.filter (fun y => par y=true)
private theorem even_spec : ∀ i, par (evenAt i)=false := by decide +kernel
private theorem edge_at (r : Mask) (i : Idx) (g : Dir 6) (hr : seen r i=true)
    (hb : evenAt i g.1=g.2) : evenAt i ∈ edges (rows r) cols g := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩,hb,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [par_flip,even_spec]⟩

private def nbr (d : Nat) (i : Idx) : Idx := ⟨(i.val ^^^ d)%32,Nat.mod_lt _ (by decide)⟩
private def tag (g : Dir 6) : Idx := ⟨2*g.1.val + (if g.2 then 1 else 0),by
  have h:=g.1.isLt; split <;> omega⟩

private theorem permitPair (r s : Mask) (g h : Dir 6) (n : Nat) (sm center corner : Mask)
    (moved : Mask → Mask)
    (act : ∀ a : Idx, seen (moved r) a=seen r (nbr n a))
    (data : g.1≠h.1 ∧ seen sm (tag g)=true ∧ seen sm (tag h)=true ∧
      (∀ i, seen center i=true → evenAt i g.1=g.2 ∧ evenAt i h.1=h.2) ∧
      (∀ i, seen corner i=true → evenAt i g.1=g.2 ∧ evenAt (nbr n i) h.1=h.2 ∧
         flip (evenAt i) g.1=flip (evenAt (nbr n i)) h.1))
    (covers : ∀ a b, incompatible (rows r) cols a b → seen s (tag a)=true ∨ seen s (tag b)=true) :
    ((s &&& sm) != 0 || (r &&& center) == 0 || ((r &&& moved r) &&& corner) == 0)=true := by
  obtain ⟨ne,sg,sh,mid,side⟩ := data
  by_cases hc : r &&& center=0
  · simp [hc]
  by_cases hp : (r &&& moved r) &&& corner=0
  · simp [hp]
  obtain ⟨i,ii⟩ := someBit (r &&& center) hc
  rw [bitAnd,Bool.and_eq_true] at ii
  obtain ⟨j,jj⟩ := someBit _ hp
  rw [bitAnd,bitAnd,Bool.and_eq_true,Bool.and_eq_true,act] at jj
  obtain ⟨ib,ic⟩ := mid i ii.2
  obtain ⟨jb,jc,jy⟩ := side j jj.2
  have bad : incompatible (rows r) cols g h :=
    ⟨ne,evenAt i,evenAt j,evenAt (nbr n j),edge_at r i g ii.1 ib,edge_at r i h ii.1 ic,
      edge_at r j g jj.1.1 jb,edge_at r (nbr n j) h jj.1.2 jc,jy⟩
  rcases covers g h bad with l|l
  · simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact Or.inl (Or.inl (setBit s sm _ l sg))
  · simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact Or.inl (Or.inl (setBit s sm _ l sh))

private theorem perm01 (r : Mask) (i : Idx) : seen (sw0 r) i=seen r (nbr 1 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm02 (r : Mask) (i : Idx) : seen (sw1 r) i=seen r (nbr 2 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm03 (r : Mask) (i : Idx) : seen (sw2 r) i=seen r (nbr 4 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm04 (r : Mask) (i : Idx) : seen (sw3 r) i=seen r (nbr 8 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm05 (r : Mask) (i : Idx) : seen (sw4 r) i=seen r (nbr 16 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm12 (r : Mask) (i : Idx) : seen (sw1 (sw0 r)) i=seen r (nbr 3 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm13 (r : Mask) (i : Idx) : seen (sw2 (sw0 r)) i=seen r (nbr 5 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm14 (r : Mask) (i : Idx) : seen (sw3 (sw0 r)) i=seen r (nbr 9 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm15 (r : Mask) (i : Idx) : seen (sw4 (sw0 r)) i=seen r (nbr 17 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm23 (r : Mask) (i : Idx) : seen (sw2 (sw1 r)) i=seen r (nbr 6 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm24 (r : Mask) (i : Idx) : seen (sw3 (sw1 r)) i=seen r (nbr 10 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm25 (r : Mask) (i : Idx) : seen (sw4 (sw1 r)) i=seen r (nbr 18 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm34 (r : Mask) (i : Idx) : seen (sw3 (sw2 r)) i=seen r (nbr 12 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm35 (r : Mask) (i : Idx) : seen (sw4 (sw2 r)) i=seen r (nbr 20 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
private theorem perm45 (r : Mask) (i : Idx) : seen (sw4 (sw3 r)) i=seen r (nbr 24 i) := by
  fin_cases i <;> unfold seen nbr <;> first | rfl | (simp only [sw0,sw1,sw2,sw3,sw4]; bv_decide)
theorem cover_to_mask (r s : Mask) (c : ∀ a b, incompatible (rows r) cols a b → seen s (tag a)=true ∨ seen s (tag b)=true) : splitFits r s=true := by
  unfold splitFits
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  · exact permitPair r s (0,false) (1,false) 1 5 1091834945 679641640 (fun r => (sw0 r)) (perm01 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (1,true) 1 9 679641640 1091834945 (fun r => (sw0 r)) (perm01 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (1,false) 1 6 339820820 2183669890 (fun r => (sw0 r)) (perm01 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (1,true) 1 10 2183669890 339820820 (fun r => (sw0 r)) (perm01 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (2,false) 2 17 554832417 1216644168 (fun r => (sw1 r)) (perm02 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (2,true) 2 33 1216644168 554832417 (fun r => (sw1 r)) (perm02 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (2,false) 2 18 304161042 2219329668 (fun r => (sw1 r)) (perm02 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (2,true) 2 34 2219329668 304161042 (fun r => (sw1 r)) (perm02 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (3,false) 4 65 151389705 1620086880 (fun r => (sw2 r)) (perm03 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (3,true) 4 129 1620086880 151389705 (fun r => (sw2 r)) (perm03 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (3,false) 4 66 101255430 2422235280 (fun r => (sw2 r)) (perm03 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (3,true) 4 130 2422235280 101255430 (fun r => (sw2 r)) (perm03 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (4,false) 8 257 9830505 1761646080 (fun r => (sw3 r)) (perm04 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (4,true) 8 513 1761646080 9830505 (fun r => (sw3 r)) (perm04 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (4,false) 8 258 6881430 2516609280 (fun r => (sw3 r)) (perm04 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (4,true) 8 514 2516609280 6881430 (fun r => (sw3 r)) (perm04 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (5,false) 16 1025 38505 1771438080 (fun r => (sw4 r)) (perm05 r) (by decide +kernel) c
  · exact permitPair r s (0,false) (5,true) 16 2049 1771438080 38505 (fun r => (sw4 r)) (perm05 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (5,false) 16 1026 27030 2523463680 (fun r => (sw4 r)) (perm05 r) (by decide +kernel) c
  · exact permitPair r s (0,true) (5,true) 16 2050 2523463680 27030 (fun r => (sw4 r)) (perm05 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (2,false) 3 20 286331153 1145324612 (fun r => (sw1 (sw0 r))) (perm12 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (2,true) 3 36 1145324612 286331153 (fun r => (sw1 (sw0 r))) (perm12 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (2,false) 3 24 572662306 2290649224 (fun r => (sw1 (sw0 r))) (perm12 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (2,true) 3 40 2290649224 572662306 (fun r => (sw1 (sw0 r))) (perm12 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (3,false) 5 68 84215045 1347440720 (fun r => (sw2 (sw0 r))) (perm13 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (3,true) 5 132 1347440720 84215045 (fun r => (sw2 (sw0 r))) (perm13 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (3,false) 5 72 168430090 2694881440 (fun r => (sw2 (sw0 r))) (perm13 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (3,true) 5 136 2694881440 168430090 (fun r => (sw2 (sw0 r))) (perm13 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (4,false) 9 260 5570645 1426085120 (fun r => (sw3 (sw0 r))) (perm14 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (4,true) 9 516 1426085120 5570645 (fun r => (sw3 (sw0 r))) (perm14 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (4,false) 9 264 11141290 2852170240 (fun r => (sw3 (sw0 r))) (perm14 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (4,true) 9 520 2852170240 11141290 (fun r => (sw3 (sw0 r))) (perm14 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (5,false) 17 1028 21845 1431633920 (fun r => (sw4 (sw0 r))) (perm15 r) (by decide +kernel) c
  · exact permitPair r s (1,false) (5,true) 17 2052 1431633920 21845 (fun r => (sw4 (sw0 r))) (perm15 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (5,false) 17 1032 43690 2863267840 (fun r => (sw4 (sw0 r))) (perm15 r) (by decide +kernel) c
  · exact permitPair r s (1,true) (5,true) 17 2056 2863267840 43690 (fun r => (sw4 (sw0 r))) (perm15 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (3,false) 6 80 50529027 808464432 (fun r => (sw2 (sw1 r))) (perm23 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (3,true) 6 144 808464432 50529027 (fun r => (sw2 (sw1 r))) (perm23 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (3,false) 6 96 202116108 3233857728 (fun r => (sw2 (sw1 r))) (perm23 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (3,true) 6 160 3233857728 202116108 (fun r => (sw2 (sw1 r))) (perm23 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (4,false) 10 272 3342387 855651072 (fun r => (sw3 (sw1 r))) (perm24 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (4,true) 10 528 855651072 3342387 (fun r => (sw3 (sw1 r))) (perm24 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (4,false) 10 288 13369548 3422604288 (fun r => (sw3 (sw1 r))) (perm24 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (4,true) 10 544 3422604288 13369548 (fun r => (sw3 (sw1 r))) (perm24 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (5,false) 18 1040 13107 858980352 (fun r => (sw4 (sw1 r))) (perm25 r) (by decide +kernel) c
  · exact permitPair r s (2,false) (5,true) 18 2064 858980352 13107 (fun r => (sw4 (sw1 r))) (perm25 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (5,false) 18 1056 52428 3435921408 (fun r => (sw4 (sw1 r))) (perm25 r) (by decide +kernel) c
  · exact permitPair r s (2,true) (5,true) 18 2080 3435921408 52428 (fun r => (sw4 (sw1 r))) (perm25 r) (by decide +kernel) c
  · exact permitPair r s (3,false) (4,false) 12 320 983055 251662080 (fun r => (sw3 (sw2 r))) (perm34 r) (by decide +kernel) c
  · exact permitPair r s (3,false) (4,true) 12 576 251662080 983055 (fun r => (sw3 (sw2 r))) (perm34 r) (by decide +kernel) c
  · exact permitPair r s (3,true) (4,false) 12 384 15728880 4026593280 (fun r => (sw3 (sw2 r))) (perm34 r) (by decide +kernel) c
  · exact permitPair r s (3,true) (4,true) 12 640 4026593280 15728880 (fun r => (sw3 (sw2 r))) (perm34 r) (by decide +kernel) c
  · exact permitPair r s (3,false) (5,false) 20 1088 3855 252641280 (fun r => (sw4 (sw2 r))) (perm35 r) (by decide +kernel) c
  · exact permitPair r s (3,false) (5,true) 20 2112 252641280 3855 (fun r => (sw4 (sw2 r))) (perm35 r) (by decide +kernel) c
  · exact permitPair r s (3,true) (5,false) 20 1152 61680 4042260480 (fun r => (sw4 (sw2 r))) (perm35 r) (by decide +kernel) c
  · exact permitPair r s (3,true) (5,true) 20 2176 4042260480 61680 (fun r => (sw4 (sw2 r))) (perm35 r) (by decide +kernel) c
  · exact permitPair r s (4,false) (5,false) 24 1280 255 16711680 (fun r => (sw4 (sw3 r))) (perm45 r) (by decide +kernel) c
  · exact permitPair r s (4,false) (5,true) 24 2304 16711680 255 (fun r => (sw4 (sw3 r))) (perm45 r) (by decide +kernel) c
  · exact permitPair r s (4,true) (5,false) 24 1536 65280 4278190080 (fun r => (sw4 (sw3 r))) (perm45 r) (by decide +kernel) c
  · exact permitPair r s (4,true) (5,true) 24 2560 4278190080 65280 (fun r => (sw4 (sw3 r))) (perm45 r) (by decide +kernel) c
theorem cap9 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤9) : pop r≤24 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap8 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤8) : pop r≤16 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})

theorem cap3 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤3) : pop r≤8 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap4 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤4) : pop r≤10 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap5 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤5) : pop r≤12 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})

def activeCount (r : Mask) : Mask :=
  (if r &&& 1771476585 = 0 then 0 else 1) + (if r &&& 2523490710 = 0 then 0 else 1) + (if r &&& 1431655765 = 0 then 0 else 1) + (if r &&& 2863311530 = 0 then 0 else 1) + (if r &&& 858993459 = 0 then 0 else 1) + (if r &&& 3435973836 = 0 then 0 else 1) + (if r &&& 252645135 = 0 then 0 else 1) + (if r &&& 4042322160 = 0 then 0 else 1) + (if r &&& 16711935 = 0 then 0 else 1) + (if r &&& 4278255360 = 0 then 0 else 1) + (if r &&& 65535 = 0 then 0 else 1) + (if r &&& 4294901760 = 0 then 0 else 1)


def freq (r : Mask) : Nat → Mask
  | 0 => pop (r &&& 2523490710)
  | 1 => pop (r &&& 2863311530)
  | 2 => pop (r &&& 3435973836)
  | 3 => pop (r &&& 4042322160)
  | 4 => pop (r &&& 4278255360)
  | 5 => pop (r &&& 4294901760)
  | _ => 0


theorem exclude1 (r s : Mask) (w : pop r=1) (h : splitFits r s=true) : 3<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude2 (r s : Mask) (w : pop r=2) (h : splitFits r s=true) : 5<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude3 (r s : Mask) (w : pop r=3) (h : splitFits r s=true) : 6<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude4 (r s : Mask) (w : pop r=4) (h : splitFits r s=true) : 7<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude5 (r s : Mask) (w : pop r=5) (h : splitFits r s=true) : 8<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude6 (r s : Mask) (w : pop r=6) (h : splitFits r s=true) : 9<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude7 (r s : Mask) (w : pop r=7) (h : splitFits r s=true) : 10<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude8 (r s : Mask) (w : pop r=8) (h : splitFits r s=true) : 11<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})

theorem exclude9 (r s : Mask) (w : pop r=9) (h : splitFits r s=true) : 12<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude10 (r s : Mask) (w : pop r=10) (h : splitFits r s=true) : 14<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude11 (r s : Mask) (w : pop r=11) (h : splitFits r s=true) : 15<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude12 (r s : Mask) (w : pop r=12) (h : splitFits r s=true) : 16<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude13 (r s : Mask) (w : pop r=13) (h : splitFits r s=true) : 17<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})

theorem profile14 (r s : Mask) (w : pop r=14) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤18) : (6≤freq r 0 ∧ freq r 0≤8) ∧ (6≤freq r 1 ∧ freq r 1≤8) ∧ (6≤freq r 2 ∧ freq r 2≤8) ∧ (6≤freq r 3 ∧ freq r 3≤8) ∧ (6≤freq r 4 ∧ freq r 4≤8) ∧ (6≤freq r 5 ∧ freq r 5≤8) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

theorem profile15 (r s : Mask) (w : pop r=15) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤18) : (7≤freq r 0 ∧ freq r 0≤8) ∧ (7≤freq r 1 ∧ freq r 1≤8) ∧ (7≤freq r 2 ∧ freq r 2≤8) ∧ (7≤freq r 3 ∧ freq r 3≤8) ∧ (7≤freq r 4 ∧ freq r 4≤8) ∧ (7≤freq r 5 ∧ freq r 5≤8) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

theorem profile16 (r s : Mask) (w : pop r=16) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤19) : 5≤(if freq r 0=8 then (1:Mask) else 0)+(if freq r 1=8 then (1:Mask) else 0)+(if freq r 2=8 then (1:Mask) else 0)+(if freq r 3=8 then (1:Mask) else 0)+(if freq r 4=8 then (1:Mask) else 0)+(if freq r 5=8 then (1:Mask) else 0) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

structure Plausible (r s : Mask) (l : Nat) : Prop where
  fit : splitFits r s=true
  area : 17*(pop r).toNat ≤ 15*l
  base : (activeCount r).toNat+(pop (s &&& 4095)).toNat ≤ l
  fifteen : pop r=15 → ((7 ≤ freq r 0 ∧ freq r 0 ≤ 8) ∧ (7 ≤ freq r 1 ∧ freq r 1 ≤ 8) ∧ (7 ≤ freq r 2 ∧ freq r 2 ≤ 8) ∧ (7 ≤ freq r 3 ∧ freq r 3 ≤ 8) ∧ (7 ≤ freq r 4 ∧ freq r 4 ≤ 8) ∧ (7 ≤ freq r 5 ∧ freq r 5 ≤ 8)) → 19 ≤ l
  sixteen : pop r=16 → (5 ≤ (if freq r 0=8 then (1:Mask) else 0)+(if freq r 1=8 then (1:Mask) else 0)+(if freq r 2=8 then (1:Mask) else 0)+(if freq r 3=8 then (1:Mask) else 0)+(if freq r 4=8 then (1:Mask) else 0)+(if freq r 5=8 then (1:Mask) else 0)) → 20 ≤ l
  eighteen : pop r=18 → ((8 ≤ freq r 0 ∧ freq r 0 ≤ 10) ∧ (8 ≤ freq r 1 ∧ freq r 1 ≤ 10) ∧ (8 ≤ freq r 2 ∧ freq r 2 ≤ 10) ∧ (8 ≤ freq r 3 ∧ freq r 3 ≤ 10) ∧ (8 ≤ freq r 4 ∧ freq r 4 ≤ 10) ∧ (8 ≤ freq r 5 ∧ freq r 5 ≤ 10)) → 22 ≤ l

private theorem farCount (r : Mask) : pop r + pop (~~~r) = 32 := by unfold pop; bv_decide
private theorem rangePop (r : Mask) : pop r ≤ 32 := by unfold pop; bv_decide
private theorem fullActive (r : Mask) (h : 16<pop r) : activeCount r=12 := by
  unfold pop at h; unfold activeCount; bv_decide
private theorem project14 (r : Mask) (p : (6 ≤ freq r 0 ∧ freq r 0 ≤ 8) ∧ (6 ≤ freq r 1 ∧ freq r 1 ≤ 8) ∧ (6 ≤ freq r 2 ∧ freq r 2 ≤ 8) ∧ (6 ≤ freq r 3 ∧ freq r 3 ≤ 8) ∧ (6 ≤ freq r 4 ∧ freq r 4 ≤ 8) ∧ (6 ≤ freq r 5 ∧ freq r 5 ≤ 8)) :
    activeCount r=12 ∧ ((8 ≤ freq (~~~r) 0 ∧ freq (~~~r) 0 ≤ 10) ∧ (8 ≤ freq (~~~r) 1 ∧ freq (~~~r) 1 ≤ 10) ∧ (8 ≤ freq (~~~r) 2 ∧ freq (~~~r) 2 ≤ 10) ∧ (8 ≤ freq (~~~r) 3 ∧ freq (~~~r) 3 ≤ 10) ∧ (8 ≤ freq (~~~r) 4 ∧ freq (~~~r) 4 ≤ 10) ∧ (8 ≤ freq (~~~r) 5 ∧ freq (~~~r) 5 ≤ 10)) := by
  simp only [freq,pop] at p; simp only [activeCount,freq,pop]; bv_decide

private theorem noWrap (r : Mask) : (pop r).toNat+(pop (~~~r)).toNat=32 := by
  have h := congrArg BitVec.toNat (farCount r)
  rw [BitVec.toNat_add] at h
  have a : (pop r).toNat ≤ 32 := rangePop r
  have b : (pop (~~~r)).toNat ≤ 32 := rangePop (~~~r)
  have ht : (pop r).toNat+(pop (~~~r)).toNat<2^32 := by omega
  rw [Nat.mod_eq_of_lt ht] at h
  exact h

private theorem splitMin (r s : Mask) (h : splitFits r s=true) (sz : (pop r).toNat>16) :
    9 ≤ (pop (s &&& 4095)).toNat := by
  by_contra! low
  have b : pop (s &&& 4095) ≤ 8 := show (pop (s &&& 4095)).toNat ≤ 8 by omega
  have u : (pop r).toNat ≤ 16 := cap8 r s h b
  omega

private theorem splitTen (r s : Mask) (h : splitFits r s=true) (sz : (pop r).toNat>24) :
    10 ≤ (pop (s &&& 4095)).toNat := by
  by_contra! low
  have b : pop (s &&& 4095) ≤ 9 := show (pop (s &&& 4095)).toNat ≤ 9 by omega
  have u : (pop r).toNat ≤ 24 := cap9 r s h b
  omega

private theorem affordable (r s : Mask) (l k : Nat) (h : Plausible r s l) (le : l ≤ k) :
    (activeCount r+pop (s &&& 4095)).toNat ≤ k := by
  rw [BitVec.toNat_add]; exact (Nat.mod_le _ _).trans (h.base.trans le)

/-- No pair of first-query subprotocols can meet the 39-leaf budget under these
    exact, independently checked arithmetic and finite-profile conditions. -/
theorem root_budget (r s t : Mask) (u v : Nat) (c : Plausible r s u)
    (d : Plausible (~~~r) t v) (nr : 0<(pop r).toNat) (small : (pop r).toNat ≤ 16)
    (tie : (pop r).toNat=16 → u ≤ v) : 40 ≤ u+v := by
  by_contra! short
  have total := noWrap r
  have areaD := d.area
  by_cases half : (pop r).toNat=16
  · have w : pop r=16 := BitVec.eq_of_toNat_eq half
    have h := tie half
    have price : activeCount r+pop (s &&& 4095) ≤ 19 := affordable r s u 19 c (by omega)
    have ans := c.sixteen w (profile16 r s w c.fit price)
    omega
  have largeSide : 16<(pop (~~~r)).toNat := by omega
  have act : activeCount (~~~r)=12 := fullActive (~~~r) largeSide
  have ba:=d.base
  rw [act] at ba
  change 12+(pop (t &&& 4095)).toNat ≤ v at ba
  have nin:=splitMin _ _ d.fit largeSide
  have sizes : (pop r).toNat=1 ∨ (pop r).toNat=2 ∨ (pop r).toNat=3 ∨ (pop r).toNat=4 ∨ (pop r).toNat=5 ∨ (pop r).toNat=6 ∨ (pop r).toNat=7 ∨ (pop r).toNat=8 ∨ (pop r).toNat=9 ∨ (pop r).toNat=10 ∨ (pop r).toNat=11 ∨ (pop r).toNat=12 ∨ (pop r).toNat=13 ∨ (pop r).toNat=14 ∨ (pop r).toNat=15 := by omega
  rcases sizes with ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne
  · have w : pop r=1 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 3 := affordable r s u 3 c (by omega)
    exact Nat.not_lt_of_ge price (exclude1 r s w c.fit)
  · have w : pop r=2 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 5 := affordable r s u 5 c (by omega)
    exact Nat.not_lt_of_ge price (exclude2 r s w c.fit)
  · have w : pop r=3 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 6 := affordable r s u 6 c (by omega)
    exact Nat.not_lt_of_ge price (exclude3 r s w c.fit)
  · have w : pop r=4 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 7 := affordable r s u 7 c (by omega)
    exact Nat.not_lt_of_ge price (exclude4 r s w c.fit)
  · have w : pop r=5 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 8 := affordable r s u 8 c (by omega)
    exact Nat.not_lt_of_ge price (exclude5 r s w c.fit)
  · have w : pop r=6 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 9 := affordable r s u 9 c (by omega)
    exact Nat.not_lt_of_ge price (exclude6 r s w c.fit)
  · have w : pop r=7 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 10 := affordable r s u 10 c (by omega)
    exact Nat.not_lt_of_ge price (exclude7 r s w c.fit)
  · have w : pop r=8 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 11 := affordable r s u 11 c (by omega)
    exact Nat.not_lt_of_ge price (exclude8 r s w c.fit)
  · have w : pop r=9 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 12 := affordable r s u 12 c (by omega)
    exact Nat.not_lt_of_ge price (exclude9 r s w c.fit)
  · have w : pop r=10 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 14 := affordable r s u 14 c (by omega)
    exact Nat.not_lt_of_ge price (exclude10 r s w c.fit)
  · have w : pop r=11 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 15 := affordable r s u 15 c (by omega)
    exact Nat.not_lt_of_ge price (exclude11 r s w c.fit)
  · have w : pop r=12 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 16 := affordable r s u 16 c (by omega)
    exact Nat.not_lt_of_ge price (exclude12 r s w c.fit)
  · have w : pop r=13 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 17 := affordable r s u 17 c (by omega)
    exact Nat.not_lt_of_ge price (exclude13 r s w c.fit)
  · have w : pop r=14 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 18 := affordable r s u 18 c (by omega)
    obtain ⟨ac,fp⟩ := project14 r (profile14 r s w c.fit price)
    have fw : pop (~~~r)=18 := BitVec.eq_of_toNat_eq (by change (pop (~~~r)).toNat=18; omega)
    have fv:=d.eighteen fw fp
    have ba:=c.base
    rw [ac] at ba
    change 12+(pop (s &&& 4095)).toNat ≤ u at ba
    have cut : pop (s &&& 4095) ≤ 5 := show (pop (s &&& 4095)).toNat ≤ 5 by omega
    have a : (pop r).toNat ≤ 12 := cap5 _ _ c.fit cut
    omega
  · have w : pop r=15 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 18 := affordable r s u 18 c (by omega)
    have ans:=c.fifteen w (profile15 r s w c.fit price)
    omega
private theorem cut_injective : Function.Injective (fun m : Mask => seen m) := by
  intro a b h
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · exact congrFun h ⟨j,hj⟩
  · have le : 2^32≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt le)).symm

private theorem cut_surjective (q : Idx → Bool) : ∃ m : Mask, seen m=q := by
  classical
  let e : (Idx → Bool) ≃ Mask := Fintype.equivOfCardEq (by
    calc
      _ = 4294967296 := by simp [Idx,Fintype.card_pi_const]
      _ = Fintype.card (Fin 4294967296) := by simp
      _ = _ := Fintype.card_congr (Equiv.symm (show Mask ≃ Fin 4294967296 from
        {toFun := fun m => m.toFin, invFun := fun j => ⟨j⟩, left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl})))
  have inj : Function.Injective (fun m : Mask => e (seen m)) :=
    e.injective.comp cut_injective
  obtain ⟨m,h⟩ := (Finite.surjective_of_injective inj) (e q)
  exact ⟨m,e.injective h⟩


private def cutCount (m : Mask) := ((Finset.univ : Finset Idx).filter (fun i => seen m i=true)).card
private theorem count_physical (m : Mask) : (pop m).toNat = cutCount m := by
  let lit (i : Idx) : ℕ := if seen m i then 1 else 0
  have sum : cutCount m = ∑ i : Idx, lit i := by
    simp [cutCount,lit,Finset.sum_boole]
  let indicator (i : Idx) : Mask := if m.getLsbD i.val then 1 else 0
  have encode : BitVec.ofNat 32 (∑ i : Idx, lit i) = ∑ i : Idx, indicator i := by
    change ((∑ i : Idx, lit i : ℕ) : Mask) = _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : seen m i=true <;> simp [lit,indicator,seen,BitVec.getLsbD] at b ⊢ <;> simp [b]
  have popword : pop m = ∑ i : Idx, indicator i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, indicator, pop]
    bv_decide
  have bound : cutCount m < 4294967296 := by
    have b := Finset.card_le_card (Finset.filter_subset (s:=Finset.univ) (fun i : Idx => seen m i=true))
    change cutCount m ≤ _ at b
    have bound : cutCount m≤32 := by simpa [Idx] using b
    omega
  have clean : pop m = BitVec.ofNat 32 (cutCount m) := by rw [sum,encode,popword]
  rw [clean]
  exact Nat.mod_eq_of_lt bound


private theorem inj6 : Function.Injective evenAt := by
  change ∀ i j : Idx, evenAt i=evenAt j → i=j
  decide +kernel
private theorem cardRows (r : Mask) : (rows r).card=(pop r).toNat := by
  rw [count_physical]
  change ((Finset.univ.filter (fun i => seen r i=true)).image evenAt).card=_
  exact Finset.card_image_of_injective _ inj6

private def dirMask (g : Dir 6) : Mask := (#[
1771476585,2523490710,1431655765,2863311530,858993459,3435973836,252645135,4042322160,16711935,4278255360,65535,4294901760 ] : Array Mask)[(tag g).val]!
private theorem dirSpec : ∀ g i, seen (dirMask g) i = decide (evenAt i g.1=g.2) := by decide +kernel
private theorem edgeRows (r : Mask) (g : Dir 6) : edges (rows r) cols g=rows (r &&& dirMask g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,bit,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [bitAnd,dirSpec,(Finset.mem_filter.mp hi).2]
      simp [bit]⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have b := (Finset.mem_filter.mp hi).2
    rw [bitAnd,dirSpec,Bool.and_eq_true] at b
    exact edge_at r i g b.1 (of_decide_eq_true b.2)
private theorem edgeSize (r : Mask) (g : Dir 6) :
    (edges (rows r) cols g).card=(pop (r &&& dirMask g)).toNat := by rw [edgeRows,cardRows]

private theorem direction_total (r : Mask) (j : Fin 6) :
    (edges (rows r) cols (j,false)).card + (edges (rows r) cols (j,true)).card=(pop r).toNat := by
  rw [←cardRows]
  have sub (b : Bool) : edges (rows r) cols (j,b)=(rows r).filter (fun x => x j=b) := by
    ext x
    constructor
    · intro h
      obtain ⟨a,q,_⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨a,q⟩
    · intro h
      obtain ⟨a,q⟩ := Finset.mem_filter.mp h
      obtain ⟨i,v,rfl⟩ := Finset.mem_image.mp a
      exact edge_at r i (j,b) (Finset.mem_filter.mp v).2 q
  rw [sub,sub]
  exact splitCard _ _
private theorem explicitSix (f : Dir 6 → Nat) : (∑ g,f g)=(f (0,false)+f (0,true)+f (1,false)+f (1,true)+f (2,false)+f (2,true)+f (3,false)+f (3,true)+f (4,false)+f (4,true)+f (5,false)+f (5,true)) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fintype.sum_bool]
  first
  | change ((f (0,false)+f (0,true))+((f (1,false)+f (1,true))+((f (2,false)+f (2,true))+((f (3,false)+f (3,true))+((f (4,false)+f (4,true))+(f (5,false)+f (5,true)))))))=_
  | change ((f (0,true)+f (0,false))+((f (1,true)+f (1,false))+((f (2,true)+f (2,false))+((f (3,true)+f (3,false))+((f (4,true)+f (4,false))+(f (5,true)+f (5,false)))))))=_
  omega

private theorem positiveCount (r : Mask) : ∑ g : Dir 6, (if (edges (rows r) cols g).card=0 then 0 else 1) =
    (activeCount r).toNat := by
  simp only [edgeSize]
  rw [explicitSix]
  change ((if (pop (r &&& 1771476585)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 2523490710)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 1431655765)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 2863311530)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 858993459)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 3435973836)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 252645135)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 4042322160)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 16711935)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 4278255360)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 65535)).toNat=0 then (0:Nat) else 1)+(if (pop (r &&& 4294901760)).toNat=0 then (0:Nat) else 1))=_
  have nz (w : Mask) : (pop w).toNat=0 ↔ w=0 := by
    have t : pop w=0 ↔ w=0 := by unfold pop; bv_decide
    constructor
    · intro h; exact t.mp (BitVec.eq_of_toNat_eq h)
    · intro h; rw [t.mpr h]; rfl
  simp only [nz]
  have ibit (w : Mask) : (if w=0 then (0:Mask) else 1).toNat = (if w=0 then (0:Nat) else 1) := by split <;> simp_all
  have ibound (w : Mask) : (if w=0 then (0:Nat) else 1)≤1 := by split <;> decide
  unfold activeCount
  simp only [BitVec.toNat_add,ibit]
  have b0 := ibound (r &&& 1771476585)
  have b1 := ibound (r &&& 2523490710)
  have b2 := ibound (r &&& 1431655765)
  have b3 := ibound (r &&& 2863311530)
  have b4 := ibound (r &&& 858993459)
  have b5 := ibound (r &&& 3435973836)
  have b6 := ibound (r &&& 252645135)
  have b7 := ibound (r &&& 4042322160)
  have b8 := ibound (r &&& 16711935)
  have b9 := ibound (r &&& 4278255360)
  have b10 := ibound (r &&& 65535)
  have b11 := ibound (r &&& 4294901760)
  omega


private theorem freqPos (r : Mask) (j : Fin 6) : (edges (rows r) cols (j,true)).card = (freq r j.val).toNat := by
  rw [edgeSize]
  congr 2
  fin_cases j <;> rfl

private def whichDir (i : Idx) : Dir 6 :=
  (⟨(i.val/2)%6,Nat.mod_lt _ (by decide)⟩,decide (i.val%2=1))
private theorem tagWhich : ∀ g, whichDir (tag g)=g ∧ (tag g).val<12 := by decide +kernel

private theorem pickSplits (u : (Fin 6 × Bool) → List Nat) : ∃ s : Mask,
    (∀ g, seen s (tag g)=decide (2≤(u g).length)) ∧
    (pop (s &&& 4095)).toNat=∑ g : Dir 6, if 2≤(u g).length then 1 else 0 := by
  obtain ⟨s,hs⟩ := cut_surjective (fun i => decide (i.val<12 ∧ 2≤(u (whichDir i)).length))
  refine ⟨s,?_,?_⟩
  · intro g
    have e:=congrFun hs (tag g)
    simpa [(tagWhich g).1,(tagWhich g).2] using e
  · rw [count_physical]
    have low : ∀ j : Idx, seen 4095 j=decide (j.val<12) := by decide +kernel
    have back : ∀ j : Idx, j.val<12 → tag (whichDir j)=j := by decide +kernel
    have sound (i : Idx) : seen (s &&& 4095) i=true ↔ i.val<12 ∧ 2≤(u (whichDir i)).length := by
      rw [bitAnd,congrFun hs i,low i,Bool.and_eq_true]
      simp <;> tauto
    have setEq : Finset.univ.filter (fun (i : Idx) => seen (s &&& 4095) i=true) =
        (Finset.univ.filter (fun (g : Dir 6) => 2≤(u g).length)).image tag := by
      ext i
      constructor
      · intro hi
        obtain ⟨v,q⟩ := (sound i).mp (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨whichDir i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩,back i v⟩
      · intro hi
        obtain ⟨g,gh,rfl⟩ := Finset.mem_image.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sound _).mpr ⟨(tagWhich g).2,?_⟩⟩
        simpa only [(tagWhich g).1] using (Finset.mem_filter.mp gh).2
    have inj : Function.Injective tag := by
      intro g h eq
      simpa only [(tagWhich g).1,(tagWhich h).1] using congrArg whichDir eq
    unfold cutCount
    rw [setEq,Finset.card_image_of_injective _ inj]
    simp [Finset.sum_boole]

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

private abbrev P6 := Prot (Word 6) (Word 6) (Fin 6)
private def works (p : P6) (r : Mask) := ∀ x∈rows r, ∀ y∈cols, x (p.run x y)≠y (p.run x y)
private def full (p : P6) := ∀ x, par x=false → ∀ y, par y=true → x (p.run x y)≠y (p.run x y)
private def transpose6 : P6 → P6
  | .leaf i => .leaf i
  | .alice q l r => .bob (fun x => q (flip x 0)) (transpose6 l) (transpose6 r)
  | .bob q l r => .alice (fun x => q (flip x 0)) (transpose6 l) (transpose6 r)
private theorem trLeaves (p : P6) : (transpose6 p).leaves=p.leaves := by
  induction p <;> simp_all [transpose6,Prot.leaves]
private theorem trRun (p : P6) (x y : Word 6) : (transpose6 p).run x y=p.run (flip y 0) (flip x 0) := by
  induction p with
  | leaf i => rfl
  | alice q l r hl hr => cases b:q (flip y 0) <;> simp [transpose6,Prot.run,b,hl,hr]
  | bob q l r hl hr => cases b:q (flip x 0) <;> simp [transpose6,Prot.run,b,hl,hr]
private theorem trFull (p : P6) (h : full p) : full (transpose6 p) := by
  intro x px y py
  rw [trRun]
  have neq:=h (flip y 0) (by simp [par_flip,py]) (flip x 0) (by simp [par_flip,px])
  intro eq
  apply neq
  by_cases b : p.run (flip y 0) (flip x 0)=0 <;> simp [flip,b] at eq ⊢ <;> simp [eq]
private theorem positiveLeaves (p : P6) : 0<p.leaves := by
  induction p <;> simp_all [Prot.leaves] <;> omega
private theorem allEven : ∀ x : Word 6, par x=false → ∃ i,evenAt i=x := by decide +kernel
private theorem otherLeaf : ∀ j : Fin 6, ∃ x y : Word 6, par x=false ∧ par y=true ∧ x j=y j := by decide +kernel
private theorem rows_member {r : Mask} {i : Idx} (h : seen r i=true) : evenAt i∈rows r :=
  Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩,rfl⟩
private theorem nonempty_pop {r : Mask} (i : Idx) (h : seen r i=true) : 0<(pop r).toNat := by
  rw [←cardRows]; exact Finset.card_pos.mpr ⟨_,rows_member h⟩

private theorem leftRoot (q : Word 6 → Bool) (a b : P6) (ok : full (.alice q a b))
    (ha : full a → 40≤a.leaves) (hb : full b → 40≤b.leaves)
    (cut : ∀ (r : Mask) (l t : P6), 0<(pop r).toNat → 0<(pop (~~~r)).toNat →
             works l r → works t (~~~r) → 40≤l.leaves+t.leaves) :
    40≤a.leaves+b.leaves := by
  obtain ⟨r,hr⟩ := cut_surjective (fun i => q (evenAt i))
  have nc (i : Idx) : seen (~~~r) i= !(q (evenAt i)) := by
    have h : seen (~~~r) i= !(seen r i) := by
      change (~~~r).getLsbD i.val= !(r.getLsbD i.val)
      simp [i.isLt]
    rw [h,congrFun hr i]
  by_cases e₁ : ∃ i,q (evenAt i)=true
  · by_cases e₀ : ∃ i,q (evenAt i)=false
    · obtain ⟨i,hi⟩:=e₁
      obtain ⟨j,hj⟩:=e₀
      have l : works b r := by
        intro x hx y hy
        obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
        have qp : q (evenAt z)=true := (congrFun hr z).symm.trans (Finset.mem_filter.mp hz).2
        simpa [Prot.run,qp] using ok (evenAt z) (even_spec z) y (Finset.mem_filter.mp hy).2
      have t : works a (~~~r) := by
        intro x hx y hy
        obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
        have nh := (Finset.mem_filter.mp hz).2
        rw [nc] at nh
        have qp : q (evenAt z)=false := by cases h:q (evenAt z) <;> simp_all
        simpa [Prot.run,qp] using ok (evenAt z) (even_spec z) y (Finset.mem_filter.mp hy).2
      have f:=cut r b a (nonempty_pop i ((congrFun hr i).trans hi))
        (nonempty_pop j (by simp [nc,hj])) l t
      omega
    · have f : full b := by
        intro x hx y hy
        obtain ⟨i,rfl⟩:=allEven x hx
        have qp : q (evenAt i)=true := by
          cases he:q (evenAt i)
          · exact (e₀ ⟨i,he⟩).elim
          · rfl
        simpa [Prot.run,qp] using ok (evenAt i) hx y hy
      have := hb f
      omega
  · have f : full a := by
      intro x hx y hy
      obtain ⟨i,rfl⟩ := allEven x hx
      have qp : q (evenAt i)=false := by
        cases he:q (evenAt i)
        · rfl
        · exact (e₁ ⟨i,he⟩).elim
      simpa [Prot.run,qp] using ok (evenAt i) hx y hy
    have := ha f
    omega

theorem physical_root (cut : ∀ (r : Mask) (l t : P6), 0<(pop r).toNat → 0<(pop (~~~r)).toNat →
             works l r → works t (~~~r) → 40≤l.leaves+t.leaves)
    (p : P6) (valid : Solves p (KW par)) : 40≤p.leaves := by
  have core (t : P6) : full t → 40≤t.leaves := by
    induction t using (measure (fun u : P6 => u.leaves)).wf.induction with
    | h t ih =>
      intro good
      cases t with
      | leaf j =>
        obtain ⟨x,y,px,py,eq⟩ := otherLeaf j
        exact (good x px y py eq).elim
      | alice q a b =>
        have u:=positiveLeaves a
        have v:=positiveLeaves b
        exact leftRoot q a b good
          (ih a (show a.leaves<a.leaves+b.leaves by omega))
          (ih b (show b.leaves<a.leaves+b.leaves by omega)) cut
      | bob q a b =>
        have u:=positiveLeaves a
        have v:=positiveLeaves b
        have f:=leftRoot (fun x => q (flip x 0)) (transpose6 a) (transpose6 b)
          (trFull (.bob q a b) good)
          (ih (transpose6 a) (show (transpose6 a).leaves<a.leaves+b.leaves by rw [trLeaves]; omega))
          (ih (transpose6 b) (show (transpose6 b).leaves<a.leaves+b.leaves by rw [trLeaves]; omega)) cut
        simpa [trLeaves,Prot.leaves] using f
  let F := fun x : Word 6 => flip x 0
  let rep := remap p F F id
  have ok : full rep := by
    intro x px y py
    have xt : par (F x)=true := by simp [F,par_flip,px]
    have yf : par (F y)=false := by simp [F,par_flip,py]
    have ne : F x≠F y := by intro z; rw [z,yf] at xt; contradiction
    have witness : ∃ i,F x i≠F y i := by by_contra! h; exact ne (funext h)
    obtain ⟨i,hi⟩:=witness
    have ans := (valid (F x) (F y) ⟨i,xt,yf,hi⟩).2.2
    change x ((remap p F F id).run x y)≠y ((remap p F F id).run x y)
    rw [remap_run]
    change x (p.run (F x) (F y))≠y (p.run (F x) (F y))
    intro e
    apply ans
    by_cases b : p.run (F x) (F y)=0 <;> simp [F,flip,b] at e ⊢ <;> simp [e]
  simpa [rep,remap_cost] using core rep ok

private theorem physical_profile (p : P6) (r : Mask) (correct : works p r) :
    ∃ s, Plausible r s p.leaves := by
  obtain ⟨u,ul,ua,us,uc⟩:=conflict_bags p (rows r) cols correct
  obtain ⟨s,ss,ns⟩:=pickSplits u
  have fit : splitFits r s=true := cover_to_mask r s (by
    intro i j conflict
    rcases uc i j conflict with a|b
    · left; rw [ss]; exact decide_eq_true a
    · right; rw [ss]; exact decide_eq_true b)
  have sq : SixTariff.squares u  ≤  32*(pop r).toNat := by
    have ns : cols.card=32 := by decide +kernel
    rw [cardRows,ns,Nat.mul_comm] at ua
    exact ua
  have ent : SixTariff.entries u=6*(pop r).toNat := by
    unfold SixTariff.entries
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _ : Fin 6, (pop r).toNat := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fintype.sum_bool,us]
        first | exact direction_total r j | simpa only [Nat.add_comm] using direction_total r j
      _ = _ := by simp
  have L : SixTariff.slots u ≤ p.leaves := ul
  have bound : (activeCount r).toNat+(pop (s &&& 4095)).toNat  ≤  p.leaves := by
    rw [←positiveCount,ns,←Finset.sum_add_distrib]
    apply le_trans _ ul
    apply Finset.sum_le_sum
    intro g _
    rw [←us]
    by_cases z : (u g).sum=0
    · by_cases big : 2 ≤ (u g).length <;> simp only [z,big,if_true,if_false,zero_add] <;> omega
    · have pos : 0<(u g).length := by
        by_contra! n
        have e:(u g).length=0:=by omega
        have nil : u g=[] := List.length_eq_zero_iff.mp e
        simp [nil] at z
      by_cases big : 2 ≤ (u g).length <;> simp only [z,big,if_true,if_false] <;> omega
  have counts (j : Fin 6) : (u (j,true)).sum=(freq r j.val).toNat :=
    (us _).trans (freqPos r j)
  have pair (j : Fin 6) : (u (j,false)).sum+(u (j,true)).sum=(pop r).toNat := by
    simp only [us]; exact direction_total r j
  refine ⟨s,fit,?_,bound,?_,?_,?_⟩
  · have T:=SixTariff.area_budget u (pop r).toNat ent sq
    omega
  · intro size bands
    have sz:(pop r).toNat=15 := by rw [size]; rfl
    have freqBound (j : Fin 6) : 7 ≤ (freq r j.val).toNat ∧ (freq r j.val).toNat ≤ 8 := by
      obtain ⟨b0,b1,b2,b3,b4,b5⟩:=bands
      fin_cases j <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5
    apply le_trans (SixTariff.price15 u (by omega) (by omega) _) L
    rintro ⟨j,b⟩
    have t:=freqBound j
    have h:=pair j
    rw [counts] at h
    cases b with
    | false => omega
    | true => rw [counts]; exact t.2
  · intro size many
    have sz:(pop r).toNat=16 := by rw [size]; rfl
    apply le_trans (SixTariff.price16 u (by omega) (by omega) _) L
    have dual (j : Fin 6) : ((u (j,false)).sum=8) ↔ freq r j.val=8 := by
      have h:=pair j
      rw [counts] at h
      constructor
      · intro z; apply BitVec.eq_of_toNat_eq; change (freq r j.val).toNat=8; omega
      · intro z; rw [z] at h; change (u (j,false)).sum+8=_ at h; omega
    have pos (j : Fin 6) : ((u (j,true)).sum=8) ↔ freq r j.val=8 := by
      rw [counts]
      constructor
      · intro e; apply BitVec.eq_of_toNat_eq; exact e
      · intro e; rw [e]; rfl
    have eql : SixTariff.balanced u=2*(∑ j : Fin 6,if freq r j.val=8 then 1 else 0) := by
      unfold SixTariff.balanced
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fintype.sum_bool,dual,pos]
      omega
    rw [eql]
    have count : 5 ≤ (∑ j : Fin 6,if freq r j.val=8 then (1:Nat) else 0) := by
      let a (i : Nat) : Bool := decide (freq r i=8)
      have transfer : ∀ a0 a1 a2 a3 a4 a5 : Bool,
        (5:Mask) ≤ (if a0 then 1 else 0)+(if a1 then 1 else 0)+(if a2 then 1 else 0)+
          (if a3 then 1 else 0)+(if a4 then 1 else 0)+(if a5 then 1 else 0) →
        5 ≤ (if a0 then (1:Nat) else 0)+((if a1 then 1 else 0)+((if a2 then 1 else 0)+
          ((if a3 then 1 else 0)+((if a4 then 1 else 0)+(if a5 then 1 else 0))))) := by decide +kernel
      have result:=transfer (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      simp only [a,decide_eq_true_eq] at result
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      exact result many
    omega
  · intro size bands
    have sz:(pop r).toNat=18 := by rw [size]; rfl
    have freqBound (j : Fin 6) : 8 ≤ (freq r j.val).toNat ∧ (freq r j.val).toNat ≤ 10 := by
      obtain ⟨b0,b1,b2,b3,b4,b5⟩:=bands
      fin_cases j <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5
    apply le_trans (SixTariff.price18 u (by omega) (by omega) _) L
    rintro ⟨j,b⟩
    have t:=freqBound j
    have h:=pair j
    rw [counts] at h
    cases b with
    | false => omega
    | true => rw [counts]; exact t.1

/-- Every deterministic parity KW protocol with arbitrary binary queries on six input bits
    has at least forty leaves. -/
theorem exact_six_lower (p : P6) (correct : Solves p (KW par)) : 40 ≤ p.leaves := by
  apply physical_root _ p correct
  intro r a b pa pb va vb
  obtain ⟨s,sa⟩:=physical_profile a r va
  obtain ⟨t,tb⟩:=physical_profile b (~~~r) vb
  have total:=noWrap r
  by_cases side : (pop r).toNat<(pop (~~~r)).toNat ∨ ((pop r).toNat=(pop (~~~r)).toNat ∧ a.leaves ≤ b.leaves)
  · apply root_budget r s t a.leaves b.leaves sa tb pa (by omega)
    omega
  · have back : Plausible (~~~(~~~r)) s a.leaves := by simpa using sa
    have ans:=root_budget (~~~r) t s b.leaves a.leaves tb back pb (by omega) (by omega)
    omega
end ParityTree.Six

namespace ParityTree
open AndreevFloor

/-- Reconstruct a formula for a rectangle of positive and negative inputs from
    its binary protocol. Empty sets may be represented by constants of cost zero. -/
theorem tree_formula (p : Prot (Word n) (Word n) (Fin n)) (A B : Finset (Word n))
    (ok : ∀ x∈A, ∀ y∈B, x (p.run x y)≠y (p.run x y)) :
    ∃ t : Output n, price t ≤ p.leaves ∧ (∀ x∈A,value t x=true) ∧ ∀ y∈B,value t y=false := by
  classical
  induction p generalizing A B with
  | leaf i =>
    by_cases emptyA : A=∅
    · exact ⟨.fixed false,Nat.zero_le _,by simp [emptyA],fun _ _ => rfl⟩
    by_cases emptyB : B=∅
    · exact ⟨.fixed true,Nat.zero_le _,fun _ _ => rfl,by simp [emptyB]⟩
    obtain ⟨a,aa⟩ := Finset.nonempty_iff_ne_empty.mpr emptyA
    obtain ⟨b,bb⟩ := Finset.nonempty_iff_ne_empty.mpr emptyB
    have ab : a i≠b i := ok a aa b bb
    refine ⟨.form (.lit i (a i)),le_rfl,?_,?_⟩
    · intro x xx
      have e : x i≠b i := ok x xx b bb
      cases h:a i <;> cases k:b i <;> cases z:x i <;> simp_all [value,DMFormula.eval]
    · intro y yy
      have e : a i≠y i := ok a aa y yy
      cases h:a i <;> cases k:y i <;> simp_all [value,DMFormula.eval]
  | alice q a b ha hb =>
    let S := fun c:Bool => A.filter (fun x => q x=c)
    obtain ⟨t,ht,ta,tb⟩ := ha (S false) B (fun x hx y hy => by
      simpa [Prot.run,(Finset.mem_filter.mp hx).2] using ok x (Finset.mem_filter.mp hx).1 y hy)
    obtain ⟨v,hv,va,vb⟩ := hb (S true) B (fun x hx y hy => by
      simpa [Prot.run,(Finset.mem_filter.mp hx).2] using ok x (Finset.mem_filter.mp hx).1 y hy)
    refine ⟨join t v,((join_spec t v (fun _ => false)).2.trans (Nat.add_le_add ht hv)),?_,?_⟩
    · intro x hx
      rw [(join_spec t v x).1]
      cases h:q x
      · simp [ta x (Finset.mem_filter.mpr ⟨hx,h⟩)]
      · simp [va x (Finset.mem_filter.mpr ⟨hx,h⟩)]
    · intro y hy
      simp [(join_spec t v y).1,tb y hy,vb y hy]
  | bob q a b ha hb =>
    let S := fun c:Bool => B.filter (fun y => q y=c)
    obtain ⟨t,ht,ta,tb⟩ := ha A (S false) (fun x hx y hy => by
      simpa [Prot.run,(Finset.mem_filter.mp hy).2] using ok x hx y (Finset.mem_filter.mp hy).1)
    obtain ⟨v,hv,va,vb⟩ := hb A (S true) (fun x hx y hy => by
      simpa [Prot.run,(Finset.mem_filter.mp hy).2] using ok x hx y (Finset.mem_filter.mp hy).1)
    refine ⟨meet t v,((meet_spec t v (fun _ => false)).2.trans (Nat.add_le_add ht hv)),?_,?_⟩
    · intro x hx
      simp [(meet_spec t v x).1,ta x hx,va x hx]
    · intro y hy
      rw [(meet_spec t v y).1]
      cases h:q y
      · simp [tb y (Finset.mem_filter.mpr ⟨hy,h⟩)]
      · simp [vb y (Finset.mem_filter.mpr ⟨hy,h⟩)]

theorem parity_tree_formula (p : Prot (Word n) (Word n) (Fin n)) (ok : Solves p (KW par)) (nn : 0<n) :
    ∃ f : DMFormula n, f.leaves ≤ p.leaves ∧ ∀ x,f.eval x=par x := by
  let A := (Finset.univ : Finset (Word n)).filter (fun x => par x=true)
  let B := (Finset.univ : Finset (Word n)).filter (fun x => par x=false)
  obtain ⟨t,c,y,z⟩:=tree_formula p A B (by
    intro x hx v hv
    have px:par x=true:=(Finset.mem_filter.mp hx).2
    have pv:par v=false:=(Finset.mem_filter.mp hv).2
    have ne:x≠v := by intro eq;rw [eq,pv] at px;contradiction
    have d : ∃ i,x i≠v i := by by_contra! h;exact ne (funext h)
    obtain ⟨i,hi⟩:=d
    exact (ok x v ⟨i,px,pv,hi⟩).2.2)
  have ev (x:Word n) : value t x=par x := by
    cases h:par x
    · exact z x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact y x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  cases t with
  | form f => exact ⟨f,c,ev⟩
  | fixed b =>
    let x : Word n := fun _ => false
    let i : Fin n := ⟨0,nn⟩
    have s:=ev x
    have q:=ev (flip x i)
    simp only [value,par_flip] at s q
    cases h:par x <;> simp_all
end ParityTree

namespace ParityTree
theorem sevenProtocolLower (p : Prot (Word 7) (Word 7) (Fin 7)) (h : Solves p (KW par)) :
    52 ≤ p.leaves := by
  obtain ⟨f,c,e⟩:=parity_tree_formula p h (by decide)
  exact (Elimination.seven_from_six Six.exact_six_lower f e).trans c
end ParityTree

namespace ParityTree
def cubeDegree (A : Finset (Word n)) (y : Word n) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => flip y i ∈A)).card

private theorem degree_split (A : Finset (Word n)) (q : Word n → Bool) (y : Word n) :
    cubeDegree (A.filter (fun x => q x=false)) y+cubeDegree (A.filter (fun x => q x=true)) y=cubeDegree A y := by
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => flip y i∈A)
  have sh (b : Bool) : cubeDegree (A.filter (fun x => q x=b)) y=(S.filter (fun i => q (flip y i)=b)).card := by
    unfold cubeDegree
    congr 1;ext i;simp [S,and_assoc]
  rw [sh,sh]
  exact splitCard S (fun i => q (flip y i))

private theorem weighted_add (a b u v : Nat) :
    a*b*(u+v)^2 ≤ (a+b)*(b*u^2+a*v^2) := by
  zify
  nlinarith only [sq_nonneg ((b:ℤ)*u-(a:ℤ)*v)]

/-- Against an arbitrary promised rectangle, the second moment of the
    right-side sensitive degrees is bounded by left size times physical leaves. -/
theorem degree_energy (p : Prot (Word n) (Word n) (Fin n)) (A B : Finset (Word n))
    (valid : ∀ x∈A,∀ y∈B,x (p.run x y) ≠ y (p.run x y)) :
    (∑ y∈B,(cubeDegree A y)^2) ≤ A.card*p.leaves := by
  classical
  induction p generalizing A B with
  | leaf o =>
    have term (y : Word n) (mem : y∈B) : (cubeDegree A y)^2 ≤ if flip y o∈A then 1 else 0 := by
      let S := Finset.univ.filter (fun i : Fin n => flip y i∈A)
      have only (i : Fin n) (h : i∈S) : i=o := by
        by_contra ne
        have bad:=valid (flip y i) (Finset.mem_filter.mp h).2 y mem
        change flip y i o≠y o at bad
        exact bad (by simp [flip,Ne.symm ne])
      by_cases belongs : flip y o∈A
      · have sub : S⊆{o} := fun i hi => Finset.mem_singleton.mpr (only i hi)
        have z:=Finset.card_le_card sub
        change S.card^2≤_ 
        rw [if_pos belongs]
        simp only [Finset.card_singleton] at z
        interval_cases S.card <;> decide
      · have no : S=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨i,hi⟩ => belongs
            (only i hi ▸ (Finset.mem_filter.mp hi).2))
        change S.card^2≤_;rw [no];simp
    have bound:=Finset.sum_le_sum term
    rw [Finset.sum_boole] at bound
    have route : (B.filter (fun y => flip y o∈A)).card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun y => flip y o) (fun y h => (Finset.mem_filter.mp h).2)
        (fun y _ z _ eq => by simpa only [flip_twice] using congrArg (fun w => flip w o) eq)
    simpa [Prot.leaves] using bound.trans route
  | bob q p t hp ht =>
    let C (b : Bool) := B.filter (fun y => q y=b)
    have hl:=hp A (C false) (by
      intro x ax y byy; obtain ⟨by',ans⟩:=Finset.mem_filter.mp byy
      simpa [Prot.run,ans] using valid x ax y by')
    have hr:=ht A (C true) (by
      intro x ax y byy; obtain ⟨by',ans⟩:=Finset.mem_filter.mp byy
      simpa [Prot.run,ans] using valid x ax y by')
    have both:=Nat.add_le_add hl hr
    have split : B=C false ∪ C true := by ext y;cases eq:q y <;> simp [C,eq]
    have dis : Disjoint (C false) (C true) := by
      apply Finset.disjoint_left.mpr;intro y ha hb
      have l:=(Finset.mem_filter.mp ha).2;have r:=(Finset.mem_filter.mp hb).2
      simp_all
    rw [split,Finset.sum_union dis]
    simpa only [Prot.leaves,Nat.mul_add] using both
  | alice q p t hp ht =>
    let C (b : Bool) := A.filter (fun x => q x=b)
    have hl:=hp (C false) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have hr:=ht (C true) B (by
      intro x ax y byy; obtain ⟨ax',ans⟩:=Finset.mem_filter.mp ax
      simpa [Prot.run,ans] using valid x ax' y byy)
    have count: (C false).card+(C true).card=A.card := splitCard A q
    change _ ≤ A.card*(p.leaves+t.leaves)
    have empty (z : Bool) (h : (C z).card=0) (y : Word n) : cubeDegree (C z) y=0 := by
      have none:=Finset.card_eq_zero.mp h;simp [none,cubeDegree]
    by_cases l : (C false).card=0
    · have e (y : Word n) : cubeDegree A y=cubeDegree (C true) y := by
        simpa [C,empty false l y] using (degree_split A q y).symm
      simp_rw [e];rw [l,zero_add] at count
      exact hr.trans (Nat.mul_le_mul (by omega) (by omega))
    by_cases r : (C true).card=0
    · have e (y : Word n) : cubeDegree A y=cubeDegree (C false) y := by
        simpa [C,empty true r y] using (degree_split A q y).symm
      simp_rw [e];rw [r,add_zero] at count
      exact hl.trans (Nat.mul_le_mul (by omega) (by omega))
    let a:=(C false).card
    let b:=(C true).card
    have item (y : Word n) : a*b*(cubeDegree A y)^2 ≤ (a+b)*
        (b*(cubeDegree (C false) y)^2+a*(cubeDegree (C true) y)^2) := by
      rw [←degree_split A q y];exact weighted_add _ _ _ _
    have total:=Finset.sum_le_sum (s:=B) (fun y _ => item y)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib] at total
    have combined:=(Nat.mul_le_mul_left (a+b) (Nat.add_le_add (Nat.mul_le_mul_left b hl) (Nat.mul_le_mul_left a hr)))
    have end' : (a+b)*(b*((C false).card*p.leaves)+a*((C true).card*t.leaves)) =
        a*b*(A.card*(p.leaves+t.leaves)) := by rw [←count];dsimp only [a,b];ring
    rw [end'] at combined
    have positive : 0<a*b := Nat.mul_pos (Nat.pos_of_ne_zero l) (Nat.pos_of_ne_zero r)
    exact Nat.le_of_mul_le_mul_left (total.trans combined) positive
end ParityTree



namespace ParityTree.NinePrice
structure Rate where
  a : Nat
  b : Nat
  ta : Nat
  tb : Nat
  c : Nat
deriving Inhabited
def rate : Nat → Nat → Rate
  | 2, 2 => ⟨1,0,81,0,0⟩
  | 4, 3 => ⟨1,0,160,0,0⟩
  | 5, 3 => ⟨1,0,81,0,0⟩
  | 6, 3 => ⟨1,0,100,0,0⟩
  | 7, 4 => ⟨1,0,128,0,0⟩
  | 8, 4 => ⟨1,0,128,0,0⟩
  | 9, 4 => ⟨1,0,160,0,0⟩
  | 10, 5 => ⟨1,0,196,0,0⟩
  | 11, 5 => ⟨1,0,196,0,0⟩
  | 12, 5 => ⟨1,0,196,0,0⟩
  | 13, 6 => ⟨1,0,225,0,0⟩
  | 14, 6 => ⟨1,0,256,0,0⟩
  | 15, 6 => ⟨1,0,256,0,0⟩
  | 16, 6 => ⟨1,0,256,0,0⟩
  | 16, 7 => ⟨1,0,289,0,0⟩
  | 17, 7 => ⟨1,0,289,0,0⟩
  | 18, 7 => ⟨1,0,289,0,0⟩
  | 20, 8 => ⟨1,0,361,0,0⟩
  | 21, 8 => ⟨1,0,361,0,0⟩
  | 22, 8 => ⟨1,0,361,0,0⟩
  | 23, 9 => ⟨1,0,400,0,0⟩
  | 24, 9 => ⟨1,0,400,0,0⟩
  | 25, 9 => ⟨1,0,400,0,0⟩
  | 26, 10 => ⟨1,0,484,0,0⟩
  | 27, 10 => ⟨1,0,484,0,0⟩
  | 28, 10 => ⟨1,0,484,0,0⟩
  | 29, 11 => ⟨1,0,529,0,0⟩
  | 30, 11 => ⟨1,0,529,0,0⟩
  | 31, 11 => ⟨1,0,529,0,0⟩
  | 32, 11 => ⟨1,0,529,0,0⟩
  | 32, 12 => ⟨1,0,625,0,0⟩
  | 33, 12 => ⟨1,0,625,0,0⟩
  | 34, 12 => ⟨1,0,625,0,0⟩
  | 35, 12 => ⟨1,0,576,0,0⟩
  | 36, 13 => ⟨1,0,682,0,0⟩
  | 37, 13 => ⟨1,0,676,0,0⟩
  | 38, 13 => ⟨1,0,650,0,0⟩
  | 39, 14 => ⟨1,0,784,0,0⟩
  | 40, 14 => ⟨1,0,784,0,0⟩
  | 41, 14 => ⟨1,0,756,0,0⟩
  | 42, 15 => ⟨1,0,961,0,0⟩
  | 43, 15 => ⟨1,0,900,0,0⟩
  | 44, 15 => ⟨1,0,870,0,0⟩
  | 45, 16 => ⟨1,0,1225,0,0⟩
  | 46, 16 => ⟨1,0,1156,0,0⟩
  | 47, 16 => ⟨1,0,1089,0,0⟩
  | 48, 16 => ⟨1,0,961,0,0⟩
  | 48, 17 => ⟨1,0,2025,0,0⟩
  | 49, 17 => ⟨1,0,2025,0,0⟩
  | 50, 17 => ⟨1,0,1600,0,0⟩
  | 51, 17 => ⟨1,0,1444,0,0⟩
  | 52, 18 => ⟨0,1,0,784,0⟩
  | 53, 18 => ⟨0,1,0,841,1⟩
  | 54, 18 => ⟨0,1,0,841,2⟩
  | 55, 19 => ⟨0,1,0,756,0⟩
  | 56, 19 => ⟨0,1,0,812,1⟩
  | 57, 19 => ⟨0,1,0,812,1⟩
  | 58, 20 => ⟨0,1,0,756,0⟩
  | 59, 20 => ⟨0,1,0,784,1⟩
  | 60, 20 => ⟨0,1,0,784,1⟩
  | 61, 21 => ⟨0,1,0,729,0⟩
  | 62, 21 => ⟨0,1,0,756,1⟩
  | 63, 21 => ⟨0,1,0,784,1⟩
  | 64, 21 => ⟨1,0,484,0,0⟩
  | 64, 22 => ⟨0,1,0,702,0⟩
  | 65, 22 => ⟨0,1,0,756,1⟩
  | 66, 22 => ⟨1,0,676,0,0⟩
  | 67, 22 => ⟨1,0,529,0,0⟩
  | 68, 23 => ⟨0,1,0,729,1⟩
  | 69, 23 => ⟨1,0,729,0,0⟩
  | 70, 23 => ⟨1,0,576,0,0⟩
  | 71, 24 => ⟨1,0,625,0,1⟩
  | 72, 24 => ⟨1,0,812,0,0⟩
  | 73, 24 => ⟨1,0,576,0,0⟩
  | 74, 25 => ⟨1,0,625,0,1⟩
  | 75, 25 => ⟨1,0,625,0,1⟩
  | 76, 25 => ⟨1,0,676,0,0⟩
  | 77, 26 => ⟨1,0,756,0,0⟩
  | 78, 26 => ⟨1,0,676,0,1⟩
  | 79, 26 => ⟨1,0,729,0,0⟩
  | 80, 26 => ⟨1,0,625,0,0⟩
  | 80, 27 => ⟨1,0,676,0,0⟩
  | 81, 27 => ⟨1,0,702,0,1⟩
  | 82, 27 => ⟨1,0,676,0,1⟩
  | 83, 27 => ⟨1,0,650,0,0⟩
  | 84, 28 => ⟨1,0,756,0,1⟩
  | 85, 28 => ⟨1,0,702,0,0⟩
  | 86, 28 => ⟨1,0,676,0,0⟩
  | 87, 29 => ⟨1,0,756,0,0⟩
  | 88, 29 => ⟨1,0,784,0,1⟩
  | 89, 29 => ⟨1,0,729,0,0⟩
  | 90, 30 => ⟨1,0,812,0,0⟩
  | 91, 30 => ⟨1,0,841,0,1⟩
  | 92, 30 => ⟨1,0,756,0,0⟩
  | 93, 31 => ⟨1,0,870,0,0⟩
  | 94, 31 => ⟨1,0,900,0,1⟩
  | 95, 31 => ⟨1,0,812,0,0⟩
  | 96, 31 => ⟨1,0,784,0,0⟩
  | 96, 32 => ⟨1,0,961,0,0⟩
  | 97, 32 => ⟨1,0,990,0,1⟩
  | 98, 32 => ⟨1,0,870,0,0⟩
  | 99, 32 => ⟨1,0,841,0,0⟩
  | 100, 33 => ⟨0,1,0,870,0⟩
  | 101, 33 => ⟨1,0,1089,0,1⟩
  | 102, 33 => ⟨1,0,900,0,0⟩
  | 103, 34 => ⟨0,1,0,812,0⟩
  | 104, 34 => ⟨0,1,0,930,1⟩
  | 105, 34 => ⟨1,0,1089,0,0⟩
  | 106, 35 => ⟨0,1,0,784,0⟩
  | 107, 35 => ⟨0,1,0,870,1⟩
  | 108, 35 => ⟨0,1,0,870,1⟩
  | 109, 36 => ⟨0,1,0,756,0⟩
  | 110, 36 => ⟨0,1,0,812,1⟩
  | 111, 36 => ⟨0,1,0,841,1⟩
  | 112, 36 => ⟨0,1,0,841,0⟩
  | 112, 37 => ⟨0,1,0,729,0⟩
  | 113, 37 => ⟨0,1,0,784,1⟩
  | 114, 37 => ⟨0,1,0,812,1⟩
  | 115, 37 => ⟨0,1,0,812,1⟩
  | 116, 38 => ⟨0,1,0,756,1⟩
  | 117, 38 => ⟨0,1,0,784,1⟩
  | 118, 38 => ⟨0,1,0,784,1⟩
  | 119, 39 => ⟨0,1,0,784,0⟩
  | 120, 39 => ⟨0,1,0,756,1⟩
  | 121, 39 => ⟨0,1,0,756,1⟩
  | 122, 40 => ⟨0,1,0,676,0⟩
  | 123, 40 => ⟨0,1,0,729,1⟩
  | 124, 40 => ⟨1,1,682,756,1⟩
  | 125, 41 => ⟨0,1,0,650,0⟩
  | 126, 41 => ⟨0,1,0,702,1⟩
  | 127, 41 => ⟨1,0,676,0,1⟩
  | 128, 41 => ⟨1,0,650,0,0⟩
  | 128, 42 => ⟨1,0,682,0,0⟩
  | _,_ => ⟨0,0,0,0,0⟩

def localMin (m l : Nat) : Nat :=
  let d:=m/l
  (2*d+1)*m-d*(d+1)*l

def scan (t m : Nat) : Nat → Nat
  | 0 => 10000000
  | k+1 => min (localMin m (k+1)+t*(k+1)) (scan t m k)

def floorCost (t m : Nat) := if t=0 ∨ m=0 then 0 else scan t m 83

theorem scan_le (t m l n : Nat) (pos : 0<l) (le : l≤n) :
    scan t m n≤localMin m l+t*l := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : l=n+1
    · rw [same,scan];exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def numerator (r u : Nat) : ℤ := 256*(r:ℤ)*u-256*r-80*(r:ℤ)^2
def cap (r u : Nat) : ℤ := min (numerator r u/48) (numerator (256-r) (83-u)/48)
def delta (r x : Nat) : ℤ := ((r:ℤ)-2*x)^2
def charge (R : Rate) (r x : Nat) : ℤ :=
  ((R.a*(floorCost R.ta x+floorCost R.ta (r-x))+
    R.b*(floorCost R.tb (128-x)+floorCost R.tb (128-(r-x))):Nat):ℤ) + (R.c:ℤ)*delta r x
def budget (R : Rate) (r u : Nat) : ℤ :=
  ((R.a*(256*r+R.ta*u)+R.b*(256*(256-r)+R.tb*(83-u)):Nat):ℤ) + (R.c:ℤ)*cap r u

def valid (r u : Nat) : Prop :=
  0<r → 0<u → u<83 → (9*(r%2):Nat)≤cap r u →
  ∀ x : Fin 129, x.val≤r → delta r x+8*(r%2:Nat)≤cap r u →
    budget (rate r u) r u < 9*charge (rate r u) r x

instance (r u : Nat) : Decidable (valid r u) := by unfold valid;infer_instance

set_option maxRecDepth 8192 in
private theorem block0 : ∀ j : Fin 8, ∀ u : Fin 83, valid (0+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block1 : ∀ j : Fin 8, ∀ u : Fin 83, valid (8+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block2 : ∀ j : Fin 8, ∀ u : Fin 83, valid (16+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block3 : ∀ j : Fin 8, ∀ u : Fin 83, valid (24+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block4 : ∀ j : Fin 8, ∀ u : Fin 83, valid (32+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block5 : ∀ j : Fin 8, ∀ u : Fin 83, valid (40+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block6 : ∀ j : Fin 8, ∀ u : Fin 83, valid (48+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block7 : ∀ j : Fin 8, ∀ u : Fin 83, valid (56+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block8 : ∀ j : Fin 8, ∀ u : Fin 83, valid (64+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block9 : ∀ j : Fin 8, ∀ u : Fin 83, valid (72+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block10 : ∀ j : Fin 8, ∀ u : Fin 83, valid (80+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block11 : ∀ j : Fin 8, ∀ u : Fin 83, valid (88+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block12 : ∀ j : Fin 8, ∀ u : Fin 83, valid (96+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block13 : ∀ j : Fin 8, ∀ u : Fin 83, valid (104+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block14 : ∀ j : Fin 8, ∀ u : Fin 83, valid (112+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block15 : ∀ j : Fin 8, ∀ u : Fin 83, valid (120+j.val) u.val := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block16 : ∀ j : Fin 1, ∀ u : Fin 83, valid (128+j.val) u.val := by decide +kernel

theorem checked (r u : Nat) (hr : r≤128) (hu : u<83) : valid r u := by
  let w : Fin 83 := ⟨u,hu⟩
  by_cases h0 : r<8
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 0+j.val=r := ⟨⟨r-0,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block0 j w
  by_cases h1 : r<16
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 8+j.val=r := ⟨⟨r-8,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block1 j w
  by_cases h2 : r<24
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 16+j.val=r := ⟨⟨r-16,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block2 j w
  by_cases h3 : r<32
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 24+j.val=r := ⟨⟨r-24,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block3 j w
  by_cases h4 : r<40
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 32+j.val=r := ⟨⟨r-32,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block4 j w
  by_cases h5 : r<48
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 40+j.val=r := ⟨⟨r-40,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block5 j w
  by_cases h6 : r<56
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 48+j.val=r := ⟨⟨r-48,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block6 j w
  by_cases h7 : r<64
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 56+j.val=r := ⟨⟨r-56,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block7 j w
  by_cases h8 : r<72
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 64+j.val=r := ⟨⟨r-64,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block8 j w
  by_cases h9 : r<80
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 72+j.val=r := ⟨⟨r-72,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block9 j w
  by_cases h10 : r<88
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 80+j.val=r := ⟨⟨r-80,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block10 j w
  by_cases h11 : r<96
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 88+j.val=r := ⟨⟨r-88,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block11 j w
  by_cases h12 : r<104
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 96+j.val=r := ⟨⟨r-96,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block12 j w
  by_cases h13 : r<112
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 104+j.val=r := ⟨⟨r-104,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block13 j w
  by_cases h14 : r<120
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 112+j.val=r := ⟨⟨r-112,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block14 j w
  by_cases h15 : r<128
  · obtain ⟨j,hj⟩ : ∃ j : Fin 8, 120+j.val=r := ⟨⟨r-120,by omega⟩,by dsimp;omega⟩
    simpa only [hj,w] using block15 j w
  have h : 128+(0 : Fin 1).val=r := by change 128+0=r;omega
  simpa only [h,w] using block16 0 w
end ParityTree.NinePrice
namespace ParityTree
namespace NinePhysical
def freq (A : Finset (Word 9)) (i : Fin 9) := (A.filter (fun x => x i=true)).card
def costEnergy (A : Finset (Word 9)) := ∑ i,NinePrice.delta A.card (freq A i)
def Spectral := ∀ A : Finset (Word 9), (∀ x∈A,par x=true) →
  256*(A.card:ℤ)+80*(A.card:ℤ)^2+48*costEnergy A ≤
      256*((∑ y∈shore 9 false,(cubeDegree A y)^2:Nat):ℤ)

private theorem list_price (s : List Nat) (t : Nat) (len : s.length≤83) :
    NinePrice.floorCost t s.sum ≤ area s+t*s.length := by
  unfold NinePrice.floorCost
  split
  · omega
  · rename_i ne
    have z : 0<s.length := by cases s <;> simp_all
    have l:=NinePrice.scan_le t s.sum s.length 83 z len
    refine l.trans (Nat.add_le_add_right ?_ _)
    dsimp only [NinePrice.localMin]
    have a:=areaSupport s (s.sum/s.length)
    omega

theorem profile (spectral : Spectral) (p : Prot (Word 9) (Word 9) (Fin 9))
    (A : Finset (Word 9)) (oddSide : ∀ x∈A,par x=true) (L : Nat) (paid : p.leaves≤L) (small : L≤83)
    (ok : ∀ x∈A,∀ y,par y=false → x (p.run x y)≠y (p.run x y)) :
    48*costEnergy A ≤ NinePrice.numerator A.card L ∧
    ∀ t,(∑ i,(NinePrice.floorCost t (freq A i)+NinePrice.floorCost t (A.card-freq A i))) ≤
      256*A.card+t*L := by
  classical
  let B:=shore 9 false
  have bc : B.card=256 := shoreCard 8 false
  have good : ∀ x∈A,∀ y∈B,x (p.run x y)≠y (p.run x y) :=
    fun x hx y hy => ok x hx y (Finset.mem_filter.mp hy).2
  constructor
  · have s:=spectral A oddSide
    have d:=(degree_energy p A B good).trans (Nat.mul_le_mul_left A.card paid)
    have d' : (((∑ y∈shore 9 false,(cubeDegree A y)^2:Nat):ℤ)) ≤ (A.card:ℤ)*L := by exact_mod_cast d
    unfold NinePrice.numerator
    nlinarith only [s,d']
  · intro t
    obtain ⟨u,slots,squares,counts,_⟩:=conflict_bags p A B good
    have lens (g : Dir 9) : (u g).length≤83 :=
      (Finset.single_le_sum (f:=fun g => (u g).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans
        (slots.trans (paid.trans small))
    have row (g : Dir 9) : (edges A B g).card=(A.filter (fun x => x g.1=g.2)).card := by
      congr 1;ext x;simp only [edges,Finset.mem_filter]
      constructor
      · rintro ⟨a,b,_⟩;exact ⟨a,b⟩
      · rintro ⟨a,b⟩
        exact ⟨a,b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [par_flip,oddSide x a,Bool.not_true]⟩⟩
    have pos (i : Fin 9) : (u (i,true)).sum=freq A i := (counts _).trans (row _)
    have neg (i : Fin 9) : (u (i,false)).sum=A.card-freq A i := by
      have p:=(counts (i,false)).trans (row _)
      have s:=splitCard A (fun x => x i)
      change (u (i,false)).sum = (A.filter (fun x => x i=false)).card at p
      unfold freq;omega
    have localCost (i : Fin 9) : NinePrice.floorCost t (freq A i)+NinePrice.floorCost t (A.card-freq A i) ≤
        (∑ b : Bool,area (u (i,b)))+t*(∑ b : Bool,(u (i,b)).length) := by
      rw [←neg,←pos]
      have a:=list_price (u (i,true)) t (lens _)
      have b:=list_price (u (i,false)) t (lens _)
      simp only [Fintype.sum_bool,Nat.mul_add];omega
    have total:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localCost i)
    conv_rhs at total => rw [Finset.sum_add_distrib,←Finset.mul_sum]
    change ∑ g,area (u g) ≤ A.card*B.card at squares
    rw [Fintype.sum_prod_type,bc,Nat.mul_comm A.card 256] at squares
    rw [Fintype.sum_prod_type] at slots
    exact total.trans (Nat.add_le_add squares (Nat.mul_le_mul_left t (slots.trans paid)))
end NinePhysical
end ParityTree
namespace ParityTree.NinePhysical
def Eliminate := ∀ (r u : Nat) (x : Fin 9 → Nat), 0<r → r≤128 → 0<u → u<83 →
    (∀ i,x i≤r) → (∑ i,NinePrice.delta r (x i))≤NinePrice.cap r u →
    (∀ t,(∑ i,(NinePrice.floorCost t (x i)+NinePrice.floorCost t (r-x i))) ≤ 256*r+t*u) →
    (∀ t,(∑ i,(NinePrice.floorCost t (128-x i)+NinePrice.floorCost t (128-(r-x i)))) ≤ 256*(256-r)+t*(83-u)) → False
private theorem totalOnes : ∀ i : Fin 9, freq (shore 9 true) i=128 := by decide +kernel

theorem price_pair (spec : Spectral) (deny : Eliminate)
    (A B : Finset (Word 9)) (dis : Disjoint A B) (both : A∪B=shore 9 true)
    (non : 0<A.card) (order : A.card≤B.card)
    (p q : Prot (Word 9) (Word 9) (Fin 9)) (pos : 0<p.leaves) (pos' : 0<q.leaves)
    (goodA : ∀ x∈A,∀ y,par y=false → x (p.run x y)≠y (p.run x y))
    (goodB : ∀ x∈B,∀ y,par y=false → x (q.run x y)≠y (q.run x y)) :
    84≤p.leaves+q.leaves := by
  classical
  by_contra! fail
  have whole : (shore 9 true).card=256 := shoreCard 8 true
  have sums : A.card+B.card=256 := by rw [←Finset.card_union_of_disjoint dis,both,whole]
  have eq (i : Fin 9) : freq A i+freq B i=128 := by
    rw [←totalOnes i,←both]
    unfold freq
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    exact dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have oddA (x : Word 9) (hx : x∈A) : par x=true := by
    have z : x∈shore 9 true := both ▸ Finset.mem_union_left B hx
    exact (Finset.mem_filter.mp z).2
  have oddB (x : Word 9) (hx : x∈B) : par x=true := by
    have z : x∈shore 9 true := both ▸ Finset.mem_union_right A hx
    exact (Finset.mem_filter.mp z).2
  obtain ⟨eA,ca⟩:=profile spec p A oddA p.leaves le_rfl (by omega) goodA
  obtain ⟨eB,cb⟩:=profile spec q B oddB (83-p.leaves) (by omega) (by omega) goodB
  have matchE : costEnergy B=costEnergy A := by
    apply Finset.sum_congr rfl;intro i _
    have bi : (B.card:ℤ)-2*(freq B i:ℤ) = -((A.card:ℤ)-2*(freq A i:ℤ)) := by have h:=eq i;omega
    simp only [NinePrice.delta,bi,neg_sq]
  rw [matchE] at eB
  have bc : B.card=256-A.card := by omega
  rw [bc] at eB
  apply deny A.card p.leaves (freq A) non (by omega) pos (by omega)
  · intro i;exact Finset.card_le_card (Finset.filter_subset _ _)
  · have div (s a : ℤ) (ok : 48*s≤a) : s≤a/48 := by omega
    exact le_min (div _ _ eA) (div _ _ eB)
  · exact ca
  · intro t
    have rewrite (i : Fin 9) : 128-freq A i=freq B i ∧
        128-(A.card-freq A i)=B.card-freq B i := by
      have a : freq A i≤A.card := Finset.card_le_card (Finset.filter_subset _ _)
      have b : freq B i≤B.card := Finset.card_le_card (Finset.filter_subset _ _)
      have g:=eq i
      omega
    simp only [(fun i => (rewrite i).1),(fun i => (rewrite i).2)]
    rw [←bc]
    exact cb t

private abbrev Tree9 := Prot (Word 9) (Word 9) (Fin 9)
private def full (p : Tree9) := ∀ x,par x=true → ∀ y,par y=false → x (p.run x y)≠y (p.run x y)
private theorem pos (p : Tree9) : 0<p.leaves := by induction p <;> simp_all [Prot.leaves] <;> omega
private def transTree : Tree9 → Tree9
  | .leaf i => .leaf i
  | .alice q a b => .bob (fun x => q (flip x 0)) (transTree a) (transTree b)
  | .bob q a b => .alice (fun x => q (flip x 0)) (transTree a) (transTree b)
private theorem trCount (p : Tree9) : (transTree p).leaves=p.leaves := by induction p <;> simp_all [transTree,Prot.leaves]
private theorem trOut (p : Tree9) (x y : Word 9) : (transTree p).run x y=p.run (flip y 0) (flip x 0) := by
  induction p with
  | leaf => rfl
  | alice q a b ia ib => cases c:q (flip y 0) <;> simp [transTree,Prot.run,c,ia,ib]
  | bob q a b ia ib => cases c:q (flip x 0) <;> simp [transTree,Prot.run,c,ia,ib]
private theorem trWorks (p : Tree9) (ok : full p) : full (transTree p) := by
  intro x xe y yo
  rw [trOut]
  have d:=ok (flip y 0) (by simp [par_flip,yo]) (flip x 0) (by simp [par_flip,xe])
  intro e;apply d
  by_cases z : p.run (flip y 0) (flip x 0)=0 <;> simp [flip,z] at e ⊢ <;> simp [e]

private theorem root (spec : Spectral) (deny : Eliminate) (q : Word 9 → Bool) (l r : Tree9)
    (ok : full (.alice q l r)) (lh : full l → 84≤l.leaves) (rh : full r → 84≤r.leaves) :
    84≤l.leaves+r.leaves := by
  classical
  let A (b : Bool) := (shore 9 true).filter (fun x => q x=b)
  have joined : A false ∪ A true=shore 9 true := by ext x;cases e:q x <;>simp [A,e]
  have dis : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr;intro x a b
    have a':=(Finset.mem_filter.mp a).2;have b':=(Finset.mem_filter.mp b).2;simp_all
  have branch (b : Bool) : ∀ x∈A b,∀ y,par y=false → x ((if b then r else l).run x y)≠y ((if b then r else l).run x y) := by
    intro x hx y yo
    obtain ⟨a,c⟩:=Finset.mem_filter.mp hx
    have ans:=ok x (Finset.mem_filter.mp a).2 y yo
    cases b <;> simpa [Prot.run,c] using ans
  by_cases empty : (A false).card=0
  · have h:=Finset.card_eq_zero.mp empty
    rw [h,Finset.empty_union] at joined
    have f:=rh (fun x xe y yo => branch true x (joined ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,xe⟩) y yo)
    omega
  by_cases empty' : (A true).card=0
  · have h:=Finset.card_eq_zero.mp empty'
    rw [h,Finset.union_empty] at joined
    have f:=lh (fun x xe y yo => branch false x (joined ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,xe⟩) y yo)
    omega
  by_cases side : (A false).card≤(A true).card
  · exact price_pair spec deny _ _ dis joined (by omega) side l r (pos l) (pos r) (branch false) (branch true)
  · have swap : A true ∪ A false=shore 9 true := (Finset.union_comm _ _).trans joined
    have z:=price_pair spec deny _ _ dis.symm swap (by omega) (by omega) r l (pos r) (pos l) (branch true) (branch false)
    omega

theorem lift (spec : Spectral) (deny : Eliminate) (p : Tree9) (ok : Solves p (KW par)) : 84≤p.leaves := by
  classical
  have any (t : Tree9) : full t → 84≤t.leaves := by
    induction t using (measure fun k : Tree9 => k.leaves).wf.induction with
    | h t ih =>
      intro good
      cases t with
      | leaf j =>
        have test : ∀ j : Fin 9, ∃ x y : Word 9, par x=true ∧ par y=false ∧ x j=y j := by decide +kernel
        obtain ⟨x,y,hx,hy,e⟩:=test j
        exact (good x hx y hy e).elim
      | alice q l r =>
        have a:=pos l;have b:=pos r
        exact root spec deny q l r good (ih l (show l.leaves<l.leaves+r.leaves by omega))
          (ih r (show r.leaves<l.leaves+r.leaves by omega))
      | bob q l r =>
        have a:=pos l;have b:=pos r
        have z:=root spec deny (fun x => q (flip x 0)) (transTree l) (transTree r) (trWorks (.bob q l r) good)
          (ih (transTree l) (show (transTree l).leaves<l.leaves+r.leaves by rw [trCount];omega))
          (ih (transTree r) (show (transTree r).leaves<l.leaves+r.leaves by rw [trCount];omega))
        simpa [trCount,Prot.leaves] using z
  apply any p
  intro x hx y hy
  obtain ⟨i,d⟩ : ∃ i,x i≠y i := by
    by_contra! same
    have e:=congrArg par (funext same);rw [hx,hy] at e;cases e
  exact (ok x y ⟨i,hx,hy,d⟩).2.2
end ParityTree.NinePhysical

namespace ParityTree.NinePrice
private theorem paritySq (r x : Nat) : ((r%2:Nat):ℤ) ≤ delta r x := by
  unfold delta
  rcases eq_or_ne ((r:ℤ)-2*x) 0 with z|nz
  · have e : r%2=0 := by omega
    simp [z,e]
  · have h:1≤((r:ℤ)-2*x)^2 := by
      rcases lt_or_gt_of_ne nz with neg|pos
      · nlinarith only [mul_nonneg (show (0:ℤ) ≤ -((r:ℤ)-2*x)-1 by omega) (show (0:ℤ) ≤ 1-((r:ℤ)-2*x) by omega)]
      · nlinarith only [mul_nonneg (show (0:ℤ) ≤ ((r:ℤ)-2*x)-1 by omega) (show (0:ℤ) ≤ ((r:ℤ)-2*x)+1 by omega)]
    omega

private theorem otherEight (f : Fin 9 → ℤ) (m : ℤ) (b : ∀ i,m≤f i) (i : Fin 9) :
    f i+8*m ≤ ∑ j,f j := by
  have term (j : Fin 9) : (if j=i then f i else m)≤f j := by by_cases eq:j=i <;> simp [eq,b]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j)
  rw [Finset.sum_ite] at z
  have h : (Finset.univ.filter (fun j : Fin 9 => ¬j=i)).card=8 := by fin_cases i <;> decide +kernel
  have one : (Finset.univ.filter (fun j : Fin 9 => j=i)).card=1 := by fin_cases i <;> decide +kernel
  simpa [h,one,mul_comm] using z

theorem eliminate_given (checked : ∀ r u : Nat,r≤128 → u<83 → valid r u) (r u : Nat) (x : Fin 9 → Nat) (hr : 0<r) (hR : r≤128) (hu : 0<u) (hU : u<83)
    (hx : ∀ i,x i≤r) (energy : (∑ i,delta r (x i))≤cap r u)
    (near : ∀ t,(∑ i,(floorCost t (x i)+floorCost t (r-x i))) ≤ 256*r+t*u)
    (far : ∀ t,(∑ i,(floorCost t (128-x i)+floorCost t (128-(r-x i)))) ≤ 256*(256-r)+t*(83-u)) : False := by
  classical
  let R:=rate r u
  have nonneg:=fun i => paritySq r (x i)
  have nine:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => nonneg i)
  have minMass : ((9*(r%2):Nat):ℤ)≤cap r u := by
    refine le_trans ?_ energy
    simpa [Finset.sum_const] using nine
  have strong (i : Fin 9) : budget R r u < 9*charge R r (x i) := by
    have side : delta r (x i)+8*((r%2:Nat):ℤ) ≤ cap r u := (otherEight _ _ nonneg i).trans energy
    exact checked r u hR hU hr hu hU minMass ⟨x i,by have :=hx i;omega⟩ (hx i) side
  have low:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _ => strong i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Int.nsmul_eq_mul,←Finset.mul_sum] at low
  have roof : (∑ i,charge R r (x i)) ≤ budget R r u := by
    let N:=fun i => floorCost R.ta (x i)+floorCost R.ta (r-x i)
    let F:=fun i => floorCost R.tb (128-x i)+floorCost R.tb (128-(r-x i))
    have boundN: (∑ i,N i) ≤ 256*r+R.ta*u := near _
    have boundF: (∑ i,F i) ≤ 256*(256-r)+R.tb*(83-u) := far _
    have natBound := Nat.add_le_add (Nat.mul_le_mul_left R.a boundN) (Nat.mul_le_mul_left R.b boundF)
    have cast : (((R.a*(∑ i,N i)+R.b*(∑ i,F i)):Nat):ℤ) ≤ ((R.a*(256*r+R.ta*u)+R.b*(256*(256-r)+R.tb*(83-u)):Nat):ℤ) := by exact_mod_cast natBound
    have last:=mul_le_mul_of_nonneg_left energy (show (0:ℤ)≤R.c by exact_mod_cast Nat.zero_le R.c)
    have rhs:=add_le_add cast last
    change (∑ i,(((R.a*N i+R.b*F i:Nat):ℤ)+(R.c:ℤ)*delta r (x i)))≤_
    rw [Finset.sum_add_distrib,←Nat.cast_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
    exact rhs
  omega
end ParityTree.NinePrice

namespace ParityTree.Walsh
def signZ (b : Bool) : ℤ := if b then -1 else 1
def digit (b x : Bool) := signZ (b && x)
def chi (s x : Word n) : ℤ := ∏ i, digit (s i) (x i)
def hat (f : Word n → ℤ) (s : Word n) := ∑ x,chi s x*f x
def adj (f : Word n → ℤ) (y : Word n) := ∑ i,f (flip y i)
def eigen (s : Word n) := ∑ i,signZ (s i)

private theorem dot (x y : Word n) :
    (∑ s : Word n,chi s x*chi s y) = if x=y then (2:ℤ)^n else 0 := by
  classical
  simp only [chi,←Finset.prod_mul_distrib]
  let factor (i : Fin n) (b : Bool) := digit b (x i)*digit b (y i)
  change (∑ s : Fin n → Bool, ∏ i, factor i (s i))=_
  rw [←Fintype.prod_sum]
  have localTerm (i : Fin n) : (∑ b, factor i b) = if x i=y i then 2 else 0 := by
    cases ex:x i <;> cases ey:y i <;> simp [factor,ex,ey,Fintype.sum_bool,digit,signZ]
  simp_rw [localTerm]
  by_cases eq:x=y
  · simp [eq]
  · rw [if_neg eq]
    obtain ⟨i,ne⟩ : ∃ i,x i≠y i := by by_contra! h;exact eq (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg ne

theorem parseval (f : Word n → ℤ) : (∑ s,(hat f s)^2)=2^n*∑ x,(f x)^2 := by
  classical
  calc
    _ = ∑ s, ∑ x, ∑ z, (chi s x*chi s z)*(f x*f z) := by
      simp only [hat,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro s _
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro z _;ring
    _ = ∑ x,∑ z,(∑ s,chi s x*chi s z)*(f x*f z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro x _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [dot,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
          ←Finset.mul_sum,pow_two]

private theorem flip_char (s x : Word n) (i : Fin n) :
    chi s (flip x i)=signZ (s i)*chi s x := by
  classical
  let ratio (j : Fin n) := if j=i then signZ (s i) else 1
  have one (j : Fin n) : digit (s j) (flip x i j)=ratio j*digit (s j) (x j) := by
    by_cases eq:j=i
    · subst j;cases es:s i <;> cases ex:x i <;> simp [digit,signZ,ratio,flip,es,ex]
    · simp [ratio,eq,flip]
  simp only [chi,one,Finset.prod_mul_distrib]
  simp [ratio,Finset.prod_ite_eq']

theorem diagonal (f : Word n → ℤ) (s : Word n) : hat (adj f) s=eigen s*hat f s := by
  classical
  unfold hat adj eigen
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  let E : Word n ≃ Word n := ⟨fun x => flip x i,fun x => flip x i,fun x => flip_twice x i,fun x => flip_twice x i⟩
  have hs:=Equiv.sum_comp E (fun x => chi s x*f (flip x i))
  change (∑ x,chi s (flip x i)*f (flip (flip x i) i)) = _ at hs
  rw [←hs]
  simp only [flip_twice,flip_char,Finset.mul_sum,mul_assoc]
end ParityTree.Walsh
namespace ParityTree.Walsh
private def noneNine : Word 9 := fun _ => false
private def allNine : Word 9 := fun _ => true
private def unitNine (i : Fin 9) : Word 9 := fun j => decide (j=i)
private def coNine (i : Fin 9) : Word 9 := fun j => decide (j≠i)
private def hit (s t : Word 9) : ℤ := if s=t then 1 else 0
private def extra (s : Word 9) : ℤ := 80*(hit s noneNine+hit s allNine) +
    48*∑ i, (hit s (unitNine i)+hit s (coNine i))
private theorem modes : ∀ s : Word 9,1+extra s≤(eigen s)^2 := by decide +kernel
private theorem at_zero : ∀ x : Word 9, chi noneNine x=1 := by decide +kernel
private theorem at_all : ∀ x : Word 9,chi allNine x=signZ (par x) := by decide +kernel
private theorem at_unit : ∀ (i : Fin 9) (x : Word 9),chi (unitNine i) x=signZ (x i) := by decide +kernel
private theorem at_co : ∀ (i : Fin 9) (x : Word 9),chi (coNine i) x=signZ (par x)*signZ (x i) := by decide +kernel

theorem nine_modes (f : Word 9 → ℤ) :
    512*(∑ x,(f x)^2)+80*((hat f noneNine)^2+(hat f allNine)^2)+
      48*∑ i, ((hat f (unitNine i))^2+(hat f (coNine i))^2) ≤
    512*∑ y,(adj f y)^2 := by
  classical
  let z (s : Word 9) := (hat f s)^2
  have hitSum (t : Word 9) : (∑ s,hit s t*z s)=z t := by simp [hit,ite_mul]
  have fsum : (∑ s,z s) = 512*∑ x,(f x)^2 := by simpa only [z,show (2:ℤ)^9=512 by decide] using parseval f
  have both (i : Fin 9) : (∑ s,(hit s (unitNine i)+hit s (coNine i))*z s)=z (unitNine i)+z (coNine i) := by
    simp only [add_mul,Finset.sum_add_distrib,hitSum]
  have aggregate : (∑ s,∑ i,(hit s (unitNine i)+hit s (coNine i))*z s)=∑ i,(z (unitNine i)+z (coNine i)) := by
    rw [Finset.sum_comm];simp only [both]
  have pt (s : Word 9) : (1+extra s)*z s = z s+80*(hit s noneNine*z s+hit s allNine*z s)+
      48*∑ i,(hit s (unitNine i)+hit s (coNine i))*z s := by
    unfold extra;rw [←Finset.sum_mul];ring
  have prod : (∑ s,(1+extra s)*z s)=
      512*(∑ x,(f x)^2)+80*(z noneNine+z allNine)+48*∑ i,(z (unitNine i)+z (coNine i)) := by
    simp only [pt,Finset.sum_add_distrib,←Finset.mul_sum,hitSum,fsum,aggregate]
  have le:=Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_right (modes s) (sq_nonneg (hat f s)))
  change (∑ s,(1+extra s)*z s)≤_ at le
  rw [prod] at le
  have eq : (∑ s,(eigen s)^2*(hat f s)^2) = 512*∑ y,(adj f y)^2 := by
    simp only [←mul_pow,←diagonal]
    simpa only [show (2:ℤ)^9=512 by decide] using parseval (adj f)
  exact le.trans_eq eq

def indicator (A : Finset (Word 9)) (x : Word 9) : ℤ := if x∈A then 1 else 0
private theorem hat_at (A : Finset (Word 9)) (s : Word 9) : hat (indicator A) s=∑ x∈A,chi s x := by
  classical
  simp [hat,indicator,mul_ite,Finset.sum_ite_mem]
def bias (A : Finset (Word 9)) (i : Fin 9) : ℤ := (A.card:ℤ)-2*((A.filter (fun x => x i=true)).card:Nat)

theorem nine_physical_spectral (A : Finset (Word 9)) (oddSide : ∀ x∈A,par x=true) :
    256*(A.card:ℤ)+80*(A.card:ℤ)^2+48*(∑ i,(bias A i)^2) ≤
      256*∑ y,(adj (indicator A) y)^2 := by
  classical
  let f:=indicator A
  have sumf : (∑ x,(f x)^2)=(A.card:ℤ) := by simp [f,indicator,ite_pow,Finset.sum_boole]
  have zero : hat f noneNine=(A.card:ℤ) := by rw [hat_at];simp only [at_zero,Finset.sum_const,Int.nsmul_eq_mul,one_mul,mul_one]
  have all : hat f allNine=-(A.card:ℤ) := by
    rw [hat_at]
    calc
      _ = ∑ _x∈A,(-1:ℤ) := Finset.sum_congr rfl (fun x hx => by rw [at_all,oddSide x hx];rfl)
      _ = _ := by simp
  have unit (i : Fin 9) : hat f (unitNine i)=bias A i := by
    have pt (x : Word 9) : signZ (x i)=1-2*(if x i=true then 1 else 0) := by cases e:x i <;> decide
    rw [hat_at];simp only [at_unit,pt,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
    simp [bias]
  have co (i : Fin 9) : hat f (coNine i) = -(bias A i) := by
    rw [←unit,hat_at,hat_at,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x hx => by rw [at_co,at_unit,oddSide x hx];cases e:x i <;> decide)
  have z:=nine_modes f
  simp only [zero,all,unit,co,sumf,neg_sq,←two_mul,←Finset.mul_sum] at z
  linarith
end ParityTree.Walsh
namespace ParityTree.NinePhysical
theorem spectral_of_walsh : Spectral := by
  classical
  intro A oddSide
  have d (y : Word 9) : Walsh.adj (Walsh.indicator A) y=(cubeDegree A y:ℤ) := by
    simp only [Walsh.adj,Walsh.indicator,cubeDegree,Finset.sum_boole]
  have zero (y : Word 9) (no : y∉shore 9 false) : cubeDegree A y=0 := by
    have py : par y=true := by cases e:par y <;> simp_all [shore]
    have nowhere (i : Fin 9) : flip y i∉A := by
      intro hi
      have p:=oddSide _ hi
      simp [par_flip,py] at p
    simp [cubeDegree,nowhere]
  have total : (∑ y : Word 9, (cubeDegree A y:ℤ)^2)=
      ((∑ y∈shore 9 false,(cubeDegree A y)^2:Nat):ℤ) := by
    push_cast
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ no;simp [zero y no]
  have e : (∑ i,(Walsh.bias A i)^2)=costEnergy A := rfl
  have w:=Walsh.nine_physical_spectral A oddSide
  simpa only [d,total,e] using w
end ParityTree.NinePhysical

namespace ParityTree
/-- Every deterministic two-party parity KW protocol on nine bits requires
    at least 84 leaves, allowing arbitrary questions from either party. -/
theorem nine_lower_84 (p : Prot (Word 9) (Word 9) (Fin 9)) (correct : Solves p (KW par)) :
    84 ≤ p.leaves :=
  NinePhysical.lift NinePhysical.spectral_of_walsh (NinePrice.eliminate_given NinePrice.checked) p correct
end ParityTree

namespace ParityTree
open scoped BigOperators
private theorem applyFee {m C fee B : ℕ} (P : Prot (Word (m+2)) (Word (m+2)) (Fin (m+2)))
    (good : Solves P (KW par))
    (localFee : ∀ s : List ℕ, s.sum = 2^m → C ≤ area s + fee * s.length)
    (bound : ∀ l : ℕ, (m+2)*2*C ≤ 2^(m+1)*2^(m+1)+fee*l → B≤l) : B≤P.leaves := by
  obtain ⟨u,ul,ua,us⟩ := directed_parity_area m P good
  apply bound
  have cost : (∑ _ : Fin (m+2) × Bool, C) ≤ ∑ g, (area (u g) + fee*(u g).length) :=
    Finset.sum_le_sum (fun g _ => localFee (u g) (us g))
  rw [Finset.sum_add_distrib, ←Finset.mul_sum] at cost
  have count : (∑ _ : Fin (m+2) × Bool, C) = (m+2)*2*C := by simp [nsmul_eq_mul]
  rw [count] at cost
  exact cost.trans (Nat.add_le_add ua (Nat.mul_le_mul_left _ ul))

private theorem width3 (P : Prot (Word 3) (Word 3) (Fin 3))
    (good : Solves P (KW par)) : 10≤P.leaves := by
  apply applyFee (m:=1) (C:=6) (fee:=2) P good
  · intro s total
    change s.sum=2 at total
    by_cases h : s.length ≤ 1
    · have t := areaSupport s 2
      rw [total] at t
      omega
    · have t := areaSupport s 1
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width5 (P : Prot (Word 5) (Word 5) (Fin 5))
    (good : Solves P (KW par)) : 27≤P.leaves := by
  apply applyFee (m:=3) (C:=52) (fee:=10) P good
  · intro s total
    change s.sum=8 at total
    by_cases h : s.length ≤ 2
    · have t := areaSupport s 4
      rw [total] at t
      omega
    · have t := areaSupport s 2
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width6 (P : Prot (Word 6) (Word 6) (Fin 6))
    (good : Solves P (KW par)) : 37≤P.leaves := by
  apply applyFee (m:=4) (C:=152) (fee:=22) P good
  · intro s total
    change s.sum=16 at total
    by_cases h : s.length ≤ 3
    · have t := areaSupport s 5
      rw [total] at t
      omega
    · have t := areaSupport s 4
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width7 (P : Prot (Word 7) (Word 7) (Fin 7))
    (good : Solves P (KW par)) : 51≤P.leaves := by
  apply applyFee (m:=5) (C:=600) (fee:=86) P good
  · intro s total
    change s.sum=32 at total
    by_cases h : s.length ≤ 3
    · have t := areaSupport s 10
      rw [total] at t
      omega
    · have t := areaSupport s 8
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width9 (P : Prot (Word 9) (Word 9) (Fin 9))
    (good : Solves P (KW par)) : 83≤P.leaves := by
  apply applyFee (m:=7) (C:=7368) (fee:=818) P good
  · intro s total
    change s.sum=128 at total
    by_cases h : s.length ≤ 4
    · have t := areaSupport s 32
      rw [total] at t
      omega
    · have t := areaSupport s 25
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width10 (P : Prot (Word 10) (Word 10) (Fin 10))
    (good : Solves P (KW par)) : 101≤P.leaves := by
  apply applyFee (m:=8) (C:=24028) (fee:=2184) P good
  · intro s total
    change s.sum=256 at total
    by_cases h : s.length ≤ 5
    · have t := areaSupport s 51
      rw [total] at t
      omega
    · have t := areaSupport s 42
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width11 (P : Prot (Word 11) (Word 11) (Fin 11))
    (good : Solves P (KW par)) : 123≤P.leaves := by
  apply applyFee (m:=9) (C:=96120) (fee:=8738) P good
  · intro s total
    change s.sum=512 at total
    by_cases h : s.length ≤ 5
    · have t := areaSupport s 102
      rw [total] at t
      omega
    · have t := areaSupport s 85
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width12 (P : Prot (Word 12) (Word 12) (Fin 12))
    (good : Solves P (KW par)) : 145≤P.leaves := by
  apply applyFee (m:=10) (C:=324560) (fee:=24966) P good
  · intro s total
    change s.sum=1024 at total
    by_cases h : s.length ≤ 6
    · have t := areaSupport s 170
      rw [total] at t
      omega
    · have t := areaSupport s 146
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width13 (P : Prot (Word 13) (Word 13) (Fin 13))
    (good : Solves P (KW par)) : 171≤P.leaves := by
  apply applyFee (m:=11) (C:=1298236) (fee:=99864) P good
  · intro s total
    change s.sum=2048 at total
    by_cases h : s.length ≤ 6
    · have t := areaSupport s 341
      rw [total] at t
      omega
    · have t := areaSupport s 292
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width14 (P : Prot (Word 14) (Word 14) (Fin 14))
    (good : Solves P (KW par)) : 197≤P.leaves := by
  apply applyFee (m:=12) (C:=4493904) (fee:=299594) P good
  · intro s total
    change s.sum=4096 at total
    by_cases h : s.length ≤ 7
    · have t := areaSupport s 585
      rw [total] at t
      omega
    · have t := areaSupport s 512
      rw [total] at t
      omega
  · intro l h
    omega

private theorem width15 (P : Prot (Word 15) (Word 15) (Fin 15))
    (good : Solves P (KW par)) : 227≤P.leaves := by
  apply applyFee (m:=13) (C:=17975600) (fee:=1198374) P good
  · intro s total
    change s.sum=8192 at total
    by_cases h : s.length ≤ 7
    · have t := areaSupport s 1170
      rw [total] at t
      omega
    · have t := areaSupport s 1024
      rw [total] at t
      omega
  · intro l h
    omega

def edgeBonus (k : ℕ) : ℕ :=
  if k=3 then 1 else
  if k=5 then 3 else
  if k=6 then 4 else
  if k=7 then 3 else
  if k=9 then 3 else
  if k=10 then 1 else
  if k=11 then 2 else
  if k=12 then 1 else
  if k=13 then 2 else
  if k=14 then 1 else
  if k=15 then 2 else 0

theorem directed_leaf_price (price5 : FiveCost) (k : ℕ) (P : Prot (Word k) (Word k) (Fin k))
    (good : Solves P (KW par)) : k^2+edgeBonus k ≤ P.leaves := by
  by_cases h3 : k=3
  · subst k
    exact width3 P good
  by_cases h5 : k=5
  · subst k
    exact price5 P good
  by_cases h6 : k=6
  · subst k
    exact Six.exact_six_lower P good
  by_cases h7 : k=7
  · subst k
    exact sevenProtocolLower P good
  by_cases h9 : k=9
  · subst k
    exact nine_lower_84 P good
  by_cases h10 : k=10
  · subst k
    exact width10 P good
  by_cases h11 : k=11
  · subst k
    exact width11 P good
  by_cases h12 : k=12
  · subst k
    exact width12 P good
  by_cases h13 : k=13
  · subst k
    exact width13 P good
  by_cases h14 : k=14
  · subst k
    exact width14 P good
  by_cases h15 : k=15
  · subst k
    exact width15 P good
  simpa [edgeBonus,h3,h5,h6,h7,h9,h10,h11,h12,h13,h14,h15] using khrap k P good

open AndreevFloor AndreevFloor.BlockHit
private theorem residual_directed (price5 : FiveCost) {n k : ℕ} (f : AndreevFloor.DMFormula n)
    (whereAt : Fin n → Option (Fin k)) (fixed : Word n) (sign : Bool)
    (computes : ∀ x : Word k, f.eval (fillFree whereAt fixed x) =
      if sign then par x else !(par x)) :
    k^2 + edgeBonus k ≤ f.leaves := by
  by_cases hk : k = 0
  · subst k
    simp [edgeBonus]
  let fallback : Fin k := ⟨0,by omega⟩
  let sectionF := fillFree whereAt fixed
  let label := fun i : Fin n => (whereAt i).getD fallback
  let F : AndreevFloor.DMFormula n := if sign then f else dual f
  have hc (x : Word k) : F.eval (sectionF x) = par x := by
    cases hs : sign <;> simp [F,sectionF,dual_eval,computes,hs]
  have cost : F.leaves = f.leaves := by cases hs : sign <;> simp [F,dual_cost,hs]
  let T := remap (dmTree F) sectionF sectionF label
  have good : Solves T (KW par) := by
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
          simp only [fillFree,hw,eq])
  simpa only [T,remap_cost,dm_cost,cost] using directed_leaf_price price5 k T good

private theorem clamp_directed (price5 : FiveCost) (r : Fin n → Option Bool) (out : AndreevFloor.Output n)
    (computes : ∀ x, value out x = par (clamp r x)) :
    ((Finset.univ.filter (fun i => r i = none)).card)^2 + edgeBonus (Finset.univ.filter (fun i => r i = none)).card ≤ price out := by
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
  | form f => exact residual_directed price5 f loc fixed sign ok
  | fixed b =>
    by_cases h : L.card = 0
    · change L.card^2 + edgeBonus L.card ≤ 0
      simp [h,edgeBonus]
    let i : Fin L.card := ⟨0,by omega⟩
    let x : Word L.card := fun _ => false
    have v := ok x
    have w := ok (flip x i)
    simp only [value,par_flip] at v w
    have opposite (s t : Bool) : (if s then t else !t) ≠ (if s then !t else t) := by
      cases s <;> cases t <;> decide
    simp only [Bool.not_not] at w
    exact False.elim (opposite sign (par x) (v.symm.trans w))


/-- Expected charge under i.i.d. symmetric restrictions, with constants charged zero. -/
theorem directed_expected (price5 : FiveCost) (F : DMFormula n) (ev : ∀ x, F.eval x = par x)
    (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (p*n)^2+(p*n)*(1-p) +
        ∑ j : Fin 16, (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) ≤
      ∑ r : Fin n → Option Bool, allWeight p r*(leastResidual F r : ℝ) := by
  classical
  have within (r : Fin n → Option Bool) :
      ((aliveSet r).card : ℝ)^2 + (edgeBonus (aliveSet r).card : ℝ) ≤ (leastResidual F r : ℝ) := by
    obtain ⟨out,cost,h⟩ := least_attained F r
    have wh := clamp_directed price5 r out (fun x => (h x).trans (ev _))
    rw [cost] at wh
    change (aliveSet r).card^2+edgeBonus (aliveSet r).card ≤ leastResidual F r at wh
    exact_mod_cast wh
  have pos (r : Fin n → Option Bool) : 0 ≤ allWeight p r :=
    Finset.prod_nonneg (fun i _ => by cases h : r i <;> simp only [atom] <;> linarith)
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left (within r) (pos r))
  simp_rw [mul_add] at lower
  rw [Finset.sum_add_distrib] at lower
  have moment := second_live_moment p n
  change (∑ r : Fin n → Option Bool, allWeight p r * (((aliveSet r).card : ℝ)^2)) = _ at moment
  rw [moment] at lower
  have select (k : ℕ) (w : ℝ) : w*(edgeBonus k : ℝ) =
      ∑ j : Fin 16, (edgeBonus j : ℝ)*(if k=(j:ℕ) then w else 0) := by
    by_cases hk : k<16
    · let z : Fin 16 := ⟨k,hk⟩
      have test (j : Fin 16) : k=(j:ℕ) ↔ j=z := by
        change (z:ℕ)=(j:ℕ) ↔ j=z
        constructor
        · intro h
          exact Fin.ext h.symm
        · rintro rfl
          rfl
      simp_rw [test, mul_ite,mul_zero]
      simp [z,mul_comm]
    · have no (j : Fin 16) : k≠(j:ℕ) := by have := j.isLt; omega
      have zero : edgeBonus k=0 := by
        unfold edgeBonus
        repeat' split
        all_goals omega
      simp [no,zero]
  simp_rw [select] at lower
  rw [Finset.sum_comm] at lower
  have extract (j : Fin 16) :
      (∑ r : Fin n → Option Bool, (edgeBonus j : ℝ) *
          (if (aliveSet r).card=(j:ℕ) then allWeight p r else 0)) =
          (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) := by
    rw [←Finset.mul_sum,live_count_mass]
    ring
  simpa only [extract] using lower

theorem balanced_directed_lower (price5 : FiveCost) (m : ℕ) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    ∃ F : DMFormula (2^m), F.leaves=(2^m)^2 ∧
      (p*(2^m:ℕ))^2+(p*(2^m:ℕ))*(1-p) +
        ∑ j : Fin 16, (edgeBonus j : ℝ)*((2^m).choose j : ℝ)*p^(j:ℕ)*(1-p)^(2^m-(j:ℕ)) ≤
        ∑ r : Fin (2^m) → Option Bool, allWeight p r*(leastResidual F r : ℝ) := by
  obtain ⟨F,sz,ev⟩ := balanced_parity m (Finset.univ : Finset (Fin (2^m))) (by simp)
  exact ⟨F,sz,directed_expected price5 F ev p hp h1⟩

end ParityTree


namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit

private theorem chooseCross (n k : ℕ) :
    (n+1).choose (k+1)*(k+1) = (n+1)*n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have z : (1:ℕ).choose (k+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      have w : (0:ℕ).choose (k+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [z,w]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have l := ih k
      have r := ih (k+1)
      have split := congrArg (fun u => (n+1)*u) (Nat.choose_succ_succ n k)
      calc
        _ = ((n+1).choose (k+1)+(n+1).choose (k+2))*(k+2) := by rw [Nat.choose_succ_succ]
        _ = _ := by nlinarith only [l,r,split]

private def chooseSmall (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseSmall n k*(n-k)/(k+1)

private theorem chooseSmall_eq (n k : ℕ) (hk : k≤n) : chooseSmall n k = n.choose k := by
  induction k with
  | zero => simp [chooseSmall]
  | succ k ih =>
    have hkn : k≤n := by omega
    have h := chooseCross n k
    rw [Nat.choose_succ_succ] at h
    have m := congrArg (fun x => x*n.choose k) (Nat.sub_add_cancel hkn)
    have prod : n.choose k*(n-k) = n.choose (k+1)*(k+1) := by nlinarith only [h,m]
    rw [chooseSmall,ih hkn,prod,Nat.mul_div_cancel _ (Nat.succ_pos k)]

-- All data in this predicate are natural numbers. Finite sums have only 16 terms.
private def rawNum (n a q : ℕ) : ℕ :=
  ∑ j : Fin 16, edgeBonus j * chooseSmall n j * a^(j:ℕ) * q^(n-(j:ℕ))

private def numTest (n a q u v : ℕ) : Prop :=
  u*((a*n)^2+(a+q)^2)*(a+q)^n <
    v*((a*n)^2+(a*n)*q)*(a+q)^n + v*(a+q)^2*rawNum n a q

private instance (n a q u v : ℕ) : Decidable (numTest n a q u v) :=
  by unfold numTest; infer_instance

set_option maxHeartbeats 3000000 in
private theorem ratio_test (n a q u v : ℕ) (hn : 15≤n) (hd : 0<a+q) (hv : 0<v)
    (check : numTest n a q u v) :
    let p := (a:ℝ)/(a+q:ℕ)
    (u:ℝ)/v*((p*n)^2+1) <
      (p*n)^2+(p*n)*(1-p) +
        ∑ j : Fin 16, (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) := by
  let d : ℝ := (a+q:ℕ)
  let p := (a:ℝ)/d
  let s : ℝ := (rawNum n a q:ℕ)
  have dn : 0<d := by change (0:ℝ)<((a+q:ℕ):ℝ); exact_mod_cast hd
  have vn : 0<(v:ℝ) := by exact_mod_cast hv
  have d0 : d≠0 := ne_of_gt dn
  have v0 : (v:ℝ)≠0 := ne_of_gt vn
  have e : 1-p=(q:ℝ)/d := by
    change 1-(a:ℝ)/d=(q:ℝ)/d
    field_simp
    dsimp [d]
    push_cast
    ring
  have term (j : Fin 16) :
      (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) =
      ((edgeBonus j * chooseSmall n j * a^(j:ℕ) * q^(n-(j:ℕ)) : ℕ):ℝ)/d^n := by
    have hj : (j:ℕ)≤n := by have := j.isLt; omega
    rw [chooseSmall_eq n j hj,e]
    simp only [p,div_pow,Nat.cast_mul,Nat.cast_pow]
    have power : d^(j:ℕ)*d^(n-(j:ℕ))=d^n := by rw [←pow_add,show (j:ℕ)+(n-(j:ℕ))=n by omega]
    rw [← power]
    field_simp [d0] <;> ring
  have tot :
      (∑ j : Fin 16, (edgeBonus j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ))) = s/d^n := by
    simp_rw [term]
    rw [←Finset.sum_div]
    simp only [s,rawNum,Nat.cast_sum]
  change (u:ℝ)/v*((p*n)^2+1) < (p*n)^2+(p*n)*(1-p)+_
  rw [tot,e]
  have ordered : (u:ℝ)*(((a:ℝ)*n)^2+d^2)*d^n <
       (v:ℝ)*(((a:ℝ)*n)^2+((a:ℝ)*n)*q)*d^n+(v:ℝ)*d^2*s := by
    dsimp only [s,d]
    unfold numTest at check
    exact_mod_cast check
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (mul_pos vn (sq_pos_of_pos dn)) (pow_pos dn n))).mp
  dsimp only [p]
  calc
    _ = (u:ℝ)*(((a:ℝ)*n)^2+d^2)*d^n := by field_simp [d0,v0] <;> ring
    _ < _ := ordered
    _ = _ := by field_simp [d0,v0] <;> ring

/-- A numeric certificate only, reusable apart from the large-width formula. -/
theorem directed_numeric :
    numTest 16384 3 19001 1283948685368 1000000000000 := by decide +kernel

def CoeffExample (m a q u v : ℕ) : Prop :=
  let n := 2^m
  let p := (a:ℝ)/(a+q:ℕ)
  ∃ F : DMFormula n, F.leaves=n^2 ∧
      (u:ℝ)/v*((p*n)^2+1) < ∑ r : Fin n → Option Bool, allWeight p r*(leastResidual F r : ℝ)

private theorem checked_example (price5 : FiveCost) (m a q u v : ℕ) (hn : 15≤2^m) (hd : 0<a+q) (hv : 0<v)
    (check : numTest (2^m) a q u v) : CoeffExample m a q u v := by
  let p := (a:ℝ)/(a+q:ℕ)
  have pos : 0 < ((a+q:ℕ):ℝ) := by exact_mod_cast hd
  obtain ⟨F,sz,h⟩ := balanced_directed_lower price5 m p (div_nonneg (Nat.cast_nonneg _) pos.le)
    ((div_le_one pos).mpr (by exact_mod_cast Nat.le_add_right a q))
  refine ⟨F,sz,?_⟩
  exact (ratio_test (2^m) a q u v hn hd hv check).trans_le h

/-- An explicit 2^14-input balanced formula, live probability 3/19004, and
    ratio strictly greater than 1.283948685368. -/
theorem directed_concrete (price5 : FiveCost) : CoeffExample 14 3 19001 1283948685368 1000000000000 :=
  checked_example price5 14 3 19001 1283948685368 1000000000000 (by decide) (by decide) (by decide) directed_numeric
end ParityTree

namespace ParityTree
theorem exact_five_parity : (five_witness.leaves=28 ∧ ∀ x, five_witness.eval x=par x) ∧ FiveCost :=
  ⟨five_witness_correct, five_leaf_lower⟩
theorem five_formula_lower (F : AndreevFloor.DMFormula 5) (correct : ∀ x, F.eval x=par x) : 28≤F.leaves := by
  have good : Solves (dmTree F) (KW par) := by
    intro x y w
    obtain ⟨i,hx,hy,_⟩ := w
    exact ⟨hx,hy,dm_correct F x y ((correct x).trans hx) ((correct y).trans hy)⟩
  simpa only [dm_cost] using five_leaf_lower (dmTree F) good
theorem exact_five_coefficient : CoeffExample 14 3 19001 1283948685368 1000000000000 :=
  directed_concrete five_leaf_lower
end ParityTree

namespace ParityTree.Binomial

/-- The alternating prefix of the binomial expansion of (1-p)^n. -/
private def prefixSum (n k : Nat) (p : ℝ) :=
  ∑ i∈Finset.range (k+1), (n.choose i : ℝ)*(-p)^i

private theorem step (n k : Nat) (p : ℝ) :
    prefixSum (n+1) (k+1) p=prefixSum n (k+1) p-p*prefixSum n k p := by
  have shift (m : Nat) (f : Nat → ℝ) :
      ∑ i∈Finset.range (m+1),f i=f 0+∑ i∈Finset.range m,f (i+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ];ring
  unfold prefixSum
  rw [shift (k+1) (fun i => ((n+1).choose i : ℝ)*(-p)^i),shift (k+1) (fun i => (n.choose i : ℝ)*(-p)^i)]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,pow_succ]
  rw [Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  rw [←Finset.sum_mul]
  ring

/-- The even truncations bound the probability from above and the odd truncations from below. -/
theorem bounds (n k : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (k%2=0 → (1-p)^n≤prefixSum n k p) ∧ (k%2=1 → prefixSum n k p≤(1-p)^n) := by
  induction n generalizing k with
  | zero =>
    have same : prefixSum 0 k p=1 := by
      unfold prefixSum
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb bn;rw [Nat.choose_eq_zero_of_lt (by omega : 0<b)];simp
      · simp
    simp [same]
  | succ n ih =>
    cases k with
    | zero =>
      have le : (1-p)^(n+1)≤1 := pow_le_one₀ (by linarith) (by linarith)
      simpa [prefixSum] using le
    | succ k =>
      rw [step,pow_succ]
      constructor
      · intro mod
        have e := (ih (k+1)).1 mod
        have o := (ih k).2 (by omega)
        nlinarith only [e,mul_nonneg hp (sub_nonneg.mpr o)]
      · intro mod
        have o := (ih (k+1)).2 mod
        have e := (ih k).1 (by omega)
        nlinarith only [o,mul_nonneg hp (sub_nonneg.mpr e)]

theorem odds (n : Nat) (p : ℝ) (hp : 0≤p) (h1 : p≤1) :
    (∑ i∈Finset.range 42,(n.choose i : ℝ)*(-p)^i)≤(1-p)^n := (bounds n 41 p hp h1).2 (by decide)
end ParityTree.Binomial


namespace ParityTree.HighRatio
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseSmall n k*(n-k)/(k+1)

def fee (i : Nat) : Nat :=
  if i=3 then 1 else if i=5 then 3 else if i=6 then 4 else if i=7 then 3 else
  if i=9 then 3 else if i=10 then 1 else if i=11 then 2 else if i=12 then 1 else
  if i=13 then 2 else if i=14 then 1 else if i=15 then 2 else 0

def massNumer (n a q : Nat) : ℤ :=
  ∑ i∈Finset.range 42, (chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i)

def feeNumer (n a q : Nat) : Nat :=
  ∑ j : Fin 16,fee j*chooseSmall n j*a^j.val*q^(15-j.val)

def relation (n a q u v : Nat) : Prop :=
  let scale : ℤ := ((a+q:Nat):ℤ)^39*(q:ℤ)^15
  0 ≤ massNumer n a q ∧
    (u:ℤ)*(((a*n:Nat):ℤ)^2+((a+q:Nat):ℤ)^2)*scale <
      (v:ℤ)*(((a*n:Nat):ℤ)^2+((a*n*q:Nat):ℤ))*scale + (v:ℤ)*massNumer n a q*(feeNumer n a q:ℤ)

private instance (n a q u v : Nat) : Decidable (relation n a q u v) := by unfold relation;infer_instance

/-- The signed integer certificate clearing the 42-term Bonferroni bound and
    all parity fees up to width fifteen at the selected live probability. -/
theorem numerical : relation (2^40) 518157 (219902325555200000-518157) 1284145251602 1000000000000 := by decide +kernel
end ParityTree.HighRatio

namespace ParityTree.HighRatio
private theorem chooseCross (n k : ℕ) :
    (n+1).choose (k+1)*(k+1) = (n+1)*n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have z : (1:ℕ).choose (k+1+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      have w : (0:ℕ).choose (k+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [z,w]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have l := ih k
      have r := ih (k+1)
      have split := congrArg (fun u => (n+1)*u) (Nat.choose_succ_succ n k)
      calc
        _ = ((n+1).choose (k+1)+(n+1).choose (k+2))*(k+2) := by rw [Nat.choose_succ_succ]
        _ = _ := by nlinarith only [l,r,split]

private theorem chooseSmall_eq (n k : ℕ) (hk : k≤n) : chooseSmall n k = n.choose k := by
  induction k with
  | zero => simp [chooseSmall]
  | succ k ih =>
    have hkn : k≤n := by omega
    have h := chooseCross n k
    rw [Nat.choose_succ_succ] at h
    have m := congrArg (fun x => x*n.choose k) (Nat.sub_add_cancel hkn)
    have prod : n.choose k*(n-k) = n.choose (k+1)*(k+1) := by nlinarith only [h,m]
    rw [chooseSmall,ih hkn,prod,Nat.mul_div_cancel _ (Nat.succ_pos k)]


end ParityTree.HighRatio

namespace ParityTree.HighRatio
set_option maxHeartbeats 4000000 in
theorem ratio_bound (n a q u v : Nat) (hn : 41≤n) (hq : 0<q) (hv : 0<v)
    (cert : relation n a q u v) :
    let p := (a:ℝ)/(a+q:ℕ)
    (u:ℝ)/v*((p*n)^2+1) < (p*n)^2+(p*n)*(1-p) +
        ∑ j : Fin 16, (fee j : ℝ)*(n.choose j : ℝ)*p^(j:ℕ)*(1-p)^(n-(j:ℕ)) := by
  let d : ℝ := (a+q:Nat)
  let p : ℝ := (a:ℝ)/d
  let h : ℝ := 1-p
  let t : ℝ := (massNumer n a q : ℤ)
  let f : ℝ := (feeNumer n a q : ℕ)
  have hd : 0<d := by dsimp [d];exact_mod_cast (show 0<a+q by omega)
  have hQ : 0<(q:ℝ) := by exact_mod_cast hq
  have hV : 0<(v:ℝ) := by exact_mod_cast hv
  have d0 := ne_of_gt hd
  have q0 := ne_of_gt hQ
  have v0 := ne_of_gt hV
  have hEq : h=(q:ℝ)/d := by
    dsimp [h,p];field_simp [d0];dsimp [d];push_cast;ring
  have hp : 0≤p := div_nonneg (Nat.cast_nonneg _) hd.le
  have h1 : p≤1 := by have z:=div_nonneg hQ.le hd.le;dsimp only [h] at hEq;linarith
  have m1 (i : Nat) (hi : i∈Finset.range 42) :
      (n.choose i : ℝ)*(-p)^i*d^41 =
       ((chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i):ℤ) := by
    obtain ib := Finset.mem_range.mp hi
    rw [chooseSmall_eq n i (by omega)]
    have dex : d^41=d^i*d^(41-i) := by rw [←pow_add];congr 1;omega
    push_cast
    rw [show (a:ℝ)+(q:ℝ)=d from (Nat.cast_add a q).symm]
    change (n.choose i : ℝ)*(-((a:ℝ)/d))^i*d^41 = (n.choose i : ℝ)*(-(a:ℝ))^i*d^(41-i)
    rw [dex,←neg_div,div_pow];field_simp [d0] <;> ring
  have mass : t≤h^n*d^41 := by
    have w:=mul_le_mul_of_nonneg_right (Binomial.odds n p hp h1) (pow_nonneg hd.le 41)
    change _ ≤ h^n*d^41 at w
    rw [Finset.sum_mul] at w
    calc
      t = ∑ i∈Finset.range 42, (((chooseSmall n i : ℤ)*(-(a:ℤ))^i*((a+q:Nat):ℤ)^(41-i):ℤ):ℝ) := by
        simp only [t,massNumer,Int.cast_sum]
      _ = _ := (Finset.sum_congr rfl (fun i hi => m1 i hi)).symm
      _ ≤ _ := w
  have m2 (j : Fin 16) :
      (fee j : ℝ)*(n.choose j : ℝ)*p^j.val*h^(n-j.val)*(q:ℝ)^15 =
       h^n*((fee j*chooseSmall n j*a^j.val*q^(15-j.val):Nat):ℝ) := by
    have jb:=j.isLt
    rw [chooseSmall_eq n j (by omega)]
    have sp : h^n=h^j.val*h^(n-j.val) := by rw [←pow_add]; congr 1;omega
    have sq : (q:ℝ)^15=(q:ℝ)^j.val*(q:ℝ)^(15-j.val) := by rw [←pow_add];congr 1;omega
    rw [sp,sq]
    simp only [hEq,p,div_pow,Nat.cast_mul,Nat.cast_pow]
    field_simp [d0] <;> ring
  let S := ∑ j : Fin 16,(fee j : ℝ)*(n.choose j : ℝ)*p^j.val*h^(n-j.val)
  have sc : S*(q:ℝ)^15=h^n*f := by
    dsimp only [S,f,feeNumer]
    push_cast
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simpa only [Nat.cast_mul,Nat.cast_pow] using m2 j)
  have fq : 0≤f := Nat.cast_nonneg _
  have bound : t*f ≤ S*(d^41*(q:ℝ)^15) := by
    calc
      t*f ≤ h^n*d^41*f := mul_le_mul_of_nonneg_right mass fq
      _ = (h^n*f)*d^41 := by ring
      _ = _ := by rw [←sc];ring
  have ordered :
      (u:ℝ)*(((a:ℝ)*n)^2+d^2)*(d^39*(q:ℝ)^15) <
       (v:ℝ)*(((a:ℝ)*n)^2+(a:ℝ)*n*q)*(d^39*(q:ℝ)^15)+(v:ℝ)*t*f := by
    dsimp only [t,f,d]
    exact_mod_cast cert.2
  change (u:ℝ)/v*((p*n)^2+1)<(p*n)^2+(p*n)*h+S
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (mul_pos hV (pow_pos hd 41)) (pow_pos hQ 15))).mp
  calc
    _ = (u:ℝ)*(((a:ℝ)*n)^2+d^2)*(d^39*(q:ℝ)^15) := by dsimp only [p];field_simp [d0,v0] <;> ring
    _ < _ := ordered
    _ ≤ (v:ℝ)*(((a:ℝ)*n)^2+(a:ℝ)*n*q)*(d^39*(q:ℝ)^15)+(v:ℝ)*(S*(d^41*(q:ℝ)^15)) := by
      linarith only [mul_le_mul_of_nonneg_left bound hV.le]
    _ = _ := by rw [hEq];dsimp only [p];field_simp [d0] <;> ring
end ParityTree.HighRatio

namespace ParityTree
set_option maxRecDepth 8192 in
private theorem coefficient_of_relation (m a q u v : Nat)
    (sizeOK : 41≤2^m) (live : 0<q) (den : 0<v)
    (cert : HighRatio.relation (2^m) a q u v) : CoeffExample m a q u v := by
  let p := (a:ℝ)/(a+q:Nat)
  have hpos : 0<((a+q:Nat):ℝ) := by exact_mod_cast (show 0<a+q by omega)
  have hp : 0≤p := div_nonneg (Nat.cast_nonneg _) hpos.le
  have h1 : p≤1 := (div_le_one hpos).mpr (by exact_mod_cast Nat.le_add_right a q)
  obtain ⟨F,sz,lower⟩:=balanced_directed_lower five_leaf_lower m p hp h1
  refine ⟨F,sz,?_⟩
  have rel := HighRatio.ratio_bound (2^m) a q u v sizeOK live den cert
  have feeEq (j : Nat) : HighRatio.fee j=edgeBonus j := by rfl
  simp only [feeEq] at rel
  exact lt_of_lt_of_le rel lower

/-- An explicit balanced parity formula on 2^40 inputs has expected minimum
    residual cost strictly greater than 1.284145251602 times (1+p²L)
    at live probability 518157/219902325555200000. -/
theorem large_coefficient : CoeffExample 40 518157 (219902325555200000-518157) 1284145251602 1000000000000 :=
  coefficient_of_relation _ _ _ _ _ (by decide) (by decide) (by decide) HighRatio.numerical
end ParityTree
