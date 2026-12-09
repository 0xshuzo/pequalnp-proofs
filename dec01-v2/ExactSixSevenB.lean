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
open AndreevFloor
private theorem signedSix (f : DMFormula 6) (h : ∀ x,f.eval x=par x) : 40≤f.leaves := by
  have t:=Six.exact_six_lower (dmTree f) (by
    intro x y why
    obtain ⟨i,px,py,_⟩:=why
    exact ⟨px,py,dm_correct f x y ((h x).trans px) ((h y).trans py)⟩)
  simpa only [dm_cost] using t
theorem six_and_seven :
    (∀ f : DMFormula 6, (∀ x,f.eval x=par x) → 40≤f.leaves) ∧
    (∀ f : DMFormula 7, (∀ x,f.eval x=par x) → 52≤f.leaves) ∧
    (∃ f : DMFormula 6,f.leaves=40 ∧ ∀ x,f.eval x=par x) ∧
    (∃ f : DMFormula 7,f.leaves=52 ∧ ∀ x,f.eval x=par x) := by
  refine ⟨signedSix,Elimination.seven_from_six Six.exact_six_lower,?_,?_⟩
  · obtain ⟨f,p,h⟩:=near_parity 2 (Finset.univ : Finset (Fin 6)) (by decide) (by decide)
    refine ⟨f,?_,?_⟩
    · change f.leaves+32=72 at p;omega
    · simpa [partParity,par] using h
  · obtain ⟨f,p,h⟩:=near_parity 2 (Finset.univ : Finset (Fin 7)) (by decide) (by decide)
    refine ⟨f,?_,?_⟩
    · change f.leaves+32=84 at p;omega
    · simpa [partParity,par] using h
theorem exact_seven_tree (p : Prot (Word 7) (Word 7) (Fin 7)) (h : Solves p (KW par)) :
    52≤p.leaves := by
  obtain ⟨f,c,e⟩:=parity_tree_formula p h (by decide)
  exact (six_and_seven.2.1 f e).trans c
end ParityTree
