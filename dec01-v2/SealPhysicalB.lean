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
  simp only [first,(d 0 : decide (m≤ move0 m)=true),(e 0 : decide (m≤~~~(move0 m))=true),(d 1 : decide (m≤ move1 m)=true),(e 1 : decide (m≤~~~(move1 m))=true),(d 2 : decide (m≤ move2 m)=true),(e 2 : decide (m≤~~~(move2 m))=true),(d 3 : decide (m≤ move3 m)=true),(e 3 : decide (m≤~~~(move3 m))=true),(d 4 : decide (m≤ move4 m)=true),(e 4 : decide (m≤~~~(move4 m))=true),(d 5 : decide (m≤ move5 m)=true),(e 5 : decide (m≤~~~(move5 m))=true),(d 6 : decide (m≤ move6 m)=true),(e 6 : decide (m≤~~~(move6 m))=true),(d 7 : decide (m≤ move7 m)=true),(e 7 : decide (m≤~~~(move7 m))=true),(d 8 : decide (m≤ move8 m)=true),(e 8 : decide (m≤~~~(move8 m))=true),(d 9 : decide (m≤ move9 m)=true),(e 9 : decide (m≤~~~(move9 m))=true),(d 10 : decide (m≤ move10 m)=true),(e 10 : decide (m≤~~~(move10 m))=true),(d 11 : decide (m≤ move11 m)=true),(e 11 : decide (m≤~~~(move11 m))=true),(d 12 : decide (m≤ move12 m)=true),(e 12 : decide (m≤~~~(move12 m))=true),(d 13 : decide (m≤ move13 m)=true),(e 13 : decide (m≤~~~(move13 m))=true),(d 14 : decide (m≤ move14 m)=true),(e 14 : decide (m≤~~~(move14 m))=true),(d 15 : decide (m≤ move15 m)=true),(e 15 : decide (m≤~~~(move15 m))=true),(d 16 : decide (m≤ move16 m)=true),(e 16 : decide (m≤~~~(move16 m))=true),Bool.true_and]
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
  change chart true i (Q.run _ _) ≠ chart false j (Q.run _ _)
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
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  all_goals first | exact ⟨0,a,b⟩ | exact ⟨1,a,b⟩ | exact ⟨2,a,b⟩ | exact ⟨3,a,b⟩ | exact ⟨4,a,b⟩ | exact ⟨5,a,b⟩ | exact ⟨6,a,b⟩ | exact ⟨7,a,b⟩ | exact ⟨8,a,b⟩ | exact ⟨9,a,b⟩ | exact ⟨10,a,b⟩ | exact ⟨11,a,b⟩ | exact ⟨12,a,b⟩ | exact ⟨13,a,b⟩ | exact ⟨14,a,b⟩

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
  have found : caseFound m l=true := by simpa [nm] using yes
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
