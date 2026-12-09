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
  if k=6 then 1 else
  if k=7 then 2 else
  if k=9 then 2 else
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
    exact width6 P good
  by_cases h7 : k=7
  · subst k
    exact width7 P good
  by_cases h9 : k=9
  · subst k
    exact width9 P good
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
    numTest 16384 3 20477 1270915918088 1000000000000 := by decide +kernel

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

/-- An explicit 2^14-input balanced formula, live probability 3/20480, and
    ratio strictly greater than 1.270915918088. -/
theorem directed_concrete (price5 : FiveCost) : CoeffExample 14 3 20477 1270915918088 1000000000000 :=
  checked_example price5 14 3 20477 1270915918088 1000000000000 (by decide) (by decide) (by decide) directed_numeric
end ParityTree
