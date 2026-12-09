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
  have good : ∀ i j : Fin 4, i≠j → KW par (odd3 i) (even3 j) (missingBit i j) := by decide
  let Q := remap P odd3 even3 id
  have q := threeTree Q (fun i j ne => by
    have answer := (h (odd3 i) (even3 j) ⟨_,good i j ne⟩).2.2
    simpa only [Q,remap_run,id_eq] using unique i j _ ne answer)
  simpa only [Q,remap_cost] using q

end ParityTree
