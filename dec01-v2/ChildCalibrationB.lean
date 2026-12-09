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

end ParityTree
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



set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private def code6 (w : Nat) : Word 6 := fun j => w.testBit j.val
private def left6 (m : Nat) : Finset (Word 6) :=
  ((Finset.range 32).filter (fun j => m.testBit j)).image (fun j =>
    code6 (2*j + (if (j.testBit 0 ^^ j.testBit 1 ^^ j.testBit 2 ^^ j.testBit 3 ^^ j.testBit 4) then 1 else 0)))
private def odd6 : Finset (Word 6) :=
  ((Finset.range 64).filter (fun w => par (code6 w)=true)).image code6

private theorem oneCharge (s : List Nat) (g p : Nat) (positive : 0<g)
    (hs : s.sum=g) (short : ¬2≤ s.length) : area s+p*s.length=g*g+p := by
  cases s with
  | nil => simp at hs; omega
  | cons e q =>
    cases q with
    | nil => simp at hs; subst e; simp [area,pow_two]
    | cons f t => simp at short

private theorem accum12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 T : Nat}
    (h0:a0≤x0) (h1:a1≤x1) (h2:a2≤x2) (h3:a3≤x3) (h4:a4≤x4) (h5:a5≤x5) (h6:a6≤x6) (h7:a7≤x7) (h8:a8≤x8) (h9:a9≤x9) (h10:a10≤x10) (h11:a11≤x11) (hh:T≤(a0+a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11)) : T≤(x0+x1+x2+x3+x4+x5+x6+x7+x8+x9+x10+x11) := by omega
private theorem fee7_256 (s : List Nat) (hs : s.sum=7) :
    305≤area s+256*s.length ∧ (2≤ s.length → 537≤area s+256*s.length) := by
  have strong (l : 2≤ s.length) : 537≤area s+256*s.length := by
    have a0 := areaSupport s 0
    rw [hs] at a0
    have a1 := areaSupport s 1
    rw [hs] at a1
    have a2 := areaSupport s 2
    rw [hs] at a2
    have a3 := areaSupport s 3
    rw [hs] at a3
    omega
  refine ⟨?_,strong⟩
  by_cases l : 2≤ s.length
  · have h := strong l; omega
  · rw [oneCharge s 7 256 (by decide) hs l]; decide
theorem canonicalCalibrationBLeft (P : Prot (Word 6) (Word 6) (Fin 6))
    (h : ∀ x∈left6 8388096, ∀ y∈odd6, x (P.run x y) ≠ y (P.run x y)) : 18≤P.leaves := by
  obtain ⟨bins,hl,ha,hs,conflict⟩ := conflict_bags P (left6 8388096) odd6 h
  have size : (left6 8388096).card*odd6.card=448 := by decide +kernel
  rw [size] at ha
  have num0 : (edges (left6 8388096) odd6 (0,false)).card=7 := by decide +kernel
  have a0 := fee7_256 (bins (0,false)) ((hs (0,false)).trans num0)
  have num1 : (edges (left6 8388096) odd6 (0,true)).card=7 := by decide +kernel
  have a1 := fee7_256 (bins (0,true)) ((hs (0,true)).trans num1)
  have num2 : (edges (left6 8388096) odd6 (1,false)).card=7 := by decide +kernel
  have a2 := fee7_256 (bins (1,false)) ((hs (1,false)).trans num2)
  have num3 : (edges (left6 8388096) odd6 (1,true)).card=7 := by decide +kernel
  have a3 := fee7_256 (bins (1,true)) ((hs (1,true)).trans num3)
  have num4 : (edges (left6 8388096) odd6 (2,false)).card=7 := by decide +kernel
  have a4 := fee7_256 (bins (2,false)) ((hs (2,false)).trans num4)
  have num5 : (edges (left6 8388096) odd6 (2,true)).card=7 := by decide +kernel
  have a5 := fee7_256 (bins (2,true)) ((hs (2,true)).trans num5)
  have num6 : (edges (left6 8388096) odd6 (3,false)).card=7 := by decide +kernel
  have a6 := fee7_256 (bins (3,false)) ((hs (3,false)).trans num6)
  have num7 : (edges (left6 8388096) odd6 (3,true)).card=7 := by decide +kernel
  have a7 := fee7_256 (bins (3,true)) ((hs (3,true)).trans num7)
  have num8 : (edges (left6 8388096) odd6 (4,false)).card=7 := by decide +kernel
  have a8 := fee7_256 (bins (4,false)) ((hs (4,false)).trans num8)
  have num9 : (edges (left6 8388096) odd6 (4,true)).card=7 := by decide +kernel
  have a9 := fee7_256 (bins (4,true)) ((hs (4,true)).trans num9)
  have num10 : (edges (left6 8388096) odd6 (5,false)).card=7 := by decide +kernel
  have a10 := fee7_256 (bins (5,false)) ((hs (5,false)).trans num10)
  have num11 : (edges (left6 8388096) odd6 (5,true)).card=7 := by decide +kernel
  have a11 := fee7_256 (bins (5,true)) ((hs (5,true)).trans num11)
  have e0_2 := conflict (0,false) (1,false) (by
    refine ⟨by decide, code6 20,code6 30,code6 29,?_⟩
    decide +kernel)
  have e0_3 := conflict (0,false) (1,true) (by
    refine ⟨by decide, code6 18,code6 20,code6 23,?_⟩
    decide +kernel)
  have e0_4 := conflict (0,false) (2,false) (by
    refine ⟨by decide, code6 18,code6 30,code6 27,?_⟩
    decide +kernel)
  have e0_5 := conflict (0,false) (2,true) (by
    refine ⟨by decide, code6 20,code6 18,code6 23,?_⟩
    decide +kernel)
  have e0_6 := conflict (0,false) (3,false) (by
    refine ⟨by decide, code6 18,code6 30,code6 23,?_⟩
    decide +kernel)
  have e0_7 := conflict (0,false) (3,true) (by
    refine ⟨by decide, code6 24,code6 18,code6 27,?_⟩
    decide +kernel)
  have e1_2 := conflict (0,true) (1,false) (by
    refine ⟨by decide, code6 29,code6 23,code6 20,?_⟩
    decide +kernel)
  have e1_3 := conflict (0,true) (1,true) (by
    refine ⟨by decide, code6 23,code6 29,code6 30,?_⟩
    decide +kernel)
  have e1_4 := conflict (0,true) (2,false) (by
    refine ⟨by decide, code6 27,code6 23,code6 18,?_⟩
    decide +kernel)
  have e1_5 := conflict (0,true) (2,true) (by
    refine ⟨by decide, code6 23,code6 27,code6 30,?_⟩
    decide +kernel)
  have e1_6 := conflict (0,true) (3,false) (by
    refine ⟨by decide, code6 23,code6 27,code6 18,?_⟩
    decide +kernel)
  have e1_7 := conflict (0,true) (3,true) (by
    refine ⟨by decide, code6 27,code6 23,code6 30,?_⟩
    decide +kernel)
  have e2_4 := conflict (1,false) (2,false) (by
    refine ⟨by decide, code6 24,code6 20,code6 18,?_⟩
    decide +kernel)
  have e2_5 := conflict (1,false) (2,true) (by
    refine ⟨by decide, code6 20,code6 24,code6 30,?_⟩
    decide +kernel)
  have e2_6 := conflict (1,false) (3,false) (by
    refine ⟨by decide, code6 20,code6 24,code6 18,?_⟩
    decide +kernel)
  have e2_7 := conflict (1,false) (3,true) (by
    refine ⟨by decide, code6 24,code6 20,code6 30,?_⟩
    decide +kernel)
  have e3_4 := conflict (1,true) (2,false) (by
    refine ⟨by decide, code6 18,code6 30,code6 24,?_⟩
    decide +kernel)
  have e3_5 := conflict (1,true) (2,true) (by
    refine ⟨by decide, code6 23,code6 18,code6 20,?_⟩
    decide +kernel)
  have e3_6 := conflict (1,true) (3,false) (by
    refine ⟨by decide, code6 18,code6 30,code6 20,?_⟩
    decide +kernel)
  have e3_7 := conflict (1,true) (3,true) (by
    refine ⟨by decide, code6 27,code6 18,code6 24,?_⟩
    decide +kernel)
  have e4_6 := conflict (2,false) (3,false) (by
    refine ⟨by decide, code6 18,code6 24,code6 20,?_⟩
    decide +kernel)
  have e4_7 := conflict (2,false) (3,true) (by
    refine ⟨by decide, code6 24,code6 18,code6 30,?_⟩
    decide +kernel)
  have total : 4801≤((area (bins (0,false))+256*(bins (0,false)).length)+(area (bins (0,true))+256*(bins (0,true)).length)+(area (bins (1,false))+256*(bins (1,false)).length)+(area (bins (1,true))+256*(bins (1,true)).length)+(area (bins (2,false))+256*(bins (2,false)).length)+(area (bins (2,true))+256*(bins (2,true)).length)+(area (bins (3,false))+256*(bins (3,false)).length)+(area (bins (3,true))+256*(bins (3,true)).length)+(area (bins (4,false))+256*(bins (4,false)).length)+(area (bins (4,true))+256*(bins (4,true)).length)+(area (bins (5,false))+256*(bins (5,false)).length)+(area (bins (5,true))+256*(bins (5,true)).length)) := by
    by_cases z0 : 2≤(bins (0,false)).length
    ·
      by_cases z1 : 2≤(bins (0,true)).length
      ·
        by_cases z2 : 2≤(bins (1,false)).length
        ·
          by_cases z3 : 2≤(bins (1,true)).length
          ·
            by_cases z4 : 2≤(bins (2,false)).length
            ·
              exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) a5.1 a6.1 a7.1 a8.1 a9.1 a10.1 a11.1 (by decide)
            ·
              have z6 := e4_6.resolve_left z4
              have z7 := e4_7.resolve_left z4
              exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) a4.1 a5.1 (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 a11.1 (by decide)
          ·
            have z4 := e3_4.resolve_left z3
            have z5 := e3_5.resolve_left z3
            have z6 := e3_6.resolve_left z3
            have z7 := e3_7.resolve_left z3
            exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) a3.1 (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 a11.1 (by decide)
        ·
          have z4 := e2_4.resolve_left z2
          have z5 := e2_5.resolve_left z2
          have z6 := e2_6.resolve_left z2
          have z7 := e2_7.resolve_left z2
          exact accum12 (a0.2 z0) (a1.2 z1) a2.1 a3.1 (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 a11.1 (by decide)
      ·
        have z2 := e1_2.resolve_left z1
        have z3 := e1_3.resolve_left z1
        have z4 := e1_4.resolve_left z1
        have z5 := e1_5.resolve_left z1
        have z6 := e1_6.resolve_left z1
        have z7 := e1_7.resolve_left z1
        exact accum12 (a0.2 z0) a1.1 (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 a11.1 (by decide)
    ·
      have z2 := e0_2.resolve_left z0
      have z3 := e0_3.resolve_left z0
      have z4 := e0_4.resolve_left z0
      have z5 := e0_5.resolve_left z0
      have z6 := e0_6.resolve_left z0
      have z7 := e0_7.resolve_left z0
      exact accum12 a0.1 a1.1 (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 a11.1 (by decide)
  have cols : (∑ i, (area (bins i)+256*(bins i).length))=((area (bins (0,false))+256*(bins (0,false)).length)+(area (bins (0,true))+256*(bins (0,true)).length)+(area (bins (1,false))+256*(bins (1,false)).length)+(area (bins (1,true))+256*(bins (1,true)).length)+(area (bins (2,false))+256*(bins (2,false)).length)+(area (bins (2,true))+256*(bins (2,true)).length)+(area (bins (3,false))+256*(bins (3,false)).length)+(area (bins (3,true))+256*(bins (3,true)).length)+(area (bins (4,false))+256*(bins (4,false)).length)+(area (bins (4,true))+256*(bins (4,true)).length)+(area (bins (5,false))+256*(bins (5,false)).length)+(area (bins (5,true))+256*(bins (5,true)).length)) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ,Fintype.sum_bool,add_assoc,add_comm,add_left_comm]
  rw [←cols, Finset.sum_add_distrib, ←Finset.mul_sum] at total
  change (∑ g,area (bins g))≤_ at ha
  omega
private theorem fee9_256 (s : List Nat) (hs : s.sum=9) :
    337≤area s+256*s.length ∧ (2≤ s.length → 553≤area s+256*s.length) := by
  have strong (l : 2≤ s.length) : 553≤area s+256*s.length := by
    have a0 := areaSupport s 0
    rw [hs] at a0
    have a1 := areaSupport s 1
    rw [hs] at a1
    have a2 := areaSupport s 2
    rw [hs] at a2
    have a3 := areaSupport s 3
    rw [hs] at a3
    have a4 := areaSupport s 4
    rw [hs] at a4
    omega
  refine ⟨?_,strong⟩
  by_cases l : 2≤ s.length
  · have h := strong l; omega
  · rw [oneCharge s 9 256 (by decide) hs l]; decide
theorem canonicalCalibrationBRight (P : Prot (Word 6) (Word 6) (Fin 6))
    (h : ∀ x∈left6 4286579199, ∀ y∈odd6, x (P.run x y) ≠ y (P.run x y)) : 22≤P.leaves := by
  obtain ⟨bins,hl,ha,hs,conflict⟩ := conflict_bags P (left6 4286579199) odd6 h
  have size : (left6 4286579199).card*odd6.card=576 := by decide +kernel
  rw [size] at ha
  have num0 : (edges (left6 4286579199) odd6 (0,false)).card=9 := by decide +kernel
  have a0 := fee9_256 (bins (0,false)) ((hs (0,false)).trans num0)
  have num1 : (edges (left6 4286579199) odd6 (0,true)).card=9 := by decide +kernel
  have a1 := fee9_256 (bins (0,true)) ((hs (0,true)).trans num1)
  have num2 : (edges (left6 4286579199) odd6 (1,false)).card=9 := by decide +kernel
  have a2 := fee9_256 (bins (1,false)) ((hs (1,false)).trans num2)
  have num3 : (edges (left6 4286579199) odd6 (1,true)).card=9 := by decide +kernel
  have a3 := fee9_256 (bins (1,true)) ((hs (1,true)).trans num3)
  have num4 : (edges (left6 4286579199) odd6 (2,false)).card=9 := by decide +kernel
  have a4 := fee9_256 (bins (2,false)) ((hs (2,false)).trans num4)
  have num5 : (edges (left6 4286579199) odd6 (2,true)).card=9 := by decide +kernel
  have a5 := fee9_256 (bins (2,true)) ((hs (2,true)).trans num5)
  have num6 : (edges (left6 4286579199) odd6 (3,false)).card=9 := by decide +kernel
  have a6 := fee9_256 (bins (3,false)) ((hs (3,false)).trans num6)
  have num7 : (edges (left6 4286579199) odd6 (3,true)).card=9 := by decide +kernel
  have a7 := fee9_256 (bins (3,true)) ((hs (3,true)).trans num7)
  have num8 : (edges (left6 4286579199) odd6 (4,false)).card=9 := by decide +kernel
  have a8 := fee9_256 (bins (4,false)) ((hs (4,false)).trans num8)
  have num9 : (edges (left6 4286579199) odd6 (4,true)).card=9 := by decide +kernel
  have a9 := fee9_256 (bins (4,true)) ((hs (4,true)).trans num9)
  have num10 : (edges (left6 4286579199) odd6 (5,false)).card=9 := by decide +kernel
  have a10 := fee9_256 (bins (5,false)) ((hs (5,false)).trans num10)
  have num11 : (edges (left6 4286579199) odd6 (5,true)).card=9 := by decide +kernel
  have a11 := fee9_256 (bins (5,true)) ((hs (5,true)).trans num11)
  have e0_2 := conflict (0,false) (1,false) (by
    refine ⟨by decide, code6 0,code6 6,code6 5,?_⟩
    decide +kernel)
  have e0_3 := conflict (0,false) (1,true) (by
    refine ⟨by decide, code6 6,code6 0,code6 3,?_⟩
    decide +kernel)
  have e0_4 := conflict (0,false) (2,false) (by
    refine ⟨by decide, code6 0,code6 6,code6 3,?_⟩
    decide +kernel)
  have e0_5 := conflict (0,false) (2,true) (by
    refine ⟨by decide, code6 6,code6 0,code6 5,?_⟩
    decide +kernel)
  have e0_6 := conflict (0,false) (3,false) (by
    refine ⟨by decide, code6 0,code6 10,code6 3,?_⟩
    decide +kernel)
  have e0_7 := conflict (0,false) (3,true) (by
    refine ⟨by decide, code6 10,code6 0,code6 9,?_⟩
    decide +kernel)
  have e0_9 := conflict (0,false) (4,true) (by
    refine ⟨by decide, code6 48,code6 0,code6 17,?_⟩
    decide +kernel)
  have e0_10 := conflict (0,false) (5,false) (by
    refine ⟨by decide, code6 0,code6 46,code6 15,?_⟩
    decide +kernel)
  have e1_2 := conflict (0,true) (1,false) (by
    refine ⟨by decide, code6 5,code6 3,code6 0,?_⟩
    decide +kernel)
  have e1_3 := conflict (0,true) (1,true) (by
    refine ⟨by decide, code6 3,code6 5,code6 6,?_⟩
    decide +kernel)
  have e1_4 := conflict (0,true) (2,false) (by
    refine ⟨by decide, code6 3,code6 5,code6 0,?_⟩
    decide +kernel)
  have e1_5 := conflict (0,true) (2,true) (by
    refine ⟨by decide, code6 5,code6 3,code6 6,?_⟩
    decide +kernel)
  have e1_6 := conflict (0,true) (3,false) (by
    refine ⟨by decide, code6 3,code6 9,code6 0,?_⟩
    decide +kernel)
  have e1_7 := conflict (0,true) (3,true) (by
    refine ⟨by decide, code6 9,code6 3,code6 10,?_⟩
    decide +kernel)
  have e1_8 := conflict (0,true) (4,false) (by
    refine ⟨by decide, code6 3,code6 17,code6 0,?_⟩
    decide +kernel)
  have e1_11 := conflict (0,true) (5,true) (by
    refine ⟨by decide, code6 51,code6 15,code6 46,?_⟩
    decide +kernel)
  have e2_4 := conflict (1,false) (2,false) (by
    refine ⟨by decide, code6 0,code6 5,code6 3,?_⟩
    decide +kernel)
  have e2_5 := conflict (1,false) (2,true) (by
    refine ⟨by decide, code6 5,code6 0,code6 6,?_⟩
    decide +kernel)
  have e2_6 := conflict (1,false) (3,false) (by
    refine ⟨by decide, code6 0,code6 9,code6 3,?_⟩
    decide +kernel)
  have e2_7 := conflict (1,false) (3,true) (by
    refine ⟨by decide, code6 9,code6 0,code6 10,?_⟩
    decide +kernel)
  have e2_8 := conflict (1,false) (4,false) (by
    refine ⟨by decide, code6 0,code6 17,code6 3,?_⟩
    decide +kernel)
  have e2_11 := conflict (1,false) (5,true) (by
    refine ⟨by decide, code6 48,code6 12,code6 46,?_⟩
    decide +kernel)
  have e3_4 := conflict (1,true) (2,false) (by
    refine ⟨by decide, code6 3,code6 6,code6 0,?_⟩
    decide +kernel)
  have e3_5 := conflict (1,true) (2,true) (by
    refine ⟨by decide, code6 6,code6 3,code6 5,?_⟩
    decide +kernel)
  have e3_6 := conflict (1,true) (3,false) (by
    refine ⟨by decide, code6 3,code6 10,code6 0,?_⟩
    decide +kernel)
  have e3_7 := conflict (1,true) (3,true) (by
    refine ⟨by decide, code6 10,code6 3,code6 9,?_⟩
    decide +kernel)
  have e3_9 := conflict (1,true) (4,true) (by
    refine ⟨by decide, code6 51,code6 3,code6 17,?_⟩
    decide +kernel)
  have e3_10 := conflict (1,true) (5,false) (by
    refine ⟨by decide, code6 3,code6 46,code6 12,?_⟩
    decide +kernel)
  have e4_6 := conflict (2,false) (3,false) (by
    refine ⟨by decide, code6 0,code6 9,code6 5,?_⟩
    decide +kernel)
  have e4_7 := conflict (2,false) (3,true) (by
    refine ⟨by decide, code6 9,code6 0,code6 12,?_⟩
    decide +kernel)
  have e4_8 := conflict (2,false) (4,false) (by
    refine ⟨by decide, code6 0,code6 17,code6 5,?_⟩
    decide +kernel)
  have e4_11 := conflict (2,false) (5,true) (by
    refine ⟨by decide, code6 48,code6 10,code6 46,?_⟩
    decide +kernel)
  have e5_6 := conflict (2,true) (3,false) (by
    refine ⟨by decide, code6 5,code6 12,code6 0,?_⟩
    decide +kernel)
  have e5_7 := conflict (2,true) (3,true) (by
    refine ⟨by decide, code6 12,code6 5,code6 9,?_⟩
    decide +kernel)
  have e5_9 := conflict (2,true) (4,true) (by
    refine ⟨by decide, code6 53,code6 5,code6 17,?_⟩
    decide +kernel)
  have e5_10 := conflict (2,true) (5,false) (by
    refine ⟨by decide, code6 5,code6 46,code6 10,?_⟩
    decide +kernel)
  have e6_8 := conflict (3,false) (4,false) (by
    refine ⟨by decide, code6 0,code6 17,code6 9,?_⟩
    decide +kernel)
  have e6_11 := conflict (3,false) (5,true) (by
    refine ⟨by decide, code6 48,code6 6,code6 46,?_⟩
    decide +kernel)
  have e7_9 := conflict (3,true) (4,true) (by
    refine ⟨by decide, code6 57,code6 9,code6 17,?_⟩
    decide +kernel)
  have e7_10 := conflict (3,true) (5,false) (by
    refine ⟨by decide, code6 9,code6 46,code6 6,?_⟩
    decide +kernel)
  have e8_11 := conflict (4,false) (5,true) (by
    refine ⟨by decide, code6 46,code6 0,code6 48,?_⟩
    decide +kernel)
  have total : 5953≤((area (bins (0,false))+256*(bins (0,false)).length)+(area (bins (0,true))+256*(bins (0,true)).length)+(area (bins (1,false))+256*(bins (1,false)).length)+(area (bins (1,true))+256*(bins (1,true)).length)+(area (bins (2,false))+256*(bins (2,false)).length)+(area (bins (2,true))+256*(bins (2,true)).length)+(area (bins (3,false))+256*(bins (3,false)).length)+(area (bins (3,true))+256*(bins (3,true)).length)+(area (bins (4,false))+256*(bins (4,false)).length)+(area (bins (4,true))+256*(bins (4,true)).length)+(area (bins (5,false))+256*(bins (5,false)).length)+(area (bins (5,true))+256*(bins (5,true)).length)) := by
    by_cases z0 : 2≤(bins (0,false)).length
    ·
      by_cases z1 : 2≤(bins (0,true)).length
      ·
        by_cases z2 : 2≤(bins (1,false)).length
        ·
          by_cases z3 : 2≤(bins (1,true)).length
          ·
            by_cases z4 : 2≤(bins (2,false)).length
            ·
              by_cases z5 : 2≤(bins (2,true)).length
              ·
                by_cases z6 : 2≤(bins (3,false)).length
                ·
                  by_cases z7 : 2≤(bins (3,true)).length
                  ·
                    by_cases z8 : 2≤(bins (4,false)).length
                    ·
                      exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) a9.1 a10.1 a11.1 (by decide)
                    ·
                      have z11 := e8_11.resolve_left z8
                      exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 a9.1 a10.1 (a11.2 z11) (by decide)
                  ·
                    have z9 := e7_9.resolve_left z7
                    have z10 := e7_10.resolve_left z7
                    exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) a7.1 a8.1 (a9.2 z9) (a10.2 z10) a11.1 (by decide)
                ·
                  have z8 := e6_8.resolve_left z6
                  have z11 := e6_11.resolve_left z6
                  by_cases z7 : 2≤(bins (3,true)).length
                  ·
                    exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) a6.1 (a7.2 z7) (a8.2 z8) a9.1 a10.1 (a11.2 z11) (by decide)
                  ·
                    have z9 := e7_9.resolve_left z7
                    have z10 := e7_10.resolve_left z7
                    exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) a6.1 a7.1 (a8.2 z8) (a9.2 z9) (a10.2 z10) (a11.2 z11) (by decide)
              ·
                have z6 := e5_6.resolve_left z5
                have z7 := e5_7.resolve_left z5
                have z9 := e5_9.resolve_left z5
                have z10 := e5_10.resolve_left z5
                exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) a5.1 (a6.2 z6) (a7.2 z7) a8.1 (a9.2 z9) (a10.2 z10) a11.1 (by decide)
            ·
              have z6 := e4_6.resolve_left z4
              have z7 := e4_7.resolve_left z4
              have z8 := e4_8.resolve_left z4
              have z11 := e4_11.resolve_left z4
              by_cases z5 : 2≤(bins (2,true)).length
              ·
                exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) a4.1 (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) a9.1 a10.1 (a11.2 z11) (by decide)
              ·
                have z9 := e5_9.resolve_left z5
                have z10 := e5_10.resolve_left z5
                exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) (a3.2 z3) a4.1 a5.1 (a6.2 z6) (a7.2 z7) (a8.2 z8) (a9.2 z9) (a10.2 z10) (a11.2 z11) (by decide)
          ·
            have z4 := e3_4.resolve_left z3
            have z5 := e3_5.resolve_left z3
            have z6 := e3_6.resolve_left z3
            have z7 := e3_7.resolve_left z3
            have z9 := e3_9.resolve_left z3
            have z10 := e3_10.resolve_left z3
            exact accum12 (a0.2 z0) (a1.2 z1) (a2.2 z2) a3.1 (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 (a9.2 z9) (a10.2 z10) a11.1 (by decide)
        ·
          have z4 := e2_4.resolve_left z2
          have z5 := e2_5.resolve_left z2
          have z6 := e2_6.resolve_left z2
          have z7 := e2_7.resolve_left z2
          have z8 := e2_8.resolve_left z2
          have z11 := e2_11.resolve_left z2
          by_cases z3 : 2≤(bins (1,true)).length
          ·
            exact accum12 (a0.2 z0) (a1.2 z1) a2.1 (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) a9.1 a10.1 (a11.2 z11) (by decide)
          ·
            have z9 := e3_9.resolve_left z3
            have z10 := e3_10.resolve_left z3
            exact accum12 (a0.2 z0) (a1.2 z1) a2.1 a3.1 (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) (a9.2 z9) (a10.2 z10) (a11.2 z11) (by decide)
      ·
        have z2 := e1_2.resolve_left z1
        have z3 := e1_3.resolve_left z1
        have z4 := e1_4.resolve_left z1
        have z5 := e1_5.resolve_left z1
        have z6 := e1_6.resolve_left z1
        have z7 := e1_7.resolve_left z1
        have z8 := e1_8.resolve_left z1
        have z11 := e1_11.resolve_left z1
        exact accum12 (a0.2 z0) a1.1 (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) a9.1 a10.1 (a11.2 z11) (by decide)
    ·
      have z2 := e0_2.resolve_left z0
      have z3 := e0_3.resolve_left z0
      have z4 := e0_4.resolve_left z0
      have z5 := e0_5.resolve_left z0
      have z6 := e0_6.resolve_left z0
      have z7 := e0_7.resolve_left z0
      have z9 := e0_9.resolve_left z0
      have z10 := e0_10.resolve_left z0
      by_cases z1 : 2≤(bins (0,true)).length
      ·
        exact accum12 a0.1 (a1.2 z1) (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) a8.1 (a9.2 z9) (a10.2 z10) a11.1 (by decide)
      ·
        have z8 := e1_8.resolve_left z1
        have z11 := e1_11.resolve_left z1
        exact accum12 a0.1 a1.1 (a2.2 z2) (a3.2 z3) (a4.2 z4) (a5.2 z5) (a6.2 z6) (a7.2 z7) (a8.2 z8) (a9.2 z9) (a10.2 z10) (a11.2 z11) (by decide)
  have cols : (∑ i, (area (bins i)+256*(bins i).length))=((area (bins (0,false))+256*(bins (0,false)).length)+(area (bins (0,true))+256*(bins (0,true)).length)+(area (bins (1,false))+256*(bins (1,false)).length)+(area (bins (1,true))+256*(bins (1,true)).length)+(area (bins (2,false))+256*(bins (2,false)).length)+(area (bins (2,true))+256*(bins (2,true)).length)+(area (bins (3,false))+256*(bins (3,false)).length)+(area (bins (3,true))+256*(bins (3,true)).length)+(area (bins (4,false))+256*(bins (4,false)).length)+(area (bins (4,true))+256*(bins (4,true)).length)+(area (bins (5,false))+256*(bins (5,false)).length)+(area (bins (5,true))+256*(bins (5,true)).length)) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ,Fintype.sum_bool,add_assoc,add_comm,add_left_comm]
  rw [←cols, Finset.sum_add_distrib, ←Finset.mul_sum] at total
  change (∑ g,area (bins g))≤_ at ha
  omega
end ParityTree
