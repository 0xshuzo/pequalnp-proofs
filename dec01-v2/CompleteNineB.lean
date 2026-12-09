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
