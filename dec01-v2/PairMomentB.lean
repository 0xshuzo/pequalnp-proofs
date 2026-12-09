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
def numerator (r u : Nat) : ℤ := 256*(r:ℤ)*u-256*r-80*(r:ℤ)^2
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
namespace ParityTree.Walsh
private def pairNine (i j : Fin 9) : Word 9 := fun a => decide (a=i ∨ a=j)
private def copairNine (i j : Fin 9) : Word 9 := fun a => !(pairNine i j a)
private def extraPair (i j : Fin 9) (s : Word 9) : ℤ :=
    80*(hit s noneNine+hit s allNine)+24*(hit s (pairNine i j)+hit s (copairNine i j))
private theorem floorMode : ∀ s : Word 9,1≤(eigen s)^2 := by decide +kernel
private theorem eigPair : ∀ i j : Fin 9,i≠j → eigen (pairNine i j)=5 ∧ eigen (copairNine i j)= -5 := by decide +kernel
private theorem modesPair (s : Word 9) (i j : Fin 9) (ne : i≠j) : 1+extraPair i j s≤(eigen s)^2 := by
  have e0 : eigen noneNine=9 := by decide
  have e1 : eigen allNine= -9 := by decide
  obtain ⟨e2,e3⟩:=eigPair i j ne
  by_cases h0 : s=noneNine
  · have es : eigen s=9 := by rw [h0]; exact e0
    have h1 : s≠allNine := by
      intro he
      rw [he,e1] at es
      contradiction
    have h2 : s≠(pairNine i j) := by
      intro he
      rw [he,e2] at es
      contradiction
    have h3 : s≠(copairNine i j) := by
      intro he
      rw [he,e3] at es
      contradiction
    rw [es]; norm_num only [extraPair,hit,if_pos h0, if_neg h1, if_neg h2, if_neg h3]
  by_cases h1 : s=allNine
  · have es : eigen s=-9 := by rw [h1]; exact e1
    have h2 : s≠(pairNine i j) := by
      intro he
      rw [he,e2] at es
      contradiction
    have h3 : s≠(copairNine i j) := by
      intro he
      rw [he,e3] at es
      contradiction
    rw [es]; norm_num only [extraPair,hit,if_neg h0, if_pos h1, if_neg h2, if_neg h3]
  by_cases h2 : s=(pairNine i j)
  · have es : eigen s=5 := by rw [h2]; exact e2
    have h3 : s≠(copairNine i j) := by
      intro he
      rw [he,e3] at es
      contradiction
    rw [es]; norm_num only [extraPair,hit,if_neg h0, if_neg h1, if_pos h2, if_neg h3]
  by_cases h3 : s=(copairNine i j)
  · have es : eigen s=-5 := by rw [h3]; exact e3
    rw [es]; norm_num only [extraPair,hit,if_neg h0, if_neg h1, if_neg h2, if_pos h3]
  simpa only [extraPair,hit,h0,h1,h2,h3,if_false,add_zero,mul_zero] using floorMode s
private theorem pairChar (i j : Fin 9) (x : Word 9) (ne : i≠j) :
    chi (pairNine i j) x=signZ (x i)*signZ (x j) := by
  have fact (a : Fin 9) : digit (pairNine i j a) (x a) =
      (if a=i then signZ (x i) else 1)*(if a=j then signZ (x j) else 1) := by
    by_cases ai : a=i
    · subst a; simp [pairNine,digit,ne,signZ]
    · by_cases aj : a=j
      · subst a; simp [pairNine,digit,ai,signZ]
      · simp [pairNine,digit,ai,aj,signZ]
  simp only [chi,fact,Finset.prod_mul_distrib]
  simp
private theorem copairChar (i j : Fin 9) (x : Word 9) (ne : i≠j) :
    chi (copairNine i j) x=signZ (par x)*(signZ (x i)*signZ (x j)) := by
  have bit : ∀ a b : Bool, digit (!a) b=digit true b*digit a b := by decide
  rw [←at_all x,←pairChar i j x ne]
  simp only [chi,copairNine,allNine,bit,Finset.prod_mul_distrib]
def pairBias (A : Finset (Word 9)) (i j : Fin 9) := ∑ x∈A,signZ (x i)*signZ (x j)
theorem nine_pair_modes (f : Word 9 → ℤ) (i j : Fin 9) (ne : i≠j) :
    512*(∑ x,(f x)^2)+80*((hat f noneNine)^2+(hat f allNine)^2)+
      24*((hat f (pairNine i j))^2+(hat f (copairNine i j))^2) ≤
    512*∑ y,(adj f y)^2 := by
  classical
  let z (s : Word 9) := (hat f s)^2
  have hitSum (t : Word 9) : (∑ s,hit s t*z s)=z t := by simp [hit,ite_mul]
  have fsum : (∑ s,z s) = 512*∑ x,(f x)^2 := by simpa only [z,show (2:ℤ)^9=512 by decide] using parseval f
  have pt (s : Word 9) : (1+extraPair i j s)*z s = z s+80*(hit s noneNine*z s+hit s allNine*z s)+
      24*(hit s (pairNine i j)*z s+hit s (copairNine i j)*z s) := by
    unfold extraPair;ring
  have prod : (∑ s,(1+extraPair i j s)*z s)=
      512*(∑ x,(f x)^2)+80*(z noneNine+z allNine)+24*(z (pairNine i j)+z (copairNine i j)) := by
    simp only [pt,Finset.sum_add_distrib,←Finset.mul_sum,hitSum,fsum]
  have le:=Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_right (modesPair s i j ne) (sq_nonneg (hat f s)))
  change (∑ s,(1+extraPair i j s)*z s)≤_ at le
  rw [prod] at le
  have eq : (∑ s,(eigen s)^2*(hat f s)^2) = 512*∑ y,(adj f y)^2 := by
    simp only [←mul_pow,←diagonal]
    simpa only [show (2:ℤ)^9=512 by decide] using parseval (adj f)
  exact le.trans_eq eq

theorem physical_pair_budget (A : Finset (Word 9)) (i j : Fin 9) (ne : i≠j) (oddSide : ∀ x∈A,par x=true) :
    256*(A.card:ℤ)+80*(A.card:ℤ)^2+24*(pairBias A i j)^2 ≤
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
  have pair : hat f (pairNine i j)=pairBias A i j := by
    rw [hat_at];exact Finset.sum_congr rfl (fun x _ => pairChar i j x ne)
  have co : hat f (copairNine i j)=-(pairBias A i j) := by
    rw [←pair,hat_at,hat_at,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x hx => by rw [copairChar i j x ne,pairChar i j x ne,oddSide x hx];simp [signZ])
  have z:=nine_pair_modes f i j ne
  simp only [zero,all,pair,co,sumf,neg_sq] at z
  linarith
end ParityTree.Walsh
namespace ParityTree.NinePhysical
theorem pairCost (A : Finset (Word 9)) (i j : Fin 9) (ne : i≠j) (oddSide : ∀ x∈A,par x=true)
    (p : Prot (Word 9) (Word 9) (Fin 9))
    (good : ∀ x∈A,∀ y∈shore 9 false,x (p.run x y) ≠ y (p.run x y)) :
    24*(Walsh.pairBias A i j)^2 ≤ NinePrice.numerator A.card p.leaves := by
  classical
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
  have w:=Walsh.physical_pair_budget A i j ne oddSide
  simp only [d,total] at w
  have c := degree_energy p A (shore 9 false) good
  have d' : (((∑ y∈shore 9 false,(cubeDegree A y)^2:Nat):ℤ)) ≤ (A.card:ℤ)*p.leaves := by exact_mod_cast c
  unfold NinePrice.numerator
  nlinarith only [w,d']
end ParityTree.NinePhysical
