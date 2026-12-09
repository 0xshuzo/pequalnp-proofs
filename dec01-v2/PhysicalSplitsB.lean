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
end ParityTree.Six
