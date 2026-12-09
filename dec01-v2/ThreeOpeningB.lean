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
/-- Given common row representatives for every two distinct directions, the
whole right endpoints of the unsplit sensitive classes pack in the right shore. -/
theorem singletonEndpoints (P : Prot (Word k) (Word k) (Fin k)) (A B : Finset (Word k))
    (valid : ∀ x∈A,∀ y∈B,x (P.run x y)≠y (P.run x y))
    (rowMix : ∀ g h : Dir k,g.1≠h.1 → ∃ x,x∈edges A B g ∧ x∈edges A B h) :
    ∃ bins : Dir k → List Nat,
      (∑ g,(bins g).length) ≤ P.leaves ∧
      (∀ g,(bins g).sum=(edges A B g).card) ∧
      (∑ g∈Finset.univ.filter (fun g => (bins g).length≤1),(edges A B g).card) ≤ B.card := by
  classical
  obtain ⟨bins,slots,_,cnt,collide⟩:=conflict_bags P A B valid
  refine ⟨bins,slots,cnt,?_⟩
  let S := Finset.univ.filter (fun g => (bins g).length≤1)
  let R (g : Dir k) := (edges A B g).image (fun x => flip x g.1)
  have size (g : Dir k) : (R g).card=(edges A B g).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by simpa only [flip_twice] using congrArg (fun x => flip x g.1) h)
  have sub (g : Dir k) : R g⊆B := by
    intro y mem
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp mem
    exact (Finset.mem_filter.mp hx).2.2
  have uniq (g h : Dir k) (gs : g∈S) (hs : h∈S) (y : Word k) (gy : y∈R g) (hy : y∈R h) : g=h := by
    obtain ⟨u,ug,gu⟩:=Finset.mem_image.mp gy
    obtain ⟨v,vh,hv⟩:=Finset.mem_image.mp hy
    have e:=gu.trans hv.symm
    by_cases same:g.1=h.1
    · have uv : u=v := by
        rw [same] at e
        simpa only [flip_twice] using congrArg (fun x => flip x h.1) e
      have os := (Finset.mem_filter.mp ug).2.1
      have ot := (Finset.mem_filter.mp vh).2.1
      exact Prod.ext same (by simpa only [uv,same,ot] using os.symm)
    · obtain ⟨x,xg,xh⟩:=rowMix g h same
      have bad:=collide g h ⟨same,x,u,v,xg,xh,ug,vh,e⟩
      have a:=(Finset.mem_filter.mp gs).2
      have b:=(Finset.mem_filter.mp hs).2
      omega
  have localBound (y : Word k) : (∑ g∈S,if y∈R g then 1 else 0) ≤ (1:Nat) := by
    rw [Finset.sum_boole]
    exact Finset.card_le_one.mpr (fun g hg h hh => uniq g h (Finset.mem_filter.mp hg).1
      (Finset.mem_filter.mp hh).1 y (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2)
  have col (g : Dir k) : (∑ y∈B,if y∈R g then 1 else 0)=(edges A B g).card := by
    rw [Finset.sum_boole,←size]
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨sub g h,h⟩⟩
  change (∑ g∈S,(edges A B g).card)≤B.card
  simp_rw [←col]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using
    Finset.sum_le_sum (s:=B) (fun y _ => localBound y)
end ParityTree

namespace ParityTree.Walsh
def pairBias (A : Finset (Word 9)) (i j : Fin 9) := ∑ x∈A,signZ (x i)*signZ (x j)
end ParityTree.Walsh
namespace ParityTree.NinePhysical
private theorem signSum (A : Finset (Word 9)) (i : Fin 9) : (∑ x∈A,Walsh.signZ (x i))=Walsh.bias A i := by
  have pt (x : Word 9) : Walsh.signZ (x i)=1-2*(if x i=true then 1 else 0) := by cases e:x i <;> decide
  simp only [pt,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
  simp [Walsh.bias]

theorem pairPresence (A : Finset (Word 9)) (i j : Fin 9) (s t : Bool)
    (b c : ℤ) (size : 2*b+c<(A.card:ℤ)) (iBound : |Walsh.bias A i|≤b)
    (jBound : |Walsh.bias A j|≤b) (pairBound : |Walsh.pairBias A i j|≤c) :
    ∃ x∈A,x i=s ∧ x j=t := by
  classical
  by_contra! no
  have point (x : Word 9) (hx : x∈A) :
      (1:ℤ)+Walsh.signZ s*Walsh.signZ (x i)+Walsh.signZ t*Walsh.signZ (x j)+
      (Walsh.signZ s*Walsh.signZ t)*(Walsh.signZ (x i)*Walsh.signZ (x j))=0 := by
    have z:=no x hx
    cases s <;> cases t <;> cases e:x i <;> cases f:x j <;> simp_all [Walsh.signZ]
  have tot:=Finset.sum_congr (rfl : A=A) point
  have refold : (∑ x∈A,Walsh.signZ (x i)*Walsh.signZ (x j))=Walsh.pairBias A i j := rfl
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const_zero,signSum,refold] at tot
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at tot
  obtain ⟨il,iu⟩:=abs_le.mp iBound
  obtain ⟨jl,ju⟩:=abs_le.mp jBound
  obtain ⟨pl,pu⟩:=abs_le.mp pairBound
  cases s <;> cases t <;> norm_num [Walsh.signZ] at tot <;> omega

/-- If every signed pair occurs and every oriented class carries at least
m edges, the full-shore cut can use at most 256/m single-leaf classes. -/
theorem fewSingles (P : Prot (Word 9) (Word 9) (Fin 9)) (A : Finset (Word 9))
    (valid : ∀ x∈A,∀ y∈shore 9 false,x (P.run x y)≠y (P.run x y))
    (mix : ∀ g h : Dir 9,g.1≠h.1 → ∃ x,x∈edges A (shore 9 false) g ∧ x∈edges A (shore 9 false) h)
    (m : Nat) (nonzero : 0 < m) (hits : ∀ g,m≤(edges A (shore 9 false) g).card) :
    (36-P.leaves)*m≤256 := by
  classical
  obtain ⟨bins,slots,counts,rights⟩:=singletonEndpoints P A (shore 9 false) valid mix
  let S := Finset.univ.filter (fun g => (bins g).length≤1)
  have pos (g : Dir 9) : 0<(bins g).length := by
    have a:=hits g
    have b:=counts g
    cases e:bins g <;> simp_all <;> omega
  have fee (g : Dir 9) : 2 ≤ (bins g).length+(if g∈S then 1 else 0) := by
    by_cases e:(bins g).length≤1 <;> simp [S,e] <;> have := pos g <;> omega
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun g _ => fee g)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,smul_eq_mul] at q
  have un : (Finset.univ : Finset (Dir 9)).card=18 := by decide
  have f : (Finset.univ.filter (fun g => g∈S))=S := by ext g;simp
  rw [un,f] at q
  have rq : 36 ≤ (∑ g,(bins g).length)+S.card := by exact q
  have k : 36-P.leaves≤S.card := by omega
  have sum:=Finset.sum_le_sum (s:=S) (fun g _ => hits g)
  have room : (36-P.leaves)*m ≤ ∑ g∈S,(edges A (shore 9 false) g).card := (Nat.mul_le_mul_right m k).trans (by simpa only [Finset.sum_const,smul_eq_mul] using sum)
  exact (room.trans rights).trans_eq (shoreCard 8 false)
end ParityTree.NinePhysical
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
    exact Finset.sum_congr rfl (fun x hx => by rw [copairChar i j x ne,pairChar i j x ne,oddSide x hx]; change (-1:ℤ)*_ = -_; ring)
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
namespace ParityTree.FrontierFee
open NinePrice
structure Fee where
  paid : Nat
  branch : Nat
  a : Nat
  b : Nat
  m : Nat
  deriving DecidableEq

def data : Nat → Fee
 | 1 => ⟨4,0,49,0,0⟩
 | 2 => ⟨4,0,81,0,0⟩
 | 3 => ⟨4,0,128,0,0⟩
 | 4 => ⟨5,0,196,0,0⟩
 | 5 => ⟨5,0,225,0,0⟩
 | 6 => ⟨5,0,256,0,0⟩
 | 7 => ⟨6,0,361,0,0⟩
 | 8 => ⟨6,0,400,0,0⟩
 | 9 => ⟨6,0,160,0,0⟩
 | 10 => ⟨7,0,576,0,0⟩
 | 11 => ⟨7,0,196,0,0⟩
 | 12 => ⟨7,0,225,0,0⟩
 | 13 => ⟨8,0,256,0,0⟩
 | 14 => ⟨8,0,256,0,0⟩
 | 15 => ⟨8,0,289,0,0⟩
 | 16 => ⟨9,0,324,0,0⟩
 | 17 => ⟨9,0,324,0,0⟩
 | 18 => ⟨9,0,324,0,0⟩
 | 19 => ⟨9,0,324,0,0⟩
 | 20 => ⟨10,0,400,0,0⟩
 | 21 => ⟨10,0,400,0,0⟩
 | 22 => ⟨10,0,400,0,0⟩
 | 23 => ⟨11,0,441,0,0⟩
 | 24 => ⟨11,0,484,0,0⟩
 | 25 => ⟨11,0,484,0,0⟩
 | 26 => ⟨12,0,529,0,0⟩
 | 27 => ⟨12,0,529,0,0⟩
 | 28 => ⟨12,0,529,0,0⟩
 | 29 => ⟨13,0,625,0,0⟩
 | 30 => ⟨13,0,625,0,0⟩
 | 31 => ⟨13,0,625,0,0⟩
 | 32 => ⟨14,0,729,0,0⟩
 | 33 => ⟨14,0,729,0,0⟩
 | 34 => ⟨14,0,702,0,0⟩
 | 35 => ⟨14,0,702,0,0⟩
 | 36 => ⟨15,0,870,0,0⟩
 | 37 => ⟨15,0,841,0,0⟩
 | 38 => ⟨15,0,812,0,0⟩
 | 39 => ⟨15,0,784,0,0⟩
 | 40 => ⟨16,0,1024,0,0⟩
 | 41 => ⟨16,0,990,0,0⟩
 | 42 => ⟨16,0,961,0,0⟩
 | 43 => ⟨16,0,900,0,0⟩
 | 44 => ⟨17,0,1296,0,0⟩
 | 45 => ⟨17,0,1225,0,0⟩
 | 46 => ⟨17,0,1156,0,0⟩
 | 47 => ⟨17,0,1089,0,0⟩
 | 48 => ⟨18,0,2025,0,0⟩
 | 49 => ⟨18,0,2025,0,0⟩
 | 50 => ⟨18,0,1600,0,0⟩
 | 51 => ⟨18,0,1444,0,0⟩
 | 52 => ⟨19,1,14,20,19⟩
 | 53 => ⟨19,1,11,15,21⟩
 | 54 => ⟨19,1,6,8,24⟩
 | 55 => ⟨20,1,15,21,20⟩
 | 56 => ⟨20,1,12,17,22⟩
 | 57 => ⟨20,1,7,10,25⟩
 | 58 => ⟨21,1,16,23,21⟩
 | 59 => ⟨21,1,13,18,23⟩
 | 60 => ⟨21,1,8,12,26⟩
 | 61 => ⟨22,1,17,24,22⟩
 | 62 => ⟨22,1,14,20,24⟩
 | 63 => ⟨22,1,10,14,27⟩
 | 64 => ⟨23,1,18,26,23⟩
 | 65 => ⟨23,1,15,21,25⟩
 | 66 => ⟨23,0,676,0,0⟩
 | 67 => ⟨23,0,529,0,0⟩
 | 68 => ⟨24,1,16,23,26⟩
 | 69 => ⟨24,0,729,0,0⟩
 | 70 => ⟨24,0,576,0,0⟩
 | 71 => ⟨25,0,676,1,0⟩
 | 72 => ⟨25,0,812,0,0⟩
 | 73 => ⟨25,0,576,0,0⟩
 | 74 => ⟨26,0,682,1,0⟩
 | 75 => ⟨26,0,625,1,0⟩
 | 76 => ⟨26,0,676,0,0⟩
 | 77 => ⟨27,0,702,1,0⟩
 | 78 => ⟨27,0,676,1,0⟩
 | 79 => ⟨27,0,729,0,0⟩
 | 80 => ⟨27,0,625,0,0⟩
 | 81 => ⟨28,0,702,1,0⟩
 | 82 => ⟨28,0,676,1,0⟩
 | 83 => ⟨28,0,650,0,0⟩
 | 84 => ⟨29,0,756,1,0⟩
 | 85 => ⟨29,0,702,0,0⟩
 | 86 => ⟨29,0,676,0,0⟩
 | 87 => ⟨30,0,812,1,0⟩
 | 88 => ⟨30,0,784,1,0⟩
 | 89 => ⟨30,0,729,0,0⟩
 | 90 => ⟨31,0,900,1,0⟩
 | 91 => ⟨31,0,841,1,0⟩
 | 92 => ⟨31,0,756,0,0⟩
 | 93 => ⟨32,0,961,1,0⟩
 | 94 => ⟨32,0,900,1,0⟩
 | 95 => ⟨32,0,812,0,0⟩
 | 96 => ⟨32,0,784,0,0⟩
 | 97 => ⟨33,0,1024,1,0⟩
 | 98 => ⟨33,0,870,0,0⟩
 | 99 => ⟨33,0,841,0,0⟩
 | 101 => ⟨34,0,1089,1,0⟩
 | 102 => ⟨34,0,900,0,0⟩
 | 105 => ⟨35,0,1089,0,0⟩
 | r => ⟨(5*r+31)/16,2,0,0,0⟩

def primary (r u : Nat) := numerator r u / 48
def tariff (r : Nat) (R : Fee) (x : Nat) : ℤ :=
    ((floorCost R.a x+floorCost R.a (r-x):Nat):ℤ)+(R.b:ℤ)*delta r x
def budget (r u : Nat) (R : Fee) : ℤ := ((256*r+R.a*u:Nat):ℤ)+(R.b:ℤ)*primary r u

def localOK (r : Nat) : Prop :=
 let R := data r
 let u := R.paid-1
 (0<R.paid ∧ R.paid≤84) ∧
 if R.branch=2 then 16*R.paid≤5*r+31
 else if R.branch=1 then
    (0<R.m ∧ R.a+2*R.m≤r+1 ∧ 2*R.a+R.b<r ∧ 256<(36-u)*R.m ∧
     numerator r u < 48*((R.a:ℤ)+1)^2 ∧ numerator r u < 24*((R.b:ℤ)+1)^2)
 else ∀ x : Fin 109,x.val≤r → delta r x.val+8*((r%2:Nat):ℤ)≤primary r u →
     budget r u R < 9*tariff r R x.val
instance (r : Nat) : Decidable (localOK r) := by unfold localOK; infer_instance

private theorem table0 : ∀ r : Fin 109,localOK r.val := by decide +kernel
theorem checked (r : Nat) (hr : r≤108) : localOK r := table0 ⟨r,by omega⟩
private theorem defaults : ∀ a : Fin 146,(data (109+a.val)).branch=2 ∧ 16*(data (109+a.val)).paid≤5*(109+a.val)+31 := by decide +kernel
theorem large (r : Nat) (ha : 108<r) (hb : r≤254) : (data r).branch=2 ∧ 16*(data r).paid≤5*r+31 := by
  simpa only [show 109+(r-109)=r by omega] using defaults ⟨r-109,by omega⟩
private theorem totals : ∀ a : Fin 86,∀ b : Fin 129,0<a.val → a.val≤b.val → b.val≤256-a.val-b.val →
    a.val+b.val≤255 → 86≤(data a.val).paid+(data b.val).paid+(data (256-a.val-b.val)).paid := by decide +kernel
theorem threeCounts (a b c : Nat) (a0 : 0<a) (ab : a≤b) (bc : b≤c) (tot : a+b+c=256) :
    86≤(data a).paid+(data b).paid+(data c).paid := by
  have ha : a<86 := by omega
  have hb : b<129 := by omega
  have s:=totals ⟨a,ha⟩ ⟨b,hb⟩ a0 ab (by change b≤256-a-b;omega) (by change a+b≤255;omega)
  simpa only [show 256-a-b=c by omega] using s
end ParityTree.FrontierFee
namespace ParityTree.FrontierFee
open NinePhysical NinePrice
def PairCost := ∀ (A : Finset (Word 9)) (i j : Fin 9),i≠j → (∀ x∈A,par x=true) →
    ∀ p : Prot (Word 9) (Word 9) (Fin 9), (∀ x∈A,∀ y∈shore 9 false,x (p.run x y)≠y (p.run x y)) →
    24*(Walsh.pairBias A i j)^2 ≤ numerator A.card p.leaves

private theorem basePay (r u v : Nat) (pos : 0<r) (lower : 0≤numerator r u)
    (raw : 16*v≤5*r+31) : v≤u := by
  unfold numerator at lower
  have h : (r:ℤ)>0 := by exact_mod_cast pos
  have bound : 16+5*r≤16*u := by
    by_contra! bad
    have bad' : (16:ℤ)*u<16+5*r := by exact_mod_cast bad
    nlinarith only [lower,mul_pos h (sub_pos.mpr bad')]
  omega

private theorem smallAbs (w : ℤ) (a : Nat) (k : ℤ) (pos : 0 < k)
    (h : k*w^2 < k*((a:ℤ)+1)^2) : |w|≤(a:ℤ) := by
  by_contra! bad
  have le : (a:ℤ)+1≤|w| := by omega
  have pw:=pow_le_pow_left₀ (show (0:ℤ)≤(a:ℤ)+1 by positivity) le 2
  rw [sq_abs] at pw
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left pw pos.le)) h

private theorem edgeForm (A : Finset (Word 9)) (oddSide : ∀ x∈A,par x=true) (i : Fin 9) (b : Bool) :
    (edges A (shore 9 false) (i,b)).card = if b then freq A i else A.card-freq A i := by
  have eq : edges A (shore 9 false) (i,b)=A.filter (fun x => x i=b) := by
    ext x; simp only [edges,Finset.mem_filter]
    constructor
    · rintro ⟨ax,q,_⟩;exact ⟨ax,q⟩
    · rintro ⟨ax,q⟩
      exact ⟨ax,q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [par_flip,oddSide _ ax]⟩⟩
  rw [eq]
  cases b with
  | true => rfl
  | false =>
    have c:=splitCard A (fun x => x i)
    unfold freq
    simp only [Bool.false_eq_true,if_false]
    omega

set_option maxHeartbeats 3000000 in
/-- Any nonempty part of the first speaker's 256 words has the tabulated
lower price against the entire other shore. -/
theorem physicalFee (physPair : PairCost) (p : Prot (Word 9) (Word 9) (Fin 9)) (A : Finset (Word 9))
    (oddSide : ∀ x∈A,par x=true) (pos : 0<A.card) (lim : A.card≤254) (budget83 : p.leaves≤83)
    (ok : ∀ x∈A,∀ y,par y=false → x (p.run x y)≠y (p.run x y)) : (data A.card).paid≤p.leaves := by
  classical
  let r:=A.card
  let R:=data r
  let u:=R.paid-1
  have hx (i : Fin 9) : freq A i≤r := Finset.card_filter_le _ _
  have nonneg : 0≤costEnergy A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound: 0≤numerator r p.leaves := by
    have eq:=(profile spectral_of_walsh p A oddSide p.leaves (le_refl _) budget83 ok).1
    change 0 ≤ numerator A.card p.leaves
    omega
  change R.paid≤p.leaves
  by_cases sm : r≤108
  · have cert:=checked r sm
    change (0<R.paid ∧ R.paid≤84) ∧ _ at cert
    obtain ⟨outer,cert⟩:=cert
    try dsimp only at cert
    by_cases base : R.branch=2
    · have raw : 16*R.paid≤5*r+31 := by simpa only [show (data r).branch=2 from base,if_true] using cert
      exact basePay r _ _ pos bound raw
    by_contra! bad
    have hpu : p.leaves≤u := by dsimp [u];omega
    have u83 : u≤83 := by dsimp [u];omega
    obtain ⟨energy,fees⟩:=profile spectral_of_walsh p A oddSide u hpu u83 ok
    change 48 * costEnergy A ≤ numerator r u at energy
    have cap : costEnergy A≤primary r u := by unfold primary;omega
    have one (i : Fin 9) : (Walsh.bias A i)^2≤costEnergy A :=
      Finset.single_le_sum (f:=fun j => delta A.card (freq A j)) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    by_cases split : R.branch=1
    · have cert' : 0<R.m ∧ R.a+2*R.m≤r+1 ∧ 2*R.a+R.b<r ∧ 256<(36-u)*R.m ∧
          numerator r u < 48*((R.a:ℤ)+1)^2 ∧ numerator r u < 24*((R.b:ℤ)+1)^2 := by
        rw [if_neg (show (data r).branch≠2 from base),if_pos (show (data r).branch=1 from split)] at cert
        exact cert
      obtain ⟨nz,margin,sides,overflow,cap1,cap2⟩:=cert'
      have uni (i : Fin 9) : |Walsh.bias A i|≤(R.a:ℤ) := by
        apply smallAbs _ _ 48 (by decide)
        exact (mul_le_mul_of_nonneg_left (one i) (by decide : (0:ℤ)≤48)).trans_lt (energy.trans_lt cap1)
      have valid : ∀ x∈A,∀ y∈shore 9 false,x (p.run x y)≠y (p.run x y) :=
        fun x ax y byy => ok x ax y (Finset.mem_filter.mp byy).2
      have mon : numerator A.card p.leaves≤numerator r u := by
        unfold numerator
        have m:=Nat.mul_le_mul_left (256*r) hpu
        dsimp [r] at m ⊢
        exact sub_le_sub_right (sub_le_sub_right (by exact_mod_cast m) _) _
      have duo (i j : Fin 9) (neq : i≠j) : |Walsh.pairBias A i j|≤(R.b:ℤ) := by
        exact smallAbs _ _ 24 (by decide) ((physPair A i j neq oddSide p valid).trans_lt (mon.trans_lt cap2))
      have mix (g h : Dir 9) (ne : g.1≠h.1) : ∃ x,x∈edges A (shore 9 false) g ∧ x∈edges A (shore 9 false) h := by
        have mixsize : 2*(R.a:ℤ)+R.b<(A.card:ℤ) := by exact_mod_cast sides
        obtain ⟨x,ax,ge,he⟩:=pairPresence A _ _ g.2 h.2 _ _ mixsize (uni _) (uni _) (duo _ _ ne)
        exact ⟨x,Finset.mem_filter.mpr ⟨ax,ge,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [par_flip,oddSide _ ax]⟩⟩,
          Finset.mem_filter.mpr ⟨ax,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [par_flip,oddSide _ ax]⟩⟩⟩
      have occ (g : Dir 9) : R.m≤(edges A (shore 9 false) g).card := by
        rcases g with ⟨i,b⟩
        have bnd:=abs_le.mp (uni i)
        change -((R.a:Nat):ℤ) ≤ (r:ℤ)-2*(freq A i:ℤ) ∧ (r:ℤ)-2*(freq A i:ℤ)≤R.a at bnd
        rw [edgeForm A oddSide i b]
        change R.m ≤ (if b then freq A i else r-freq A i)
        cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
      have room:=fewSingles p A valid mix R.m nz occ
      have k:=Nat.mul_le_mul_right R.m (show 36-u≤36-p.leaves by omega)
      omega
    · have cert' : ∀ x : Fin 109,x.val≤r → delta r x.val+8*((r%2:Nat):ℤ)≤primary r u →
          budget r u R < 9*tariff r R x.val := by
        rw [if_neg (show (data r).branch≠2 from base),if_neg (show (data r).branch≠1 from split)] at cert
        exact cert
      let x:=freq A
      have oneTax (i : Fin 9) : budget r u R<9*tariff r R (x i) := by
        have hix:=hx i
        exact cert' ⟨x i,by change freq A i<109;omega⟩ hix
          ((NinePrice.otherEight _ _ (fun j => NinePrice.paritySq r (x j)) i).trans cap)
      have low:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _ => oneTax i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Int.nsmul_eq_mul,←Finset.mul_sum] at low
      have roof : (∑ i,tariff r R (x i))≤budget r u R := by
        have cst : (((∑ i,(floorCost R.a (x i)+floorCost R.a (r-x i)):Nat)):ℤ) ≤ ((256*r+R.a*u:Nat):ℤ) := by
          exact_mod_cast fees R.a
        have e:=mul_le_mul_of_nonneg_left cap (show (0:ℤ)≤R.b by positivity)
        simp only [tariff,Finset.sum_add_distrib,←Nat.cast_sum,←Finset.mul_sum,budget]
        rw [Finset.sum_add_distrib] at cst
        exact add_le_add cst e
      omega
  · have raw:=large r (by omega) lim
    exact basePay r _ _ pos bound raw.2

theorem threePhysical (physPair : PairCost) (A : Fin 3 → Finset (Word 9)) (p : Fin 3 → Prot (Word 9) (Word 9) (Fin 9))
    (oddSide : ∀ j,∀ x∈A j,par x=true) (pos : ∀ j,0<(A j).card)
    (a : (A 0).card≤(A 1).card) (b : (A 1).card≤(A 2).card)
    (sum : (A 0).card+(A 1).card+(A 2).card=256)
    (ok : ∀ j,∀ x∈A j,∀ y,par y=false → x ((p j).run x y)≠y ((p j).run x y)) :
    86≤(p 0).leaves+(p 1).leaves+(p 2).leaves := by
  by_contra! no
  have live (j : Fin 3) : 0<(p j).leaves := by
    generalize p j=t
    induction t <;> simp_all [Prot.leaves] <;> omega
  have small (j : Fin 3) : (p j).leaves≤83 := by
    have l:=live 0;have m:=live 1;have n:=live 2
    rcases (show ∀ (t : Fin 3), t=0 ∨ t=1 ∨ t=2 by decide) j with rfl | rfl | rfl <;> omega
  have lim (j : Fin 3) : (A j).card≤254 := by
    have x:=pos 0;have y:=pos 1;have z:=pos 2
    rcases (show ∀ (t : Fin 3), t=0 ∨ t=1 ∨ t=2 by decide) j with rfl | rfl | rfl <;> omega
  have h (j : Fin 3) := physicalFee physPair (p j) (A j) (oddSide j) (pos j) (lim j) (small j) (ok j)
  have t:=threeCounts _ _ _ (pos 0) a b sum
  have x:=h 0;have y:=h 1;have z:=h 2;omega
end ParityTree.FrontierFee

namespace ParityTree.FrontierFee
theorem threeOpeningLower (A : Fin 3 → Finset (Word 9)) (p : Fin 3 → Prot (Word 9) (Word 9) (Fin 9))
    (oddSide : ∀ j,∀ x∈A j,par x=true) (pos : ∀ j,0<(A j).card)
    (a : (A 0).card≤(A 1).card) (b : (A 1).card≤(A 2).card)
    (sum : (A 0).card+(A 1).card+(A 2).card=256)
    (ok : ∀ j,∀ x∈A j,∀ y,par y=false → x ((p j).run x y)≠y ((p j).run x y)) :
    86≤(p 0).leaves+(p 1).leaves+(p 2).leaves :=
  threePhysical NinePhysical.pairCost A p oddSide pos a b sum ok
end ParityTree.FrontierFee
