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
namespace ParityTree

private def Prot.pull (t : Prot X Y O) (f : U → X) (g : V → Y) : Prot U V O :=
  match t with
  | .leaf o => .leaf o
  | .alice q a b => .alice (q ∘ f) (a.pull f g) (b.pull f g)
  | .bob q a b => .bob (q ∘ g) (a.pull f g) (b.pull f g)

private theorem pull_run (t : Prot X Y O) (f : U → X) (g : V → Y) (u : U) (v : V) :
    (t.pull f g).run u v = t.run (f u) (g v) := by
  induction t <;> simp_all [Prot.pull,Prot.run]

private theorem pull_cost (t : Prot X Y O) (f : U → X) (g : V → Y) :
    (t.pull f g).leaves = t.leaves := by induction t <;> simp_all [Prot.pull,Prot.leaves]

/-- Lift a labeled edge family through equal finite fibers and copy each label once per j. -/
theorem fiber_mass {I X Y O J U : Type} [Fintype U] [Nonempty U] [Fintype J]
    (l : I → X) (r : I → Y) (o : I → O) (S : Finset I) (A : Finset X) (B : Finset Y)
    (hl : ∀ i ∈ S, l i ∈ A) (hr : ∀ i ∈ S, r i ∈ B)
    (ul : ∀ i ∈ S, ∀ j ∈ S, l i = l j → o i = o j → i = j)
    (ur : ∀ i ∈ S, ∀ j ∈ S, r i = r j → o i = o j → i = j)
    (shift : I → J → U → U) (hinj : ∀ i j, Function.Injective (shift i j))
    (t : Prot (X × U) (Y × U) (O × J))
    (correct : ∀ i ∈ S, ∀ j u, t.run (l i,u) (r i,shift i j u) = (o i,j)) :
    (S.card * Fintype.card J)^2 ≤ t.leaves * A.card * B.card := by
  classical
  let E := S ×ˢ (Finset.univ : Finset (J × U))
  let L := fun e : I × J × U => (l e.1,e.2.2)
  let R := fun e : I × J × U => (r e.1,shift e.1 e.2.1 e.2.2)
  let C := fun e : I × J × U => (o e.1,e.2.1)
  have he (e) (h : e ∈ E) : e.1 ∈ S := (Finset.mem_product.mp h).1
  have res := mass L R C t E (A ×ˢ Finset.univ) (B ×ˢ Finset.univ)
    (fun e h => Finset.mem_product.mpr ⟨hl _ (he _ h),Finset.mem_univ _⟩)
    (fun e h => Finset.mem_product.mpr ⟨hr _ (he _ h),Finset.mem_univ _⟩)
    (fun e h => correct _ (he _ h) _ _)
    (fun e h e' h' hL hC => Prod.ext
      (ul _ (he _ h) _ (he _ h') (congrArg Prod.fst hL) (congrArg Prod.fst hC))
      (Prod.ext (congrArg Prod.snd hC) (congrArg (fun z : X × U => z.2) hL)))
    (fun e h e' h' hR hC => by
      have hI := ur _ (he _ h) _ (he _ h') (congrArg Prod.fst hR) (congrArg Prod.fst hC)
      have hJ : e.2.1 = e'.2.1 := congrArg Prod.snd hC
      have hU : shift e.1 e.2.1 e.2.2 = shift e'.1 e'.2.1 e'.2.2 := congrArg Prod.snd hR
      rw [hI,hJ] at hU
      exact Prod.ext hI (Prod.ext hJ (hinj _ _ hU)))
  simp only [E,Finset.card_product,Finset.card_univ,Fintype.card_prod] at res
  have pos := Fintype.card_pos (α:=U)
  by_contra! h
  have := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos pos pos)
  nlinarith only [res,this]

abbrev Bit := ZMod 2
abbrev Outer (m : ℕ) := Fin m → Bit
abbrev Tail (m b : ℕ) := Fin m → Fin b → Bit
abbrev Physical (m b : ℕ) := Fin m × Option (Fin b) → Bit

def blockAddress (v : Physical m b) (i : Fin m) : Bit :=
  v (i,none) + ∑ j : Fin b, v (i,some j)

private def encodeOuter (x : Outer m) (u : Tail m b) : Physical m b
  | (i,none) => x i - ∑ j : Fin b, u i j
  | (i,some j) => u i j

private theorem address_encode (x : Outer m) (u : Tail m b) : blockAddress (encodeOuter x u) = x := by
  funext i
  simp [blockAddress,encodeOuter]

private def perturb (i : Fin m) (c : Option (Fin b)) (delta : Bit) (u : Tail m b) :
    Tail m b := fun a j => u a j + (if a = i ∧ some j = c then delta else 0)

private theorem perturb_inj (i : Fin m) (c : Option (Fin b)) (delta : Bit) :
    Function.Injective (perturb i c delta) := by
  intro u v eq
  funext a j
  exact add_right_cancel (congrFun (congrFun eq a) j :
    u a j + (if a=i ∧ some j=c then delta else 0) = v a j + _)

private theorem physical_eq {x y : Outer m} (i : Fin m)
    (outside : ∀ z, z ≠ i → x z = y z) (u : Tail m b) (c : Option (Fin b))
    (w : Fin m × Option (Fin b)) (hw : w ≠ (i,c)) :
    encodeOuter x u w = encodeOuter y (perturb i c (y i-x i) u) w := by
  rcases w with ⟨z,j⟩
  by_cases hz : z = i
  · subst z
    cases c with
    | none =>
      cases j with
      | none => exact (hw rfl).elim
      | some k => simp [encodeOuter,perturb]
    | some a =>
      cases j with
      | none =>
        simp [encodeOuter,perturb,Finset.sum_add_distrib] <;> abel
      | some j =>
        have hj : j ≠ a := by rintro rfl; exact hw rfl
        simp [encodeOuter,perturb,hj]
  · have eq := outside z hz
    cases j <;> simp [encodeOuter,perturb,hz,eq]

/-- A sensitivity edge family for f lifts through parity blocks of width b+1 with
a squared width factor. The physical inputs are ordinary bit vectors in ZMod 2 notation. -/
theorem parity_composition {m b : ℕ} {I : Type}
    (f : Outer m → Bool) (x y : I → Outer m) (i : I → Fin m)
    (S : Finset I) (A B : Finset (Outer m))
    (hx : ∀ e ∈ S, x e ∈ A) (hy : ∀ e ∈ S, y e ∈ B)
    (signed : ∀ e ∈ S, f (x e) = true ∧ f (y e) = false)
    (outside : ∀ e ∈ S, ∀ z, z ≠ i e → x e z = y e z)
    (ul : ∀ e ∈ S, ∀ g ∈ S, x e = x g → i e = i g → e = g)
    (ur : ∀ e ∈ S, ∀ g ∈ S, y e = y g → i e = i g → e = g)
    (P : Prot (Physical m b) (Physical m b) (Fin m × Option (Fin b)))
    (correct : ∀ a d, f (blockAddress a) = true → f (blockAddress d) = false →
      a (P.run a d) ≠ d (P.run a d)) :
    (S.card * (b+1))^2 ≤ P.leaves * A.card * B.card := by
  let enc := fun z : Outer m × Tail m b => encodeOuter z.1 z.2
  let T := P.pull enc enc
  have bound := fiber_mass x y i S A B hx hy ul ur
    (fun e c => perturb (i e) c (y e (i e)-x e (i e)))
    (fun e c => perturb_inj _ _ _) T (fun e he c u => by
      let v := perturb (i e) c (y e (i e)-x e (i e)) u
      change (P.pull enc enc).run (x e,u) (y e,v) = _
      rw [pull_run]
      change P.run (encodeOuter (x e) u) (encodeOuter (y e) v) = (i e,c)
      by_contra h
      have d := correct (encodeOuter (x e) u) (encodeOuter (y e) v)
        (by simpa only [address_encode] using (signed e he).1)
        (by simpa only [address_encode] using (signed e he).2)
      exact d (physical_eq (i e) (outside e he) u c _ h))
  simpa [T,pull_cost,Nat.add_comm] using bound

end ParityTree
namespace ParityTree

private theorem two_alternatives : ∀ a b c : Bit, a ≠ b → a ≠ c → b = c := by decide

/-- For an actual set of sensitive pairs the injectivity assumptions of
    parity_composition follow from binary coordinates and opposite f-values. -/
theorem sensitive_pairs {m b : ℕ} (f : Outer m → Bool)
    (S : Finset (Outer m × Outer m)) (A B : Finset (Outer m)) (i : Outer m × Outer m → Fin m)
    (hx : ∀ e ∈ S, e.1 ∈ A) (hy : ∀ e ∈ S, e.2 ∈ B)
    (signed : ∀ e ∈ S, f e.1 = true ∧ f e.2 = false)
    (outside : ∀ e ∈ S, ∀ z, z ≠ i e → e.1 z = e.2 z)
    (P : Prot (Physical m b) (Physical m b) (Fin m × Option (Fin b)))
    (correct : ∀ a d, f (blockAddress a) = true → f (blockAddress d) = false →
      a (P.run a d) ≠ d (P.run a d)) :
    (S.card * (b+1))^2 ≤ P.leaves * A.card * B.card := by
  have diff (e) (he : e ∈ S) : e.1 (i e) ≠ e.2 (i e) := by
    intro eq
    have same : e.1 = e.2 := by
      funext j
      by_cases hj : j = i e
      · simpa only [hj] using eq
      · exact outside e he j hj
    have h := (signed e he).1
    rw [same,(signed e he).2] at h
    contradiction
  apply parity_composition f Prod.fst Prod.snd i S A B hx hy signed outside _ _ P correct
  · intro e he g hg h₁ hi
    apply Prod.ext h₁
    funext j
    by_cases hj : j = i e
    · exact two_alternatives (e.1 j) _ _ (by simpa only [hj] using diff e he)
        (by simpa only [hj,h₁,hi] using diff g hg)
    · rw [←outside e he j hj,←outside g hg j (by simpa only [←hi] using hj),h₁]
  · intro e he g hg h₂ hi
    apply Prod.ext _ h₂
    funext j
    by_cases hj : j = i e
    · exact two_alternatives (e.2 j) _ _ (by simpa only [hj] using (diff e he).symm)
        (by simpa only [hj,h₂,hi] using (diff g hg).symm)
    · rw [outside e he j hj,outside g hg j (by simpa only [←hi] using hj),h₂]

end ParityTree
