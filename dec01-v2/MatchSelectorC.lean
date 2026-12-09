import Mathlib

namespace MatchingRectangleFloor.PhysicalPairing
open Finset
variable {R D P : Type} [DecidableEq R]
abbrev V (R D P : Type) := R ⊕ (D ⊕ P)

/-- Pair the fixed points of the real involution to the dummies, and keep
all padding points fixed. The choice of g can depend on the real matching alone. -/
def hop (f : Equiv.Perm R) (g : {z // f z = z} ≃ D) : V R D P → V R D P
  | .inl r => if h : f r = r then .inr (.inl (g ⟨r,h⟩)) else .inl (f r)
  | .inr (.inl d) => .inl (g.symm d).val
  | .inr (.inr p) => .inr (.inr p)

theorem twice (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) (z : V R D P) : hop f g (hop f g z) = z := by
  rcases z with r | d
  · by_cases eq : f r = r
    · simp [hop,eq]
    · have h : f (f r) ≠ f r := fun t => eq (f.injective t)
      simp [hop,eq,Ne.symm eq,hinv]
  · rcases d with d|p
    · simp [hop,(g.symm d).property]
    · rfl

def permutation (f : Equiv.Perm R) (hinv : ∀ r, f (f r) = r)
    (g : {z // f z = z} ≃ D) : Equiv.Perm (V R D P) :=
  { toFun := hop f g, invFun := hop f g, left_inv := twice f hinv g, right_inv := twice f hinv g }

/-- The actual two sets queried on the two shores. U is the real pool left
after removing the retained markers. -/
def left [Fintype P] (U : Finset R) (w : R) : Finset (V R D P) :=
  (U.erase w).disjSum ((∅ : Finset D).disjSum (univ : Finset P))
def right (U : Finset R) : Finset (V R D P) := U.disjSum (∅ : Finset (D ⊕ P))

theorem exact_shores [Fintype P] (U : Finset R) (w : R) (hw : w∈U)
    (k : ℕ) (u : U.card = 2*k+1) :
    (left (D:=D) (P:=P) U w).card + (right (D:=D) (P:=P) U).card =
      4*k+Fintype.card P+1 := by
  simp [left,right,Finset.card_erase_of_mem hw,u]
  <;> omega

/-- Every valid returned index and its mate are real uncovered points of a
nontrivial real edge. Dummy edges and padding fixed points cannot be returned. -/
theorem valid_edge [Fintype P] (f : Equiv.Perm R) (g : {z // f z = z} ≃ D)
    (U : Finset R) (w : R) (z : V R D P)
    (hz : z∈left U w) (hy : hop f g z∈right U) :
    ∃ r : R, z = Sum.inl r ∧ f r ≠ r ∧ r∈U ∧ f r∈U := by
  rcases z with r|d
  · have l : r∈U.erase w := by simpa [left] using hz
    by_cases h : f r = r
    · simp [hop,h,right] at hy
    · have y : f r∈U := by simpa [hop,h,right] using hy
      exact ⟨r,rfl,h,(mem_erase.mp l).2,y⟩
  · rcases d with d|p
    · simp [left] at hz
    · simp [hop,right] at hy

end MatchingRectangleFloor.PhysicalPairing

namespace MatchingRectangleFloor.PhysicalSelector
open Finset PhysicalPairing
variable {R D P : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype D] [Fintype P]
variable {L : Type}

noncomputable def row (f : Equiv.Perm R) : Equiv.Perm (V R D P) := by
  classical
  exact if h : (∀ r, f (f r)=r) ∧ Fintype.card {r // f r = r} = Fintype.card D then
    permutation f h.1 (Fintype.equivOfCardEq h.2) else Equiv.refl _

def pool (q : R → Bool) : Finset R := univ.filter (fun r => q r = false)

noncomputable def w (q : R → Bool) : R := by
  classical
  exact if h : (pool q).Nonempty then h.choose else Classical.choice inferInstance

theorem mem_w (q : R → Bool) (h : (pool q).Nonempty) : w q∈pool q := by
  simpa [w,h] using h.choose_spec

noncomputable def col (q : R → Bool) : Finset (V R D P) × Finset (V R D P) :=
  (left (pool q) (w q),right (pool q))

/-- The selected real endpoint is computed just from the physical real
matching and marker record. The original leaf map and ans are fixed.
The same selector therefore works on every labeling in a conditional fiber. -/
noncomputable def pick
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool) : R :=
  match ans (leaf (row f) (col q)) with
  | .inl r => r
  | .inr _ => Classical.choice inferInstance

theorem valid
    (leaf : Equiv.Perm (V R D P) → Finset (V R D P) × Finset (V R D P) → L)
    (ans : L → V R D P) (f : Equiv.Perm R) (q : R → Bool)
    (inv : ∀ r, f (f r)=r) (gcard : Fintype.card {r // f r=r} = Fintype.card D)
    (k : ℕ) (u : (pool q).card=2*k+1)
    (answer : ∀ π (b : Finset (V R D P) × Finset (V R D P)),
      b.1.card+b.2.card = 4*k+Fintype.card P+1 →
      ans (leaf π b)∈b.1 ∧ π (ans (leaf π b))∈b.2) :
    let j := pick leaf ans f q
    (ans (leaf (row f) (col q)) = Sum.inl j) ∧ f j ≠ j ∧ q j = false ∧ q (f j)=false := by
  classical
  have nonempty : (pool q).Nonempty := card_pos.mp (by omega)
  have both := answer (row f) (col q)
    (exact_shores (D:=D) (P:=P) (pool q) (w q) (mem_w q nonempty) k u)
  let z := ans (leaf (row f) (col q))
  have hz : z∈left (pool q) (w q) := both.1
  let g : {r // f r=r} ≃ D := Fintype.equivOfCardEq gcard
  have hy : hop f g z ∈ right (pool q) := by
    have h := both.2
    change row f z∈right (pool q) at h
    simpa [row,show (∀ r, f (f r)=r) ∧ Fintype.card {r // f r=r} = Fintype.card D from ⟨inv,gcard⟩,
      permutation,g] using h
  obtain ⟨r,er,act,qr,qf⟩ := valid_edge f g (pool q) (w q) z hz hy
  have sel : pick leaf ans f q = r := by
    have eq : ans (leaf (row f) (col q)) = Sum.inl r := er
    simp [pick,eq]
  dsimp only
  rw [sel]
  exact ⟨er,act,(mem_filter.mp qr).2,(mem_filter.mp qf).2⟩

end MatchingRectangleFloor.PhysicalSelector

namespace MatchingRectangleFloor.SeedAverage
open Finset

/-- Per-input exact counting for the matching reduction gives a single
public seed working simultaneously for the entire unique-input distribution. -/
theorem deterministic_seed {S X : Type} [Fintype S] [Nonempty S] (unique : Finset X)
    (accept : S → X → Bool)
    (half : ∀ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card ≤ Fintype.card S) :
    ∃ s, 2*(unique.filter (fun x => accept s x = true)).card ≤ unique.card := by
  by_contra h
  push_neg at h
  have large : Fintype.card S*unique.card <
      ∑ s, 2*(unique.filter (fun x => accept s x = true)).card := by
    have := Finset.sum_lt_sum_of_nonempty (s:=univ) Finset.univ_nonempty (fun s _ => h s)
    simpa [Nat.mul_comm] using this
  have small : (∑ x∈unique,2*(univ.filter (fun s => accept s x = true)).card) ≤
      Fintype.card S*unique.card := by
    have := sum_le_sum (s:=unique) (fun x hx => half x hx)
    simpa [Nat.mul_comm] using this
  have same : (∑ s, 2*(unique.filter (fun x => accept s x = true)).card) =
      ∑ x∈unique, 2*(univ.filter (fun s => accept s x = true)).card := by
    simp only [card_filter,mul_sum]
    rw [sum_comm]
  omega

end MatchingRectangleFloor.SeedAverage

namespace MatchingRectangleFloor.PartitionMass
open Finset

def count {P : Type} [Fintype P] (b : P → Bool) : ℕ := (univ.filter (fun p => b p=true)).card

theorem sum_count {P I : Type} [Fintype P] [Fintype I] (hit : P → I → Bool) :
    (∑ i, count (fun p => hit p i)) = ∑ p, count (hit p) := by
  simp only [count,card_filter]
  rw [sum_comm]

/-- A disjoint family of accepting rectangles has the same total mass as its
accepted predicate. Only pairwise disjointness and coverage are used. -/
theorem counted {P I : Type} [Fintype P] [Fintype I]
    (good : P → Bool) (hit : P → I → Bool)
    (cover : ∀ p, good p=true ↔ ∃ i, hit p i=true)
    (disj : ∀ p i j, hit p i=true → hit p j=true → i=j) :
    (∑ i, count (fun p => hit p i)) = count good := by
  classical
  rw [sum_count]
  unfold count
  rw [card_filter]
  apply sum_congr rfl
  intro p _
  by_cases gp : good p=true
  · obtain ⟨i,hi⟩ := (cover p).mp gp
    have eq : univ.filter (fun j => hit p j=true)={i} := by
      ext j
      constructor
      · intro h
        exact mem_singleton.mpr (disj p _ _ (mem_filter.mp h).2 hi)
      · intro h
        have := mem_singleton.mp h
        simpa [this] using hi
    simp [eq,gp]
  · have eq : univ.filter (fun j => hit p j=true)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j h
      exact gp ((cover p).mpr ⟨j,(mem_filter.mp h).2⟩)
    simp [eq,gp]

def prob {P : Type} [Fintype P] (b : P → Bool) : ℚ := count b/Fintype.card P

theorem normalized {P I : Type} [Fintype P] [Fintype I]
    (good : P → Bool) (hit : P → I → Bool)
    (cover : ∀ p, good p=true ↔ ∃ i, hit p i=true)
    (disj : ∀ p i j, hit p i=true → hit p j=true → i=j) :
    (∑ i, prob (fun p => hit p i)) = prob good := by
  unfold prob
  rw [← sum_div,← Nat.cast_sum,counted good hit cover disj]

end MatchingRectangleFloor.PartitionMass
