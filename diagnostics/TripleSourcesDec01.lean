import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134_triples
namespace BPHP

open PEqualNP.ProofComplexity

abbrev Variable := Fin 5 × Fin 2
abbrev Assignment := Variable → Bool

structure Collision where
  left : Fin 5
  right : Fin 5
  hole : Fin 4
  ordered : left < right
  deriving DecidableEq

def otherHoles (h : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (· != h)

def otherRank (i j p : Fin 5) : ℕ :=
  ((List.finRange 5).filter (fun q => decide (q < p) && q != i && q != j)).length

def sampleHole (i j : Fin 5) (h : Fin 4) (phase : Fin 3) (p : Fin 5) : Fin 4 :=
  if p = i ∨ p = j then h else (otherHoles h).getD ((otherRank i j p + phase.val) % 3) h

def sample (c : Collision) (phase : Fin 3) : Assignment :=
  fun v => (sampleHole c.left c.right c.hole phase v.1).val.testBit v.2.val

def allIn (h : Fin 4) : Assignment := fun v => h.val.testBit v.2.val

theorem sample_hole_facts : ∀ (i j : Fin 5) (h : Fin 4) (r : Fin 3), i < j →
    sampleHole i j h r i = h ∧ sampleHole i j h r j = h ∧
    ∀ p q : Fin 5, p < q →
      (sampleHole i j h r p = sampleHole i j h r q ↔ p = i ∧ q = j) := by
  decide +kernel

theorem bit_geometry : ∀ (i j : Fin 5) (h : Fin 4) (p : Fin 5) (b : Fin 2), i < j →
    ((∀ r : Fin 3, (sampleHole i j h r p).val.testBit b.val = h.val.testBit b.val) ↔
      p = i ∨ p = j) ∧
    ((sampleHole i j h 0 p).val.testBit b.val ^^
      ((sampleHole i j h 1 p).val.testBit b.val ^^
        (sampleHole i j h 2 p).val.testBit b.val)) = h.val.testBit b.val := by
  decide +kernel

theorem sample_bits_xor (c : Collision) (v : Variable) :
    (sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole v :=
  (bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).2

def parity (f : Finset Variable) (a : Assignment) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

theorem parity_insert (a : Assignment) (f : Finset Variable) (v : Variable)
    (fresh : v ∉ f) : parity (insert v f) a = (a v ^^ parity f a) := by
  cases hv : a v
  · simp [parity, Finset.filter_insert, hv]
  · simp [parity, Finset.filter_insert, hv, Finset.card_insert_of_notMem,
      (show v ∉ f.filter (fun v => a v = true) from fun hm => fresh (Finset.mem_of_mem_filter v hm)),
      Nat.odd_add_one]
    let n := (f.filter (fun v => a v = true)).card
    change decide (Even n) = !decide (Odd n)
    by_cases ho : Odd n
    · have he : ¬ Even n := fun h => (Nat.not_odd_iff_even.mpr h) ho
      simp [ho, he]
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simp [ho, he]

theorem parity_xor (f : Finset Variable) (a b : Assignment) :
    parity f (fun v => a v ^^ b v) = (parity f a ^^ parity f b) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [parity]
  | insert v f fresh ih =>
    rw [parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, ih]
    cases a v <;> cases b v <;> cases parity f a <;> cases parity f b <;> rfl

theorem allIn_follows (c : Collision) (f : Finset Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, parity f (sample c r) = b) :
    parity f (allIn c.hole) = b := by
  have eq : (fun v => sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole :=
    funext (sample_bits_xor c)
  rw [← eq, parity_xor, parity_xor, agrees 0, agrees 1, agrees 2]
  cases b <;> rfl

theorem bit_constant (c : Collision) (v : Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, sample c r v = b) :
    (v.1 = c.left ∨ v.1 = c.right) ∧ b = allIn c.hole v := by
  have eq := sample_bits_xor c v
  rw [agrees 0, agrees 1, agrees 2] at eq
  have value : b = allIn c.hole v := by cases b <;> simpa using eq
  exact ⟨(bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).1.mp
    (fun r => (agrees r).trans value), value⟩

theorem parity_singleton (v : Variable) (a : Assignment) : parity {v} a = a v := by
  cases hv : a v <;> simp [parity, Finset.filter_singleton, hv]

def bits (h : Fin 4) : Fin 2 → Bool := fun b => h.val.testBit b.val

def holeOf (a : Fin 2 → Bool) : Fin 4 :=
  if a 1 then (if a 0 then 3 else 2) else (if a 0 then 1 else 0)

theorem bits_hole (a : Fin 2 → Bool) : bits (holeOf a) = a := by
  funext b
  cases h0 : a 0 <;> cases h1 : a 1 <;> fin_cases b <;> simp [holeOf, bits, h0, h1] <;> rfl

theorem hole_bits : ∀ h : Fin 4, holeOf (bits h) = h := by decide +kernel

theorem bits_injective : Function.Injective bits := by
  intro h k eq
  rw [← hole_bits h, ← hole_bits k, eq]

def pairClause (i j : Fin 5) (a : Fin 2 → Bool) : Clause Variable :=
  Finset.univ.image (fun b : Fin 2 => ((i, b), !a b)) ∪
    Finset.univ.image (fun b : Fin 2 => ((j, b), !a b))

def Collision.clause (c : Collision) : LinClause Variable :=
  linOfClause (pairClause c.left c.right (bits c.hole))

abbrev Formula := (fun C => linOfClause C) '' BPHP 5 2

theorem Collision.mem_formula (c : Collision) : c.clause ∈ Formula :=
  ⟨pairClause c.left c.right (bits c.hole), ⟨c.left, c.right, bits c.hole, c.ordered.ne, rfl⟩, rfl⟩

theorem clause_key {D : LinClause Variable} (mem : D ∈ Formula) :
    ∃ c : Collision, D = c.clause := by
  obtain ⟨D0, ⟨i, j, a, hne, rfl⟩, rfl⟩ := mem
  rcases lt_or_gt_of_ne hne with forward | backward
  · exact ⟨⟨i, j, holeOf a, forward⟩, by simp [Collision.clause, pairClause, bits_hole]⟩
  · exact ⟨⟨j, i, holeOf a, backward⟩, by simp [Collision.clause, pairClause, bits_hole, Finset.union_comm]⟩

theorem singleton_iff (v : Variable) (s : Bool) (a : Assignment) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem falsifies_pair_iff (i j : Fin 5) (b : Fin 2 → Bool) (a : Assignment) :
    ¬ LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∀ q, a (i, q) = b q) ∧ (∀ q, a (j, q) = b q) := by
  have eval : LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∃ q, a (i, q) = !(b q)) ∨ (∃ q, a (j, q) = !(b q)) := by
    unfold LinClauseSat linOfClause pairClause
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, (⟨q, rfl⟩ | ⟨q, rfl⟩), rfl⟩, sat⟩
      · exact Or.inl ⟨q, (singleton_iff _ _ _).mp sat⟩
      · exact Or.inr ⟨q, (singleton_iff _ _ _).mp sat⟩
    · rintro (⟨q, e⟩ | ⟨q, e⟩)
      · exact ⟨_, ⟨_, Or.inl ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
      · exact ⟨_, ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
  rw [eval]
  constructor
  · intro hn
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have no : a (i, q) ≠ !(b q) := fun e => hn (Or.inl ⟨q, e⟩)
      cases hv : a (i, q) <;> cases hb : b q <;> simp_all
    · have no : a (j, q) ≠ !(b q) := fun e => hn (Or.inr ⟨q, e⟩)
      cases hv : a (j, q) <;> cases hb : b q <;> simp_all
  · rintro ⟨l, r⟩ (⟨q, e⟩ | ⟨q, e⟩)
    · have eq := l q; rw [eq] at e; cases h : b q <;> simp [h] at e
    · have eq := r q; rw [eq] at e; cases h : b q <;> simp [h] at e

theorem sample_falsifies (c : Collision) (r : Fin 3) :
    ¬ LinClauseSat (sample c r) c.clause := by
  have h := sample_hole_facts c.left c.right c.hole r c.ordered
  exact (falsifies_pair_iff _ _ _ _).mpr
    ⟨fun q => by simp [sample, bits, h.1], fun q => by simp [sample, bits, h.2.1]⟩

theorem unique_collision (c d : Collision) (r : Fin 3)
    (falsified : ¬ LinClauseSat (sample c r) d.clause) : c = d := by
  obtain ⟨l, r'⟩ := (falsifies_pair_iff _ _ _ _).mp falsified
  have lh : sampleHole c.left c.right c.hole r d.left = d.hole := bits_injective (funext l)
  have rh : sampleHole c.left c.right c.hole r d.right = d.hole := bits_injective (funext r')
  have samples := sample_hole_facts c.left c.right c.hole r c.ordered
  obtain ⟨leftEq, rightEq⟩ := (samples.2.2 d.left d.right d.ordered).mp (lh.trans rh.symm)
  have holeEq : c.hole = d.hole := by rw [leftEq, samples.1] at lh; exact lh
  cases c; cases d; simp_all

theorem sample_only_axiom (c : Collision) (r : Fin 3) {D : LinClause Variable}
    (mem : D ∈ Formula) (falsified : ¬ LinClauseSat (sample c r) D) : D = c.clause := by
  obtain ⟨d, rfl⟩ := clause_key mem
  rw [← unique_collision c d r falsified]

theorem clause_injective : Function.Injective Collision.clause := by
  intro c d same
  exact unique_collision c d 0 (same ▸ sample_falsifies c 0)

abbrev CollisionData := { t : Fin 5 × Fin 5 × Fin 4 // t.1 < t.2.1 }

def collisionEquiv : Collision ≃ CollisionData where
  toFun c := ⟨⟨c.left, c.right, c.hole⟩, c.ordered⟩
  invFun t := ⟨t.val.1, t.val.2.1, t.val.2.2, t.property⟩
  left_inv := by rintro ⟨i, j, h, p⟩; rfl
  right_inv := by rintro ⟨⟨i, j, h⟩, p⟩; rfl

instance : Fintype Collision := Fintype.ofEquiv CollisionData collisionEquiv.symm

theorem collision_count : Fintype.card Collision = 40 :=
  (Fintype.card_congr collisionEquiv).trans (by decide +kernel)

theorem Collision.mem_clause_bit (c : Collision) (b : Fin 2) :
    ({(c.left, b)}, !bits c.hole b) ∈ c.clause ∧
    ({(c.right, b)}, !bits c.hole b) ∈ c.clause := by
  constructor
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩), rfl⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩), rfl⟩


end BPHP

namespace TripleSearch
open PEqualNP.ProofComplexity BPHP

def mask (t : Fin 10) : ℕ := [7,11,19,13,21,25,14,22,26,28].getD t.val 0

def monochromatic (t : Fin 10) (sign : Bool) (a : Assignment) : Prop :=
  ∀ p : Fin 5, (mask t).testBit p.val=true → a (p,0)=sign

def fits (t : Fin 10) (sign : Bool) (c : Collision) : Prop :=
  (mask t).testBit c.left.val=true ∧ (mask t).testBit c.right.val=true ∧
  c.hole.val.testBit 0=sign

instance (t : Fin 10) (s : Bool) (c : Collision) : Decidable (fits t s c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def needed (t : Fin 10) (s : Bool) : Finset Collision :=
  Finset.univ.filter (fits t s)

set_option maxRecDepth 8192 in
theorem six_inputs : ∀ (t : Fin 10) (s : Bool), (needed t s).card=6 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem unique_pattern : ∀ (t : Fin 10) (s : Bool) (i j : Fin 5) (h : Fin 4),
    i<j → (mask t).testBit i.val=true → (mask t).testBit j.val=true →
    h.val.testBit 0=s → ∃ r : Fin 3, ∀ (other : Fin 10) (value : Bool),
      (∀ p : Fin 5, (mask other).testBit p.val=true →
         (sampleHole i j h r p).val.testBit 0=value) ↔ other=t ∧ value=s := by
  decide +kernel

/-- Giving every other monochromatic triple as a possible output leaves six input clauses
    necessary on this triple's falsity region. -/
theorem six_private_sources (t : Fin 10) (s : Bool) (available : Finset Collision)
    (covers : ∀ a : Assignment, monochromatic t s a →
      (∃ c∈available, ¬LinClauseSat a c.clause) ∨
      ∃ (other : Fin 10) (value : Bool), (other≠t ∨ value≠s) ∧ monochromatic other value a) :
    6≤available.card := by
  have sub : needed t s ⊆ available := by
    intro c hc
    obtain ⟨hl,hr,hs⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨r,only⟩ := unique_pattern t s c.left c.right c.hole c.ordered hl hr hs
    have target : monochromatic t s (sample c r) := (only t s).mpr ⟨rfl,rfl⟩
    rcases covers (sample c r) target with ⟨d,hd,bad⟩ | ⟨other,value,different,hit⟩
    · exact (unique_collision c d r bad).symm ▸ hd
    · have eq := (only other value).mp hit
      exact (different.elim (fun h => h eq.1) (fun h => h eq.2)).elim
  rw [←six_inputs t s]
  exact Finset.card_le_card sub

end TripleSearch

end PEqualNP.Outside.L_pcx_134_triples
