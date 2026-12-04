import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.DeletedUnit
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem false_res {C D R : LinClause V} (h : IsLinResolvent C D R)
    (a : V → Bool) (hR : ¬ LinClauseSat a R) :
    ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := by
  obtain ⟨f, hC, hD, rfl⟩ := h
  by_cases hf : Odd (f.filter (fun v => a v = true)).card
  · left
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    have := hs.1 hf
    cases this
  · right
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    exact hf (hs.2 rfl)



theorem falseAncestor {F : Set (LinClause V)} {pi : List (LinClause V)}
    (d : IsLinDerivation F pi) (a : V → Bool) : ∀ R ∈ pi,
    ¬ LinClauseSat a R → ∃ Q ∈ pi, Q ∈ F ∧ ¬ LinClauseSat a Q := by
  induction d with
  | nil => simp
  | @ax ps C d hC ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · exact ⟨_,List.Mem.head _,hC,hf⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
  | @res ps C D A d hc hd rule ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · obtain h | h := false_res rule a hf
      · obtain ⟨Q,hq,hF,hn⟩ := ih C hc h
        exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
      · obtain ⟨Q,hq,hF,hn⟩ := ih D hd h
        exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
  | @weak ps C A d hc rule ih =>
    intro R hr hf
    rcases List.mem_cons.mp hr with rfl | h
    · obtain ⟨Q,hq,hF,hn⟩ := ih C hc (fun hh => hf (rule a hh))
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩
    · obtain ⟨Q,hq,hF,hn⟩ := ih R h hf
      exact ⟨_,List.Mem.tail _ hq,hF,hn⟩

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


def parity (f : Finset Variable) (a : Assignment) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)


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

def missing : LinClause Variable := (⟨0, 1, 0, by decide⟩ : Collision).clause
def word (t : Fin 6) (p : Fin 5) : Fin 4 :=
  (![![0,0,1,2,3], ![0,0,1,3,2], ![0,0,2,1,3], ![0,0,2,3,1],
     ![0,0,3,1,2], ![0,0,3,2,1]] : Fin 6 → Fin 5 → Fin 4) t p
def board (w : Fin 5 → Fin 4) : Assignment := fun v => bits (w v.1) v.2

theorem onlyCollision : ∀ (t : Fin 6) (i j : Fin 5) (h : Fin 4),
    i < j → word t i = h → word t j = h → i = 0 ∧ j = 1 ∧ h = 0 := by
  decide +kernel

theorem labelEq : ∀ (i j : Fin 5) (h : Fin 4) (ord : i < j),
    (⟨i,j,h,ord⟩ : Collision).clause = missing → i = 0 ∧ j = 1 ∧ h = 0 := by
  decide +kernel

theorem onlyBad {Q : LinClause Variable} (hq : Q ∈ Formula) (t : Fin 6)
    (bad : ¬ LinClauseSat (board (word t)) Q) : Q = missing := by
  obtain ⟨⟨i,j,h,ord⟩, rfl⟩ := clause_key hq
  obtain ⟨hi,hj⟩ := (falsifies_pair_iff i j (bits h) _).mp bad
  have pi : word t i = h := bits_injective (funext hi)
  have pj : word t j = h := bits_injective (funext hj)
  obtain ⟨rfl,rfl,rfl⟩ := onlyCollision t i j h ord pi pj
  rfl

def five (a b c d e : Fin 4) : Fin 5 → Fin 4 := ![a,b,c,d,e]

def correctPairs (w : Fin 5 → Fin 4) : Prop :=
  ∀ (i j : Fin 5) (h : Fin 4), i < j → w i = h → w j = h →
      i = 0 ∧ j = 1 ∧ h = 0
instance (w : Fin 5 → Fin 4) : Decidable (correctPairs w) := by
  unfold correctPairs
  infer_instance

def agreesAt (w : Fin 5 → Fin 4) (t : Fin 6) : Prop := ∀ i : Fin 5, w i = word t i
instance (w : Fin 5 → Fin 4) (t : Fin 6) : Decidable (agreesAt w t) := by
  unfold agreesAt
  infer_instance
def listedWord (w : Fin 5 → Fin 4) : Prop := ∃ t : Fin 6, agreesAt w t
instance (w : Fin 5 → Fin 4) : Decidable (listedWord w) := by
  unfold listedWord
  infer_instance
def coverTest (w : Fin 5 → Fin 4) : Bool :=
  !(decide (correctPairs w)) || decide (listedWord w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveTest : ∀ a b c d e : Fin 4, coverTest (five a b c d e) = true := by
  decide +kernel

theorem classifyFive (a b c d e : Fin 4) (h : correctPairs (five a b c d e)) :
    listedWord (five a b c d e) := by
  have ht := fiveTest a b c d e
  simpa [coverTest, h] using ht

theorem classifyWords (w : Fin 5 → Fin 4)
    (collision : ∀ (i j : Fin 5) (h : Fin 4), i < j → w i = h → w j = h →
      i = 0 ∧ j = 1 ∧ h = 0) : ∃ t : Fin 6, w = word t := by
  have hw : five (w 0) (w 1) (w 2) (w 3) (w 4) = w := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨t, ht⟩ := classifyFive (w 0) (w 1) (w 2) (w 3) (w 4) (by rwa [hw])
  exact ⟨t, hw.symm.trans (funext ht)⟩

theorem sixModels (w : Fin 5 → Fin 4) :
    (∀ Q ∈ Formula, Q ≠ missing → LinClauseSat (board w) Q) ↔
      ∃ t : Fin 6, w = word t := by
  constructor
  · intro hm
    apply classifyWords w
    intro i j h ord pi pj
    let c : Collision := ⟨i,j,h,ord⟩
    have bad : ¬ LinClauseSat (board w) c.clause := by
      apply (falsifies_pair_iff i j (bits h) _).mpr
      exact ⟨fun b => congrArg (fun z => bits z b) pi, fun b => congrArg (fun z => bits z b) pj⟩
    exact labelEq i j h ord (by
      by_contra ne
      exact bad (hm c.clause c.mem_formula ne))
  · rintro ⟨t, rfl⟩ Q hq ne
    by_contra bad
    exact ne (onlyBad hq t bad)

def onMask (f : Fin 1024) : Finset Variable :=
  Finset.univ.filter (fun v => f.val.testBit (2*v.1.val + v.2.val))

def sameTail (f : Fin 1024) : Prop :=
  f.val / 16 % 4 = f.val / 64 % 4 ∧ f.val / 64 % 4 = f.val / 256

instance (f : Fin 1024) : Decidable (sameTail f) := by unfold sameTail; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixPrices : ∀ (f : Fin 1024) (s : Bool),
    (∀ t : Fin 6, parity (onMask f) (board (word t)) = s) ↔
      s = false ∧ sameTail f := by
  decide +kernel

theorem eq_iff (f : Finset Variable) (a : Assignment) (s : Bool) :
    LinEqSat a (f,s) ↔ parity f a = s := by
  cases s <;> simp [LinEqSat, parity]

theorem physicalUnit {pi : List (LinClause Variable)} (d : IsLinDerivation Formula pi)
    (omitted : missing ∉ pi) (f : Fin 1024) (s : Bool)
    (occurs : ({(onMask f, s)} : LinClause Variable) ∈ pi) : s = false ∧ sameTail f := by
  apply (sixPrices f s).mp
  intro t
  apply (eq_iff _ _ _).mp
  by_contra bad
  have failure : ¬ LinClauseSat (board (word t)) ({(onMask f, s)} : LinClause Variable) := by
    rintro ⟨q,hq,hs⟩
    obtain rfl := Finset.mem_singleton.mp hq
    exact bad hs
  obtain ⟨Q,hQ,hF,hbad⟩ := falseAncestor d _ _ occurs failure
  exact omitted (onlyBad hF t hbad ▸ hQ)

theorem exactUnits (f : Fin 1024) (s : Bool) :
    (∀ w : Fin 5 → Fin 4, (∀ Q ∈ Formula, Q ≠ missing → LinClauseSat (board w) Q) →
      LinEqSat (board w) (onMask f,s)) ↔ s = false ∧ sameTail f := by
  rw [← sixPrices]
  constructor
  · intro valid t
    exact (eq_iff _ _ _).mp (valid (word t) ((sixModels _).mpr ⟨t,rfl⟩))
  · intro h w hm
    obtain ⟨t,rfl⟩ := (sixModels w).mp hm
    exact (eq_iff _ _ _).mpr (h t)
end PEqualNP.Outside.L_pcx_133.DeletedUnit
