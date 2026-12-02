import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.GraphCover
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

abbrev Edge := Fin 10
abbrev Mask := Fin 1024

def left (e : Edge) : Fin 5 := ![0,0,0,0,1,1,1,2,2,3] e
def right (e : Edge) : Fin 5 := ![1,2,3,4,2,3,4,3,4,4] e
def edgeSet (m : Mask) : Finset Edge := Finset.univ.filter (fun e => m.val.testBit e.val)
def touching (e f : Edge) : Bool :=
  left e == left f || left e == right f || right e == left f || right e == right f
def transversal (m : Mask) : Finset Edge :=
  Finset.univ.filter (fun e => ∀ f ∈ edgeSet m, touching e f = true)
def star (v : Fin 5) : Finset Edge :=
  Finset.univ.filter (fun e => left e = v ∨ right e = v)
def triangleFree (m : Mask) : Bool :=
  [19,37,73,134,266,524,176,336,608,896].all (fun t : Nat => m.val &&& t != t)


def atHole (n : Nat) (p : Fin 5) : Fin 4 := ⟨(n / (4 ^ p.val)) % 4, Nat.mod_lt _ (by decide)⟩
def fiber (w : Fin 5 → Fin 4) : Bool :=
  (w 0).val ^^^ (w 1).val ^^^ (w 2).val ^^^ (w 3).val ^^^ (w 4).val == 0
def bad (w : Fin 5 → Fin 4) (e : Edge) : Bool := w (left e) == w (right e)
def zeroBoard (e : Edge) : Fin 5 → Fin 4 := atHole (![912,900,804,228,897,801,225,777,201,57] e)
def triangle (t : Fin 10) : Mask := ![19,37,73,134,266,524,176,336,608,896] t
def triBoard (h : Fin 3) (t : Fin 10) : Fin 5 → Fin 4 := atHole ((![![917,869,485,857,473,377,854,470,374,350],![874,922,730,934,742,694,937,745,697,685],![639,735,927,759,951,999,765,957,1005,1017]] h) t)
def pairBoard (h k : Fin 3) (e f : Edge) (p : Fin 5) : Fin 4 :=
  if p = left e ∨ p = right e then h.succ else if p = left f ∨ p = right f then k.succ else 0

def Covers (m : Fin 4 → Mask) : Prop := ∀ w : Fin 5 → Fin 4, fiber w = true →
  ∃ d : Edge, bad w d = true ∧ d ∉ edgeSet (m (w (left d)))


theorem edgeRep : ∀ i j : Fin 5, i < j → ∃ e : Edge, left e = i ∧ right e = j := by
  decide +kernel
def board (w : Fin 5 → Fin 4) : Assignment := fun v => bits (w v.1) v.2
def pairLabel (e : Edge) (h : Fin 4) : LinClause Variable :=
  linOfClause (pairClause (left e) (right e) (bits h))

theorem chartCovers {pi : List (LinClause Variable)} (d : IsLinDerivation Formula pi)
    {R : LinClause Variable} (hr : R ∈ pi)
    (fails : ∀ w : Fin 5 → Fin 4, fiber w = true → ¬ LinClauseSat (board w) R)
    (m : Fin 4 → Mask)
    (represented : ∀ e h, pairLabel e h ∈ pi → e ∉ edgeSet (m h)) : Covers m := by
  intro w hw
  obtain ⟨Q, hQ, hF, hbad⟩ := falseAncestor d (board w) R hr (fails w hw)
  obtain ⟨c, rfl⟩ := clause_key hF
  obtain ⟨a, b⟩ := (falsifies_pair_iff c.left c.right (bits c.hole) (board w)).mp hbad
  have wa : w c.left = c.hole := bits_injective (funext a)
  have wb : w c.right = c.hole := bits_injective (funext b)
  obtain ⟨e, he, hf⟩ := edgeRep c.left c.right c.ordered
  have inPi : pairLabel e c.hole ∈ pi := by
    simpa [pairLabel, Collision.clause, he, hf] using hQ
  refine ⟨e, ?_, ?_⟩
  · simp [bad, he, hf, wa, wb]
  · rw [he, wa]
    exact represented e c.hole inPi

def fullAxis (b : Fin 2) : Finset Variable := {(0,b),(1,b),(2,b),(3,b),(4,b)}
def fullGuard : LinClause Variable := {(fullAxis 0, true), (fullAxis 1, true)}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem axisEven : ∀ (w : Fin 5 → Fin 4), fiber w = true →
    ∀ b : Fin 2, ¬ Odd ((fullAxis b).filter (fun v => board w v = true)).card := by
  decide +kernel

theorem concrete {pi : List (LinClause Variable)} (d : IsLinDerivation Formula pi)
    (hr : fullGuard ∈ pi) (m : Fin 4 → Mask)
    (represented : ∀ e h, pairLabel e h ∈ pi → e ∉ edgeSet (m h)) : Covers m := by
  apply chartCovers d hr _ m represented
  intro w hw
  rintro ⟨q, hq, sat⟩
  simp only [fullGuard, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact axisEven w hw 0 (sat.2 rfl)
  · exact axisEven w hw 1 (sat.2 rfl)
end PEqualNP.Outside.L_pcx_133.GraphCover
