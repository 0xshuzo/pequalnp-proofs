import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.SharedAxis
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

def left (e : Fin 10) : Fin 5 := ![0,0,0,0,1,1,1,2,2,3] e
def right (e : Fin 10) : Fin 5 := ![1,2,3,4,2,3,4,3,4,4] e
theorem oriented : ∀ e, left e < right e := by decide +kernel
def coll (code : Nat) : Collision :=
  let e : Fin 10 := ⟨code / 108 % 10, by omega⟩
  ⟨left e, right e, ⟨code / 27 % 4, by omega⟩, oriented e⟩
def phase (code offset : Nat) : Fin 3 := ⟨code / offset % 3, by omega⟩
def coord (k : Fin 10) : Variable :=
  (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
def axis (u : Fin 4) : Variable := coord ⟨u.val, by omega⟩
def values : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,438,456,438,780,438,502,438,564,438,502,438,456,456,438,456,438,502,438,0,0,141,192,141,159,141,150,249,141,141,192,141,150,159,141,150,141,150,141,0,0,138,195,138,156,138,147,246,138,138,195,138,147,156,138,147,138,147,138,0,0,33,84,246,33,33,84,33,51,33,42,33,42,51,33,42,33,42,33,0,0,30,87,245,30,30,87,30,48,30,39,30,39,48,30,39,30,39,30,0,0,30,82,138,30,30,82,30,48,30,39,30,39,48,30,39,30,39,30,0,0,29,84,137,29,29,84,29,47,29,38,29,38,47,29,38,29,38,29,0,0,28,87,136,28,28,87,28,46,28,37,28,37,46,28,37,28,37,28,0,0,28,82,136,28,28,82,28,46,28,37,28,37,46,28,37,28,37,28,448,457,0,0,448,475,448,772,448,475,448,556,484,448,457,448,457,448,448,457,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,165,192,0,0,165,174,165,183,165,192,273,165,183,165,165,174,174,165,174,165,168,195,0,0,168,177,168,186,168,195,276,168,186,168,168,177,177,168,177,168,57,84,0,0,57,84,272,57,57,66,57,75,75,57,57,66,66,57,66,57,60,87,0,0,60,87,273,60,60,69,60,78,78,60,60,69,69,60,69,60,56,82,0,0,56,82,164,56,56,65,56,74,74,56,56,65,65,56,65,56,57,84,0,0,57,84,165,57,57,66,57,75,75,57,57,66,66,57,66,57,55,87,0,0,55,87,163,55,55,64,55,73,73,55,55,64,64,55,64,55,55,82,0,0,55,82,163,55,55,64,55,73,73,55,55,64,64,55,64,55,465,483,465,474,0,0,465,516,573,465,465,516,465,474,483,465,474,465,474,465,462,480,462,471,0,0,462,519,570,462,462,519,462,471,480,462,471,462,471,462,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114,779,114,178,0,0,114,132,114,240,114,178,114,132,132,114,132,114,178,114,222,33,33,84,0,0,33,84,33,51,33,42,33,42,51,33,42,33,42,33,218,30,30,87,0,0,30,87,30,48,30,39,30,39,48,30,39,30,39,30,114,30,30,82,0,0,30,82,30,48,30,39,30,39,48,30,39,30,39,30,110,29,29,84,0,0,29,84,29,47,29,38,29,38,47,29,38,29,38,29,110,28,28,87,0,0,28,87,28,46,28,37,28,37,46,28,37,28,37,28,460,28,28,82,0,0,28,82,28,46,28,37,28,37,46,28,37,28,37,28,489,498,489,507,489,516,0,0,489,516,597,489,507,489,489,498,498,489,498,489,492,501,492,510,492,519,0,0,492,519,600,492,510,492,492,501,501,492,501,492,124,151,124,768,124,133,0,0,124,151,124,232,160,124,133,124,133,124,124,133,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,84,257,57,57,84,0,0,57,66,57,75,75,57,57,66,66,57,66,57,60,87,230,60,60,87,0,0,60,69,60,78,78,60,60,69,69,60,69,60,56,82,149,56,56,82,0,0,56,65,56,74,74,56,56,65,65,56,65,56,57,84,122,57,57,84,0,0,57,66,57,75,75,57,57,66,66,57,66,57,55,87,122,55,55,87,0,0,55,64,55,73,73,55,55,64,64,55,64,55,55,82,124,55,55,82,0,0,55,64,55,73,73,55,55,64,64,55,64,55]
def codeOf (u : Fin 4) (j k : Fin 10) (b : Bool) : Nat :=
  values[(u.val*100+j.val*10+k.val)*2+(if b then 1 else 0)]!

def hit (n offset : Nat) (v : Variable) : Bool := sample (coll n) (phase n offset) v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem observations : ∀ (u : Fin 4) (j k : Fin 10) (b : Bool),
    j.val ≠ u.val → k.val ≠ u.val →
    let n := codeOf u j k b
    hit n 1 (axis u) = true ∧ hit n 1 (coord j) = false ∧
    hit n 3 (axis u) = true ∧ hit n 3 (coord j) = true ∧
    hit n 9 (axis u) = true ∧ hit n 9 (coord k) = b := by decide +kernel

theorem privateSample (c : Collision) (t : Fin 3) {Q : LinClause Variable}
    (mem : Q ∈ Formula) (bad : ¬ LinClauseSat (sample c t) Q) : Q = c.clause := by
  obtain ⟨⟨i,j,h,ord⟩, rfl⟩ := clause_key mem
  obtain ⟨hi,hj⟩ := (falsifies_pair_iff i j (bits h) _).mp bad
  let w := sampleHole c.left c.right c.hole t
  have pi : w i = h := bits_injective (funext hi)
  have pj : w j = h := bits_injective (funext hj)
  obtain ⟨p0,p1,unique⟩ := sample_hole_facts c.left c.right c.hole t c.ordered
  obtain ⟨rfl,rfl⟩ := (unique i j ord).mp (pi.trans pj.symm)
  have he : c.hole = h := p0.symm.trans pi
  change linOfClause (pairClause c.left c.right (bits h)) = linOfClause (pairClause c.left c.right (bits c.hole))
  rw [← he]

theorem sourceOn {p : List (LinClause Variable)} {Q : LinClause Variable}
    (d : IsLinDerivation Formula p) (inside : Q ∈ p) (c : Collision) (t : Fin 3)
    (miss : ¬ LinClauseSat (sample c t) Q) : c.clause ∈ p := by
  obtain ⟨A,hA,hF,hbad⟩ := falseAncestor d _ _ inside miss
  exact privateSample c t hF hbad ▸ hA

theorem commonVariation (u : Fin 4) (j k : Fin 10) (b : Bool)
    (hj : j.val ≠ u.val) (hk : k.val ≠ u.val)
    {p q : List (LinClause Variable)} (dp : IsLinDerivation Formula p)
    (dq : IsLinDerivation Formula q) {A B : LinClause Variable} (hp : A ∈ p) (hq : B ∈ q)
    (leftMiss : ∀ a : Assignment, a (axis u) = true → a (coord j) = false → ¬LinClauseSat a A)
    (rightMiss : ∀ a : Assignment, a (axis u) = true → a (coord j) = true → ¬LinClauseSat a B) :
    ∃ (c : Collision) (t : Fin 3), c.clause ∈ p ∧ c.clause ∈ q ∧
      sample c t (axis u) = true ∧ sample c t (coord k) = b := by
  let n := codeOf u j k b
  obtain ⟨ua,ja,ub,jb,uc,kc⟩ := observations u j k b hj hk
  exact ⟨coll n, phase n 9,
    sourceOn dp hp _ _ (leftMiss _ ua ja), sourceOn dq hq _ _ (rightMiss _ ub jb), uc,kc⟩

end PEqualNP.Outside.L_pcx_133.SharedAxis
