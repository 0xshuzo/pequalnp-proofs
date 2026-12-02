import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_133.GraphCover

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem profile : ∀ m : Mask, triangleFree m = true →
    (edgeSet m).card ≤ 6 ∧
    (5 ≤ (edgeSet m).card → (transversal m).card ≤ 1) ∧
    ((edgeSet m).card = 4 → 4 ≤ (transversal m).card →
      ∃ v : Fin 5, edgeSet m = star v ∧ transversal m = star v) := by
  decide +kernel

theorem three_masks (a b c : Mask)
    (fa : triangleFree a = true) (fb : triangleFree b = true) (fc : triangleFree c = true)
    (ab : edgeSet b ⊆ transversal a) (ac : edgeSet c ⊆ transversal a)
    (ba : edgeSet a ⊆ transversal b) (bc : edgeSet c ⊆ transversal b)
    (ca : edgeSet a ⊆ transversal c) (cb : edgeSet b ⊆ transversal c) :
    (edgeSet a).card + (edgeSet b).card + (edgeSet c).card ≤ 12 ∧
    ((edgeSet a).card + (edgeSet b).card + (edgeSet c).card = 12 →
      ∃ v : Fin 5, edgeSet a = star v ∧ edgeSet b = star v ∧ edgeSet c = star v) := by
  obtain ⟨a6, ah, astar⟩ := profile a fa
  obtain ⟨b6, bh, _⟩ := profile b fb
  obtain ⟨c6, ch, _⟩ := profile c fc
  have h1 := Finset.card_le_card ab
  have h2 := Finset.card_le_card ac
  have h3 := Finset.card_le_card ba
  have h4 := Finset.card_le_card bc
  have h5 := Finset.card_le_card ca
  have h6 := Finset.card_le_card cb
  by_cases bigA : 5 ≤ (edgeSet a).card
  · have := ah bigA
    constructor
    · omega
    · intro eq; exfalso; omega
  by_cases bigB : 5 ≤ (edgeSet b).card
  · have := bh bigB
    constructor
    · omega
    · intro eq; exfalso; omega
  by_cases bigC : 5 ≤ (edgeSet c).card
  · have := ch bigC
    constructor
    · omega
    · intro eq; exfalso; omega
  constructor
  · omega
  intro total
  have a4 : (edgeSet a).card = 4 := by omega
  have b4 : (edgeSet b).card = 4 := by omega
  have c4 : (edgeSet c).card = 4 := by omega
  obtain ⟨v, av, hit⟩ := astar a4 (by omega)
  rw [← av] at hit
  rw [hit] at ab ac
  exact ⟨v, av, (Finset.eq_of_subset_of_card_le ab (by omega)).trans av,
    (Finset.eq_of_subset_of_card_le ac (by omega)).trans av⟩

def atHole (n : Nat) (p : Fin 5) : Fin 4 := ⟨(n / (4 ^ p.val)) % 4, Nat.mod_lt _ (by decide)⟩
def fiber (w : Fin 5 → Fin 4) : Bool :=
  (w 0).val ^^^ (w 1).val ^^^ (w 2).val ^^^ (w 3).val ^^^ (w 4).val == 0
def bad (w : Fin 5 → Fin 4) (e : Edge) : Bool := w (left e) == w (right e)
def zeroBoard (e : Edge) : Fin 5 → Fin 4 := atHole (![912,900,804,228,897,801,225,777,201,57] e)
def triangle (t : Fin 10) : Mask := ![19,37,73,134,266,524,176,336,608,896] t
def triBoard (h : Fin 3) (t : Fin 10) : Fin 5 → Fin 4 := atHole ((![![917,869,485,857,473,377,854,470,374,350],![874,922,730,934,742,694,937,745,697,685],![639,735,927,759,951,999,765,957,1005,1017]] h) t)
def pairBoard (h k : Fin 3) (e f : Edge) (p : Fin 5) : Fin 4 :=
  if p = left e ∨ p = right e then h.succ else if p = left f ∨ p = right f then k.succ else 0

theorem zeroWitness : ∀ e : Edge, fiber (zeroBoard e) = true ∧
    ∀ d : Edge, bad (zeroBoard e) d = true → d = e ∧ zeroBoard e (left d) = 0 := by
  decide +kernel
theorem triWitness : ∀ (h : Fin 3) (t : Fin 10), fiber (triBoard h t) = true ∧
    ∀ d : Edge, bad (triBoard h t) d = true →
      d ∈ edgeSet (triangle t) ∧ triBoard h t (left d) = h.succ := by
  decide +kernel
theorem pairWitness : ∀ (h k : Fin 3) (e f : Edge), h ≠ k → touching e f = false →
    fiber (pairBoard h k e f) = true ∧ ∀ d : Edge, bad (pairBoard h k e f) d = true →
    (d = e ∧ pairBoard h k e f (left d) = h.succ) ∨
    (d = f ∧ pairBoard h k e f (left d) = k.succ) := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem triDetect : ∀ m : Mask, triangleFree m = false →
    ∃ t : Fin 10, edgeSet (triangle t) ⊆ edgeSet m := by decide +kernel

def Covers (m : Fin 4 → Mask) : Prop := ∀ w : Fin 5 → Fin 4, fiber w = true →
  ∃ d : Edge, bad w d = true ∧ d ∉ edgeSet (m (w (left d)))

theorem omitZero {m : Fin 4 → Mask} (cover : Covers m) : edgeSet (m 0) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨d, hd, present⟩ := cover _ (zeroWitness e).1
  obtain ⟨ed, h0⟩ := (zeroWitness e).2 d hd
  rw [h0, ed] at present
  exact present he

theorem omitTriangle {m : Fin 4 → Mask} (cover : Covers m) (h : Fin 3) :
    triangleFree (m h.succ) = true := by
  cases ht : triangleFree (m h.succ) with
  | true => rfl
  | false =>
    obtain ⟨t, sub⟩ := triDetect _ ht
    obtain ⟨d, hd, present⟩ := cover _ (triWitness h t).1
    obtain ⟨dt, hk⟩ := (triWitness h t).2 d hd
    rw [hk] at present
    exact (present (sub dt)).elim

theorem omitCross {m : Fin 4 → Mask} (cover : Covers m) (h k : Fin 3) (ne : h ≠ k) :
    edgeSet (m h.succ) ⊆ transversal (m k.succ) := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro f hf
  cases ht : touching e f with
  | true => rfl
  | false =>
    obtain ⟨d, hd, present⟩ := cover _ (pairWitness h k e f ne ht).1
    rcases (pairWitness h k e f ne ht).2 d hd with ⟨ed, hk⟩ | ⟨fd, hk⟩
    · rw [hk, ed] at present
      exact (present he).elim
    · rw [hk, fd] at present
      exact (present hf).elim

def retained (m : Fin 4 → Mask) : Nat :=
  40 - ((edgeSet (m 0)).card + (edgeSet (m 1)).card + (edgeSet (m 2)).card + (edgeSet (m 3)).card)

theorem minimum {m : Fin 4 → Mask} (c : Covers m) :
    28 ≤ retained m ∧ (retained m = 28 → ∃ v : Fin 5,
      edgeSet (m 0) = ∅ ∧ edgeSet (m 1) = star v ∧ edgeSet (m 2) = star v ∧
      edgeSet (m 3) = star v) := by
  have z := omitZero c
  have h := three_masks (m 1) (m 2) (m 3)
    (omitTriangle c 0) (omitTriangle c 1) (omitTriangle c 2)
    (omitCross c 1 0 (by decide)) (omitCross c 2 0 (by decide))
    (omitCross c 0 1 (by decide)) (omitCross c 2 1 (by decide))
    (omitCross c 0 2 (by decide)) (omitCross c 1 2 (by decide))
  obtain ⟨bound, classification⟩ := h
  simp only [retained, z, Finset.card_empty, Nat.zero_add]
  constructor
  · omega
  intro eq
  obtain ⟨v, a, b, d⟩ := classification (by omega)
  exact ⟨v, trivial, a, b, d⟩

def starMask (v : Fin 5) : Mask := ![15,113,402,676,840] v
def scheme (v : Fin 5) (h : Fin 4) : Mask := if h = 0 then 0 else starMask v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight : ∀ v : Fin 5, retained (scheme v) = 28 ∧
    ∀ w : Fin 5 → Fin 4, fiber w = true →
    ∃ d : Edge, bad w d = true ∧ d ∉ edgeSet (scheme v (w (left d))) := by
  decide +kernel
end PEqualNP.Outside.L_pcx_133.GraphCover
