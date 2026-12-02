import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.ParityShore
open Finset
open scoped BigOperators
abbrev P := Fin 25
abbrev Q := Fin 30
abbrev F := ZMod 2
abbrev Box := Finset P × Finset Q

def rows : Array ℕ := #[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def N : Matrix P Q F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def A {k : ℕ} (R : Fin k → Box) : Matrix P (Fin k) F := fun p t => if p ∈ (R t).1 then 1 else 0
def B {k : ℕ} (R : Fin k → Box) : Matrix (Fin k) Q F := fun t l => if l ∈ (R t).2 then 1 else 0
def cls (l : Q) : ℕ := l.val/5
def hole (l : Q) : Fin 5 := ⟨l.val % 5, Nat.mod_lt _ (by decide)⟩
def pivot (c : Fin 5) (l : Q) : Q := ⟨5*cls l+c.val, by unfold cls; omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem rowDot : ∀ i j : P, (∑ l, N i l * N j l) = if i=j then 0 else 1 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem colDot : ∀ i j : Q, (∑ p, N p i * N p j) =
    if i=j then 0 else if cls i=cls j then 1 else 0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rowDual (i j b : P) (h : i ≠ b) :
    (∑ l, N i l * (N j l + N b l)) = if i=j then 1 else 0 := by
  simp_rw [mul_add]
  rw [sum_add_distrib, rowDot, rowDot]
  rw [if_neg h]
  split_ifs <;> decide

theorem colDual (i j : Q) (c : Fin 5) (h : hole i ≠ c) :
    (∑ p, (N p j + N p (pivot c j)) * N p i) = if j=i then 1 else 0 := by
  have classTable : ∀ c : Fin 5, ∀ j : Q, cls (pivot c j) = cls j := by decide +kernel
  have holeTable : ∀ c : Fin 5, ∀ j : Q, hole (pivot c j) = c := by decide +kernel
  have he : pivot c j ≠ i := by
    intro eq
    exact h (eq ▸ holeTable c j)
  simp_rw [add_mul]
  rw [sum_add_distrib, colDot, colDot, if_neg he, classTable]
  by_cases e : j=i
  · have d : cls j=cls i := congrArg cls e
    simp only [if_pos e, if_pos d] <;> decide
  · by_cases d : cls j=cls i
    · simp only [if_neg e, if_pos d] <;> decide
    · simp only [if_neg e, if_neg d] <;> decide

private theorem dimFactor {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Matrix I J F) (Y : Matrix J K F) : (X*Y).rank ≤ Fintype.card J := by
  calc (X*Y).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
       _ = Module.finrank F (LinearMap.range X.mulVecLin) := rfl
       _ ≤ Module.finrank F (J → F) := LinearMap.finrank_range_le _
       _ = Fintype.card J := Module.finrank_pi F

theorem rowCapacity {k : ℕ} (R : Fin k → Box) (b : P) (S : Finset P)
    (avoids : b ∉ S) (clean : ∀ i ∈ S, ∀ l, (A R * B R) i l = N i l) : S.card ≤ k := by
  classical
  let X : Matrix S (Fin k) F := fun i t => A R i.val t
  let Y : Matrix Q S F := fun l j => N j.val l + N b l
  have eq : (X * B R) * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have entry (l : Q) : (X * B R) i l = N i.val l := clean i.val i.property l
    simp_rw [entry]
    change (∑ l, N i.val l * (N j.val l + N b l)) = _
    have hi : i.val ≠ b := fun he => avoids (he ▸ i.property)
    rw [rowDual _ _ _ hi]
    simp
  rw [Matrix.mul_assoc] at eq
  have dim := dimFactor X (B R * Y)
  rw [eq, Matrix.rank_one] at dim
  simpa using dim

theorem colCapacity {k : ℕ} (R : Fin k → Box) (c : Fin 5) (S : Finset Q)
    (avoids : ∀ l ∈ S, hole l ≠ c) (clean : ∀ l ∈ S, ∀ p, (A R * B R) p l = N p l) :
    S.card ≤ k := by
  classical
  let X : Matrix S P F := fun j p => N p j.val + N p (pivot c j.val)
  let Y : Matrix (Fin k) S F := fun t i => B R t i.val
  have eq : X * (A R * Y) = 1 := by
    ext j i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have entry (p : P) : (A R * Y) p i = N p i.val := clean i.val i.property p
    simp_rw [entry]
    change (∑ p, (N p j.val + N p (pivot c j.val)) * N p i.val) = _
    rw [colDual _ _ _ (avoids i.val i.property)]
    simp
  rw [← Matrix.mul_assoc] at eq
  have dim := dimFactor (X * A R) Y
  rw [eq, Matrix.rank_one] at dim
  simpa using dim

private theorem countAway {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (w : ℕ) (one : ∀ a, (∑ b : β, (if f a ≠ b then 1 else 0 : ℕ)) = w)
    (S : Finset α) :
    (∑ b : β, (S.filter fun a => f a ≠ b).card) = S.card * w := by
  classical
  calc (∑ b : β, (S.filter fun a => f a ≠ b).card)
      = ∑ b : β, ∑ a ∈ S, (if f a ≠ b then 1 else 0 : ℕ) := by
        simp only [card_filter]
    _ = ∑ a ∈ S, ∑ b : β, (if f a ≠ b then 1 else 0 : ℕ) := sum_comm
    _ = ∑ _a ∈ S, w := sum_congr rfl (fun a _ => one a)
    _ = S.card*w := by
      simp only [sum_const, nsmul_eq_mul]
      first | rfl | norm_cast | simp

private theorem singleRow : ∀ p : P, (∑ b : P, (if p ≠ b then 1 else 0 : ℕ)) = 24 := by decide +kernel
private theorem singleCol : ∀ c : Fin 5, (∑ b : Fin 5, (if c ≠ b then 1 else 0 : ℕ)) = 4 := by decide +kernel

theorem rowCount {k : ℕ} (R : Fin k → Box) (S : Finset P)
    (clean : ∀ p ∈ S, ∀ l, (A R * B R) p l = N p l) : 24 * S.card ≤ 25 * k := by
  classical
  have cap (b : P) : (S.filter fun p => p ≠ b).card ≤ k := by
    apply rowCapacity R b
    · simp
    · intro p hp l
      exact clean p (mem_filter.mp hp).1 l
  have counted := countAway (fun p : P => p) 24 singleRow S
  have le : (∑ b : P, (S.filter fun p => p ≠ b).card) ≤ ∑ _ : P, k :=
    sum_le_sum fun b _ => cap b
  rw [counted] at le
  simpa [Nat.mul_comm] using le

theorem colCount {k : ℕ} (R : Fin k → Box) (S : Finset Q)
    (clean : ∀ l ∈ S, ∀ p, (A R * B R) p l = N p l) : 4 * S.card ≤ 5 * k := by
  classical
  have cap (c : Fin 5) : (S.filter fun l => hole l ≠ c).card ≤ k := by
    apply colCapacity R c
    · intro l hl
      exact (mem_filter.mp hl).2
    · intro l hl p
      exact clean l (mem_filter.mp hl).1 p
  have counted := countAway hole 4 (fun l => singleCol (hole l)) S
  have le : (∑ c : Fin 5, (S.filter fun l => hole l ≠ c).card) ≤ ∑ _ : Fin 5, k :=
    sum_le_sum fun c _ => cap c
  rw [counted] at le
  simpa [Nat.mul_comm] using le

noncomputable def cleanRows {k : ℕ} (R : Fin k → Box) : Finset P := by
  classical
  exact univ.filter fun p => ∀ l, (A R * B R) p l = N p l
noncomputable def cleanCols {k : ℕ} (R : Fin k → Box) : Finset Q := by
  classical
  exact univ.filter fun l => ∀ p, (A R * B R) p l = N p l

theorem fifteen (R : Fin 15 → Box) :
    10 ≤ (univ \ cleanRows R).card ∧ 12 ≤ (univ \ cleanCols R).card := by
  classical
  have a := rowCount R (cleanRows R) (fun p hp => (mem_filter.mp hp).2)
  have b := colCount R (cleanCols R) (fun l hl => (mem_filter.mp hl).2)
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _)]
  simp only [card_univ, Fintype.card_fin]
  omega

theorem cellMultiplicity {k : ℕ} (R : Fin k → Box) (p : P) (l : Q) :
    (A R * B R) p l =
      (((univ.filter fun t => p ∈ (R t).1 ∧ l ∈ (R t).2).card : ℕ) : F) := by
  rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  by_cases a : p ∈ (R t).1 <;> by_cases b : l ∈ (R t).2 <;> simp [A,B,a,b]


def members {k : ℕ} (R : Fin k → Box) (p : P) (l : Q) : Finset (Fin k) :=
  univ.filter fun t => p ∈ (R t).1 ∧ l ∈ (R t).2

def Legal {k : ℕ} (R : Fin k → Box) : Prop :=
  ∀ t p, p ∈ (R t).1 → ∀ l, l ∈ (R t).2 → (rows[p.val]!).testBit l.val = false

def Full {k : ℕ} (R : Fin k → Box) : Prop :=
  ∀ p : P, ∀ l : Q, (rows[p.val]!).testBit l.val = false → ∃ t, p ∈ (R t).1 ∧ l ∈ (R t).2

theorem positiveEven {k : ℕ} (R : Fin k → Box) (legal : Legal R) (full : Full R)
    (p : P) (l : Q) (bad : (A R * B R) p l ≠ N p l) :
    (rows[p.val]!).testBit l.val = false ∧ ∃ d : ℕ, 0 < d ∧ (members R p l).card = 2*d := by
  classical
  let n := (members R p l).card
  have cast : (A R * B R) p l = (n : F) := cellMultiplicity R p l
  have zero : (rows[p.val]!).testBit l.val = false := by
    cases h : (rows[p.val]!).testBit l.val with
    | false => rfl
    | true =>
      by_cases z : n = 0
      · exact (bad (by rw [cast, z]; simp [N,h])).elim
      · obtain ⟨t, ht⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
        obtain ⟨hp, hl⟩ := (mem_filter.mp ht).2
        have contra := legal t p hp l hl
        simp [h] at contra
  obtain ⟨t, hp, hl⟩ := full p l zero
  have pos : 0 < n := card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hp, hl⟩⟩
  have one : (n : F) ≠ 1 := by simpa [cast, N, zero] using bad
  have even : n % 2 = 0 := by
    by_contra hn
    have hh : n = 2*(n/2)+1 := by omega
    have double : (2 : F) = 0 := by decide
    have cc : (n : F) = 2*((n/2 : ℕ) : F)+1 := calc
      (n : F) = ((2*(n/2)+1 : ℕ) : F) := congrArg (fun m : ℕ => (m : F)) hh
      _ = _ := by push_cast <;> rfl
    exact one (by simpa [double] using cc)
  refine ⟨zero, n/2, by omega, ?_⟩
  change n = 2*(n/2)
  omega

attribute [local instance] Classical.propDecidable

theorem evenOverlapShores (R : Fin 15 → Box) (legal : Legal R) (full : Full R) :
    10 ≤ (univ.filter fun p : P => ∃ l : Q, ∃ d : ℕ, 0 < d ∧ (members R p l).card = 2*d).card ∧
    12 ≤ (univ.filter fun l : Q => ∃ p : P, ∃ d : ℕ, 0 < d ∧ (members R p l).card = 2*d).card := by
  classical
  constructor
  · apply (fifteen R).1.trans
    apply card_le_card
    intro p hp
    have h : ¬∀ l, (A R * B R) p l = N p l :=
      fun he => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
    push_neg at h
    obtain ⟨l, bad⟩ := h
    exact mem_filter.mpr ⟨mem_univ _, l, (positiveEven R legal full p l bad).2⟩
  · apply (fifteen R).2.trans
    apply card_le_card
    intro l hl
    have h : ¬∀ p, (A R * B R) p l = N p l :=
      fun he => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
    push_neg at h
    obtain ⟨p, bad⟩ := h
    exact mem_filter.mpr ⟨mem_univ _, p, (positiveEven R legal full p l bad).2⟩

end PEqualNP.Outside.L_meta_10025.ParityShore
