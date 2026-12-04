import PEqualNP.Defs

namespace CornerPrice

-- A route selects a physical leaf occurrence. A positive raw input receives
-- its own label; negative and composite-tap leaves may all use none.
structure Partition (A B T : Type) (n : Nat) where
  label : T → Option (Fin n)
  route : A → B → T
  rect : ∀ p u q v, route p u = route q v → route p v = route p u

variable {A B T : Type} {n : Nat} [Fintype T] [DecidableEq T]
def part (P : Partition A B T n) (i : Fin n) :=
  Finset.univ.filter (fun t => P.label t = some i)

def Crossed (P : Partition A B T n) (i j : Fin n) :=
  ∃ (p p₁ p₂ : A) (q q₁ q₂ : B),
    P.label (P.route p q₁) = some i ∧ P.label (P.route p₁ q) = some i ∧
    P.label (P.route p q₂) = some j ∧ P.label (P.route p₂ q) = some j

theorem repeated (P : Partition A B T n) {i j : Fin n} (different : i ≠ j)
    (h : Crossed P i j) : 2 ≤ (part P i).card ∨ 2 ≤ (part P j).card := by
  by_contra! small
  obtain ⟨p, p₁, p₂, q, q₁, q₂, u, v, w, z⟩ := h
  have self {k : Fin n} {a b : T} (size : (part P k).card < 2)
      (ha : P.label a = some k) (hb : P.label b = some k) : a = b := by
    apply Finset.card_le_one.mp (by omega : (part P k).card ≤ 1)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have eq₁ := P.rect _ _ _ _ (self small.1 u v)
  have eq₂ := P.rect _ _ _ _ (self small.2 w z)
  rw [← eq₁] at u
  rw [← eq₂] at w
  exact different (Option.some.inj (u.symm.trans w))

theorem leaves (P : Partition A B T n) {m : Nat}
    (used : ∀ i, ∃ t, P.label t = some i)
    (edge : Fin n → Fin n → Prop)
    (crossing : ∀ i j, edge i j → i ≠ j ∧ Crossed P i j)
    (cover : ∀ S : Finset (Fin n), (∀ i j, edge i j → i ∈ S ∨ j ∈ S) → m ≤ S.card) :
    n + m ≤ (Finset.univ.filter (fun t => (P.label t).isSome)).card := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => 2 ≤ (part P i).card)
  have floor := cover S (by
    intro i j h
    obtain ⟨neq, pair⟩ := crossing i j h
    rcases repeated P neq pair with a|b
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b⟩))
  have resource (i : Fin n) : 1 + (if i ∈ S then 1 else 0) ≤ (part P i).card := by
    by_cases h : i ∈ S
    · have h' := (Finset.mem_filter.mp h).2
      simpa [h] using h'
    · obtain ⟨t, ht⟩ := used i
      have positive : 0 < (part P i).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      simp only [h, if_false, Nat.add_zero]
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => resource i)
  have count : (∑ i : Fin n, if i ∈ S then 1 else 0 : Nat) = S.card := by simp
  have ones : (∑ _i : Fin n, (1 : Nat)) = n := by simp
  rw [Finset.sum_add_distrib, ones, count] at total
  have disjoint : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (part P) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro t hi hj
    exact ne (Option.some.inj (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2))
  have subs : Finset.univ.biUnion (part P) ⊆
      (Finset.univ.filter (fun t => (P.label t).isSome)) := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hi).2]⟩
  have card := Finset.card_le_card subs
  rw [Finset.card_biUnion disjoint] at card
  exact (Nat.add_le_add_left floor n).trans (total.trans card)
end CornerPrice
