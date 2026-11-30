import PEqualNP.Defs
namespace Grant1796044508.FiftyFour
/-- When each private receiving gate must choose the same side on two
different maximal negatives, their two orientation strings must differ on
at least one additional site. The physical gate labels may be arbitrary. -/
theorem extraGate {A : Type*} [DecidableEq A] [Fintype A]
    (named : Finset A) (u v : A → Bool) (diff : u ≠ v)
    (fixed : ∀ g ∈ named, u g=v g) : named.card < Fintype.card A := by
  classical
  have left : ∃ g, g ∉ named := by
    by_contra! h
    exact diff (funext (fun g => fixed g (h g)))
  obtain ⟨g,ng⟩ := left
  have count := Finset.card_le_card (s := insert g named) (Finset.subset_univ _)
  simpa [Finset.card_insert_of_notMem ng,Nat.succ_le_iff] using count

/-- Distinct pools: ten canonical line receivers, their thirty point mergers,
three point mergers with the exceptional line active, and ten independent
line mergers avoiding that entire chart. -/
theorem threshold {A W : Type*} [Fintype A] [DecidableEq A] [DecidableEq W]
 (name : Finset A) (names : 10 ≤ name.card) (a b : A → Bool)
 (distinct : a ≠ b) (agrees : ∀ g ∈ name, a g=b g)
 (base exceptional collect allOr : Finset W) (b30 : 30 ≤ base.card)
 (s3 : 3 ≤ exceptional.card) (c10 : 10 ≤ collect.card)
 (bs : Disjoint base exceptional) (cs : Disjoint (base ∪ exceptional) collect)
 (sub : (base ∪ exceptional) ∪ collect ⊆ allOr) (n : Nat)
 (count : Fintype.card A + allOr.card ≤ n) : 54 ≤ n := by
  have pa := extraGate name a b distinct agrees
  have po := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint cs,Finset.card_union_of_disjoint bs] at po
  omega
end Grant1796044508.FiftyFour
