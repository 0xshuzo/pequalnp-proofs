import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115688.FiberCounts

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem pair_count (P : Finset α) (L : Finset β) (F : β → Finset α)
    (sub : ∀ l ∈ L, F l ⊆ P)
    (uniq : ∀ l ∈ L, ∀ k ∈ L, ∀ a ∈ F l, ∀ b ∈ F l,
      a ≠ b → a ∈ F k → b ∈ F k → l = k) :
    (∑ l ∈ L, (F l).card.choose 2) ≤ P.card.choose 2 := by
  classical
  let pairs (l : β) := (F l).powersetCard 2
  have disj : (L : Set β).PairwiseDisjoint pairs := by
    intro l hl k hk hne
    apply Finset.disjoint_left.mpr
    intro s hsl hsk
    obtain ⟨hlsub,hs⟩ := Finset.mem_powersetCard.mp hsl
    have hksub := (Finset.mem_powersetCard.mp hsk).1
    obtain ⟨a,b,hab,hsab⟩ := Finset.card_eq_two.mp hs
    have ha : a ∈ s := by rw [hsab]; simp
    have hb : b ∈ s := by rw [hsab]; simp
    exact hne (uniq l hl k hk a (hlsub ha) b (hlsub hb) hab (hksub ha) (hksub hb))
  have small : L.biUnion pairs ⊆ P.powersetCard 2 := by
    intro s hs
    obtain ⟨l,hl,hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hs
    exact Finset.mem_powersetCard.mpr ⟨hs.trans (sub l hl),hcard⟩
  have h := Finset.card_le_card small
  rw [Finset.card_biUnion disj] at h
  simpa only [pairs, Finset.card_powersetCard] using h

theorem prices : ∀ r : Fin 6, r.val ≤ r.val.choose 2 + 1 ∧
    3*r.val ≤ r.val.choose 2 + 6 := by decide +kernel

theorem fiber_inequalities (P : Finset α) (Q L : Finset β)
    (R : α → β → Prop) [DecidableRel R]
    (hQ : Q ⊆ L) (size : L.card = 21)
    (degree : ∀ p ∈ P, (L.filter (R p)).card = 5)
    (cap : ∀ l ∈ L, (P.filter (fun p => R p l)).card ≤ 5)
    (uniq : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∀ l ∈ L, ∀ k ∈ L,
      R a l → R b l → R a k → R b k → l = k) :
    let E := ((P ×ˢ Q).filter (fun e => R e.1 e.2)).card
    5*(P.card+Q.card) ≤ E+105 ∧
      15*P.card ≤ 2*E + P.card*(P.card-1)/2 + 6*(21-Q.card) + Q.card := by
  classical
  let F (l : β) := P.filter (fun p => R p l)
  let d (l : β) := (F l).card
  have hf (p : α) (l : β) : p ∈ F l ↔ p ∈ P ∧ R p l := Finset.mem_filter
  have hd : ∀ l ∈ L, d l ≤ 5 := cap
  have pairBound := pair_count P L F (fun _ _ => Finset.filter_subset _ _) (by
    intro l hl k hk a ha b hb hab hak hbk
    exact uniq a ((hf a l).mp ha).1 b ((hf b l).mp hb).1 hab l hl k hk
      ((hf a l).mp ha).2 ((hf b l).mp hb).2 ((hf a k).mp hak).2 ((hf b k).mp hbk).2)
  change (∑ l ∈ L, (d l).choose 2) ≤ P.card.choose 2 at pairBound
  rw [Nat.choose_two_right P.card] at pairBound
  have rect (S : Finset β) :
      ((P ×ˢ S).filter (fun e => R e.1 e.2)).card = ∑ l ∈ S, d l := by
    simp only [Finset.card_filter, Finset.sum_product, d, F]
    rw [Finset.sum_comm]
  have total : (∑ l ∈ L, d l) = 5*P.card := by
    calc
      _ = ∑ l ∈ L, ∑ p ∈ P, (if R p l then 1 else 0 : Nat) := by
        simp only [d,F,Finset.card_filter]
      _ = ∑ p ∈ P, (L.filter (R p)).card := by
        rw [Finset.sum_comm]
        simp only [Finset.card_filter]
      _ = ∑ _p ∈ P, 5 := Finset.sum_congr rfl degree
      _ = _ := by simp [Nat.mul_comm]
  let T := L \ Q
  have hT : T ⊆ L := Finset.sdiff_subset
  have nT : T.card = 21-Q.card := by rw [Finset.card_sdiff_of_subset hQ,size]
  have part (f : β → Nat) : (∑ l ∈ T, f l) + (∑ l ∈ Q, f l) = ∑ l ∈ L, f l :=
    Finset.sum_sdiff hQ
  have sumD := part d
  rw [total] at sumD
  have sumPair := part (fun l => (d l).choose 2)
  have tail : (∑ l ∈ T, d l) ≤ 5*T.card := by
    calc
      _ ≤ ∑ _l ∈ T, 5 := Finset.sum_le_sum (fun l hl => hd l (hT hl))
      _ = _ := by simp [Nat.mul_comm]
  have onQ : (∑ l ∈ Q, d l) ≤ ∑ l ∈ Q, ((d l).choose 2 + 1) :=
    Finset.sum_le_sum (fun l hl =>
    (prices (⟨d l, Nat.lt_succ_of_le (hd l (hQ hl))⟩ : Fin 6)).1)
  have onT : (∑ l ∈ T, 3 * d l) ≤ ∑ l ∈ T, ((d l).choose 2 + 6) :=
    Finset.sum_le_sum (fun l hl =>
    (prices (⟨d l, Nat.lt_succ_of_le (hd l (hT hl))⟩ : Fin 6)).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
    ← Finset.mul_sum] at onQ onT
  have nq := Finset.card_le_card hQ
  rw [size] at nq
  dsimp only
  rw [rect Q]
  omega

end PEqualNP.Outside.L_meta_115688.FiberCounts

namespace PEqualNP.Outside.L_meta_115688.FiberCounts.Physical

abbrev V := Fin 42

def rel (u v : V) : Prop :=
  u.val < 21 ∧ 21 ≤ v.val ∧ (v.val+21-u.val)%21 ∈ ([0,5,7,17,20] : List Nat)

def plane : SimpleGraph V := SimpleGraph.fromRel rel

instance planeDec : DecidableRel plane.Adj := by
  intro u v
  change Decidable (u ≠ v ∧ (rel u v ∨ rel v u))
  unfold rel
  infer_instance

def lines := (Finset.univ : Finset V).filter fun l => 21 ≤ l.val

theorem line_count : lines.card = 21 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem point_degree : ∀ a : V, a.val < 21 → (lines.filter (plane.Adj a)).card = 5 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem line_degree : ∀ l : V, ((Finset.univ : Finset V).filter (fun a => plane.Adj a l)).card = 5 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem common : ∀ a b : V, a ≠ b →
    (lines.filter (fun l => plane.Adj a l ∧ plane.Adj b l)).card ≤ 1 := by
  decide +kernel

end PEqualNP.Outside.L_meta_115688.FiberCounts.Physical

open PEqualNP.Outside.L_meta_115688.FiberCounts
open PEqualNP.Outside.L_meta_115688.FiberCounts.Physical

theorem PEqualNP.Outside.L_meta_115688 :
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
letI : ∀ R : Prop, Decidable R := Classical.propDecidable
∀ (P Q : Finset (Fin (42 : ℕ))), (∀ v ∈ P, (v : ℕ) < 21) → (∀ v ∈ Q, 21 ≤ (v : ℕ)) →
  let p := P.card
  let q := Q.card
  let E := ((P ×ˢ Q).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
  5 * (p + q) ≤ E + 105 ∧ 15 * p ≤ 2 * E + p * (p - 1) / 2 + 6 * (21 - q) + q := by
  dsimp only
  intro P Q hP hQ
  have within : Q ⊆ lines := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ l hl⟩
  have cap (l : V) (_hl : l ∈ lines) : (P.filter (fun a => plane.Adj a l)).card ≤ 5 := by
    rw [← line_degree l]
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  have single (a : V) (_ha : a ∈ P) (b : V) (_hb : b ∈ P) (hne : a ≠ b)
      (l : V) (hl : l ∈ lines) (k : V) (hk : k ∈ lines) (hal : plane.Adj a l)
      (hbl : plane.Adj b l) (hak : plane.Adj a k) (hbk : plane.Adj b k) : l = k := by
    exact Finset.card_le_one.mp (common a b hne) l (Finset.mem_filter.mpr ⟨hl,hal,hbl⟩)
      k (Finset.mem_filter.mpr ⟨hk,hak,hbk⟩)
  have prices := fiber_inequalities P Q lines plane.Adj within line_count
    (fun a ha => point_degree a (hP a ha)) cap single
  dsimp only at prices
  let G := SimpleGraph.fromRel fun (x y : Fin 42) =>
    x.val < 21 ∧ 21 ≤ y.val ∧ (y.val+21-x.val)%21 ∈ ([0,5,7,17,20] : List Nat)
  have same :
      @Finset.filter (V × V) (fun e => G.Adj e.1 e.2)
          (fun e => Classical.propDecidable _) (P ×ˢ Q) =
      (P ×ˢ Q).filter (fun e => plane.Adj e.1 e.2) := by
    ext z
    simp only [Finset.mem_filter] <;> rfl
  change 5*(P.card+Q.card) ≤ _ + 105 ∧ 15*P.card ≤ _
  rw [same]
  exact prices
