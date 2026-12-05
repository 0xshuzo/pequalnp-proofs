import PEqualNP.Defs

namespace Lines9740
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev P := Fin 20
abbrev Q := Fin 21
abbrev F := Fin 100
abbrev X := Q → Bool
abbrev Signal := X → Bool
def row : F → P := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19]
def col : F → Q := ![1, 2, 5, 15, 17, 2, 3, 6, 16, 18, 3, 4, 7, 17, 19, 4, 5, 8, 18, 20, 0, 5, 6, 9, 19, 1, 6, 7, 10, 20, 0, 2, 7, 8, 11, 1, 3, 8, 9, 12, 2, 4, 9, 10, 13, 3, 5, 10, 11, 14, 4, 6, 11, 12, 15, 5, 7, 12, 13, 16, 6, 8, 13, 14, 17, 7, 9, 14, 15, 18, 8, 10, 15, 16, 19, 9, 11, 16, 17, 20, 0, 10, 12, 17, 18, 1, 11, 13, 18, 19, 2, 12, 14, 19, 20, 0, 3, 13, 15, 20]
def ng : P → Nat := ![163878, 327756, 655512, 1311024, 524897, 1049794, 2437, 4874, 9748, 19496, 38992, 77984, 155968, 311936, 623872, 1247744, 398337, 796674, 1593348, 1089545]

def has (p : P) (q : Q) := (ng p).testBit q.val
def out (p : P) : X := fun j => !(has p j)
def one (q : Q) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X,(∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : Q) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x
theorem flags : ∀ (i j : F),row i=row j → col i=col j → i=j := by decide +kernel
theorem edgeHere : ∀ i : F, has (row i) (col i)=true := by decide +kernel
theorem common : ∀ (p q : P) (a b : Q),has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q := by decide +kernel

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

open Finset
def neighbours (T : Finset P) : Finset Q := univ.filter (fun q=>∃ i∈T,has i q=true)
theorem degree : ∀ i : P, (univ.filter (fun q=>has i q=true)).card=5 := by decide +kernel
theorem cap : ∀ q : Q,(univ.filter (fun i=>has i q=true)).card≤5 := by decide +kernel
theorem oneSlope : ∀ d : Fin 6,4*d.val≤d.val.choose 2+10 := by decide +kernel
theorem strongSlope : ∀ k : Fin 20,2≤k.val →
    k.val.choose 2+10*(k.val+1)<20*k.val := by decide +kernel

theorem density (T : Finset P) : 20*T.card ≤ T.card.choose 2+10*(neighbours T).card := by
  classical
  let F (q : Q) := T.filter (fun i=>has i q=true)
  have pairSum := pair_count T (neighbours T) F (fun _ _=>filter_subset _ _) (by
    intro p hp q hq i hi j hj diff hqi hqj
    by_contra ne
    exact diff (common i j p q (mem_filter.mp hi).2 (mem_filter.mp hqi).2
      (mem_filter.mp hj).2 (mem_filter.mp hqj).2 ne))
  have capF (q : Q) : (F q).card≤5 := by
    apply le_trans _ (cap q)
    apply card_le_card
    exact fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have measured (i : P) (hi : i∈T) :
      ((neighbours T).filter (fun q=>has i q=true)).card=5 := by
    have eq : (neighbours T).filter (fun q=>has i q=true)=univ.filter (fun q=>has i q=true) := by
      ext q
      simp only [neighbours,mem_filter,mem_univ,true_and]
      exact ⟨fun z=>z.2,fun z=>⟨⟨i,hi,z⟩,z⟩⟩
    rw [eq,degree]
  have total : (∑ q∈neighbours T,(F q).card) = 5*T.card := by
    calc
      _ = ∑ q∈neighbours T,∑ i∈T, (if has i q=true then 1 else 0 : Nat) := by simp only [F,card_filter]
      _ = ∑ i∈T,((neighbours T).filter (fun q=>has i q=true)).card := by rw [sum_comm];simp only [card_filter]
      _ = ∑ _i∈T,5 := sum_congr rfl measured
      _ = _ := by simp [Nat.mul_comm]
  have slopes : ∑ q∈neighbours T,4*(F q).card ≤ ∑ q∈neighbours T,((F q).card.choose 2+10) :=
    sum_le_sum (fun q _=>oneSlope ⟨(F q).card,Nat.lt_succ_of_le (capF q)⟩)
  simp only [←Finset.mul_sum,total,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at slopes
  omega

theorem robust (T : Finset P) (live : 0<T.card) (proper : T.card<20) :
    T.card+2≤(neighbours T).card := by
  classical
  by_cases small : T.card=1
  · obtain ⟨i,hi⟩ := card_pos.mp live
    have sub : univ.filter (fun q=>has i q=true) ⊆ neighbours T := by
      exact fun q h=>mem_filter.mpr ⟨mem_univ _,i,hi,(mem_filter.mp h).2⟩
    have le := card_le_card sub
    rw [degree] at le
    omega
  have lo : 2≤T.card := by omega
  have s := strongSlope (⟨T.card,proper⟩ : Fin 20) lo
  change T.card.choose 2+10*(T.card+1)<20*T.card at s
  have h := density T
  omega

theorem cover21 (T : Finset P) (X : Finset Q) (cover : neighbours T⊆X)
    (ports : 20-T.card+X.card≤21) : T.card=0 ∨ (T.card=20 ∧ X.card=21) := by
  have upper : T.card≤20 := Finset.card_le_univ _
  have upperX : X.card≤21 := Finset.card_le_univ _
  have subsetH := card_le_card cover
  rcases Nat.eq_zero_or_pos T.card with emptyT|positive
  · exact Or.inl emptyT
  by_cases full : T.card=20
  · have bound := density T
    rw [full] at bound
    norm_num [Nat.choose] at bound
    exact Or.inr ⟨full,by omega⟩
  have h := robust T positive (by omega)
  omega
end Lines9740
