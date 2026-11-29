import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397
open Finset

theorem sumPairs {α : Type*} [DecidableEq α] (S : Finset α) (v : α → ℕ) (k : ℕ)
    (two : 2 ≤ S.card) (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i + v j ≤ k) :
    2 * (∑ i ∈ S, v i) ≤ S.card * k := by
  classical
  have total {T : Finset α} (h : ∀ i∈T, 2*v i ≤ k) :
      2*(∑ i∈T, v i) ≤ T.card*k := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum h : (∑ i∈T, 2*v i) ≤ ∑ _i∈T, k)
  by_cases low : ∀ i∈S, 2*v i ≤ k
  · exact total low
  push_neg at low
  obtain ⟨i,hi,large⟩ := low
  have ecard := Finset.card_erase_of_mem hi
  have ne : (S.erase i).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj⟩ := ne
  obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
  have pay := pair i hi j js ji.symm
  have rem := total (T:=(S.erase i).erase j) (by
    intro x hx
    have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
    have h := pair x hx'.2 i hi hx'.1
    omega)
  have s1 := Finset.sum_erase_add S v hi
  have s2 := Finset.sum_erase_add (S.erase i) v hj
  have c2 := Finset.card_erase_of_mem hj
  have eq : S.card = ((S.erase i).erase j).card + 2 := by omega
  rw [eq, Nat.add_mul]
  omega

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def NoSquare (E : Finset (α × β)) : Prop :=
  ∀ p q l k, p ≠ q → l ≠ k → ¬ ((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E)

theorem squareFreeDensity (A : Finset α) (B : Finset β) (F : Finset (α × β))
    (inBox : F ⊆ A ×ˢ B) (sq : NoSquare F) (two : 2 ≤ A.card) :
    2*F.card ≤ A.card*(B.card+1) := by
  classical
  let row (i : α) := (F.filter fun e => e.1=i).image Prod.snd
  have mem (i : α) (j : β) : j∈row i ↔ (i,j)∈F := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hf,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨fab,eq⟩ := Finset.mem_filter.mp hf
      change a=i at eq
      simpa [eq] using fab
    · intro h
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have rs (i : α) : row i ⊆ B := fun j hj =>
    (Finset.mem_product.mp (inBox ((mem i j).mp hj))).2
  have cards (i : α) : (row i).card = (F.filter fun e => e.1=i).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf eq
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) eq
  have hs : F.card = ∑ i∈A, (row i).card := by
    simp_rw [cards]
    exact Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (fun e he => (Finset.mem_product.mp (inBox he)).1)
  rw [hs]
  apply sumPairs A _ _ two
  intro i _ j _ ij
  have hint : ((row i) ∩ (row j)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ia,ja⟩ := Finset.mem_inter.mp ha
    obtain ⟨ib,jb⟩ := Finset.mem_inter.mp hb
    exact sq i j a b ij ne ⟨(mem i a).mp ia,(mem i b).mp ib,(mem j a).mp ja,(mem j b).mp jb⟩
  have un : (row i ∪ row j) ⊆ B := Finset.union_subset (rs i) (rs j)
  have u := Finset.card_le_card un
  have iden := Finset.card_union_add_card_inter (row i) (row j)
  omega

theorem rowCoverWithHoles (A : Finset α) (B : Finset β) (F : Finset (α × β))
    (inBox : F ⊆ A ×ˢ B) (sq : NoSquare F) (small : A.card ≤ B.card) :
    F.card + A.card ≤ A.card + B.card + ((A ×ˢ B) \ F).card := by
  classical
  have span := Finset.card_sdiff_add_card_eq_card inBox
  rw [Finset.card_product] at span
  by_cases h : 2 ≤ A.card
  · have count := squareFreeDensity A B F inBox sq h
    rw [Nat.mul_add, Nat.mul_one] at count
    omega
  · have le := Finset.card_le_card inBox
    rw [Finset.card_product] at le
    have k : A.card ≤ 1 := by omega
    have price : A.card*B.card ≤ B.card := by
      simpa using Nat.mul_le_mul_right B.card k
    omega

theorem minCoverWithHoles (A : Finset α) (B : Finset β) (F : Finset (α × β))
    (sub : F ⊆ A ×ˢ B) (sq : NoSquare F) :
    F.card + min A.card B.card ≤ A.card+B.card + ((A ×ˢ B) \ F).card := by
  classical
  by_cases le : A.card ≤ B.card
  · simpa [Nat.min_eq_left le] using rowCoverWithHoles A B F sub sq le
  have bl : B.card ≤ A.card := by omega
  let Q := F.image Prod.swap
  have sw (b : β) (a : α) : (b,a)∈Q ↔ (a,b)∈F := by
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,mem,eq⟩ := Finset.mem_image.mp h
      have hxy : (x,y)=(a,b) := by simpa using congrArg Prod.swap eq
      exact hxy ▸ mem
    · intro h
      exact Finset.mem_image.mpr ⟨(a,b),h,rfl⟩
  have qs : Q ⊆ B ×ˢ A := by
    rintro ⟨b,a⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (sub ((sw b a).mp h))
    exact Finset.mem_product.mpr ⟨hb,ha⟩
  have qsq : NoSquare Q := by
    rintro l k p q lk pq ⟨a,b,c,d⟩
    exact sq p q l k pq lk ⟨(sw _ _).mp a,(sw _ _).mp c,(sw _ _).mp b,(sw _ _).mp d⟩
  have eq : Q.card=F.card := Finset.card_image_of_injective _ Prod.swap_injective
  have bill := rowCoverWithHoles B A Q qs qsq bl
  have left := Finset.card_sdiff_add_card_eq_card sub
  have right := Finset.card_sdiff_add_card_eq_card qs
  rw [Finset.card_product] at left right
  rw [Nat.mul_comm B.card A.card] at right
  rw [Nat.min_eq_right bl]
  omega

theorem rectangleCover {ι : Type*} [Fintype ι] (A : ι → Finset α) (B : ι → Finset β)
    (F : ι → Finset (α × β)) (E : Finset (α × β)) (sq : NoSquare E)
    (sub : ∀ i, F i ⊆ E) (box : ∀ i, F i ⊆ A i ×ˢ B i)
    (covers : ∀ e∈E, ∃ i, e∈F i) :
    ∃ U : Finset α, ∃ V : Finset β, (∀ e∈E, e.1∈U ∨ e.2∈V) ∧
      E.card + U.card + V.card +
        ((∑ i, (F i).card) - E.card) +
        ((∑ i, min (A i).card (B i).card) - (U.card+V.card)) ≤
        ∑ i, ((A i).card + (B i).card + ((A i ×ˢ B i) \ F i).card) := by
  classical
  let lhs (i : ι) := if (A i).card≤(B i).card then A i else ∅
  let rhs (i : ι) := if (A i).card≤(B i).card then ∅ else B i
  let U := Finset.univ.biUnion lhs
  let V := Finset.univ.biUnion rhs
  have cost (i : ι) : (lhs i).card + (rhs i).card = min (A i).card (B i).card := by
    by_cases z : (A i).card≤(B i).card
    · simp [lhs,rhs,z,Nat.min_eq_left z]
    · simp [lhs,rhs,z,Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge z))]
  have portion (i : ι) : NoSquare (F i) :=
    fun p q l k pq lk ⟨a,b,c,d⟩ => sq p q l k pq lk ⟨sub i a,sub i b,sub i c,sub i d⟩
  refine ⟨U,V,?_,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := covers e he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (box i hi)
    by_cases z : (A i).card≤(B i).card
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simpa [lhs,z] using ha⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simpa [rhs,z] using hb⟩)
  · have u : U.card ≤ ∑ i, (lhs i).card := Finset.card_biUnion_le
    have v : V.card ≤ ∑ i, (rhs i).card := Finset.card_biUnion_le
    have sides : U.card + V.card ≤ ∑ i, min (A i).card (B i).card := by
      simp_rw [←cost]
      rw [Finset.sum_add_distrib]
      omega
    have union : E ⊆ Finset.univ.biUnion F := by
      intro e he
      obtain ⟨i,hi⟩ := covers e he
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
    have edges : E.card ≤ ∑ i, (F i).card := (Finset.card_le_card union).trans Finset.card_biUnion_le
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => minCoverWithHoles (A i) (B i) (F i) (box i) (portion i))
    rw [Finset.sum_add_distrib] at total
    omega

theorem exactGoodRectangles {ι : Type*} [Fintype ι] (A : ι → Finset α) (B : ι → Finset β)
    (E : Finset (α × β)) (sq : NoSquare E) (inside : ∀ i, ∀ a∈A i, ∀ b∈B i, (a,b)∈E)
    (covers : ∀ e∈E, ∃ i, e.1∈A i ∧ e.2∈B i) :
    ∃ U : Finset α, ∃ V : Finset β, (∀ e∈E, e.1∈U ∨ e.2∈V) ∧
      E.card + U.card + V.card ≤ ∑ i, ((A i).card+(B i).card) := by
  classical
  let F (i : ι) := A i ×ˢ B i
  obtain ⟨U,V,cv,pay⟩ := rectangleCover A B F E sq (fun i ⟨a,b⟩ he => inside i a (Finset.mem_product.mp he).1 b (Finset.mem_product.mp he).2)
    (fun _ => Finset.Subset.rfl) (fun e he => by
      obtain ⟨i,hi⟩ := covers e he
      exact ⟨i,Finset.mem_product.mpr hi⟩)
  have h : ∀ i, (A i ×ˢ B i) \ F i = ∅ := fun i => by simp [F]
  simp only [h,Finset.card_empty,Nat.add_zero] at pay
  exact ⟨U,V,cv,by omega⟩

end PEqualNP.Outside.L_meta_18397
