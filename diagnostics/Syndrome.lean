import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_754_aux

open Finset
open scoped Classical

private theorem partialPrice {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U K : Finset V)
    (inside : ∀x∈F, x⊆U) (unq : ∀x∈F,∀z∈F,x\K=z\K→x=z) :
    F.card ≤ 2^(U\K).card := by
  classical
  have inj : Set.InjOn (fun x : Finset V => x\K) (↑F) := fun x hx z hz e=>unq x hx z hz e
  have sub : (F.image (fun x=>x\K)) ⊆ (U\K).powerset := by
    intro t ht
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
    apply mem_powerset.mpr
    intro a ha
    exact mem_sdiff.mpr ⟨inside x hx (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  calc
    F.card = (F.image (fun x=>x\K)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans (by simp)

theorem sparseReceivers {n l g h : ℕ} (X : Finset (Finset (Fin n))) (base : ∀x∈X,x.card=l)
    (recover : ∀w∈X,∃K⊆w,w.card ≤ K.card+h ∧ ∀x∈X,∀z∈X,x\K=z\K→x=z)
    (y : Finset (Fin n)) (size : y.card=l+g) :
    (X.filter (fun x=>(x\y).card=1)).card ≤ n*2^(g+h+1) := by
  classical
  let F (i : Fin n) := X.filter (fun x=>x\y={i})
  have within (i) (x) (hx:x∈F i) : x⊆insert i y := by
    intro a ha
    by_cases e:a∈y
    · exact mem_insert_of_mem e
    · have r := mem_sdiff.mpr ⟨ha,e⟩
      rw [(mem_filter.mp hx).2] at r
      exact mem_insert.mpr (Or.inl (mem_singleton.mp r))
  have cost (i : Fin n) : (F i).card ≤ 2^(g+h+1) := by
    rcases (F i).eq_empty_or_nonempty with emp|⟨w,hw⟩
    · simp [emp]
    obtain ⟨K,ks,kl,unq⟩:=recover w (mem_filter.mp hw).1
    have ku := ks.trans (within i w hw)
    have ui : (insert i y).card≤y.card+1 := card_insert_le _ _
    have wc:=base w (mem_filter.mp hw).1
    have p : ((insert i y)\K).card≤g+h+1 := by rw [card_sdiff_of_subset ku];omega
    exact (partialPrice (F i) (insert i y) K (within i) (fun x hx z hz=>unq x (mem_filter.mp hx).1 z (mem_filter.mp hz).1)).trans
      (Nat.pow_le_pow_right (by decide) p)
  have cover : X.filter (fun x=>(x\y).card=1) ⊆ univ.biUnion F := by
    intro x hx
    obtain ⟨i,eq⟩:=card_eq_one.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hx).1,eq⟩⟩
  calc
    _ ≤ (univ.biUnion F).card := card_le_card cover
    _ ≤ ∑i : Fin n,(F i).card := card_biUnion_le
    _ ≤ ∑_i : Fin n,2^(g+h+1) := sum_le_sum (fun i _=>cost i)
    _ = _ := by simp

theorem syndromeCertificate {V H : Type*} [DecidableEq V] [AddCancelCommMonoid H] (code : V → H)
    (X : Finset (Finset V)) (s : H) (fixed : ∀x∈X,∑i∈x,code i=s)
    (K : Finset V)
    (indep : ∀u⊆K,∀v⊆K,(∑i∈u,code i)=(∑i∈v,code i) → u=v) :
    ∀ x∈X,∀z∈X,x\K=z\K → x=z := by
  classical
  let own (x : Finset V) := x∩K
  have add (x : Finset V) : (∑i∈own x,code i) + (∑i∈x\K,code i) = ∑i∈x,code i := by
    have dis : Disjoint (own x) (x\K) := disjoint_left.mpr (fun a ha hb=>(mem_sdiff.mp hb).2 (mem_inter.mp ha).2)
    rw [←sum_union dis]
    have eq : own x ∪ (x\K)=x := by ext i;simp [own];tauto
    rw [eq]
  intro x hx z hz outside
  have sums : (∑i∈own x,code i) + (∑i∈x\K,code i) =
      (∑i∈own z,code i) + (∑i∈x\K,code i) := by
    calc
      _ = s := (add x).trans (fixed x hx)
      _ = (∑i∈own z,code i)+(∑i∈z\K,code i) := ((add z).trans (fixed z hz)).symm
      _ = _ := by rw [outside]
  have eq := indep (own x) (inter_subset_right) (own z) (inter_subset_right) (add_right_cancel sums)
  ext a
  by_cases ha:a∈K
  · simpa only [own,mem_inter,ha,and_true] using (show a∈own x ↔ a∈own z by rw [eq])
  · simpa only [mem_sdiff,ha,not_false_eq_true,and_true] using (show a∈x\K ↔ a∈z\K by rw [outside])

end PEqualNP.Outside.L_clb_754_aux
