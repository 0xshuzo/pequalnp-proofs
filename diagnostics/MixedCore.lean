import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_707_aux.Mixed
variable {V : Type} [DecidableEq V]
abbrev F (V : Type) := (Finset V × Finset (Fin 2)) × (Finset V × Finset (Fin 2))

def hiFlag (d : Finset V) (z : V × Fin 2) : F V :=
  ((d.erase z.1, ∅), (d, {z.2}))
def loFlag (c : Finset V) (z : Fin 2 × V) : F V :=
  ((c, {z.1}), (insert z.2 c, Finset.univ))

def hiPool (d : Finset V) := (d ×ˢ (Finset.univ : Finset (Fin 2))).image (hiFlag d)
def loPool [Fintype V] (c : Finset V) :=
  ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ \ c)).image (loFlag c)

theorem hi_size (d : Finset V) : (hiPool d).card=d.card*2 := by
  classical
  have inj : Set.InjOn (hiFlag d) (↑(d ×ˢ (Finset.univ : Finset (Fin 2))) : Set (V × Fin 2)) := by
    intro a ha b hb eq
    have h := congrArg (fun f : F V => f.1.1) eq
    have h' := congrArg (fun f : F V => f.2.2) eq
    change d.erase a.1=d.erase b.1 at h
    apply Prod.ext
    · by_contra ne
      have mem : a.1 ∈ d.erase b.1 := Finset.mem_erase.mpr ⟨ne,(Finset.mem_product.mp ha).1⟩
      rw [←h] at mem
      exact (Finset.mem_erase.mp mem).1 rfl
    · simpa [hiFlag] using h'
  simp [hiPool,Finset.card_image_of_injOn inj]

theorem lo_size [Fintype V] (c : Finset V) : (loPool c).card=2*(Fintype.card V-c.card) := by
  classical
  have inj : Set.InjOn (loFlag c) (↑((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ \ c)) : Set (Fin 2 × V)) := by
    intro a ha b hb eq
    have h := congrArg (fun f : F V => f.2.1) eq
    have h' := congrArg (fun f : F V => f.1.2) eq
    change insert a.2 c=insert b.2 c at h
    apply Prod.ext
    · simpa [loFlag] using h'
    · have mem : a.2∈insert b.2 c := h ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_sdiff.mp (Finset.mem_product.mp ha).2).2
  simp [loPool,Finset.card_image_of_injOn inj,Finset.card_sdiff_of_subset (Finset.subset_univ c)]

def bank [Fintype V] (L H : Finset (Finset V)) := L.biUnion loPool ∪ H.biUnion hiPool

theorem bank_size {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1) :
    (bank L H).card = 2*(k+1)*(L.card+H.card) := by
  classical
  have dl : (↑L : Set (Finset (Fin (2*k)))).PairwiseDisjoint loPool := by
    intro c hc d hd ne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨w,hw,eq⟩:=Finset.mem_image.mp hg
    exact ne (congrArg (fun f : F (Fin (2*k)) => f.1.1) eq).symm
  have dh : (↑H : Set (Finset (Fin (2*k)))).PairwiseDisjoint hiPool := by
    intro c hc d hd ne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨w,hw,eq⟩:=Finset.mem_image.mp hg
    exact ne (congrArg (fun f : F (Fin (2*k)) => f.2.1) eq).symm
  have dis : Disjoint (L.biUnion loPool) (H.biUnion hiPool) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨c,hc,z⟩:=Finset.mem_biUnion.mp hf
    obtain ⟨d,hd,w⟩:=Finset.mem_biUnion.mp hg
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp z
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp w
    simpa [hiFlag,loFlag] using congrArg (fun f : F (Fin (2*k)) => f.1.2) eq
  rw [bank,Finset.card_union_of_disjoint dis,Finset.card_biUnion dl,Finset.card_biUnion dh]
  have a (c) (h : c∈L) : (loPool c).card=2*(k+1) := by
    have e:=lc c h
    rw [lo_size,Fintype.card_fin]
    omega
  have b (d) (h : d∈H) : (hiPool d).card=2*(k+1) := by rw [hi_size,hc d h,Nat.mul_comm]
  rw [Finset.sum_congr rfl a,Finset.sum_congr rfl b]
  simp [Nat.mul_add,Nat.mul_comm]

theorem diffBalance (a b : Finset V) :
    (a\b).card+b.card=(b\a).card+a.card := by
  have ca:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : a∩b⊆a)
  have cb:=Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : a∩b⊆b)
  have e1 : a\(a∩b)=a\b := by ext v;simp;tauto
  have e2 : b\(a∩b)=b\a := by ext v;simp;tauto
  rw [e1] at ca
  rw [e2] at cb
  omega

theorem erase_loss (a b : Finset V) (i : V) : (a\b).card ≤ (a.erase i\b).card+1 := by
  have z : a\b ⊆ insert i (a.erase i\b) := by
    intro v hv
    by_cases e : v=i
    · exact Finset.mem_insert.mpr (Or.inl e)
    · obtain ⟨h,g⟩:=Finset.mem_sdiff.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨e,h⟩,g⟩)
  exact (Finset.card_le_card z).trans (Finset.card_insert_le _ _)

theorem insert_loss (a b : Finset V) (j : V) : (a\b).card ≤ (a\insert j b).card+1 := by
  have z : a\b ⊆ insert j (a\insert j b) := by
    intro v hv
    by_cases e : v=j
    · exact Finset.mem_insert.mpr (Or.inl e)
    · obtain ⟨h,g⟩:=Finset.mem_sdiff.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h,by simp [e,g]⟩)
  exact (Finset.card_le_card z).trans (Finset.card_insert_le _ _)

theorem within (a b : Finset V) (sizes : a.card=b.card)
    (h : 6≤(a\b).card+(b\a).card) : 3≤(a\b).card := by
  have z:=diffBalance a b
  omega

theorem between {k : Nat} (d c : Finset V) (big : d.card=k+1) (small : c.card+1=k)
    (h : 6≤(d\c).card+(c\d).card) : 4≤(d\c).card ∧ 2≤(c\d).card := by
  have z:=diffBalance d c
  omega

def charge (p q : F V) := (p.1.1\q.2.1).card+(p.1.2\q.2.2).card

theorem no_cross {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    (sep : ∀ a∈L∪H,∀ b∈L∪H,a≠b → 6≤(a\b).card+(b\a).card) :
    ∀ p∈bank L H,∀ q∈bank L H,charge p q≠1 := by
  intro p hp q hq
  rcases Finset.mem_union.mp hp with pl|ph <;> rcases Finset.mem_union.mp hq with ql|qh
  · obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp pl
    obtain ⟨d,dl,dz⟩:=Finset.mem_biUnion.mp ql
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    by_cases eq : c=d
    · subst d
      simp [charge,loFlag,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)]
    · have dif:=within c d (by have a:=lc c cl;have b:=lc d dl;omega)
          (sep c (Finset.mem_union_left _ cl) d (Finset.mem_union_left _ dl) eq)
      have loss:=insert_loss c d w.2
      simp only [charge,loFlag]
      omega
  · obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp pl
    obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp qh
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;omega
    have dif:=(between d c (hc d dh) (lc c cl)
      (sep d (Finset.mem_union_right _ dh) c (Finset.mem_union_left _ cl) ne)).2
    simp only [charge,hiFlag,loFlag]
    omega
  · obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp ph
    obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp ql
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp dz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp cz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;omega
    have dif:=(between d c (hc d dh) (lc c cl)
      (sep d (Finset.mem_union_right _ dh) c (Finset.mem_union_left _ cl) ne)).1
    have a:=erase_loss d c z.1
    have b:=insert_loss (d.erase z.1) c w.2
    simp only [charge,hiFlag,loFlag]
    omega
  · obtain ⟨c,ch,cz⟩:=Finset.mem_biUnion.mp ph
    obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp qh
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    by_cases eq : c=d
    · subst d
      simp [charge,hiFlag,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
    · have dif:=within c d ((hc c ch).trans (hc d dh).symm)
            (sep c (Finset.mem_union_right _ ch) d (Finset.mem_union_right _ dh) eq)
      have loss:=erase_loss c d z.1
      simp only [charge,hiFlag]
      omega

end PEqualNP.Outside.L_clb_707_aux.Mixed
