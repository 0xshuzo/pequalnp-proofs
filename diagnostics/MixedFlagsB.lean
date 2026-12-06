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
  have e1 : a\(a∩b)=a\b := by ext v;simp
  have e2 : b\(a∩b)=b\a := by ext v;simp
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
      have extra : ({z.1} : Finset (Fin 2)) \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
      simp [charge,loFlag,extra,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)]
    · have dif:=within c d (by have a:=lc c cl;have b:=lc d dl;omega)
          (sep c (Finset.mem_union_left _ cl) d (Finset.mem_union_left _ dl) eq)
      have loss:=insert_loss c d w.2
      simp only [charge,loFlag]
      omega
  · obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp pl
    obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp qh
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp cz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp dz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;rw [e] at b;omega
    have dif:=(between d c (hc d dh) (lc c cl)
      (sep d (Finset.mem_union_right _ dh) c (Finset.mem_union_left _ cl) ne)).2
    simp only [charge,hiFlag,loFlag]
    omega
  · obtain ⟨d,dh,dz⟩:=Finset.mem_biUnion.mp ph
    obtain ⟨c,cl,cz⟩:=Finset.mem_biUnion.mp ql
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp dz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp cz
    have ne : d≠c := by intro e;have a:=lc c cl;have b:=hc d dh;rw [e] at b;omega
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

namespace PEqualNP.Outside.L_clb_707_aux.Mixed

abbrev Layer (n : Nat) := Finset (Fin n) × Finset (Fin 2)
def pack {n : Nat} (a : Layer n) : Finset (Fin (n+2)) :=
  (a.1.disjSum a.2).map finSumFinEquiv.toEmbedding

theorem left_mem {n : Nat} (a : Layer n) (i : Fin n) :
    finSumFinEquiv (Sum.inl i) ∈ pack a ↔ i∈a.1 := by simp [pack]
theorem right_mem {n : Nat} (a : Layer n) (j : Fin 2) :
    finSumFinEquiv (Sum.inr j) ∈ pack a ↔ j∈a.2 := by simp [pack]
theorem pack_size {n : Nat} (a : Layer n) :
    (pack a).card = a.1.card+a.2.card := by simp [pack]
theorem pack_inj {n : Nat} : Function.Injective (@pack n) := by
  intro a b eq
  apply Prod.ext
  · ext i
    rw [←left_mem a i,←left_mem b i,eq]
  · ext j
    rw [←right_mem a j,←right_mem b j,eq]

theorem pack_sub {n : Nat} {a b : Layer n} (l : a.1⊆b.1) (r : a.2⊆b.2) :
    pack a ⊆ pack b := by
  intro x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i => simpa only [left_mem] using (@l i)
  | inr j => simpa only [right_mem] using (@r j)

theorem pack_diff {n : Nat} (a b : Layer n) :
    (pack a \ pack b).card=(a.1\b.1).card+(a.2\b.2).card := by
  rw [←pack_size ((a.1\b.1,a.2\b.2) : Layer n)]
  congr 1
  ext x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i => simp only [Finset.mem_sdiff,left_mem]
  | inr j => simp only [Finset.mem_sdiff,right_mem]

def encode {n : Nat} (p : F (Fin n)) := (pack p.1,pack p.2)
theorem encode_inj {n : Nat} : Function.Injective (@encode n) := by
  intro a b h
  exact Prod.ext (pack_inj (congrArg Prod.fst h)) (pack_inj (congrArg Prod.snd h))

theorem shape {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    {p : F (Fin (2*k))} (mem : p∈bank L H) :
    (pack p.1).card=k ∧ (pack p.2).card=k+2 ∧ pack p.1 ⊆ pack p.2 := by
  rcases Finset.mem_union.mp mem with l|h
  · obtain ⟨c,cl,w⟩:=Finset.mem_biUnion.mp l
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp w
    have fresh := (Finset.mem_sdiff.mp (Finset.mem_product.mp hz).2).2
    have e:=lc c cl
    constructor
    · rw [pack_size]
      simpa [loFlag] using e
    constructor
    · rw [pack_size]
      simp only [loFlag,Finset.card_insert_of_notMem fresh,Finset.card_univ,Fintype.card_fin]
      omega
    · exact pack_sub (Finset.subset_insert _ _) (Finset.subset_univ _)
  · obtain ⟨d,dh,w⟩:=Finset.mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp w
    have inside := (Finset.mem_product.mp hz).1
    have e:=hc d dh
    constructor
    · rw [pack_size]
      simp only [hiFlag,Finset.card_erase_of_mem inside,Finset.card_empty,Nat.add_zero]
      omega
    constructor
    · rw [pack_size]
      simp only [hiFlag,Finset.card_singleton]
      omega
    · exact pack_sub (Finset.erase_subset _ _) (Finset.empty_subset _)

theorem mixed_flags {k : Nat} (L H : Finset (Finset (Fin (2*k))))
    (lc : ∀ c∈L,c.card+1=k) (hc : ∀ d∈H,d.card=k+1)
    (sep : ∀ a∈L∪H,∀ b∈L∪H,a≠b → 6≤(a\b).card+(b\a).card) :
    ∃ S : Finset (Finset (Fin (2*k+2)) × Finset (Fin (2*k+2))),
      S.card=2*(k+1)*(L.card+H.card) ∧
      (∀ p∈S,p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2) ∧
      ∀ p∈S,∀ q∈S,(p.1\q.2).card≠1 := by
  classical
  refine ⟨(bank L H).image encode,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ encode_inj,bank_size L H lc hc]
  · intro p hp
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hp
    exact shape L H lc hc hf
  · intro p hp q hq
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hq
    change (pack f.1 \ pack g.2).card ≠ 1
    rw [pack_diff]
    exact no_cross L H lc hc sep f hf g hg

end PEqualNP.Outside.L_clb_707_aux.Mixed
