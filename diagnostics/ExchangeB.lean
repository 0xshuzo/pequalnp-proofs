import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_696_aux.Exchange
variable {V : Type} [DecidableEq V]

def swap (x : Finset V) (i g : V) := insert g (x.erase i)
theorem swap_card {x : Finset V} {i g : V} (hi : i∈x) (hg : g∉x) :
    (swap x i g).card=x.card := by
  have ne : g∉x.erase i := fun h => hg (Finset.mem_of_mem_erase h)
  rw [swap,Finset.card_insert_of_notMem ne,Finset.card_erase_of_mem hi]
  have hx:=Finset.card_pos.mpr ⟨i,hi⟩
  omega

theorem swap_sub {x y : Finset V} {i g : V} (xy : x⊆y) (h : g∈y) : swap x i g⊆y :=
  Finset.insert_subset h ((Finset.erase_subset _ _).trans xy)

theorem force_row {x Y : Finset V} {i g : V} (contained : swap x i g⊆Y)
    (noOne : (x \ Y).card≠1) : x⊆Y := by
  intro z hz
  by_contra h
  have e : x \ Y = {i} := by
    have zi : z=i := by
      by_contra neq
      exact h (contained (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨neq,hz⟩)))
    subst z
    ext v
    constructor
    · intro hv
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hv
      apply Finset.mem_singleton.mpr
      by_contra neq
      exact hn (contained (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨neq,hx⟩)))
    · intro hv
      rw [Finset.mem_singleton.mp hv]
      exact Finset.mem_sdiff.mpr ⟨hz,h⟩
  exact noOne (by rw [e,Finset.card_singleton])

theorem same_column_or_adjacent {x y Y : Finset V} {i g : V} {k : Nat}
    (sx : x.card=k) (sy : y.card=k+2) (xy : x⊆y) (gy : g∈y) (gx : g∉x)
    (z : swap x i g⊆Y) (noOne : (x \ Y).card≠1) : (y \ Y).card ≤ 1 := by
  have os : insert g x ⊆ y := Finset.insert_subset gy xy
  have ot : insert g x ⊆ Y := Finset.insert_subset (z (Finset.mem_insert_self _ _)) (force_row z noOne)
  have sub : y \ Y ⊆ y \ insert g x := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,fun h=>(Finset.mem_sdiff.mp hv).2 (ot h)⟩
  have eq := Finset.card_sdiff_add_card_eq_card os
  rw [Finset.card_insert_of_notMem gx,sx,sy] at eq
  have le:=Finset.card_le_card sub
  omega

theorem swap_inj {x : Finset V} {i j a b : V} (hi : i∈x) (hj : j∈x)
    (ha : a∉x) (hb : b∉x) (eq : swap x i a=swap x j b) : i=j ∧ a=b := by
  have ab : a=b := by
    have h : a∈swap x j b := eq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h with e|e
    · exact e
    · exact (ha (Finset.mem_of_mem_erase e)).elim
  subst b
  refine ⟨?_,rfl⟩
  by_contra ne
  have yes : i∈swap x j a := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hi⟩)
  rw [←eq] at yes
  rcases Finset.mem_insert.mp yes with e|e
  · exact ha (e ▸ hi)
  · exact (Finset.mem_erase.mp e).1 rfl

def neighbors (p : Finset V × Finset V) :=
  (p.1 ×ˢ (p.2 \ p.1)).image fun t=>swap p.1 t.1 t.2

theorem neighbor_size {p : Finset V × Finset V} {k : Nat}
    (hx : p.1.card=k) (hy : p.2.card=k+2) (inc : p.1⊆p.2) :
    (neighbors p).card=2*k := by
  have diff:=Finset.card_sdiff_add_card_eq_card inc
  have two : (p.2 \ p.1).card=2 := by omega
  have inj : Set.InjOn (fun t : V×V=>swap p.1 t.1 t.2) (↑(p.1 ×ˢ (p.2 \ p.1)) : Set (V×V)) := by
    intro u hu v hv eq
    have a := Finset.mem_product.mp hu
    have b := Finset.mem_product.mp hv
    exact Prod.ext (swap_inj a.1 b.1 (Finset.mem_sdiff.mp a.2).2 (Finset.mem_sdiff.mp b.2).2 eq).1
      (swap_inj a.1 b.1 (Finset.mem_sdiff.mp a.2).2 (Finset.mem_sdiff.mp b.2).2 eq).2
  simpa [neighbors,Finset.card_image_of_injOn inj,Finset.card_product,hx,two,Nat.mul_comm]
    using Finset.card_image_of_injOn inj

theorem separated {n k : Nat} (S : Finset (Finset (Fin n) × Finset (Fin n)))
    (ok : ∀ p∈S, p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2)
    (noOne : ∀ p∈S, ∀ q∈S, (p.1 \ q.2).card≠1)
    (separate : ∀ p∈S, ∀ q∈S, p≠q → 2≤(p.2 \ q.2).card) :
    2*k*S.card ≤ Nat.choose n k := by
  classical
  have dis : (↑S : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint neighbors := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨b,hb,eq⟩:=Finset.mem_image.mp hz'
    have A:=Finset.mem_product.mp ha
    have B:=Finset.mem_product.mp hb
    have pp:=ok p hp
    have qq:=ok q hq
    have sub:=swap_sub (i:=b.1) qq.2.2 (Finset.mem_sdiff.mp B.2).1
    rw [show swap q.1 b.1 b.2=swap p.1 a.1 a.2 from eq] at sub
    have price:=same_column_or_adjacent pp.1 pp.2.1 pp.2.2 (Finset.mem_sdiff.mp A.2).1
      (Finset.mem_sdiff.mp A.2).2 sub (noOne p hp q hq)
    have gap:=separate p hp q hq ne
    omega
  have sub : S.biUnion neighbors ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro z hz
    obtain ⟨p,hp,w⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_image.mp w
    have h:=Finset.mem_product.mp hab
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (swap_card h.1 (Finset.mem_sdiff.mp h.2).2).trans (ok p hp).1⟩
  have card:=Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at card
  calc
    2*k*S.card = ∑ _p∈S, 2*k := by simp [Nat.mul_comm]
    _ = ∑ p∈S, (neighbors p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (neighbor_size (ok p hp).1 (ok p hp).2.1 (ok p hp).2.2).symm
    _ ≤ Nat.choose n k := card

end PEqualNP.Outside.L_clb_696_aux.Exchange
