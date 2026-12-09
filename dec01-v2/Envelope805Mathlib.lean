import Mathlib

namespace PEqualNP.Outside.L_clb_805_aux.TraceBand
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ))%3=0
def Good (A : S) : Prop := ∃ s : Pick, legal s ∧ word s ⊆ A
def input (A : S) (v : V) := decide (v∈A)

theorem encoding (A : S) : Good A ↔
    ∃ s : Fin 4 → Fin 3, (∑ b,(s b : ℕ))%3=0 ∧ ∀ b,input A (finProdFinEquiv (b,s b))=true := by
  simp [Good,legal,word,input,Finset.image_subset_iff]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem weights : ∀ s : Pick, (word s).card=4 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem separated : ∀ s t : Pick, (∑ b,(s b:ℕ))%3=0 → (∑ b,(t b:ℕ))%3=0 →
    3 ≤ ((word s) ∩ (word t)).card → word s = word t := by decide

theorem four {A : S} (ha : A.card=4) (g : Good A) :
    ∃ s, legal s ∧ word s=A := by
  obtain ⟨s,hs,h⟩:=g
  exact ⟨s,hs,Finset.eq_of_subset_of_card_le h (by rw [ha,weights])⟩

theorem near {A B : S} (ha : A.card=4) (hb : B.card=4) (hc : 3 ≤ (A∩B).card)
    (ga : Good A) (gb : Good B) : A=B := by
  obtain ⟨s,ls,rfl⟩:=four ha ga
  obtain ⟨t,lt,rfl⟩:=four hb gb
  exact separated s t ls lt hc

theorem enlarge {A U : S} (sub : A ⊆ U) {k : ℕ} (lo : A.card ≤ k) (hi : k ≤ U.card) :
    ∃ B, A ⊆ B ∧ B ⊆ U ∧ B.card=k := by
  have eq := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨E,he,ce⟩:=Finset.exists_subset_card_eq (show k-A.card ≤ (U \ A).card by omega)
  have dis : Disjoint A E := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp (he hb)).2 ha)
  exact ⟨A∪E,Finset.subset_union_left,Finset.union_subset sub (he.trans Finset.sdiff_subset),
    by rw [Finset.card_union_of_disjoint dis,ce];omega⟩

theorem smallEscape {A U : S} (sub : A⊆U) (ha : A.card≤3) (hu : 5≤U.card) :
    ∃ B, A⊆B ∧ B⊆U ∧ B.card=4 ∧ ¬Good B := by
  obtain ⟨T,at',tu,ct⟩:=enlarge sub ha (by omega : 3≤U.card)
  obtain ⟨X,tx,xu,cx⟩:=enlarge tu (by omega : T.card≤4) (by omega : 4≤U.card)
  obtain ⟨j,ju,jx⟩:=Finset.exists_mem_notMem_of_card_lt_card (show X.card<U.card by omega)
  have jt : j∉T:=fun h=> jx (tx h)
  let Y:=insert j T
  have cy : Y.card=4 := by simp [Y,jt,ct]
  by_cases gx : Good X
  · refine ⟨Y,at'.trans (Finset.subset_insert j T),Finset.insert_subset ju tu,cy,?_⟩
    intro gy
    have mid : T⊆X∩Y:=Finset.subset_inter tx (Finset.subset_insert j T)
    have eq:=near cx cy (by have h:=Finset.card_le_card mid;omega) gx gy
    apply jx
    rw [eq]
    exact Finset.mem_insert_self j T
  · exact ⟨X,at'.trans tx,xu,cx,gx⟩

theorem forcePositive {A N X : S} (an : Disjoint A N) (hn : N.card≤7)
    (sub : A⊆X) (hx : X.card≤6)
    (sound : ∀ B : S, A⊆B → Disjoint B N → 4≤B.card → B.card≤6 → Good B) :
    Good X := by
  have small : 4≤A.card := by
    by_contra! h
    let U : S := Finset.univ \ N
    have au : A⊆U := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp an hi⟩
    have hu : 5≤U.card := by
      have hcard:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      have hf : (Finset.univ : S).card=12 := by decide
      change 5≤(Finset.univ \ N).card
      omega
    obtain ⟨B,ab,bu,cb,ng⟩:=smallEscape au (by omega) hu
    have bn : Disjoint B N:=Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp (bu hi)).2)
    exact ng (sound B ab bn (by omega) (by omega))
  obtain ⟨s,hs,sa⟩:=sound A (Finset.Subset.refl _) an small ((Finset.card_le_card sub).trans hx)
  exact ⟨s,hs,sa.trans sub⟩

end PEqualNP.Outside.L_clb_805_aux.TraceBand
namespace PEqualNP.Outside.L_clb_805_aux.TraceBand

def inhabited (p q : S) := ∃ X : S, p⊆X ∧ Disjoint X q ∧ 4≤X.card ∧ X.card≤6
def implicant (p q : S) := ∀ X : S, p⊆X → Disjoint X q → 4≤X.card → X.card≤6 → Good X

theorem classify {p q : S} (real : inhabited p q) :
  implicant p q ↔ Good p ∨ ((Finset.univ \ q).card=4 ∧ Good (Finset.univ \ q)) := by
  obtain ⟨X,px,xq,x4,x6⟩:=real
  have pq : Disjoint p q := xq.mono_left px
  have xu : X⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,Finset.disjoint_left.mp xq hi⟩
  constructor
  · intro h
    by_cases hp : 4≤p.card
    · exact Or.inl (h p (Finset.Subset.refl _) pq hp ((Finset.card_le_card px).trans x6))
    · have hn : 8≤q.card := by
        by_contra! small
        have force:=forcePositive (X:=p) pq (by omega) (Finset.Subset.refl p)
          (by omega) h
        obtain ⟨s,_,sub⟩:=force
        have lb:=Finset.card_le_card sub
        rw [weights] at lb
        omega
      have c:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ q)
      have hf : (Finset.univ : S).card=12 := by decide
      have le:=Finset.card_le_card xu
      have eq : X=Finset.univ \ q := Finset.eq_of_subset_of_card_le xu (by omega)
      exact Or.inr ⟨by omega,eq ▸ h X px xq x4 x6⟩
  · intro h Y py yq y4 y6
    rcases h with ⟨s,hs,sp⟩|⟨c,g⟩
    · exact ⟨s,hs,sp.trans py⟩
    · have yu : Y⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,Finset.disjoint_left.mp yq hi⟩
      have eq := Finset.eq_of_subset_of_card_le yu (by omega)
      rw [eq]
      exact g

/-- Positive cover from the sets of raw indices occurring with each polarity. -/
def envelope (positive negative X : S) : Prop :=
  Good (positive ∩ X) ∨ ∃ s : Pick, legal s ∧ Finset.univ \ negative ⊆ word s ∧ word s ⊆ X

theorem envelope_sound {positive negative X : S} (h : envelope positive negative X) : Good X := by
  rcases h with ⟨s,hs,sub⟩|⟨s,hs,_,sub⟩
  · exact ⟨s,hs,sub.trans Finset.inter_subset_right⟩
  · exact ⟨s,hs,sub⟩

theorem trace_to_envelope {p q positive negative X : S}
    (h : implicant p q) (pu : p ⊆ positive) (qn : q ⊆ negative)
    (px : p ⊆ X) (xq : Disjoint X q) (lo : 4 ≤ X.card) (hi : X.card ≤ 6) :
    envelope positive negative X := by
  rcases (classify (p:=p) (q:=q) ⟨X,px,xq,lo,hi⟩).mp h with ⟨s,ls,sp⟩|⟨card,good⟩
  · exact Or.inl ⟨s,ls,Finset.subset_inter (sp.trans pu) (sp.trans px)⟩
  · have incl : X ⊆ Finset.univ \ q := fun i hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun hq => Finset.disjoint_left.mp xq hx hq⟩
    have eq : X = Finset.univ \ q := Finset.eq_of_subset_of_card_le incl (by omega)
    obtain ⟨s,hs,sw⟩ := four card good
    refine Or.inr ⟨s,hs,?_,?_⟩
    · rw [sw]
      intro i hn
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hq => (Finset.mem_sdiff.mp hn).2 (qn hq)⟩
    · rw [sw,eq] <;> exact Finset.Subset.refl _

end PEqualNP.Outside.L_clb_805_aux.TraceBand
