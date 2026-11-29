import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9809.SentinelBank
open scoped BigOperators
abbrev V := Fin 7
abbrev Cell := V × V
def masks : Array Nat := #[10,65,98,49,88,44,22]
def nb (r : V) : Finset V := Finset.univ.filter fun c => (masks[r.val]!).testBit c.val
def cells : Finset Cell := Finset.univ.filter fun e => e.2 ∈ nb e.1
def mate (r : V) : V := ![1,0,5,4,6,3,2] r
theorem card19 : cells.card = 19 := by decide +kernel
theorem mate_ok : ∀ r, mate r ∈ nb r := by decide +kernel
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r = s := by decide +kernel
  exact fun _ _ => h _ _
set_option maxHeartbeats 1000000 in
theorem linear : ∀ r s : V, r ≠ s → ((nb r) ∩ (nb s)).card ≤ 1 := by decide +kernel

def active {k : Nat} (A B : Fin k → Finset V) (R C : Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun j => (A j ∩ R).Nonempty ∧ (B j ∩ C).Nonempty
def target (R C : Finset V) := ∃ r ∈ R, ∃ c ∈ C, c ∈ nb r

end PEqualNP.Outside.L_meta_9809.SentinelBank

namespace PEqualNP.Outside.L_meta_9809.ResidualTaps
open SentinelBank Finset
def pattern {n : Nat} (S : Fin n → Finset V) (C : Finset V) : Finset (Fin n) :=
  univ.filter fun j => (S j ∩ C).Nonempty
theorem isolate {n : Nat} (S : Fin n → Finset V) (T : Finset V) (vote : Finset (Fin n) → Prop)
    (decodes : ∀ C, vote (pattern S C) ↔ (T ∩ C).Nonempty) (c : V) (hc : c ∈ T) :
    ∃ j, c ∈ S j ∧ S j ⊆ T := by
  classical
  let Z : Finset V := univ \ T
  have lo : ¬vote (pattern S Z) := by
    intro yes
    obtain ⟨u,hu⟩ := (decodes _).mp yes
    exact (mem_sdiff.mp (mem_inter.mp hu).2).2 (mem_inter.mp hu).1
  have hi : vote (pattern S (insert c Z)) := (decodes _).mpr
    ⟨c,mem_inter.mpr ⟨hc,mem_insert_self _ _⟩⟩
  have no : ¬ pattern S (insert c Z) ⊆ pattern S Z := by
    intro rev
    have fwd : pattern S Z ⊆ pattern S (insert c Z) := by
      intro i hi'
      obtain ⟨u,hu⟩ := (mem_filter.mp hi').2
      exact mem_filter.mpr ⟨mem_univ _,u,mem_inter.mpr
        ⟨(mem_inter.mp hu).1,mem_insert_of_mem (mem_inter.mp hu).2⟩⟩
    exact lo ((Subset.antisymm rev fwd) ▸ hi)
  obtain ⟨j,yes,nay⟩ := Finset.not_subset.mp no
  have sub : S j ⊆ T := by
    intro u hu
    by_contra bad
    exact nay (mem_filter.mpr ⟨mem_univ _,u,mem_inter.mpr ⟨hu,mem_sdiff.mpr ⟨mem_univ _,bad⟩⟩⟩)
  obtain ⟨v,hv⟩ := (mem_filter.mp yes).2
  obtain ⟨vj,vin⟩ := mem_inter.mp hv
  rcases mem_insert.mp vin with eq|off
  · exact ⟨j,eq ▸ vj,sub⟩
  · exact False.elim ((mem_sdiff.mp off).2 (sub vj))

theorem mandatory {n : Nat} (S : Fin n → Finset V) (R : Finset V)
    (external : ∀ j, (S j).card ≤ 1 ∨ ∃ q, q ∉ R ∧ S j ⊆ nb q)
    (decodes : ∀ r ∈ R, ∃ vote : Finset (Fin n) → Prop, ∀ C : Finset V, vote (pattern S C) ↔ (nb r ∩ C).Nonempty) :
    ∀ r ∈ R, ∀ c ∈ nb r, ∃ j, S j = {c} := by
  intro r hr c hc
  obtain ⟨vote,hv⟩ := decodes r hr
  obtain ⟨j,cj,sr⟩ := isolate S (nb r) vote hv c hc
  have small : (S j).card ≤ 1 := by
    rcases external j with t|⟨q,hq,sq⟩
    · exact t
    · have ne : r≠q := fun e => hq (e ▸ hr)
      exact (card_le_card (show S j ⊆ nb r ∩ nb q from fun _ hx => mem_inter.mpr ⟨sr hx,sq hx⟩)).trans (linear r q ne)
  refine ⟨j,?_⟩
  ext v
  exact ⟨fun h => mem_singleton.mpr (card_le_one.mp small _ h _ cj),fun h => (mem_singleton.mp h) ▸ cj⟩
theorem distinctRows {n : Nat} (S : Fin n → Finset V) (R : Finset V)
    (external : ∀ j, (S j).card ≤ 1 ∨ ∃ q, q ∉ R ∧ S j ⊆ nb q)
    (decodes : ∀ r ∈ R, ∃ vote : Finset (Fin n) → Prop, ∀ C : Finset V, vote (pattern S C) ↔ (nb r ∩ C).Nonempty) :
    (R.biUnion nb).card ≤ n := by
  classical
  have pick (c : R.biUnion nb) : ∃ j, S j={c.val} := by
    obtain ⟨r,hr,hc⟩ := mem_biUnion.mp c.property
    exact mandatory S R external decodes r hr c.val hc
  choose f own using pick
  have inj : Function.Injective f := by
    intro x y e
    have eq : ({x.val}:Finset V) = {y.val} := (own x).symm.trans ((congrArg S e).trans (own y))
    exact Subtype.ext (Finset.singleton_inj.mp eq)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj
end PEqualNP.Outside.L_meta_9809.ResidualTaps
