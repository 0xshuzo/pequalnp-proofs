import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_695_aux.Extend
open Finset
variable {V : Type} [DecidableEq V]

/-- The negative edges must avoid containment and the positive edges must be hit. -/
def valid (A B : Finset (Finset V)) (M : Finset V) : Prop :=
  (∀ a∈A, ¬a⊆M) ∧ (∀ b∈B, ¬Disjoint b M)

theorem complete (A B : Finset (Finset V)) (L U : Finset V) (lu : L⊆U)
    (lower : ∀a∈A,¬a⊆L) (upper : ∀b∈B,¬Disjoint b U)
    (no1 : ∀a∈A,∀b∈B,(a∩b).card≠1) :
    ∃ M, L⊆M ∧ M⊆U ∧ valid A B M := by
  classical
  let F := U.powerset.filter (fun M=>L⊆M ∧ ∀a∈A,¬a⊆M)
  have lf : L∈F := mem_filter.mpr ⟨mem_powerset.mpr lu,Subset.rfl,lower⟩
  obtain ⟨M,hm,maximal⟩ := exists_max_image F Finset.card ⟨L,lf⟩
  obtain ⟨mU,lm,free⟩ := mem_filter.mp hm
  have mu := mem_powerset.mp mU
  refine ⟨M,lm,mu,free,?_⟩
  intro b hb dis
  obtain ⟨j,jb,ju⟩ := Finset.not_disjoint_iff.mp (upper b hb)
  have jm : j∉M := fun jM => Finset.disjoint_left.mp dis jb jM
  have step : insert j M ∉ F := by
    intro hit
    have h := maximal _ hit
    rw [card_insert_of_notMem jm] at h
    omega
  have ex : ∃a∈A,a⊆insert j M := by
    by_contra! none
    exact step (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ju mu),lm.trans (subset_insert _ _),none⟩)
  obtain ⟨a,ha,sub⟩ := ex
  have ja : j∈a := by
    by_contra jn
    apply free a ha
    intro i hi
    exact (mem_insert.mp (sub hi)).resolve_left (fun e=>jn (e ▸ hi))
  have eq : a∩b={j} := by
    ext i
    constructor
    · intro h
      obtain ⟨ia,ib⟩ := mem_inter.mp h
      rcases mem_insert.mp (sub ia) with e|im
      · exact mem_singleton.mpr e
      · exact (Finset.disjoint_left.mp dis ib im).elim
    · intro h
      rw [mem_singleton.mp h]
      exact mem_inter.mpr ⟨ja,jb⟩
  exact no1 a ha b hb (by rw [eq,card_singleton])

theorem removal (A B : Finset (Finset V)) (U P : Finset V) (pu : P⊆U)
    (hbU : ∀b∈B,b⊆U) (nb : ∀b∈B,1 < b.card)
    (old : valid A B P) (no1 : ∀a∈A,∀b∈B,(a∩b).card≠1) (r : V) :
    ∃ M, P.erase r⊆M ∧ M⊆U.erase r ∧ valid A B M := by
  apply complete
  · intro i hi
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1,pu (mem_erase.mp hi).2⟩
  · intro a ha sub
    exact old.1 a ha (sub.trans (erase_subset _ _))
  · intro b hb dis
    have single : b⊆{r} := by
      intro i hi
      by_contra h
      have ne : i≠r := fun e=>h (mem_singleton.mpr e)
      exact Finset.disjoint_left.mp dis hi (mem_erase.mpr ⟨ne,hbU b hb hi⟩)
    have card := card_le_card single
    rw [card_singleton] at card
    have gt := nb b hb
    omega
  · exact no1

theorem stars (A B : Finset (Finset V)) (U P : Finset V) (pu : P⊆U)
    (hbU : ∀b∈B,b⊆U) (nb : ∀b∈B,1 < b.card)
    (old : valid A B P) (no1 : ∀a∈A,∀b∈B,(a∩b).card≠1) :
    ∃ F : Finset (Finset V), F.card=P.card ∧ (∀M∈F,M⊆U ∧ valid A B M) ∧
      (∀ M∈F,∀ N∈F,M⊆N → M=N) := by
  classical
  choose f inside outside good using removal A B U P pu hbU nb old no1
  have uniq {r s : V} (rs : r∈P) (ss : s∈P) (inc : f r⊆f s) : r=s := by
    by_contra diff
    have sf := inside r (mem_erase.mpr ⟨Ne.symm diff,ss⟩)
    exact (mem_erase.mp (outside s (inc sf))).1 rfl
  have inj : Set.InjOn f (P : Set V) := fun r hr s hs e=>uniq hr hs e.le
  refine ⟨P.image f,card_image_of_injOn inj,?_,?_⟩
  · intro M hm
    obtain ⟨r,_,rfl⟩ := mem_image.mp hm
    exact ⟨(outside r).trans (erase_subset _ _),good r⟩
  · intro M hm N hn sub
    obtain ⟨r,hr,er⟩ := mem_image.mp hm
    obtain ⟨s,hs,es⟩ := mem_image.mp hn
    subst M; subst N
    exact congrArg f (uniq hr hs sub)

end PEqualNP.Outside.L_clb_695_aux.Extend
