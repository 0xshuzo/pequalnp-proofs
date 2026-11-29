import PEqualNP.Outside.L_meta_33636

namespace PEqualNP.Outside.L_meta_33636.LeafBoard
open Math
abbrev Sample (k : Nat) (c : Bool) := (Fin (nr k c) → Bool) × (Fin (nc k c) → Bool)

def sample {k c} (e : TM.Edge k) : Sample k c :=
  ((fun i => decide (i.val=e.1.val ∨ i.val=e.2.val)),fun _ => false)

def ban {k} (c : Bool) (A : Finset (TM.Edge k)) : List (Sample k c) :=
  ((TM.Packed.pairs k).filter (fun e => decide (e∉A))).map sample

theorem projected {k c} (A : Finset (TM.Edge k)) (g : Fn k c) :
    fits k c (ban c A) g ↔ eligible k c g ∧ probe k c g ⊆ A := by
  constructor
  · rintro ⟨hel,hard⟩
    refine ⟨hel,fun e he => ?_⟩
    by_contra outside
    obtain ⟨ordered,hit⟩ := Finset.mem_filter.mp he
    have hm : sample (c:=c) e ∈ ban c A := List.mem_map.mpr
      ⟨e,List.mem_filter.mpr ⟨List.mem_toFinset.mp ordered,decide_eq_true outside⟩,rfl⟩
    have bound := hard _ hm
    change g (sample (c:=c) e).1 (sample (c:=c) e).2 = !c at hit
    rw [bound] at hit
    cases c <;> contradiction
  · rintro ⟨hel,sub⟩
    refine ⟨hel,?_⟩
    intro z hz
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ordered,outside⟩ := List.mem_filter.mp hm
    by_contra neq
    exact (of_decide_eq_true outside) (sub (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ordered,(bool_ne_iff_eq_not _ _).mp neq⟩))

def available {k : Nat} (E P N : Finset (TM.Edge k)) :=
  E.filter fun e => e∉N ∧ ∀ p∈P, Disjoint (TM.ends p) (TM.ends e)

theorem joined {k} {E P N U : Finset (TM.Edge k)} (hp : P⊆E)
    (clean : Disjoint P N) (mat : TM.disjointEdges P) (hU : TM.disjointEdges U)
    (hu : U⊆available E P N) :
    P∪U⊆E ∧ Disjoint (P∪U) N ∧ TM.disjointEdges (P∪U) := by
  refine ⟨Finset.union_subset hp (hu.trans (Finset.filter_subset _ _)),?_,?_⟩
  · apply Finset.disjoint_union_left.mpr
    exact ⟨clean,Finset.disjoint_left.mpr (fun he hn => (Finset.mem_filter.mp (hu he)).2.1 hn)⟩
  · intro e he z hz ne
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hz with hz|hz
    · exact mat _ he _ hz ne
    · exact (Finset.mem_filter.mp (hu hz)).2.2 e he
    · exact ((Finset.mem_filter.mp (hu he)).2.2 z hz).symm
    · exact hU _ he _ hz ne

theorem inflate {k c} (hk : 2≤k) (hc : c=true → 7≤k)
    (hard : List (Sample k c)) (ok : hardBad k c hard=false)
    (P N : Finset (TM.Edge k)) (hp : P⊆allowedEdges k c hard)
    (clean : Disjoint P N) (mat : TM.disjointEdges P) {g : Fn k c}
    (hg : fits k c (ban c (available (allowedEdges k c hard) P N)) g) :
    ∃ f, fits k c hard f ∧ probe k c f=P∪probe k c g ∧ Disjoint (probe k c f) N := by
  obtain ⟨elig,sub⟩ := (projected _ _).mp hg
  obtain ⟨U,_,hU,eq,_⟩ := classify_obs hk hc elig
  rw [eq] at sub ⊢
  obtain ⟨both,neg,matchP⟩ := joined hp clean mat hU sub
  obtain ⟨f,fit,mask⟩ := exists_fits hk ok both matchP
  exact ⟨f,fit,mask,mask.symm ▸ neg⟩

end PEqualNP.Outside.L_meta_33636.LeafBoard
