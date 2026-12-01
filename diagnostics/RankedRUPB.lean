import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9248_rank
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]
abbrev L (V : Type) := Literal V
variable (G : Set (Clause V)) (A : Set (L V))

def Stage : Nat → L V → Prop
  | 0,l => l∈A
  | n+1,l => l∈A ∨ ∃ D∈G, l∈D ∧ ∀ q∈D, q≠l → Stage n (negLit q)

theorem stage_next (n : Nat) (l : L V) (h : Stage G A n l) : Stage G A (n+1) l := by
  induction n generalizing l with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with a | ⟨D,m,hit,others⟩
    · exact Or.inl a
    · exact Or.inr ⟨D,m,hit,fun q hq ne => ih _ (others q hq ne)⟩

theorem stage_mono {n m : Nat} (le : n≤m) (l : L V) (h : Stage G A n l) : Stage G A m l := by
  induction le with
  | refl => exact h
  | step _ ih => exact stage_next G A _ l ih

theorem exists_stage {l : L V} (forced : UPForces G A l) : ∃ n,Stage G A n l := by
  classical
  induction forced with
  | hyp h => exact ⟨0,h⟩
  | @unit D l hd hl others ih =>
    let dep (q : L V) := if h : q∈D ∧ q≠l then Nat.find (ih q h.1 h.2) else 0
    refine ⟨D.sup dep+1,Or.inr ⟨D,hd,hl,?_⟩⟩
    intro q hq ne
    have H : q∈D ∧ q≠l := ⟨hq,ne⟩
    have hit : Stage G A (dep q) (negLit q) := by
      simpa only [dep,dif_pos H] using Nat.find_spec (ih q hq ne)
    exact stage_mono G A (Finset.le_sup hq) _ hit

noncomputable def depth (l : L V) : Nat := by
  classical exact if h : ∃ n,Stage G A n l then Nat.find h else 0

def lowerSet [Fintype V] (f : L V → Nat) (l : L V) :=
  Finset.univ.filter (fun q => f q<f l)

theorem lower_card_lt [Fintype V] (f : L V → Nat) (l : L V) :
    (lowerSet f l).card < Fintype.card (L V) := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply lt_of_le_of_ne (Finset.filter_subset _ _)
  intro eq
  change lowerSet f l = (Finset.univ : Finset (L V)) at eq
  have h : l ∈ lowerSet f l := eq.symm ▸ Finset.mem_univ l
  exact (Nat.lt_irrefl _) (Finset.mem_filter.mp h).2

theorem lower_card_mono [Fintype V] (f : L V → Nat) {a b : L V} (h : f a<f b) :
    (lowerSet f a).card<(lowerSet f b).card := by
  classical
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro l m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp m).2).trans h⟩
  · intro eq
    have m : a∈lowerSet f b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [← eq] at m
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp m).2

def Ranked [Fintype V] (C : Clause V) : Prop :=
  ∃ (active : L V → Prop) (rank : L V → Nat),
    (∀ l,rank l<Fintype.card (L V)) ∧
    (∀ l,active l → l∈negLit '' (↑C : Set (L V)) ∨
      ∃ D∈G,l∈D ∧ ∀ q∈D,q≠l → active (negLit q) ∧ rank (negLit q)<rank l) ∧
    ∃ D∈G,∀ q∈D,active (negLit q)

theorem ranked_iff [Fintype V] (C : Clause V) : Ranked G C ↔ IsRUP G C := by
  classical
  let assumptions := negLit '' (↑C : Set (L V))
  constructor
  · rintro ⟨active,rank,_,why,D,mem,all⟩
    have lift (n : Nat) : ∀ l, rank l=n → active l → UPForces G assumptions l := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro l eq live
        rcases why l live with h | ⟨P,p,hit,rest⟩
        · exact .hyp h
        · apply UPForces.unit p hit
          intro q mq ne
          obtain ⟨on,lt⟩ := rest q mq ne
          exact ih _ (lt.trans_le eq.le) _ rfl on
    exact ⟨D,mem,fun q h => lift _ _ rfl (all q h)⟩
  · rintro ⟨D,mem,all⟩
    let used (l : L V) := ∃ n,Stage G assumptions n l
    let f := depth G assumptions
    refine ⟨used,fun l => (lowerSet f l).card,lower_card_lt f,?_,D,mem,?_⟩
    · intro l live
      change (∃ n,Stage G assumptions n l) at live
      have chosen : Stage G assumptions (f l) l := by
        simpa only [f,depth,dif_pos live] using Nat.find_spec live
      cases eq : f l with
      | zero => rw [eq] at chosen; exact Or.inl chosen
      | succ n =>
        rw [eq] at chosen
        rcases chosen with a | ⟨P,p,hit,rest⟩
        · exact Or.inl a
        · refine Or.inr ⟨P,p,hit,?_⟩
          intro q mq ne
          have st := rest q mq ne
          have u : used (negLit q) := ⟨n,st⟩
          change (∃ n,Stage G assumptions n (negLit q)) at u
          have small : f (negLit q)≤n := by
            simpa only [f,depth,dif_pos u] using Nat.find_min' u st
          exact ⟨u,lower_card_mono f (by omega)⟩
    · exact fun q h => exists_stage G assumptions (all q h)


def RankedRun [Fintype V] (F : Set (Clause V)) : List (Clause V) → Prop
  | [] => True
  | C :: cs => RankedRun F cs ∧ Ranked (F ∪ {D | D∈cs}) C

theorem rankedRun_iff [Fintype V] (F : Set (Clause V)) (cs : List (Clause V)) :
    RankedRun F cs ↔ IsRUPRun F cs := by
  induction cs with
  | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨a,b⟩
      exact .learn (ih.mp a) ((ranked_iff _ _).mp b)
    · intro r
      cases r with
      | learn a b => exact ⟨ih.mpr a,(ranked_iff _ _).mpr b⟩

private theorem finish_at_empty (F : Set (Clause V)) {cs : List (Clause V)}
    (r : IsRUPRun F cs) (m : (∅ : Clause V) ∈ cs) :
    ∃ t : List (Clause V), IsRUPRun F (∅ :: t) ∧ t.length + 1 ≤ cs.length := by
  induction r with
  | nil => simp at m
  | @learn cs c prev ok ih =>
    rcases List.mem_cons.mp m with eq | behind
    · subst c
      exact ⟨cs,.learn prev ok,le_rfl⟩
    · obtain ⟨t,rt,le⟩ := ih behind
      exact ⟨t,rt,le.trans (Nat.le_succ _)⟩

private theorem pad_after_empty (F : Set (Clause V)) (cs : List (Clause V))
    (r : IsRUPRun F (∅ :: cs)) (n : Nat) :
    ∃ t : List (Clause V), t.length = cs.length + n ∧ IsRUPRun F (∅ :: t) := by
  induction n with
  | zero => exact ⟨cs,by simp,r⟩
  | succ n ih =>
    obtain ⟨t,h,rt⟩ := ih
    refine ⟨∅ :: t,by simp [h,Nat.add_assoc],.learn rt ?_⟩
    refine ⟨∅,Or.inr (by simp),?_⟩
    simp

theorem capped_iff_exact_ranked [Fintype V] (F : Set (Clause V)) (cap : Nat) :
    (∃ cs : List (Clause V), IsRUPRun F cs ∧ (∅ : Clause V) ∈ cs ∧ cs.length ≤ cap) ↔
    ∃ t : List (Clause V), t.length + 1 = cap ∧ RankedRun F (∅ :: t) := by
  constructor
  · rintro ⟨cs,r,m,l⟩
    obtain ⟨t,rt,le⟩ := finish_at_empty F r m
    obtain ⟨u,hu,ru⟩ := pad_after_empty F t rt (cap-(t.length+1))
    exact ⟨u,by omega,(rankedRun_iff _ _).mpr ru⟩
  · rintro ⟨t,ht,rr⟩
    exact ⟨∅ :: t,(rankedRun_iff _ _).mp rr,by simp,by simpa using ht.le⟩

theorem physical_twelve :
    (¬ ∃ cs : List (Clause (Fin 5 × Fin 4)), IsRUPRun (PHP 5 4) cs ∧ ∅ ∈ cs ∧ cs.length ≤ 12) ↔
    ¬ ∃ t : List (Clause (Fin 5 × Fin 4)), t.length + 1 = 12 ∧ RankedRun (PHP 5 4) (∅ :: t) :=
  not_congr (capped_iff_exact_ranked _ _)

end PEqualNP.Outside.L_meta_9248_rank
