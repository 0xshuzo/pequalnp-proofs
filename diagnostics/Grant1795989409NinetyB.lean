import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17685
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev J := Fin 3
def point (t : I) (i : J) : I := t + ![0,1,4] i
def line (t : I) (j : J) : I := t + ![1,4,0] j
def diagonal (t : I) (i : J) : I × I := (point t i,line t i)
def val (C : Circuit) (a : Nat) (p l : I) : Bool :=
  PEqualNP.LowMerge.wireVal C (incidenceInput {p} {l}) a
def leaks (C : Circuit) (a : Nat) : Finset (I × I) :=
  Finset.univ.filter fun r => r.1 ∉ singerLines3 r.2 ∧ val C a r.1 r.2 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shape : ∀ t : I, ∀ i j : J, point t i ∈ singerLines3 (line t j) ↔ i≠j := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separate : ∀ t u : I, ∀ i j : J, diagonal t i = diagonal u j → t=u := by decide +kernel

theorem cleanCrown (C : Circuit) (a : Nat)
    (small : (leaks C a).card≤12)
    (good : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit)) :
    ∃ t : I, ∀ i j : J, val C a (point t i) (line t j) = decide (i≠j) := by
  classical
  have clean : ∃ t : I, ∀ i : J, diagonal t i ∉ leaks C a := by
    by_contra! bad
    choose idx hi using bad
    let f (t : I) := diagonal t (idx t)
    have inj : Function.Injective f := fun t u eq => separate t u _ _ eq
    have bound := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=leaks C a) f
      (fun i _ => hi i) inj.injOn
    simp only [Finset.card_univ,Fintype.card_fin] at bound
    omega
  obtain ⟨t,ht⟩ := clean
  refine ⟨t,fun i j => ?_⟩
  by_cases eq : i=j
  · subst j
    simp only [ne_eq,not_true_eq_false,decide_false]
    cases hv : val C a (point t i) (line t i) with
    | false => rfl
    | true =>
      exact False.elim (ht i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => ((shape t i i).mp h) rfl,hv⟩))
  · simp only [decide_eq_true eq]
    exact good _ _ ((shape t i j).mpr eq)

abbrev Shape := Fin 18
abbrev Tag := Shape × I
def rotP : Shape → J → I := ![![0,1,2],![0,1,4],![0,1,5],![0,1,6],![0,1,7],![0,1,8],![0,1,10],![0,1,11],![0,2,4],![0,2,5],![0,2,6],![0,2,7],![0,2,9],![0,2,10],![0,3,6],![0,3,7],![0,3,8],![0,4,8]]
def rotL : Shape → J → I := ![![1,12,0],![1,4,0],![5,4,0],![5,10,0],![11,4,0],![5,12,0],![1,10,0],![11,10,0],![1,4,12],![2,4,12],![6,10,12],![6,4,12],![6,0,12],![1,10,12],![3,10,0],![7,4,0],![7,12,0],![8,12,4]]
def pp (k : Tag) (i : J) : I := k.2+rotP k.1 i
def ll (k : Tag) (i : J) : I := k.2+rotL k.1 i
def bar (k : Tag) (i : J) : I × I := (pp k i,ll k i)
def touches (e : I×I) (k : Tag) := ∃ i : J, bar k i=e
instance (e : I×I) (k : Tag) : Decidable (touches e k) := inferInstanceAs (Decidable (∃ i:J,_))
def spoiled (S : Finset (I×I)) := S.biUnion fun e => Finset.univ.filter (touches e)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem flags (k : Shape) : ∀ t : I,∀ i j : J, pp (k,t) i ∈ singerLines3 (ll (k,t) j) ↔ i≠j := by
  fin_cases k <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem six (p : I) : ∀ l : I, (Finset.univ.filter (touches (p,l))).card ≤ 6 := by
  fin_cases p <;> decide +kernel
theorem damage (S : Finset (I×I)) : (spoiled S).card≤S.card*6 := by
  calc
    _ ≤ ∑ e∈S, (Finset.univ.filter (touches e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e∈S, 6 := Finset.sum_le_sum fun e _ => six e.1 e.2
    _ = _ := by simp
def cleanOn (k : Tag) (C : Circuit) (a : Nat) := ∀ i j : J,val C a (pp k i) (ll k j)=decide (i≠j)
theorem cleanOutside (S : Finset (I×I)) (k : Tag) (outside : k∉spoiled S) (C : Circuit) (a : Nat)
    (sub : leaks C a ⊆ S) (ok : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit)) : cleanOn k C a := by
  intro i j
  by_cases eq : i=j
  · subst j
    simp only [ne_eq,not_true_eq_false,decide_false]
    cases hv : val C a (pp k i) (ll k i) with
    | false => rfl
    | true =>
      exfalso
      apply outside
      apply Finset.mem_biUnion.mpr
      refine ⟨bar k i,sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hv⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,rfl⟩⟩⟩
      exact fun h => (flags k.1 k.2 i i).mp h rfl
  · simp only [decide_eq_true eq]
    exact ok _ _ ((flags k.1 k.2 i j).mpr eq)
theorem survivorCount (S : Finset (I×I)) : 234 ≤ (Finset.univ \ spoiled S).card + 6*S.card := by
  have bound := damage S
  have tot : (Finset.univ : Finset Tag).card=234 := by simp [Tag,Shape,I]
  rw [Finset.card_sdiff,Finset.inter_univ,tot]
  omega
theorem sharedCrowns (C : Circuit) (a b : Nat)
    (ha : RightOnIncidentPairs singerLines3 (⟨C.gates,a⟩ : Circuit))
    (hb : RightOnIncidentPairs singerLines3 (⟨C.gates,b⟩ : Circuit))
    (la : (leaks C a).card≤12) (lb : (leaks C b).card≤12) :
    ∃ K : Finset Tag, 90≤K.card ∧ ∀ k∈K, cleanOn k C a ∧ cleanOn k C b := by
  let S := leaks C a ∪ leaks C b
  refine ⟨Finset.univ \ spoiled S,?_,?_⟩
  · have h := survivorCount S
    have sum : S.card ≤ (leaks C a).card + (leaks C b).card := Finset.card_union_le _ _
    omega
  · intro k hk
    have out := (Finset.mem_sdiff.mp hk).2
    exact ⟨cleanOutside S k out C a Finset.subset_union_left ha,cleanOutside S k out C b Finset.subset_union_right hb⟩
end PEqualNP.Outside.L_meta_17685
