import PEqualNP.Outside.L_meta_6240
import PEqualNP.Outside.L_meta_1491
import PEqualNP.Outside.L_meta_6838
import PEqualNP.Outside.L_meta_18800
import PEqualNP.Outside.L_meta_1527
import PEqualNP.Outside.L_meta_8567
import PEqualNP.Outside.L_meta_8725
import PEqualNP.Outside.L_meta_8933
import PEqualNP.Outside.L_meta_6369
namespace PEqualNP.Outside.L_meta_18810.Charge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm PEqualNP.ReadK
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev V := Fin 26
def edges : List (Nat × Nat) := [(0, 13), (0, 17), (0, 23), (0, 25), (1, 13), (1, 14), (1, 18), (1, 24), (2, 14), (2, 15), (2, 19), (2, 25), (3, 13), (3, 15), (3, 16), (3, 20), (4, 14), (4, 16), (4, 17), (4, 21), (5, 15), (5, 17), (5, 18), (5, 22), (6, 16), (6, 18), (6, 19), (6, 23), (7, 17), (7, 19), (7, 20), (7, 24), (8, 18), (8, 20), (8, 21), (8, 25), (9, 13), (9, 19), (9, 21), (9, 22), (10, 14), (10, 20), (10, 22), (10, 23), (11, 15), (11, 21), (11, 23), (11, 24), (12, 16), (12, 22), (12, 24), (12, 25)]
def rel (a b : V) := (a.val,b.val) ∈ edges ∨ (b.val,a.val) ∈ edges
instance (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance
def G : SimpleGraph V where
  Adj := rel
  symm := ⟨fun a b h => Or.symm h⟩
  loopless := by
    have h : ∀ a : V, ¬rel a a := by decide +kernel
    exact ⟨h⟩
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (rel a b))
theorem flagMatrix : ∀ a b : V, (a.val,b.val) ∈ edges ↔
    ∃ p l : Fin 13, (p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9) ∧
      a=Fin.castAdd 13 p ∧ b=Fin.natAdd 13 l := by decide +kernel

theorem c4 : NoFourCycle G := by decide +kernel
theorem edgeCount : G.edgeFinset.card = 52 := by decide +kernel
def leftPoint (i : Fin 13) : V := Fin.castAdd 13 i

def rightLine (i : Fin 13) : V := ⟨13+i.val,by omega⟩

private theorem matched : ∀ i : Fin 13, G.Adj (leftPoint i) (rightLine i) := by decide +kernel

private theorem apart : ∀ i j : Fin 13, i ≠ j →
    leftPoint i ≠ leftPoint j ∧ leftPoint i ≠ rightLine j ∧
    rightLine i ≠ leftPoint j ∧ rightLine i ≠ rightLine j := by decide +kernel

theorem coverCount (S : Finset V) (covers : ∀ a b : V, G.Adj a b → a ∈ S ∨ b ∈ S) :
    13 ≤ S.card := by
  let pick (i : Fin 13) : V := if leftPoint i ∈ S then leftPoint i else rightLine i
  have chosen (i : Fin 13) : pick i ∈ S := by
    by_cases h : leftPoint i ∈ S
    · simpa [pick,h] using h
    · simpa [pick,h] using (covers _ _ (matched i)).resolve_left h
  have injective : Function.Injective pick := by
    intro i j eq
    by_contra ne
    obtain ⟨hll,hlr,hrl,hrr⟩ := apart i j ne
    by_cases hi : leftPoint i ∈ S <;> by_cases hj : leftPoint j ∈ S <;>
      simp only [pick,hi,hj,ite_true,ite_false] at eq
    · exact hll eq
    · exact hlr eq
    · exact hrl eq
    · exact hrr eq
  let f (i : Fin 13) : {v // v ∈ S} := ⟨pick i,chosen i⟩
  have bound := Fintype.card_le_of_injective f (fun i j eq =>
    injective (congrArg Subtype.val eq))
  simpa using bound

theorem lower (C : Circuit) (ao : IsAO2 26 C) (r : IsReadK 26 C 1)
    (ok : ∀ x : V → Bool, C.eval (List.ofFn x)=true ↔ ∃ a b : V,(a.val,b.val)∈edges ∧ x a=true ∧ x b=true) : 64 ≤ C.size := by
  have h (x : V → Bool) : circuitFun 26 C x = decide (∃ a b : V, G.Adj a b ∧ x a=true ∧ x b=true) := by
    apply Bool.eq_iff_iff.mpr
    change C.eval (List.ofFn x)=true ↔ _
    rw [decide_eq_true_eq,ok]
    constructor
    · rintro ⟨a,b,ab,ha,hb⟩
      exact ⟨a,b,Or.inl ab,ha,hb⟩
    · rintro ⟨a,b,ab,ha,hb⟩
      rcases ab with ab | ba
      · exact ⟨a,b,ab,ha,hb⟩
      · exact ⟨b,a,ba,hb,ha⟩
  obtain ⟨S,hS,hcost⟩ := PEqualNP.Outside.L_meta_6369 26 G C c4 ao h r
  have hs := coverCount S hS
  rw [edgeCount] at hcost
  omega

open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def repeatedPair (C : Circuit) : Prop :=
  ∃ j < C.size, (gateAt C j).op = GateOp.and ∧ ¬ BelowF G C j ∧
    ∃ a b c d : V, G.Adj a b ∧ G.Adj c d ∧ s(a,b) ≠ s(c,d) ∧
      readsAtMost C 26 [a.val,b.val] 1 = false ∧
      readsAtMost C 26 [c.val,d.val] 1 = false ∧
      gateVal 26 C j (pairInput a b) = true ∧ gateVal 26 C j (pairInput c d) = true

theorem normalizeCounterexample (C : Circuit) (m : Monotone2 C) (small : C.size ≤ 62)
    (ok : ∀ x : V → Bool, C.eval (List.ofFn x)=true ↔
      ∃ a b : V,(a.val,b.val)∈edges ∧ x a=true ∧ x b=true) :
    ∃ T : Circuit, IsLeastAO G T ∧ TopForm G T ∧ T.size ≤ 62 ∧
      2 ≤ (junk G T).card ∧ repeatedPair T := by
  have computed (x : V → Bool) : C.eval (List.ofFn x) = true ↔
      ∃ a b : V, G.Adj a b ∧ x a=true ∧ x b=true := by
    rw [ok]
    constructor
    · rintro ⟨a,b,ab,ha,hb⟩
      exact ⟨a,b,Or.inl ab,ha,hb⟩
    · rintro ⟨a,b,ab,ha,hb⟩
      rcases ab with ab | ba
      · exact ⟨a,b,ab,ha,hb⟩
      · exact ⟨b,a,ba,hb,ha⟩
  have nonempty : G.edgeFinset.Nonempty := Finset.card_pos.mp (by rw [edgeCount]; decide)
  obtain ⟨D,ao,agree,sz⟩ := PEqualNP.Outside.L_meta_1527 26 G inferInstance C m computed
  obtain ⟨T,least,top,szT⟩ := PEqualNP.Outside.L_meta_8567 26 G D nonempty ao agree
  have sz' : T.size ≤ 62 := by omega
  have pair : repeatedPair T := by
    by_contra none
    obtain ⟨S,covers,hcost⟩ := PEqualNP.Outside.L_meta_8933 26 G T c4 nonempty
      least.1 least.2.1 none
    have atLeast := coverCount S covers
    rw [edgeCount] at hcost
    omega
  have large : 2 ≤ (junk G T).card := by
    have bip : ∀ a b : V, G.Adj a b → decide (13 ≤ a.val) ≠ decide (13 ≤ b.val) := by
      decide +kernel
    have nonunit := PEqualNP.Outside.L_meta_8725 26 G T (fun a => decide (13 ≤ a.val)) bip c4 least
    obtain ⟨j,hj,hop,notBelow,_⟩ := pair
    unfold BelowF at notBelow
    push_neg at notBelow
    obtain ⟨x,hx,hf⟩ := notBelow
    have hfalse : graphFun G ∅ x = false := by
      cases e : graphFun G ∅ x <;> simp_all
    have member : j ∈ junk G T := by
      change j ∈ (Finset.range T.gates.length).filter _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr hj,hop,hj,x,hx,hfalse⟩
    have positive := Finset.card_pos.mpr (show (junk G T).Nonempty from ⟨j,member⟩)
    omega
  exact ⟨T,least,top,sz',large,pair⟩


private def incident (v : V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => v ∈ e

private theorem degreeLimit : ∀ v : V, (incident v).card ≤ 4 := by decide +kernel

theorem coverAfterDeleting (U : Finset (Sym2 V)) (K : Finset V)
    (cover : ∀ u v : V, G.Adj u v → s(u,v) ∉ U → u ∈ K ∨ v ∈ K) :
    52 ≤ 4*K.card + U.card := by
  classical
  have included : G.edgeFinset ⊆ U ∪ K.biUnion incident := by
    intro e he
    by_cases eu : e ∈ U
    · exact Finset.mem_union_left _ eu
    · apply Finset.mem_union_right
      induction e using Sym2.ind with
      | _ u v =>
        rcases cover u v (SimpleGraph.mem_edgeFinset.mp he) eu with hu | hv
        · exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨he,by simp⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨he,by simp⟩⟩
  have a := Finset.card_le_card included
  have b := Finset.card_union_le U (K.biUnion incident)
  have c := Finset.card_biUnion_le_card_mul K incident 4 (fun v _ => degreeLimit v)
  rw [edgeCount] at a
  omega

theorem necessaryCharge (T : Circuit) (least : IsLeastAO G T) (top : TopForm G T)
    (small : T.size ≤ 62) (two : 2 ≤ (junk G T).card) :
    4 ≤ (Ustar G T).card ∧
    4 * (2 * (centreless G T).card + (junk G T).card + (orN G T \ lam G T).card) + 8
      ≤ 5 * (Ustar G T).card := by
  have nonempty : G.edgeFinset.Nonempty := Finset.card_pos.mp (by rw [edgeCount]; decide)
  obtain ⟨K,covers,count⟩ := PEqualNP.Outside.L_meta_18800 26 G T c4 least top
  have geom := coverAfterDeleting (Ustar G T) K covers
  have sum := (PEqualNP.Outside.L_meta_1491 26 G T c4 nonempty least top).1
  rw [edgeCount] at sum
  have budget : 4 * (2 * (centreless G T).card + (junk G T).card + (orN G T \ lam G T).card) + 8
      ≤ 5 * (Ustar G T).card := by omega
  have positive : 0 < (Ustar G T).card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp positive
  have extra : 1 ≤ 2 * (centreless G T).card + (orN G T \ lam G T).card := by
    induction e using Sym2.ind with
    | _ u v => exact PEqualNP.Outside.L_meta_6838 26 G T c4 nonempty least top u v he
  exact ⟨by omega,budget⟩

theorem tightResidual (T : Circuit) (least : IsLeastAO G T) (top : TopForm G T)
    (small : T.size≤62) (two : 2≤(junk G T).card) (four : (Ustar G T).card=4) :
    T.size=62 ∧ (tops G T \ centreless G T).card=12 ∧ (centreless G T).card=0 ∧
    (junk G T).card=2 ∧ (orN G T \ lam G T).card=1 ∧
    (∃ K : Finset V, K.card=12 ∧ ∀ u v : V, G.Adj u v → s(u,v) ∉ Ustar G T → u ∈ K ∨ v ∈ K) := by
  have nonempty : G.edgeFinset.Nonempty := Finset.card_pos.mp (by rw [edgeCount]; decide)
  obtain ⟨K,covers,count⟩ := PEqualNP.Outside.L_meta_18800 26 G T c4 least top
  have geom := coverAfterDeleting (Ustar G T) K covers
  have sum := (PEqualNP.Outside.L_meta_1491 26 G T c4 nonempty least top).1
  rw [edgeCount] at sum
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (Ustar G T).card by omega)
  have extra : 1 ≤ 2 * (centreless G T).card + (orN G T \ lam G T).card := by
    induction e using Sym2.ind with
    | _ u v => exact PEqualNP.Outside.L_meta_6838 26 G T c4 nonempty least top u v he
  exact ⟨by omega,by omega,by omega,by omega,by omega,K,by omega,covers⟩

theorem jointFiring (T : Circuit) (least : IsLeastAO G T) (top : TopForm G T)
    (small : T.size ≤ 62) (two : 2 ≤ (junk G T).card) :
    ∃ j ∈ centreless G T ∪ junk G T ∪ mixing G T,
      2 ≤ (gammaE G T j ∩ Ustar G T).card := by
  by_contra no
  push_neg at no
  have single : ∀ j ∈ centreless G T ∪ junk G T ∪ mixing G T,
      (gammaE G T j ∩ Ustar G T).card ≤ 1 := by
    intro j mem
    have := no j mem
    omega
  have twice := PEqualNP.Outside.L_meta_6240 26 G T least top single
  have budget := (necessaryCharge T least top small two).2
  omega


theorem uniqueMix (T : Circuit) (least : IsLeastAO G T) (top : TopForm G T)
    (small : T.size≤62) (two : 2≤(junk G T).card) (four : (Ustar G T).card=4) :
    ∃ j, mixing G T={j} ∧ Ustar G T ⊆ gammaE G T j := by
  obtain ⟨_,_,empty,_,one,_⟩ := tightResidual T least top small two four
  have ec : centreless G T=∅ := Finset.card_eq_zero.mp empty
  have dispatch {e} (he : e ∈ Ustar G T) :
      ∃ j ∈ mixing G T, e ∈ gammaE G T j := by
    rcases PEqualNP.Outside.L_meta_6240.ustarCover least top he with c | ⟨_,m⟩
    · simp [ec] at c
    · obtain ⟨j,hj,act⟩ := Finset.mem_biUnion.mp m
      exact ⟨j,hj,(Finset.mem_inter.mp act).1⟩
  have bound : (mixing G T).card ≤ (orN G T \ lam G T).card :=
    Finset.card_le_card (fun _ hm => PEqualNP.Outside.L_meta_6240.mixingNotLam hm)
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (Ustar G T).card by omega)
  obtain ⟨j,hj,_⟩ := dispatch he
  have pos := Finset.card_pos.mpr (show (mixing G T).Nonempty from ⟨j,hj⟩)
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show (mixing G T).card=1 by omega)
  refine ⟨g,hg,?_⟩
  intro f hf
  obtain ⟨k,hk,act⟩ := dispatch hf
  rw [hg,Finset.mem_singleton] at hk
  simpa only [hk] using act

end PEqualNP.Outside.L_meta_18810.Charge
