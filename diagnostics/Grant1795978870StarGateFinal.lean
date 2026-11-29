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

namespace PEqualNP.Outside.L_meta_18810.Blocker
abbrev V := Fin 26
abbrev I := Fin 13
abbrev M := Fin 14
def point (p : I) : V := Fin.castAdd 13 p
def line (l : I) : V := Fin.natAdd 13 l
def pair (p l : I) : Sym2 V := s(point p,line l)
def inc (p l : I) : Prop := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
instance (p l : I) : Decidable (inc p l) := by unfold inc; infer_instance
def choices : List (List I) := [[0, 1, 2, 3, 5, 6, 9, 10, 4, 12, 11, 7, 8], [1, 4, 3, 6, 0, 8, 2, 7, 9, 5, 10, 11, 12], [9, 2, 11, 12, 4, 5, 7, 3, 8, 10, 6, 1, 0], [3, 10, 5, 4, 7, 1, 6, 8, 11, 9, 0, 12, 2], [3, 10, 2, 6, 4, 1, 9, 7, 8, 5, 11, 12, 0], [1, 2, 3, 12, 7, 5, 6, 10, 4, 9, 0, 11, 8], [0, 4, 11, 3, 5, 6, 7, 8, 9, 12, 10, 1, 2], [9, 1, 5, 4, 0, 8, 2, 3, 11, 10, 6, 7, 12], [0, 2, 3, 6, 4, 1, 9, 8, 11, 5, 10, 7, 12], [1, 10, 3, 4, 0, 5, 9, 7, 8, 12, 6, 11, 2], [0, 10, 5, 6, 7, 8, 2, 3, 4, 9, 11, 1, 12], [9, 4, 2, 3, 5, 1, 6, 7, 11, 10, 0, 12, 8], [1, 4, 2, 12, 7, 6, 9, 3, 8, 5, 10, 11, 0], [0, 1, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12]]
def marks : List (List Nat) := [[9537, 8321, 6161, 10305, 8468, 548, 2088, 10770, 12820, 9256, 12610, 12834, 9602], [4642, 292, 802, 648, 2113, 12353, 68, 328, 66, 2180, 1041, 2072, 4116], [24, 6210, 9352, 1298, 5160, 1154, 4881, 33, 2440, 577, 2088, 1092, 584], [2180, 1560, 68, 4132, 642, 2328, 9346, 5252, 1057, 4370, 644, 385, 2081]]
def P (j : M) (l : I) : I := (choices.getD j.val []).getD l.val 0
def mask (c : Nat) (l : I) : Nat := (marks.getD c []).getD l.val 0
def choice (a b c d : I) : M :=
  ⟨Nat.log2 (16383 ^^^ (mask 0 a ||| mask 1 b ||| mask 2 c ||| mask 3 d))%14,by omega⟩

def star (a b c d : I) : Prop := (a=b ∧ a=c ∧ a=d) ∨ (a=b+1 ∧ a=c+3 ∧ a=d+9)
def avoids (j : M) (a b c d : I) : Prop :=
  P j a ≠ a ∧ P j b ≠ b+1 ∧ P j c ≠ c+3 ∧ P j d ≠ d+9
instance (a b c d : I) : Decidable (star a b c d) := by unfold star; infer_instance
instance (j : M) (a b c d : I) : Decidable (avoids j a b c d) := by unfold avoids; infer_instance
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem valid : ∀ j l, inc (P j l) l := by decide +kernel
theorem perms : ∀ j : M, ∀ l k : I, P j l=P j k → l=k := by decide +kernel
theorem apart : ∀ p l : I, point p ≠ line l := by decide +kernel
theorem eqPair (p l q k : I) : pair p l=pair q k ↔ p=q ∧ l=k := by
  change s(point p,line l) = s(point q,line k) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨a,b⟩|⟨a,_⟩)
    · exact ⟨Fin.ext (congrArg (fun z : V => z.val) a), Fin.ext (by have h := congrArg (fun z : V => z.val) b; change 13+l.val=13+k.val at h; omega)⟩
    · exact False.elim (apart _ _ a)
  · rintro ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩

def fourEdges (a b c d : I) : Finset (Sym2 V) :=
  {pair a a, pair (b+1) b, pair (c+3) c, pair (d+9) d}

theorem disjoint {a b c d : I} {j : M} (avo : avoids j a b c d) (l : I) :
    pair (P j l) l ∉ fourEdges a b c d := by
  have ⟨ha,hb,hc,hd⟩ := avo
  simp only [fourEdges,Finset.mem_insert,Finset.mem_singleton,eqPair]
  rintro (⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩)
  · exact ha h
  · exact hb h
  · exact hc h
  · exact hd h

theorem thirteen (j : M) (K : Finset V) (covers : ∀ l : I, point (P j l)∈K ∨ line l∈K) :
    13 ≤ K.card := by
  let pick (l : I) := if point (P j l) ∈ K then point (P j l) else line l
  have mem (l : I) : pick l ∈ K := by
    by_cases h : point (P j l) ∈ K
    · simpa [pick,h] using h
    · simpa [pick,h] using (covers l).resolve_left h
  have inj : Function.Injective pick := by
    intro l k h
    by_cases hl : point (P j l)∈K <;> by_cases hk : point (P j k)∈K <;>
      simp only [pick,hl,hk,ite_true,ite_false] at h
    · exact perms j l k (Fin.ext (congrArg (fun z : V => z.val) h))
    · exact False.elim (apart _ _ h)
    · exact False.elim (apart _ _ h.symm)
    · apply Fin.ext; have e := congrArg (fun z : V => z.val) h; change 13+l.val=13+k.val at e; omega
  let f (l : I) : {v // v∈K} := ⟨pick l,mem l⟩
  have ht := Fintype.card_le_of_injective f (fun x y eq => inj (congrArg Subtype.val eq))
  simpa using ht

private theorem page0 : ∀ b c d : I, star 0 b c d ∨ avoids (choice 0 b c d) 0 b c d := by decide +kernel
private theorem page1 : ∀ b c d : I, star 1 b c d ∨ avoids (choice 1 b c d) 1 b c d := by decide +kernel
private theorem page2 : ∀ b c d : I, star 2 b c d ∨ avoids (choice 2 b c d) 2 b c d := by decide +kernel
private theorem page3 : ∀ b c d : I, star 3 b c d ∨ avoids (choice 3 b c d) 3 b c d := by decide +kernel
private theorem page4 : ∀ b c d : I, star 4 b c d ∨ avoids (choice 4 b c d) 4 b c d := by decide +kernel
private theorem page5 : ∀ b c d : I, star 5 b c d ∨ avoids (choice 5 b c d) 5 b c d := by decide +kernel
private theorem page6 : ∀ b c d : I, star 6 b c d ∨ avoids (choice 6 b c d) 6 b c d := by decide +kernel
private theorem page7 : ∀ b c d : I, star 7 b c d ∨ avoids (choice 7 b c d) 7 b c d := by decide +kernel
private theorem page8 : ∀ b c d : I, star 8 b c d ∨ avoids (choice 8 b c d) 8 b c d := by decide +kernel
private theorem page9 : ∀ b c d : I, star 9 b c d ∨ avoids (choice 9 b c d) 9 b c d := by decide +kernel
private theorem page10 : ∀ b c d : I, star 10 b c d ∨ avoids (choice 10 b c d) 10 b c d := by decide +kernel
private theorem page11 : ∀ b c d : I, star 11 b c d ∨ avoids (choice 11 b c d) 11 b c d := by decide +kernel
private theorem page12 : ∀ b c d : I, star 12 b c d ∨ avoids (choice 12 b c d) 12 b c d := by decide +kernel

theorem certificate (a b c d : I) : star a b c d ∨ avoids (choice a b c d) a b c d := by
  fin_cases a <;> first | apply page0 | apply page1 | apply page2 | apply page3 | apply page4 | apply page5 | apply page6 | apply page7 | apply page8 | apply page9 | apply page10 | apply page11 | apply page12

theorem fourBlocker (a b c d : I) (K : Finset V) (small : K.card≤12)
  (covers : ∀ p l : I, inc p l → pair p l ∉ fourEdges a b c d → point p∈K ∨ line l∈K) :
  star a b c d := by
  rcases certificate a b c d with done | avoidsAll
  · exact done
  · have h := thirteen (choice a b c d) K (fun l =>
      covers _ _ (valid _ _) (disjoint avoidsAll l))
    omega


theorem offsetCover (d : I) (K : Finset V) (covers : ∀ l : I, point (l+d)∈K ∨ line l∈K) :
    13 ≤ K.card := by
  let pick (l : I) := if point (l+d) ∈ K then point (l+d) else line l
  have mem (l : I) : pick l ∈ K := by
    by_cases h : point (l+d) ∈ K
    · simpa [pick,h] using h
    · simpa [pick,h] using (covers l).resolve_left h
  have inj : Function.Injective pick := by
    intro l k h
    by_cases hl : point (l+d)∈K <;> by_cases hk : point (k+d)∈K <;>
      simp only [pick,hl,hk,ite_true,ite_false] at h
    · exact add_right_cancel (show l+d=k+d from Fin.ext (congrArg (fun z : V => z.val) h))
    · exact False.elim (apart _ _ h)
    · exact False.elim (apart _ _ h.symm)
    · apply Fin.ext; have e := congrArg (fun z : V => z.val) h; change 13+l.val=13+k.val at e; omega
  let f (l : I) : {v // v∈K} := ⟨pick l,mem l⟩
  have ht := Fintype.card_le_of_injective f (fun x y eq => inj (congrArg Subtype.val eq))
  simpa using ht

theorem cross (a b s t : I) (ne : s ≠ t) : pair (a+s) a ≠ pair (b+t) b := by
  intro eq
  obtain ⟨hp,hl⟩ := (eqPair _ _ _ _).mp eq
  subst b
  exact ne (add_left_cancel hp)
theorem countFour (a b c d : I) : (fourEdges a b c d).card=4 := by
  have sep (s t : I) (ne : s≠t) (u v : I) : pair (u+s) u ≠ pair (v+t) v := cross u v s t ne
  have ab := sep 0 1 (by decide) a b
  have ac := sep 0 3 (by decide) a c
  have ad := sep 0 9 (by decide) a d
  have bc := sep 1 3 (by decide) b c
  have bd := sep 1 9 (by decide) b d
  have cd := sep 3 9 (by decide) c d
  simp only [add_zero] at ab ac ad
  simp [fourEdges,ab,ac,ad,bc,bd,cd]
theorem everyBlocker (U : Finset (Sym2 V)) (sizeU : U.card=4) (K : Finset V) (small : K.card≤12)
    (covers : ∀ p l : I, inc p l → pair p l ∉ U → point p∈K ∨ line l∈K) :
    ∃ v : V, ∀ e∈U, v ∈ e := by
  have each (s : I) (isFlag : ∀ l : I, inc (l+s) l) :
      ∃ l : I, pair (l+s) l∈U := by
    by_contra absent
    push_neg at absent
    have h := offsetCover s K (fun l => covers _ _ (isFlag l) (absent l))
    omega
  obtain ⟨a,ha⟩ := each 0 (fun l => Or.inl (add_zero l))
  obtain ⟨b,hb⟩ := each 1 (fun _ => Or.inr (Or.inl rfl))
  obtain ⟨c,hc⟩ := each 3 (fun _ => Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨d,hd⟩ := each 9 (fun _ => Or.inr (Or.inr (Or.inr rfl)))
  simp only [add_zero] at ha
  have sub : fourEdges a b c d ⊆ U := by
    intro e he
    simp only [fourEdges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  have eq : fourEdges a b c d=U := Finset.eq_of_subset_of_card_le sub (by rw [countFour,sizeU])
  rw [←eq] at covers ⊢
  rcases fourBlocker a b c d K small covers with ⟨ab,ac,ad⟩ | ⟨ab,ac,ad⟩
  · refine ⟨line a,?_⟩
    intro e he
    simp only [fourEdges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [pair,←ab,←ac,←ad]
  · refine ⟨point a,?_⟩
    intro e he
    simp only [fourEdges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [pair,←ab,←ac,←ad]

end PEqualNP.Outside.L_meta_18810.Blocker


namespace PEqualNP.Outside.L_meta_18810.Charge
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_18810.Blocker (I point line pair)
theorem chartAdj : ∀ p l : I, Blocker.inc p l → G.Adj (point p) (line l) := by decide +kernel
theorem sharpAlternative (T : Circuit) (least : IsLeastAO G T) (top : TopForm G T)
    (small : T.size≤62) (two : 2≤(junk G T).card) :
    5 ≤ (Ustar G T).card ∨ ((Ustar G T).card=4 ∧ T.size=62 ∧
      (∃ v : V, ∀ e ∈ Ustar G T, v ∈ e) ∧ ∃ j, mixing G T={j} ∧ Ustar G T ⊆ gammaE G T j) := by
  by_cases large : 5 ≤ (Ustar G T).card
  · exact Or.inl large
  · have lower := (necessaryCharge T least top small two).1
    have four : (Ustar G T).card=4 := by omega
    obtain ⟨sizeT,_,_,_,_,K,cardK,cov⟩ := tightResidual T least top small two four
    refine Or.inr ⟨four,sizeT,?_,uniqueMix T least top small two four⟩
    apply Blocker.everyBlocker _ four K (by omega)
    intro p l i absent
    exact cov _ _ (chartAdj p l i) absent
end PEqualNP.Outside.L_meta_18810.Charge
