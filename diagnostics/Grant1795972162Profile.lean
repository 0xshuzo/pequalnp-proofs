import PEqualNP.Defs

namespace G17171.Cover

open PEqualNP.EdgeOwnership

def El : List (ℕ × ℕ) := [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7), (4, 8),
  (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]

-- a set of vertices covers every listed edge
abbrev cov (T : Finset (Fin 11)) : Prop :=
  ∀ e ∈ El, (∃ v ∈ T, v.val = e.1) ∨ (∃ v ∈ T, v.val = e.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tau_dec : ∀ T : Finset (Fin 11), ¬ (T.card ≤ 6 ∧ cov T) := by
  decide +kernel

theorem tau (T : Finset (Fin 11)) (h : cov T) : 7 ≤ T.card := by
  by_contra hc
  exact tau_dec T ⟨by omega, h⟩

theorem hEl : ∀ e ∈ El, e.1 < 11 ∧ e.2 < 11 ∧ e.1 ≠ e.2 := by decide

theorem main : ∀ (D : Finset (Sym2 (Fin 11))) (S : Finset (Fin 11)),
    ((edgeGraph 11 El).deleteEdges ↑D).IsVertexCover ↑S → 7 ≤ S.card + D.card := by
  intro D S hS
  classical
  let T : Finset (Fin 11) := S ∪ D.image (fun e => (Quot.out e).1)
  have hT : cov T := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hEl e he
    let a : Fin 11 := ⟨e.1, h1⟩
    let b : Fin 11 := ⟨e.2, h2⟩
    have hab : (edgeGraph 11 El).Adj a b := by
      refine ⟨fun h => h3 (congrArg Fin.val h), Or.inl ?_⟩
      exact he
    by_cases hd : s(a, b) ∈ D
    · -- the chosen endpoint of this deleted edge is in T
      obtain ⟨p, hp⟩ : ∃ p : Fin 11 × Fin 11, p = Quot.out (s(a, b) : Sym2 (Fin 11)) := ⟨_, rfl⟩
      have hq : s(p.1, p.2) = s(a, b) := by
        rw [hp]; exact Quot.out_eq (s(a, b) : Sym2 (Fin 11))
      have hmem : p.1 ∈ T :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hd, by rw [hp]⟩)
      rcases Sym2.eq_iff.mp hq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl ⟨_, hmem, by rw [h]⟩
      · exact Or.inr ⟨_, hmem, by rw [h]⟩
    · have hadj : ((edgeGraph 11 El).deleteEdges ↑D).Adj a b :=
        (SimpleGraph.deleteEdges_adj).mpr ⟨hab, hd⟩
      rcases hS hadj with h | h
      · exact Or.inl ⟨a, Finset.mem_union_left _ h, rfl⟩
      · exact Or.inr ⟨b, Finset.mem_union_left _ h, rfl⟩
  have h7 := tau T hT
  have hc : T.card ≤ S.card + D.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  omega


end G17171.Cover

namespace G17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
abbrev V := Fin 11
abbrev E := Sym2 V
abbrev board := edgeGraph 11 Cover.El
noncomputable abbrev pay (C : Circuit) := 2*(centreless board C).card + (orN board C \ lam board C).card
def touches (K : Finset V) (e : E) : Prop := ∃ v ∈ K, v ∈ e

theorem centres {ι : Type} [DecidableEq ι] (A : Finset ι) (S : Finset E) (F : ι → Finset E)
    (covered : ∀ e ∈ S, ∃ j ∈ A, e ∈ F j)
    (stars : ∀ j ∈ A, ∃ v : V, ∀ e ∈ F j, v ∈ e) :
    ∃ K : Finset V, K.card ≤ A.card ∧ ∀ e ∈ S, touches K e := by
  classical
  let f : ι → V := fun j => if h : j ∈ A then Classical.choose (stars j h) else 0
  refine ⟨A.image f, Finset.card_image_le, ?_⟩
  intro e he
  obtain ⟨j,hj,hit⟩ := covered e he
  refine ⟨f j, Finset.mem_image.mpr ⟨j,hj,rfl⟩, ?_⟩
  simpa only [f,dif_pos hj] using Classical.choose_spec (stars j hj) e hit

theorem coverLoss (S : Finset E) (hs : S ⊆ board.edgeFinset) (K : Finset V)
    (covered : ∀ e ∈ S, touches K e) : S.card ≤ K.card + 9 := by
  classical
  let M := board.edgeFinset \ S
  have cap : (board.deleteEdges (↑M : Set E)).IsVertexCover (↑K : Set V) := by
    intro a b hab
    obtain ⟨adj,keep⟩ := SimpleGraph.deleteEdges_adj.mp hab
    have edge : s(a,b) ∈ board.edgeFinset := SimpleGraph.mem_edgeFinset.mpr adj
    have mem : s(a,b) ∈ S := by
      by_contra hm
      exact keep (Finset.mem_sdiff.mpr ⟨edge,hm⟩)
    obtain ⟨v,hv,hEnd⟩ := covered _ mem
    rcases Sym2.mem_iff.mp hEnd with h | h <;> subst v
    · exact Or.inl hv
    · exact Or.inr hv
  have hτ := Cover.main M K cap
  have hc : M.card = board.edgeFinset.card - S.card := Finset.card_sdiff_of_subset hs
  have allEdges : board.edgeFinset.card = 16 := by decide +kernel
  have h16 := Finset.card_le_card hs
  omega

theorem window (C : Circuit) (S : Finset E) (A : Finset ℕ)
    (sub : S ⊆ Ustar board C)
    (balance : S.card + (junk board C).card = (Ustar board C).card + A.card)
    (cov : ∀ e ∈ S, ∃ g ∈ A, e ∈ S ∩ gammaE board C g)
    (star : ∀ g ∈ A, ∃ h : V, ∀ e ∈ S ∩ gammaE board C g, h ∈ e) :
    ∃ K : Finset V, K.card ≤ A.card ∧ (∀ e ∈ S, touches K e) ∧
      S.card ≤ K.card+9 ∧ (Ustar board C).card + A.card ≤ (junk board C).card + K.card + 9 ∧
      (S.card ≤ 2*(centreless board C).card+A.card+(orN board C \ lam board C).card ↔
        (Ustar board C).card ≤ (junk board C).card + pay C) := by
  obtain ⟨K,n,hits⟩ := centres A S _ cov star
  have upper := coverLoss S (fun _ h => (Finset.mem_sdiff.mp (sub h)).1) K hits
  refine ⟨K,n,hits,upper,by omega,?_⟩
  unfold pay
  omega

end G17171

namespace Profile17171
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership G17171

def pair : Fin 16 → V × V := fun i => ([
(0,9), (0,10), (1,4), (1,8), (2,5), (2,10), (3,6), (3,7), (4,8), (4,10), (5,8), (5,9), (6,7), (6,10), (7,9), (8,9)] : List (V × V)).getD i.val (0,0)
def edge (i : Fin 16) : E := s((pair i).1,(pair i).2)
def ed (K : Finset V) := (Finset.univ : Finset (Fin 16)).filter fun i =>
  (pair i).1∈K ∨ (pair i).2∈K
def low : Finset V := {0,1,2,3}
def left : Finset V := {0,1,2,3,4}
def right : Finset V := {5,6,7,8,9,10}
def seeds : List (Finset V) := [
∅, {0}, {1}, {0,1}, {2}, {0,2}, {1,2}, {0,1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {0,2,3}, {1,2,3}, {0,1,2,3}, {4}, {0,4}, {1,4}, {0,1,4}, {2,4}, {0,2,4}, {1,2,4}, {0,1,2,4}, {3,4}, {0,3,4}, {1,3,4}, {0,1,3,4}, {2,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}]
def seed (i : Fin 32) := seeds.getD i.val ∅
def extra : Nat → Nat → Nat
  | 0, 0 => 0
  | 1, 0 => 3
  | 1, 1 => 1
  | 2, 0 => 6
  | 2, 1 => 4
  | 2, 2 => 2
  | 3, 0 => 8
  | 3, 1 => 7
  | 3, 2 => 5
  | 3, 3 => 3
  | 4, 0 => 9
  | 4, 1 => 9
  | 4, 2 => 8
  | 4, 3 => 6
  | 4, 4 => 4
  | 5, 0 => 9
  | 5, 1 => 9
  | 5, 2 => 9
  | 5, 3 => 8
  | 5, 4 => 6
  | 6, 0 => 9
  | 6, 1 => 9
  | 6, 2 => 9
  | 6, 3 => 9
  | 6, 4 => 7
  | 7, 0 => 9
  | 7, 1 => 9
  | 7, 2 => 9
  | 7, 3 => 9
  | 7, 4 => 8
  | 8, 1 => 8
  | 8, 2 => 8
  | 8, 3 => 8
  | 8, 4 => 8
  | 9, 2 => 7
  | 9, 3 => 7
  | 9, 4 => 7
  | 10, 3 => 6
  | 10, 4 => 6
  | 11, 4 => 5
  | _, _ => 0
def ok (K : Finset V) : Prop := (ed K).card ≤ K.card + extra K.card (K ∩ low).card
instance (K : Finset V) : Decidable (ok K) := by unfold ok; infer_instance

def sectionOk (i : Fin 32) := ∀ t∈right.powerset, ok (seed i ∪ t)
instance (i : Fin 32) : Decidable (sectionOk i) := by unfold sectionOk; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seedComplete : ∀ k∈left.powerset, ∃ i : Fin 32, seed i=k := by decide +kernel

theorem partition : left ∪ right=Finset.univ := by decide +kernel

theorem rows : board.edgeFinset=Finset.univ.image edge := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price0 : sectionOk 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price1 : sectionOk 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price2 : sectionOk 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price3 : sectionOk 3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price4 : sectionOk 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price5 : sectionOk 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price6 : sectionOk 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price7 : sectionOk 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price8 : sectionOk 8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price9 : sectionOk 9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price10 : sectionOk 10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price11 : sectionOk 11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price12 : sectionOk 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price13 : sectionOk 13 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price14 : sectionOk 14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price15 : sectionOk 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price16 : sectionOk 16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price17 : sectionOk 17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price18 : sectionOk 18 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price19 : sectionOk 19 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price20 : sectionOk 20 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price21 : sectionOk 21 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price22 : sectionOk 22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price23 : sectionOk 23 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price24 : sectionOk 24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price25 : sectionOk 25 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price26 : sectionOk 26 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price27 : sectionOk 27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price28 : sectionOk 28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price29 : sectionOk 29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price30 : sectionOk 30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price31 : sectionOk 31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem price (i : Fin 32) : sectionOk i := by
  fin_cases i
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10
  · exact price11
  · exact price12
  · exact price13
  · exact price14
  · exact price15
  · exact price16
  · exact price17
  · exact price18
  · exact price19
  · exact price20
  · exact price21
  · exact price22
  · exact price23
  · exact price24
  · exact price25
  · exact price26
  · exact price27
  · exact price28
  · exact price29
  · exact price30
  · exact price31

theorem actual (K : Finset V) : ok K := by
  let L := K ∩ left
  let R := K ∩ right
  have memL : L∈left.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have memR : R∈right.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  obtain ⟨i,hi⟩ := seedComplete L memL
  have eq : L ∪ R=K := by
    dsimp [L,R]
    rw [← Finset.inter_union_distrib_left,partition,Finset.inter_univ]
  simpa only [hi,eq] using price i R memR

theorem load (S : Finset E) (sub : S⊆board.edgeFinset) (K : Finset V)
    (hit : ∀ e∈S, touches K e) : S.card ≤ K.card+extra K.card (K∩low).card := by
  classical
  have inc : S ⊆ (ed K).image edge := by
    intro e he
    have mem := sub he
    rw [rows] at mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨v,hk,hv⟩ := hit _ he
    have terms : v=(pair i).1 ∨ v=(pair i).2 := Sym2.mem_iff.mp hv
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rcases terms with h|h
    · exact Or.inl (h ▸ hk)
    · exact Or.inr (h ▸ hk)
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (actual K))

theorem marked (C : Circuit) (S : Finset E) (A : Finset Nat) (sub : S⊆Ustar board C)
    (covered : ∀ e∈S, ∃ j∈A, e∈S∩gammaE board C j)
    (stars : ∀ j∈A, ∃ c : V, ∀ e∈S∩gammaE board C j,c∈e) :
    ∃ K : Finset V, K.card≤A.card ∧ (∀ e∈S, touches K e) ∧
      S.card≤K.card+extra K.card (K∩low).card := by
  obtain ⟨K,small,hit⟩ := centres A S _ covered stars
  exact ⟨K,small,hit,load S (fun _ he => (Finset.mem_sdiff.mp (sub he)).1) K hit⟩

end Profile17171
