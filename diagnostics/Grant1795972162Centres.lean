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
