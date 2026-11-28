import PEqualNP.Defs
namespace PEqualNP.Outside.ExteriorCredit9838
variable {V : Type} [DecidableEq V]
def Charged (A : Set (Finset V)) (n : Nat) : Prop :=
  ∀ T : Finset (Finset V), (∀ s ∈ T,s ∈ A) → (T.biUnion id).card ≤ T.card+n

theorem start (A : Set (Finset V)) (small : ∀ s ∈ A,s.card ≤ 1) : Charged A 0 := by
  intro T all
  have h : ∑ s ∈ T, (id s).card ≤ ∑ s ∈ T, 1 := by
    apply Finset.sum_le_sum
    intro s hs
    exact small s (all s hs)
  have b : (T.biUnion id).card ≤ ∑ s ∈ T, (id s).card :=
    Finset.card_biUnion_le (s := T) (t := (id : Finset V → Finset V))
  have hc : (∑ _s ∈ T, (1 : Nat)) = T.card := by simp
  omega

theorem step {A : Set (Finset V)} {n : Nat} (old : Charged A n)
    (p q u : Finset V) (hp : p ∈ A) (hq : q ∈ A) (dep : u ⊆ p ∪ q) :
    Charged (insert u A) (n+1) := by
  classical
  intro T inc
  by_cases hu : u ∈ T
  · let W := insert p (insert q (T.erase u))
    have all : ∀ s ∈ W, s ∈ A := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl|hs
      · exact hp
      rcases Finset.mem_insert.mp hs with rfl|hs
      · exact hq
      have em := Finset.mem_erase.mp hs
      exact (Set.mem_insert_iff.mp (inc s em.2)).resolve_left em.1
    have bound := old W all
    have incl : T.biUnion id ⊆ W.biUnion id := by
      intro v hv
      obtain ⟨s,st,x⟩ := Finset.mem_biUnion.mp hv
      by_cases eq : s=u
      · subst s
        rcases Finset.mem_union.mp (dep x) with l|r
        · exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_insert_self _ _,l⟩
        · exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),r⟩
      · exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,st⟩)),x⟩
    have h1 := Finset.card_insert_le p (insert q (T.erase u))
    have h2 := Finset.card_insert_le q (T.erase u)
    have h3 := Finset.card_erase_of_mem hu
    have h4 := Finset.card_le_card incl
    have h5 := Finset.card_pos.mpr ⟨u,hu⟩
    change (W.biUnion id).card ≤ (insert p (insert q (T.erase u))).card+n at bound
    omega
  · have all : ∀ s ∈ T,s ∈ A := by
      intro s hs
      rcases Set.mem_insert_iff.mp (inc s hs) with e|h
      · subst s
        contradiction
      · exact h
    have h := old T all
    omega

theorem price {A : Set (Finset V)} {n : Nat} (h : Charged A n) {u : Finset V}
    (used : u ∈ A) : u.card ≤ n+1 := by
  have atU := h {u} (by simpa using used)
  simpa [Nat.add_comm] using atU

end PEqualNP.Outside.ExteriorCredit9838
