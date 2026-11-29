import PEqualNP.Outside.L_meta_971
namespace SlotGeometry
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}
def pureAt (D : Dag) (B : Finset (Fin n)) (x : Fin n) (e : Nat × Bool) :=
  ∀a∈B, a∈supp n D (src D e) → a=x

theorem privateTwo (graph : sem_Gr G) (strict : Strict n D) (correct : sem_Comp n G D)
    (B : Finset (Fin n)) (x : Fin n)
    (separate : ∀a∈B, a≠x → ∀b∈B,b≠x → ¬G a b ∧ ∃y,G x y ∧ ¬G y a ∧ ¬G y b)
    (pos : (sem_W n D x).Nonempty) (size : (sem_W n D x).card≤2) :
    ∃e∈sem_W n D x, pureAt D B x e := by
  classical
  let W := sem_W n D x
  by_contra no
  have mixed (e) (he:e∈W) : ∃ a∈B, a∈supp n D (src D e) ∧ a≠x := by
    by_contra! empty
    exact no ⟨e,he,fun a ha on => empty a ha on⟩
  obtain ⟨u,hu⟩ := pos
  obtain ⟨a,ha,au,ax⟩ := mixed u hu
  obtain ⟨v,hv,off⟩ := sem_antichain graph strict correct ax.symm
  have diff : u≠v := fun e=>off (e ▸ au)
  have two : (List.toFinset [u,v])=W := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,Finset.notMem_empty,or_false] at he
      rcases he with rfl|rfl
      · exact hu
      · exact hv
    · simpa [W,diff] using size
  obtain ⟨b,hb,bv,bx⟩ := mixed v hv
  obtain ⟨ab,y,xy,ya,yb⟩ := separate a ha ax b hb bx
  obtain ⟨e,he,ea,eb⟩ := sem_cover_free graph strict correct ab xy ya yb
  have inside : e∈([u,v].toFinset) := two.symm ▸ he
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,Finset.notMem_empty,or_false] at inside
  rcases inside with rfl|rfl
  · exact ea au
  · exact eb bv
end SlotGeometry
