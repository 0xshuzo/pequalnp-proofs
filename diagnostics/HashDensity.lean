import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.HashDensity

variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def good (k : Nat) (s : Finset V) : Finset (V → Fin (2*k)) := by
  classical
  exact Finset.univ.filter (fun h=> Set.InjOn h (↑s : Set V))

theorem mem_good {k : Nat} {s : Finset V} {h : V → Fin (2*k)} :
    h∈good k s ↔ Set.InjOn h (↑s : Set V) := by
  classical
  simp [good]

theorem step {k : Nat} (hk : 0<k) {s : Finset V} (hs : s.card≤k) {i : V} (hi : i∉s) :
    (good k s).card≤2*(good k (insert i s)).card := by
  classical
  let colors := (Finset.univ : Finset (Fin (2*k)))
  let fiber (h : V → Fin (2*k)) := ({h} : Finset (V → Fin (2*k))) ×ˢ (colors \ s.image h)
  let A := (good k s).biUnion fiber
  have dis : ∀h∈good k s,∀g∈good k s,h≠g → Disjoint (fiber h) (fiber g) := by
    intro h _ g _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have p:=Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have q:=Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    exact ne (p.symm.trans q)
  have lower : (good k s).card*k≤A.card := by
    change _≤((good k s).biUnion fiber).card
    rw [Finset.card_biUnion (by
      intro h hh g hg ne
      exact dis h hh g hg ne)]
    calc
      _ = ∑ _h ∈ good k s, k := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro h _
        have sum:=Finset.card_sdiff_add_card_eq_card (show s.image h⊆colors from Finset.subset_univ _)
        have le:=Finset.card_image_le (s:=s) (f:=h)
        have top : colors.card=2*k := by simp [colors]
        simp only [fiber,Finset.card_product,Finset.card_singleton,one_mul]
        omega
  let tag (p : (V → Fin (2*k)) × Fin (2*k)) := (Function.update p.1 i p.2, p.1 i)
  have inj : Function.Injective tag := by
    rintro ⟨h,c⟩ ⟨g,d⟩ eq
    have funs : Function.update h i c=Function.update g i d := congrArg Prod.fst eq
    have old : h i = g i := congrArg Prod.snd eq
    have cd : c=d := by simpa using congrFun funs i
    have hg : h=g := by
      funext x
      by_cases e : x=i
      · simpa [e] using old
      · simpa [Function.update_of_ne e] using congrFun funs x
    exact Prod.ext hg cd
  have land : ∀p∈A,tag p∈(good k (insert i s)) ×ˢ colors := by
    rintro ⟨h,c⟩ hp
    obtain ⟨g,hg,mem⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨singleton,diff⟩:=Finset.mem_product.mp mem
    have hg' : h=g := Finset.mem_singleton.mp singleton
    subst g
    have avoid:= (Finset.mem_sdiff.mp diff).2
    refine Finset.mem_product.mpr ⟨mem_good.mpr ?_,Finset.mem_univ _⟩
    intro x hx y hy eq
    change x∈insert i s at hx
    change y∈insert i s at hy
    change Function.update h i c x=Function.update h i c y at eq
    by_cases ex : x=i
    · subst x
      by_cases ey : y=i
      · exact ey.symm
      · have oy := (Finset.mem_insert.mp hy).resolve_left ey
        have bad : h y=c := by simpa [Function.update_of_ne ey] using eq.symm
        exact False.elim (avoid (Finset.mem_image.mpr ⟨y,oy,bad⟩))
    · have ox := (Finset.mem_insert.mp hx).resolve_left ex
      by_cases ey : y=i
      · subst y
        have bad : h x=c := by simpa [Function.update_of_ne ex] using eq
        exact False.elim (avoid (Finset.mem_image.mpr ⟨x,ox,bad⟩))
      · have oy := (Finset.mem_insert.mp hy).resolve_left ey
        exact (mem_good.mp hg) ox oy (by simpa [Function.update_of_ne ex,Function.update_of_ne ey] using eq)
  have upper := Finset.card_le_card (show A.image tag ⊆ (good k (insert i s)) ×ˢ colors from
    fun x hx => by obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx; exact land p hp)
  rw [Finset.card_image_of_injective _ inj, Finset.card_product] at upper
  have cap : colors.card = 2*k := by simp [colors]
  rw [cap] at upper
  apply Nat.le_of_mul_le_mul_right _ hk
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using lower.trans upper

theorem density (k : Nat) (hk : 0<k) (s : Finset V) (hs : s.card≤k) :
    Fintype.card (V→Fin (2*k)) ≤ 2^s.card*(good k s).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [good, Set.InjOn]
  | @insert i s hi ih =>
    have le : s.card≤k := by rw [Finset.card_insert_of_notMem hi] at hs; omega
    have a:=ih le
    have b:=Nat.mul_le_mul_left (2^s.card) (step hk le hi)
    rw [Finset.card_insert_of_notMem hi,pow_succ,Nat.mul_assoc]
    exact a.trans b

end PEqualNP.Outside.L_clb_554_aux.HashDensity
