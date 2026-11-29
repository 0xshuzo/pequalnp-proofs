import PEqualNP.Defs
namespace GroupSelector9838
open Finset
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
def bits {n : Nat} (f : Fin n → Finset R) (s : Finset R) : Finset (Fin n) :=
  univ.filter fun i => ((f i) ∩ s).Nonempty
def hit (g : C → Finset R) (s : Finset R) (p : Finset C) : Prop :=
  ∃ c ∈ p, ((g c) ∩ s).Nonempty

theorem singletonPort {n d : Nat} (g : C → Finset R) (f : Fin n → Finset R)
    (codes : Finset C → Finset (Fin d)) (read : Finset (Fin n) → Finset (Fin d) → Prop)
    (correct : ∀ s p, p.Nonempty → (read (bits f s) (codes p) ↔ hit g s p))
    (thin : ∀ i c, f i ⊆ g c → (f i).card ≤ 1) {c : C} {r : R} (hr : r ∈ g c) :
    ∃ i, f i = {r} := by
  classical
  let low := univ \ g c
  let high := insert r low
  have off : ¬ hit g low {c} := by
    rintro ⟨z,hz,v,hm⟩
    have eq := mem_singleton.mp hz
    subst z
    exact (mem_sdiff.mp (mem_inter.mp hm).2).2 (mem_inter.mp hm).1
  have on : hit g high {c} := ⟨c,by simp,r,mem_inter.mpr ⟨hr,mem_insert_self _ _⟩⟩
  have diff : bits f low ≠ bits f high := by
    intro e
    have yes := (correct high {c} (singleton_nonempty _)).2 on
    rw [← e] at yes
    exact off ((correct low _ (singleton_nonempty _)).1 yes)
  have someNew : ∃ i, i ∈ bits f high ∧ i ∉ bits f low := by
    by_contra! no
    apply diff
    ext i
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,v,mem_inter.mpr ⟨(mem_inter.mp hv).1,
        mem_insert_of_mem (mem_inter.mp hv).2⟩⟩
    · exact no i
  obtain ⟨i,hi,lo⟩ := someNew
  have absent : ¬ ((f i) ∩ low).Nonempty := fun h => lo (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨v,hw⟩ := (mem_filter.mp hi).2
  obtain ⟨hv,side⟩ := mem_inter.mp hw
  have eq : v=r := (mem_insert.mp side).resolve_right (fun z => absent ⟨v,mem_inter.mpr ⟨hv,z⟩⟩)
  subst v
  have sub : f i ⊆ g c := by
    intro w hw
    by_contra notIn
    exact absent ⟨w,mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨mem_univ _,notIn⟩⟩⟩
  have incl : ({r} : Finset R) ⊆ f i := singleton_subset_iff.mpr hv
  exact ⟨i,(eq_of_subset_of_card_le incl (by simpa using thin i c sub)).symm⟩

theorem injectCodes {n d : Nat} (g : C → Finset R) (f : Fin n → Finset R)
    (codes : Finset C → Finset (Fin d)) (read : Finset (Fin n) → Finset (Fin d) → Prop)
    (correct : ∀ s p, p.Nonempty → (read (bits f s) (codes p) ↔ hit g s p))
    (witness : ∀ c, ∃ r ∈ g c, ∀ j, r ∈ g j → j=c)
    {a b : Finset C} (ha : a.Nonempty) (hb : b.Nonempty) (same : codes a = codes b) : a=b := by
  ext c
  obtain ⟨r,hr,privateAt⟩ := witness c
  have test (s : Finset C) : hit g {r} s ↔ c∈s := by
    constructor
    · rintro ⟨j,hj,v,hv⟩
      obtain ⟨vIn,vEq⟩ := mem_inter.mp hv
      have eq := mem_singleton.mp vEq
      subst v
      simpa [privateAt j vIn] using hj
    · intro hc
      exact ⟨c,hc,r,mem_inter.mpr ⟨hr,mem_singleton_self _⟩⟩
  rw [← test a,← test b,← correct {r} a ha,← correct {r} b hb,same]

theorem codeBill {d : Nat} (codes : Finset C → Finset (Fin d))
    (inj : ∀ a b : Finset C, a.Nonempty → b.Nonempty → codes a = codes b → a=b) :
    2^(Fintype.card C)-1 ≤ 2^d := by
  classical
  let S : Finset (Finset C) := univ.erase ∅
  have non (p : Finset C) (h : p ∈ S) : p.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  have distinct : Set.InjOn codes (S : Set (Finset C)) :=
    fun x hx y hy eq => inj x y (non x hx) (non y hy) eq
  have le := (S.image codes).card_le_univ
  rw [card_image_of_injOn distinct] at le
  simpa [S,card_erase_of_mem] using le
end GroupSelector9838
