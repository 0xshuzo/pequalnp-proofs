import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_772_aux

open Finset

def Band {n : Nat} (l g : Nat) (f : Finset (Fin n) → Prop) :=
  ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s'

theorem dictator {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i})
    {z : Finset (Fin n)} (low : x∩y⊆z) (high : z⊆x∪y)
    (sz : l≤z.card) (tz : z.card≤l+g) : f z ↔ i∈z := by
  have outside {a : Fin n} (ax : a∈x) (ay : a∉y) : a=i := by
    have h : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
    rwa [diff,mem_singleton] at h
  constructor
  · intro fz
    by_contra iz
    apply fy
    apply mono z y _ sz (le_of_eq hy) fz
    intro a az
    by_contra ay
    have ax := (mem_union.mp (high az)).resolve_right ay
    exact iz (outside ax ay ▸ az)
  · intro iz
    apply mono x z _ (le_of_eq hx.symm) tz fx
    intro a ax
    by_cases ay : a∈y
    · exact low (mem_inter.mpr ⟨ax,ay⟩)
    · exact outside ax ay ▸ iz

theorem swapAt {n l g : Nat} {f : Finset (Fin n) → Prop} (mono : Band l g f)
    {x y : Finset (Fin n)} {i j : Fin n} (hx : x.card=l) (hy : y.card=l+g)
    (fx : f x) (fy : ¬f y) (diff : x \ y={i}) (jmem : j∈y\x)
    (k : Nat) (hk : k≤g) :
    ∃ R : Finset (Fin n), i∉R ∧ j∉R ∧ (insert i R).card=l+k ∧
      (insert j R).card=l+k ∧ f (insert i R) ∧ ¬ f (insert j R) := by
  have ii : i∈ x \ y := by rw [diff]; simp
  obtain ⟨ix,iy⟩ := mem_sdiff.mp ii
  obtain ⟨jy,jx⟩ := mem_sdiff.mp jmem
  have c1 := card_sdiff_add_card_eq_card (inter_subset_left : x∩y⊆x)
  have c2 := card_sdiff_add_card_eq_card (inter_subset_right : x∩y⊆y)
  have e1 : x \ (x∩y)=x\y := by ext a; simp
  have e2 : y \ (x∩y)=y\x := by ext a; simp
  rw [e1,diff,card_singleton] at c1
  rw [e2] at c2
  have cb : k ≤ ((y\x).erase j).card := by rw [card_erase_of_mem jmem];omega
  obtain ⟨T,sub,st⟩ := exists_subset_card_eq cb
  let R := (x∩y) ∪ T
  have sm {a} (h : a∈T) := mem_erase.mp (sub h)
  have ds : Disjoint (x∩y) T := disjoint_left.mpr fun a h t =>
    (mem_sdiff.mp (sm t).2).2 (mem_inter.mp h).1
  have cr : R.card=(x∩y).card+k := by rw [R,card_union_of_disjoint ds,st]
  have inot : i∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact iy (mem_inter.mp h).2
    · exact iy (mem_sdiff.mp (sm h).2).1
  have jnot : j∉R := by
    intro e
    rcases mem_union.mp e with h|h
    · exact jx (mem_inter.mp h).1
    · exact (sm h).1 rfl
  have size (a) (ha : a∉R) : (insert a R).card=l+k := by rw [card_insert_of_notMem ha,cr];omega
  have ry : R⊆y := union_subset inter_subset_right (fun _ t => (mem_sdiff.mp (sm t).2).1)
  have xup : x⊆insert i R := by
    intro a ax
    by_cases ay : a∈y
    · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ax,ay⟩))
    · have diffmem : a∈x\y := mem_sdiff.mpr ⟨ax,ay⟩
      rw [diff,mem_singleton] at diffmem
      exact mem_insert.mpr (Or.inl diffmem)
  have jdown : insert j R ⊆y := insert_subset jy ry
  have si := size i inot
  have sj := size j jnot
  exact ⟨R,inot,jnot,si,sj,mono _ _ xup (by omega) (by omega) fx,
    fun fz=>fy (mono _ _ jdown (by omega) (by omega) fz)⟩

end PEqualNP.Outside.L_clb_772_aux
