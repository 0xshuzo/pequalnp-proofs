import PEqualNP.Defs
namespace PEqualNP.Outside.Dual136996
abbrev V := Fin 10
abbrev R := Fin 14
abbrev C := Fin 18
abbrev M := Fin 16
def board : C → Nat := ![100,104,135,138,149,152,165,168,263,277,280,326,330,515,529,545,578,608]
def index : V → R → Fin 5 := ![![0,1,4,4,4,4,4,4,4,4,4,4,4,4],![4,4,0,1,4,4,4,4,4,4,4,4,4,4],![4,4,4,4,0,1,4,4,4,4,4,4,4,4],![0,4,4,4,1,4,2,4,4,4,4,4,4,4],![4,4,0,4,4,4,4,1,2,4,4,4,4,4],![4,4,4,0,4,4,4,1,4,2,4,4,4,4],![4,0,4,4,4,4,4,4,1,4,2,4,4,4],![4,4,4,4,4,4,4,4,4,4,0,1,2,4],![4,4,4,4,4,4,4,4,4,0,4,1,4,2],![4,4,4,4,4,0,1,4,4,4,4,4,2,3]]
def tag (v : V) (m : M) (r : R) : Bool := m.val.testBit ((index v r).val) && decide (index v r < 4)
def present (j : C) (v : V) : Bool := (board j).testBit v.val
structure Tile where
 v : V
 m : M
 used : C → Bool
def tileHit (q : Tile) (j : C) (r : R) := q.used j && tag q.v q.m r
structure Price where
 w : C → R → ℤ
 b : V → ℤ
 d : ℤ
 total : ℤ
 need : Finset V
def rowCost (p : Price) (v : V) (m : M) (j : C) := ∑ r, if tag v m r then p.w j r else 0
def cap (p : Price) (v : V) (m : M) :=
 ∑ j : C, if present j v then 0 else max 0 (rowCost p v m j)
def Local (p : Price) : Prop := 0 < p.d ∧ (∀ v, 0 ≤ p.b v) ∧
 p.total = (∑ j, ∑ r, p.w j r) ∧
 ∀ v m, (v ∉ p.need ∨ m=15) → cap p v m + p.b v ≤ p.d
def demand (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 2
def ValidAt (p : Price) (S : Finset V) : Prop := p.need ⊆ S ∧
 19*p.d < p.total + ∑ v, p.b v * demand S v
def countTile {k} (Q : Fin k → Tile) (v : V) : ℤ := ∑ i, if (Q i).v=v then 1 else 0
def byColor {k : ℕ} (Q : Fin k → Tile) (v : V) : Finset (Fin k) := Finset.univ.filter (fun i => (Q i).v = v)
theorem colorCount {k : ℕ} (Q : Fin k → Tile) (v : V) : countTile Q v = (byColor Q v).card := by
  classical
  rw [byColor, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases q : (Q i).v = v <;> simp [q]
theorem tag_full (v : V) (m : M) (r : R) (h : tag v m r = true) : tag v 15 r = true := by
  have H : ∀ (v : V) (m : M) (r : R), tag v m r = true → tag v 15 r = true := by decide +kernel
  exact H _ _ _ h
theorem exclusive : ∀ (v : V) (r : R),tag v 15 r = true →
 ∃ j : C, ∀ w : V,tag w 15 r = true → present j w = false → w=v := by decide +kernel
theorem usedVertex : ∀ v : V, ∃ r : R, tag v 15 r = true := by decide +kernel
def Tiled {k : ℕ} (Q : Fin k → Tile) : Prop :=
 (∀ i j,(Q i).used j = true → present j (Q i).v = false) ∧
 (∀ j r,(∑ i, if tileHit (Q i) j r then (1:ℤ) else 0)=1)
theorem normalize {k : ℕ} (Q : Fin k → Tile) (H : Tiled Q) :
 ∃ (S : Finset V) (P : Fin k → Tile), Tiled P ∧
 (∀ v,demand S v ≤ countTile P v) ∧ (∀ i,(P i).v ∈ S → (P i).m=15) := by
 classical
 obtain ⟨pos,cover⟩ := H
 let S := Finset.univ.filter (fun v => (byColor Q v).card ≤ 1)
 let P : Fin k → Tile := fun i => { Q i with m := if (Q i).v ∈ S then 15 else (Q i).m }
 have find (v : V) (r : R) (hr : tag v 15 r = true) : ∃ i,(Q i).v=v ∧ tag v (Q i).m r=true := by
  obtain ⟨j,hj⟩ := exclusive v r hr
  have hh : ∃ i,tileHit (Q i) j r = true := by
   by_contra! h
   have hv (i : Fin k) : tileHit (Q i) j r = false := by cases h' : tileHit (Q i) j r <;> simp_all
   have := cover j r
   simp [hv] at this
  obtain ⟨i,hi⟩ := hh
  obtain ⟨hu,ht⟩ := Bool.and_eq_true_iff.mp hi
  have vv := hj (Q i).v (tag_full _ _ _ ht) (pos i j hu)
  exact ⟨i,vv,vv ▸ ht⟩
 have same (i : Fin k) (r : R) : tag (P i).v (P i).m r = tag (Q i).v (Q i).m r := by
  dsimp [P]
  split
  next hin =>
   by_cases h : tag (Q i).v 15 r = true
   · obtain ⟨j,hj,hg⟩ := find _ _ h
     have le : (byColor Q (Q i).v).card ≤ 1 := (Finset.mem_filter.mp hin).2
     have ji : j=i := Finset.card_le_one.mp le j (by simp [byColor,hj]) i (by simp [byColor])
     subst j
     simp [h,hg]
   · have h0 := Bool.eq_false_iff.mpr h
     have hh : tag (Q i).v (Q i).m r = false := Bool.eq_false_iff.mpr (fun z => h (tag_full _ _ _ z))
     rw [h0,hh]
  next => rfl
 refine ⟨S,P,⟨pos,?_⟩,?_,?_⟩
 · intro j r
   apply Eq.trans (b := ∑ i, if tileHit (Q i) j r then (1:ℤ) else 0) _ (cover j r)
   apply Finset.sum_congr rfl
   intro i hi
   simp only [tileHit, show (P i).used=(Q i).used from rfl, same]
 · intro v
   have hz : 0 < (byColor Q v).card := by
    obtain ⟨r,hr⟩ := usedVertex v
    obtain ⟨i,hi,ht⟩ := find v r hr
    exact Finset.card_pos.mpr ⟨i,by simp [byColor,hi]⟩
   rw [show countTile P v=countTile Q v from rfl, colorCount]
   by_cases h : v ∈ S
   · rw [demand,if_pos h]
     exact_mod_cast (show 1 ≤ (byColor Q v).card from hz)
   · have hn : ¬ (byColor Q v).card ≤ 1 := by simpa [S] using h
     rw [demand,if_neg h]
     exact_mod_cast (show 2 ≤ (byColor Q v).card by omega)
 · intro i hi
   exact if_pos hi
end PEqualNP.Outside.Dual136996
