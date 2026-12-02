import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_177.SharpRank

abbrev Cell := Fin 5 × Fin 4
abbrev Board := Cell → Bool

def mix {ι : Type} (x y : ι → Bool) : ι → Bool := fun i => x i != y i

def Rows (x : Board) := ∀ i : Fin 5, ∃ h : Fin 4, x (i,h) = true
def CollisionFree (x : Board) := ∀ i j : Fin 5, ∀ h : Fin 4,
  x (i,h) = true → x (j,h) = true → i=j

def hole (r i : Fin 5) : Fin 4 := Fin.ofNat 4 (if i.val<r.val then i.val else i.val-1)
theorem hole_inj : ∀ r i j : Fin 5, i ≠ r → j ≠ r → hole r i = hole r j → i=j := by
  decide +kernel

def repair (v : Board) (r : Fin 5) : Board := fun z =>
  decide (z.1 ≠ r ∧ hole r z.1 = z.2 ∧ ∀ h : Fin 4, v (z.1,h) = false)

theorem repair_free (v : Board) (r : Fin 5) : CollisionFree (repair v r) := by
  intro i j h hi hj
  obtain ⟨ir,ih,_⟩ := of_decide_eq_true hi
  obtain ⟨jr,jh,_⟩ := of_decide_eq_true hj
  exact hole_inj r i j ir jr (ih.trans jh.symm)

theorem repaired_rows (v : Board) (r : Fin 5) (k : Fin 4) (hv : v (r,k) = true) :
    Rows (mix (repair v r) v) := by
  intro i
  by_cases used : ∃ h : Fin 4, v (i,h)=true
  · obtain ⟨h,hh⟩ := used
    refine ⟨h,?_⟩
    have no : ¬(i≠r ∧ hole r i=h ∧ ∀ q : Fin 4, v (i,q)=false) := by
      intro hp
      have := hp.2.2 h
      simp_all
    simp [mix,repair,no,hh]
  · have zero (h : Fin 4) : v (i,h)=false := by
      cases hval : v (i,h) with
      | false => rfl
      | true => exact False.elim (used ⟨h,hval⟩)
    have ir : i ≠ r := by
      rintro rfl
      exact used ⟨k,hv⟩
    exact ⟨hole r i,by simp [mix,repair,ir,zero]⟩

theorem all_differences (v : Board) (hv : ∃ z, v z=true) :
    ∃ c : Board, CollisionFree c ∧ Rows (mix c v) := by
  obtain ⟨⟨r,k⟩,h⟩ := hv
  exact ⟨repair v r,repair_free _ _,repaired_rows _ _ _ h⟩

theorem full_rank {J : Type} (sig : Board → J → Bool)
    (linear : ∀ a b, sig (mix a b)=mix (sig a) (sig b))
    (separates : ∀ c y, CollisionFree c → Rows y → sig c ≠ sig y) :
    Function.Injective sig := by
  intro a b eq
  funext z
  by_contra opposite
  have nn : ∃ u, mix a b u = true := ⟨z,by simpa [mix] using opposite⟩
  obtain ⟨c,free,served⟩ := all_differences _ nn
  apply separates c (mix c (mix a b)) free served
  rw [linear,linear,eq]
  funext j
  simp [mix]

theorem twenty (k : Nat) (sig : Board → Fin k → Bool)
    (linear : ∀ a b, sig (mix a b)=mix (sig a) (sig b))
    (separates : ∀ c y, CollisionFree c → Rows y → sig c ≠ sig y) : 20 ≤ k := by
  have count := Fintype.card_le_of_injective sig (full_rank sig linear separates)
  have bd : 2^20 ≤ 2^k := by simpa [Board,Cell] using count
  by_contra! h
  have p : 2^k ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  omega


def Affine {J : Type} (sig : Board → J → Bool) := ∀ c a b,
  sig (mix c (mix a b)) = mix (sig c) (mix (sig a) (sig b))
def Separates {J : Type} (sig : Board → J → Bool) := ∀ c y,
  CollisionFree c → Rows y → sig c ≠ sig y

theorem affine_injective {J : Type} (sig : Board → J → Bool)
    (affine : Affine sig) (separates : Separates sig) : Function.Injective sig := by
  intro a b eq
  funext z
  by_contra opposite
  have nn : ∃ u, mix a b u = true := ⟨z,by simpa [mix] using opposite⟩
  obtain ⟨c,free,served⟩ := all_differences _ nn
  apply separates c (mix c (mix a b)) free served
  rw [affine,eq]
  funext j
  simp [mix]

theorem affine_twenty (k : Nat) (sig : Board → Fin k → Bool)
    (affine : Affine sig) (separates : Separates sig) : 20 ≤ k := by
  have count := Fintype.card_le_of_injective sig (affine_injective sig affine separates)
  have bd : 2^20 ≤ 2^k := by simpa [Board,Cell] using count
  by_contra! h
  have p : 2^k ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem incompatible (c : Board) (free : CollisionFree c) (served : Rows c) : False := by
  choose h present using served
  have inj : Function.Injective h := by
    intro i j eq
    exact free i j (h i) (present i) (by simpa [eq] using present j)
  have count := Fintype.card_le_of_injective h inj
  simpa using count

def encode (z : Cell) : Fin 20 := ⟨4*z.1.val+z.2.val,by have := z.1.isLt; have := z.2.isLt; omega⟩
def decode (j : Fin 20) : Cell :=
  (⟨j.val/4,by have := j.isLt; omega⟩,⟨j.val%4,Nat.mod_lt _ (by decide)⟩)
theorem decode_encode : ∀z : Cell, decode (encode z) = z := by decide +kernel
def exactSig (c : Board) (j : Fin 20) := c (decode j)
theorem sharp : Affine exactSig ∧ Separates exactSig := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro c y free served eq
  have same : c=y := by
    funext z
    have e := congrFun eq (encode z)
    simpa [exactSig,decode_encode] using e
  exact incompatible y (same ▸ free) served
end PEqualNP.Outside.L_pcx_177.SharpRank
