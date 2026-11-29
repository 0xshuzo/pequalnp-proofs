import Mathlib
namespace FiveBoard
open Finset
abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev V := Fin 31
abbrev D := Fin 15
def rows : Array Nat := #[1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736]
def N : Matrix V V F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def tableB : Array Nat := #[0x49249008249,0x49248041248,0x49240209241,0x49201049209,0x49008249049,0x48041248248,0x40209241241,0x1049209209,0x8249049049,0x41248248249,0x9241241249,0x49209209248,0x49049049241,0x48248249209,0x41241249049,0x9209248249,0x49049241249,0x48249209249,0x41249049249,0x9248249249,0x49241249249,0x49209249249,0x49049249249,0x48249249249,0x41249249248,0x9249249240,0x49249249201,0x49249249008,0x49249248041,0x49249240209,0x49249201049]
def B : Matrix (Fin 31) (Fin 15) F := fun i j => (((tableB[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableC : Array Nat := #[0x4c02486408b200000000001,0x191004c1513800000000008,0xc880260a89c000000000040,0xd20016c2489400000000200,0x12302128041b400000001000,0x24100261020200000008000,0x120801308101000000040000,0xb0006a4893200000200000,0x58003524499000001000000,0xa10230c3442800008000000,0xa21020c4243600040000000,0x828220cb24a600200000000,0xc1122103282601000000000,0x9b90348c524408000000000,0x4980490c811640000000000]
def C : Matrix (Fin 15) (Fin 31) F := fun i j => (((tableC[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableL : Array Nat := #[0x9a89a309321,0xe3922724449,0x9b650883413,0x123109823244,0xa1854459201,0xe2292509023,0x903149112e3,0x5c8940c970b,0x122064698301,0x608ca2d32c3,0x63649219614,0x5224164b09c,0x1082039184dc,0x10a0242026c1,0x4b85b65c90a]
def L : Matrix (Fin 15) (Fin 31) F := fun i j => (((tableL[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableR : Array Nat := #[0x1,0x8,0x40,0x200,0x1000,0x8000,0x40000,0x200000,0x1000000,0x8000000,0x40000000,0x200000000,0x1000000000,0x8000000000,0x40000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def R : Matrix (Fin 31) (Fin 15) F := fun i j => (((tableR[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
theorem bc : B * C = N := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem lb : L * B = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem cr : C * R = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem rankBoard : N.rank = 15 := by
  have lo : 15 ≤ B.rank := by
    have z := Matrix.rank_mul_le_right L B
    rw [lb,Matrix.rank_one,Fintype.card_fin] at z; exact z
  have up : B.rank ≤ 15 := by
    calc B.rank = Module.finrank F (LinearMap.range B.mulVecLin) := rfl
         _ ≤ Module.finrank F (D → F) := LinearMap.finrank_range_le _
         _ = 15 := by rw [Module.finrank_pi,Fintype.card_fin]
  have bot : B = N * R := by rw [←bc,Matrix.mul_assoc,cr,Matrix.mul_one]
  have down : B.rank ≤ N.rank := by rw [bot]; exact Matrix.rank_mul_le_left _ _
  have top : N.rank ≤ B.rank := by rw [←bc]; exact Matrix.rank_mul_le_left _ _
  omega
end FiveBoard
namespace CleanCharge
open LinearMap Module Submodule
variable {K U V X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem injected {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (f : A →ₗ[K] B)
    (inj : Function.Injective f) : finrank K A ≤ finrank K B := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj] at h
  have le := Submodule.finrank_mono (show LinearMap.range f ≤ (⊤ : Submodule K B) from le_top)
  have eqn : finrank K (LinearMap.range f) = finrank K A := by simpa using h
  rw [eqn] at le
  simpa using le

theorem clean (A E : U →ₗ[K] V) (rows : V →ₗ[K] X) (cols : Y →ₗ[K] U)
    (hr : ∀ x, rows (E x) = 0) (hc : ∀ y, E (cols y) = 0) :
    finrank K (range E) + finrank K (range (rows.comp A)) + finrank K (range (A.comp cols)) ≤
    finrank K (range (A+E)) + finrank K (range A) := by
  let W := range (A+E) ⊔ range A
  have inA (x : U) : A x ∈ W := (show range A ≤ W from le_sup_right) ⟨x,rfl⟩
  have inE (x : U) : E x ∈ W := by
    have u : (A+E) x ∈ W := (show range (A+E) ≤ W from le_sup_left) ⟨x,rfl⟩
    simpa using W.sub_mem u (inA x)
  let g : W →ₗ[K] X := rows.comp W.subtype
  let lift : range E →ₗ[K] ker g :=
    { toFun := fun z => ⟨⟨z.val,by obtain ⟨x,e⟩ := z.property; rw [←e]; exact inE x⟩,by
                            change rows z.val=0; obtain ⟨x,e⟩ := z.property; rw [←e]; exact hr x⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective lift := by
    intro a b eqn; exact Subtype.ext (congrArg (fun t : ker g => (t.val.val : V)) eqn)
  have kerg := injected lift inj
  have image : range (rows.comp A) ≤ range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨A x,inA x⟩,rfl⟩
  have bot : range (A.comp cols) ≤ range (A+E) ⊓ range A := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨cols y,by simp [hc]⟩,⟨cols y,rfl⟩⟩
  have im := Submodule.finrank_mono image
  have co := Submodule.finrank_mono bot
  have dim := g.finrank_range_add_finrank_ker
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (range (A+E)) (range A)
  change finrank K W + _ = _ at sum
  omega
end CleanCharge
namespace FiveCover
open FiveBoard LinearMap Module
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Box := Finset V × Finset V
def rowMatrix {k : ℕ} (s : Fin k → Box) : Matrix V (Fin k) F := fun i b => if i ∈ (s b).1 then 1 else 0
def colMatrix {k : ℕ} (s : Fin k → Box) : Matrix (Fin k) V F := fun b j => if j ∈ (s b).2 then 1 else 0
def M {k : ℕ} (s : Fin k → Box) := rowMatrix s * colMatrix s
def E {k : ℕ} (s : Fin k → Box) := M s - N
theorem price {k r t : ℕ} (s : Fin k → Box)
    (rows : (V → F) →ₗ[F] (Fin r → F)) (cols : (Fin t → F) →ₗ[F] (V → F))
    (hr : ∀ x, rows ((E s).mulVecLin x)=0)
    (hc : ∀ x, (E s).mulVecLin (cols x)=0) :
    (E s).rank + finrank F (range (rows.comp N.mulVecLin)) + finrank F (range (N.mulVecLin.comp cols)) ≤ k+15 := by
  have ch := CleanCharge.clean N.mulVecLin (E s).mulVecLin rows cols hr hc
  have me : N + E s = M s := by unfold E; abel
  have lin : N.mulVecLin + (E s).mulVecLin = (M s).mulVecLin := by
    rw [← me]
    ext x i
    simp
  rw [lin] at ch
  change (E s).rank + _ + _ ≤ (M s).rank + N.rank at ch
  have cap : (M s).rank ≤ k := by
    calc (M s).rank ≤ (rowMatrix s).rank := Matrix.rank_mul_le_left _ _
         _ = finrank F (range (rowMatrix s).mulVecLin) := rfl
         _ ≤ finrank F (Fin k → F) := LinearMap.finrank_range_le _
         _ = k := by rw [Module.finrank_pi,Fintype.card_fin]
  rw [rankBoard] at ch
  omega
end FiveCover
