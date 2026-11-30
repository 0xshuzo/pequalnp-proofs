import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18639
abbrev Port:=Fin 32768
abbrev Idx:=Fin 13
def step (b:Bool) (s:List Nat) (g:Port):List Nat :=
 let a:=s.getD (g.val%128) 0
 let c:=s.getD (g.val/128%128) 0
 s.concat (if g.val<16384 then bif b then a+c else min a c else max a c)
def seed (b:Bool) (x:List Nat) : List Nat := 0::(bif b then 0 else 1)::x
def wires (b:Bool) (P:List Port) (x:List Nat):List Nat := P.foldl (step b) (seed b x)
def ev (b:Bool) (P:List Port) (x:List Nat):Nat := (wires b P x).getD (27+P.length) 0
def ds:Finset Idx:={(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}
def inputs (x y:Idx→Bool):List Nat := List.map Bool.toNat (List.ofFn x ++ List.ofFn y)
def good (S:Finset Idx):Prop := (S.card=3 ∨ S.card=4) ∧ ∀l:Idx,(S.filter (fun p=>p-l∈ds)).card≤2
def arcRow (S:Finset Idx):List Nat:=inputs (fun p=>decide (p∈S)) (fun l=>decide (∀p∈S,p-l∉ds))
def pointRow (p l:Idx):List Nat:=inputs (fun u=>decide(u=p)) (fun u=>decide(u=l))
def gradeRow (S:Finset Nat):List Nat := List.ofFn (fun i:Fin 26=>if i.val∈S then 1 else 0)
def grades (P:List Port) := ∀S∈[Finset.range 13,Finset.Ico 13 26],1<ev true P (gradeRow S)
def positive (P:List Port) := ∀p l:Idx,p-l∈ds→ev false P (pointRow p l)=1
def bad (P:List Port) := ∃S:Finset Idx,good S ∧ ev false P (arcRow S)≠0
def posted:Prop := have x1 : Bool → List (Fin (32768 : ℕ)) → List ℕ → ℕ := fun (x1 : Bool) (x2 : List (Fin (32768 : ℕ))) (x3 : List ℕ) =>   (List.foldl         (fun (x4 : List ℕ) (x5 : Fin (32768 : ℕ)) =>           have x6 : ℕ := x4.getD (↑x5 % (128 : ℕ)) (0 : ℕ);           have x7 : ℕ := x4.getD (↑x5 / (128 : ℕ) % (128 : ℕ)) (0 : ℕ);           x4.concat (if ↑x5 < (16384 : ℕ) then bif x1 then x6 + x7 else Min.min x6 x7 else Max.max x6 x7))         ((0 : ℕ) :: (bif x1 then (0 : ℕ) else (1 : ℕ)) :: x3) x2).getD     ((27 : ℕ) + x2.length) (0 : ℕ); have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x3 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → List ℕ := fun (x3 x4 : Fin (13 : ℕ) → Bool) => List.map Bool.toNat (List.ofFn x3 ++ List.ofFn x4); ∀ (x4 : List (Fin (32768 : ℕ))), x4.length ≤ (63 : ℕ) → (∀ x6 ∈ [Finset.range (13 : ℕ), Finset.Ico (13 : ℕ) (26 : ℕ)], (1 : ℕ) < x1 Bool.true x4 (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 ∈ x6 then (1 : ℕ) else (0 : ℕ))) → (∀ (x7 x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 → x1 Bool.false x4 (x3 (fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x7)) fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x8)) = (1 : ℕ)) → ∃ (x8 : Finset (Fin (13 : ℕ))), (x8.card = (3 : ℕ) ∨ x8.card = (4 : ℕ)) ∧ (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x8 | x10 - x9 ∈ x2}.card ≤ (2 : ℕ)) ∧ x1 Bool.false x4 (x3 (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x2)) ≠ (0 : ℕ)
theorem interface : posted ↔ ∀P:List Port,P.length≤63→grades P→positive P→bad P := by
  constructor
  · intro all P k d pos
    obtain ⟨S,size,arc,v⟩:=all P k d pos
    exact ⟨S,⟨size,arc⟩,v⟩
  · intro all P k d pos
    obtain ⟨S,⟨size,arc⟩,v⟩:=all P k d pos
    exact ⟨S,size,arc,v⟩
def pre59 : List Port := [16899, 17180, 17949, 2078, 17028, 17312, 18081, 2210, 17157, 17444, 18213, 2342, 17154, 17320, 17577, 2474, 17283, 17452, 17709, 2606, 17412, 17584, 17841, 2738, 17541, 17716, 17973, 2870, 17670, 17848, 18105, 3002, 17799, 17980, 18237, 3134, 17410, 17984, 18113, 3266, 17539, 18116, 18245, 3398, 16898, 17736, 18249, 3530, 20895, 21452, 21965, 22478, 22991, 23504, 24017, 24530, 25043, 25556, 26069]
def posSix (i:Fin 6): Idx×Idx := [(0,0),(1,0),(3,0),(9,0),(0,0),(1,1)][i.val]!
def negSix (i:Fin 6): Finset Idx := [{2,4,6},{2,5,7},{2,4,7},{2,4,5},{0,1,2},{0,1,2}][i.val]!

def sixRow (i:Fin 6) (side:Bool):List Nat := if side then pointRow (posSix i).1 (posSix i).2 else arcRow (negSix i)
def sh (i:Fin 6) (side:Bool) := wires false pre59 (sixRow i side)
def sep (W:Fin 6→Bool→List Nat) (i:Fin 6) (r:Nat):Prop := (W i false).getD r 0 < (W i true).getD r 0
def thinAt (r:Nat):Bool :=
 let yes := (List.finRange 6).filter (fun i=>decide ((sh i false).getD r 0<(sh i true).getD r 0))
 decide (yes.length≤1)
theorem preLen : pre59.length=59 := by decide
theorem sixRowsValid : ∀i:Fin 6, (posSix i).1-(posSix i).2∈ds ∧ good (negSix i) := by
 change ∀i:Fin 6, _ ∧ (_ ∨ _) ∧ ∀l:Idx, _; decide +kernel
def snap (i:Fin 6) (b:Bool):List Nat :=
 ([([0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),([0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),([0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),([0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),([0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),([0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],[0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])] : List (List Nat × List Nat))[i.val]!.elim (fun x y=>if b then y else x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem snapTrue (i:Fin 6) (b:Bool):sh i b=snap i b := by
 fin_cases i <;> cases b <;> decide +kernel
def fixed (i:Fin 6) (r:Nat) : Bool := decide ((snap i false).getD r 0<(snap i true).getD r 0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem fixedThin : ∀i j:Fin 6,∀r:Fin 87,fixed i r.val=true → fixed j r.val=true → i=j := by decide +kernel
theorem shLen : ∀i:Fin 6,∀b:Bool,(snap i b).length=87 := by decide +kernel
theorem thin (r:Nat) (i j:Fin 6) (u:sep sh i r) (v:sep sh j r) : i=j := by
 unfold sep at u v
 simp only [snapTrue] at u v
 by_cases h:r<87
 · exact fixedThin i j ⟨r,h⟩ (decide_eq_true u) (decide_eq_true v)
 · have out (b:Bool) : (snap i b).getD r 0=0 := List.getD_eq_default _ _ (by rw [shLen];omega)
   rw [out false,out true] at u
   omega
end PEqualNP.Outside.L_meta_18639
