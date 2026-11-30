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
def control65:List Port := [16770,17052,17821,1950,16899,17184,17953,2082,17028,17316,18085,2214,17157,17448,18217,2346,17154,17324,17581,2478,17283,17456,17713,2610,17412,17588,17845,2742,17541,17720,17977,2874,17670,17852,18109,3006,17799,17984,18241,3138,17410,17988,18117,3270,17539,18120,18249,3402,16898,17740,18253,3534,20895,21456,21969,22482,22995,23508,24021,24534,25047,25560,26073,26586,11739]
def near63:List Port := [17027,17820,1949,16899,17183,17952,2081,17028,17315,18084,2213,17157,17447,18216,2345,17154,17323,17580,2477,17283,17455,17712,2609,17412,17587,17844,2741,17673,17975,2872,17670,17850,18107,3004,17799,17982,18239,3136,17410,17986,18115,3268,17539,18118,18247,3400,16898,17738,18251,3532,20766,21326,21839,22352,22865,23378,23763,24276,24789,25302,25815,26328,11481]

def model (P:List Port) (A:List (Finset (Finset Nat))) : Finset (Finset Nat) :=
 (P.foldl (fun w g=>
  let a:=w.getD (g.val%128) ∅
  let b:=w.getD (g.val/128%128) ∅
  w.concat (if g.val<16384 then
    (if a=b then a else a.biUnion (fun t=>b.image (fun u=>t∪u)))
    else a∪b)) A).getD (27+P.length) ∅
def atomSeed : List (Finset (Finset Nat)) :=
 ∅ :: {∅} :: (List.range 26).map (fun i=>{{i}})
def board (p l:Idx):Finset Nat := {p.val,13+l.val}
def monoms (drop:Idx→Idx→Bool):Finset (Finset Nat) := Finset.univ.biUnion (fun (p:Idx)=>
 ((Finset.univ : Finset Idx).filter (fun l=>p-l∈ds ∧ drop p l=false)).image (board p))
def removed (p l:Idx):Bool:=decide ((p=0 ∧ l=0) ∨ (p=3 ∧ l=7))
set_option maxHeartbeats 4000000 in
theorem model65 : model control65 atomSeed=monoms (fun _ _=>false) := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem model63 : model near63 atomSeed=monoms removed := by decide +kernel
theorem controlStats : control65.length=65 ∧ grades control65 ∧ near63.length=63 ∧ grades near63 := by
  change _ ∧ (∀S∈_,_) ∧ _ ∧ (∀S∈_,_)
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide +kernel
end PEqualNP.Outside.L_meta_18639
