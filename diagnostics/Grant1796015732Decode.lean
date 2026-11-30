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
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
inductive Atom where
| z
| o
| wire (k:Nat)
def atom (n a:Nat):Atom := match a with
 | 0=>.z
 | 1=>.o
 | k+2=>if k<n then .wire k else .z
def atomVal (w:List Bool) : Atom→Bool
 | .z=>false
 | .o=>true
 | .wire i=>w.getD i false
def gate (isAnd:Bool) (a b:Atom):Gate :=
 match a,b with
 | .wire u,.wire v=>⟨if isAnd then .and else .or,[u,v]⟩
 | .z,.wire v | .wire v,.z=>if isAnd then ⟨.or,[]⟩ else ⟨.or,[v]⟩
 | .o,.wire v | .wire v,.o=>if isAnd then ⟨.and,[v]⟩ else ⟨.and,[]⟩
 | .o,.o =>⟨.and,[]⟩
 | .z,.z =>⟨.or,[]⟩
 | _,_ => if isAnd then ⟨.or,[]⟩ else ⟨.and,[]⟩
def opValue (w:List Bool) (g:Gate):Bool := g.op.eval (g.inputs.map fun i=>w.getD i false)
theorem truth (w:List Bool) (u v:Atom) (b:Bool):
 opValue w (gate b u v) = if b then atomVal w u && atomVal w v else atomVal w u || atomVal w v := by
 cases b <;> cases u <;> cases v <;> simp [opValue,gate,atomVal,GateOp.eval]
theorem mono (u v:Atom) (b:Bool) :
 ((gate b u v).op=.and ∨ (gate b u v).op=.or) ∧ (gate b u v).inputs.length≤2 := by
 cases b <;> cases u <;> cases v <;> simp [gate]
theorem portVal (w:List Bool) (a:Nat):
 (0::1::w.map Bool.toNat).getD a 0=(atomVal w (atom w.length a)).toNat := by
 cases a with
 | zero=>rfl
 | succ a=>
  cases a with
  | zero=>rfl
  | succ a=>
   change (w.map Bool.toNat).getD a 0 = (atomVal w (if a<w.length then Atom.wire a else Atom.z)).toNat
   by_cases h:a<w.length
   · simp only [h,if_true,atomVal,List.getD_eq_getElem?_getD,List.getElem?_map]
     cases w[a]? <;> rfl
   · rw [List.getD_eq_default _ _ (by simpa using (Nat.le_of_not_lt h))]
     simp [h,atomVal,Bool.toNat]
def decodeGate (n:Nat) (v:Port):Gate := gate (decide (v.val<16384))
 (atom n (v.val%128)) (atom n (v.val/128%128))
def gates (n:Nat):List Port→List Gate
 | []=>[]
 | u::l=>decodeGate n u::gates (n+1) l
def circuit (P:List Port):Circuit := ⟨gates 26 P,25+P.length⟩
theorem count (n:Nat) (P:List Port) : (gates n P).length=P.length := by
 induction P generalizing n with
 | nil=>rfl
 | cons g P ih=>simp [gates,ih]
theorem physical (n:Nat) (P:List Port) :
 ∀g∈gates n P,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by
 induction P generalizing n with
 | nil=>simp [gates]
 | cons g P ih=>
  intro k hk
  rcases List.mem_cons.mp hk with eq|h
  · subst k; exact mono _ _ _
  · exact ih _ _ h
theorem boolNat (b u v:Bool) :
 (if b then (u&&v) else (u||v)).toNat = if b then min u.toNat v.toNat else max u.toNat v.toNat := by
 cases b <;> cases u <;> cases v <;> rfl
theorem oneStep (w:List Bool) (v:Port):
 step false (0::1::w.map Bool.toNat) v =
 0::1::(w++[opValue w (decodeGate w.length v)]).map Bool.toNat := by
 simp only [step,decodeGate,truth,boolNat,List.map_append,List.map_cons,List.map_nil,
   portVal,List.concat_eq_append,List.cons_append]
 split <;> rename_i h <;> simp [h]
theorem simulate (w:List Bool) (P:List Port):
 P.foldl (step false) (0::1::w.map Bool.toNat)=
 0::1::((gates w.length P).foldl (fun st g=>st++[opValue st g]) w).map Bool.toNat := by
 induction P generalizing w with
 | nil=>rfl
 | cons g l ih=>
  rw [List.foldl_cons,oneStep,ih]
  simp [gates]
theorem evalDecode (w:List Bool) (n:w.length=26) (P:List Port) :
 ev false P (w.map Bool.toNat)=((circuit P).eval w).toNat := by
 change (P.foldl (step false) (0::1::w.map Bool.toNat)).getD (27+P.length) 0=_
 rw [simulate]
 have idx:27+P.length=(25+P.length)+2:=by omega
 rw [idx]
 change ((((gates w.length P).foldl (fun st g=>st++[opValue st g]) w).map Bool.toNat).getD (25+P.length) 0)=_
 rw [n]
 change (((circuit P).wires w).map Bool.toNat).getD (25+P.length) 0 = (((circuit P).wires w).getD (25+P.length) false).toNat
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 cases ((circuit P).wires w)[25+P.length]? <;> rfl

theorem sizeDecode (P:List Port) : (circuit P).size=P.length := count _ _
theorem monoDecode (P:List Port) : Monotone2 (circuit P) := physical _ _
end PEqualNP.Outside.L_meta_18639
