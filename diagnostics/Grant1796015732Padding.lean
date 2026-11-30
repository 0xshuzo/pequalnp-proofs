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
theorem length_fold (b:Bool) (P:List Port) (x:List Nat) :
 (P.foldl (step b) x).length=x.length+P.length := by
 induction P generalizing x with
 | nil => simp
 | cons g ps ih => rw [List.foldl_cons,ih]; simp [step,List.concat_eq_append]; omega
def copy (n:Nat):Port := Fin.ofNat _ (16384+129*(27+n))
theorem copy_step (P:List Port) (n:P.length≤62) (b:Bool) (x:List Nat) (hx:x.length=26) :
 ev b (P++[copy P.length]) x=ev b P x := by
 let ptr:=27+P.length
 have bounds:16384+129*ptr<32768:=by dsimp [ptr];omega
 have num:(copy P.length).val=16384+129*ptr:=by
  change (16384+129*ptr)%32768=_;exact Nat.mod_eq_of_lt bounds
 have mod1:(16384+129*ptr)%128=ptr:=by dsimp [ptr];omega
 have mod2:(16384+129*ptr)/128%128=ptr:=by dsimp [ptr];omega
 have op:¬16384+129*ptr<16384:=by omega
 have ln:(wires b P x).length=28+P.length:=by simp only [wires,length_fold,seed,List.length_cons,hx];omega
 change (((P++[copy P.length]).foldl (step b) (seed b x)).getD (27+(P++[copy P.length]).length) 0=_
 rw [List.foldl_append]
 simp only [List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
 change ((wires b P x).concat _).getD (27+(P.length+1)) 0=_
 have ix:27+(P.length+1)=(wires b P x).length:=by omega
 rw [ix]
 simp only [List.concat_eq_append,List.getD_eq_getElem?_getD,List.getElem?_append_right,
   Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,le_refl]
 simp [step,num,mod1,mod2,op,ev,ptr,List.getD_eq_getElem?_getD]

theorem pad (k:Nat) (P:List Port) (budget:P.length+k≤63) :
 ∃Q:List Port,Q.length=P.length+k ∧ ∀b x,x.length=26→ev b Q x=ev b P x := by
 induction k generalizing P with
 | zero => exact ⟨P,by simp,by simp⟩
 | succ k ih =>
   let Q:=P++[copy P.length]
   have h:Q.length=P.length+1:=by simp [Q]
   obtain ⟨R,hr,eq⟩:=ih Q (by omega)
   refine ⟨R,by omega,?_⟩
   intro b x hx
   exact (eq b x hx).trans (copy_step P (by omega) b x hx)

theorem exact63 : posted ↔ ∀P:List Port,P.length=63→grades P→positive P→bad P := by
 rw [interface]
 refine ⟨fun all P h=>all P h.le,?_⟩
 intro full P h g e
 obtain ⟨Q,hq,same⟩:=pad (63-P.length) P (by omega)
 have gp : grades Q := by
  intro S hs
  rw [same true (gradeRow S) (by simp [gradeRow])]
  exact g S hs
 have ep:positive Q := by
  intro p l hpl
  rw [same false (pointRow p l) (by simp [pointRow,inputs])]
  exact e p l hpl
 obtain ⟨S,arc,fire⟩:=full Q (by omega) gp ep
 rw [same false (arcRow S) (by simp [arcRow,inputs])] at fire
 exact ⟨S,arc,fire⟩
end PEqualNP.Outside.L_meta_18639
