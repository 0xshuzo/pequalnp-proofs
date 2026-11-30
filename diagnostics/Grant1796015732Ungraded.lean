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
def pointRow (p l:Idx):List Nat:=inputs (fun u=>decide (u=p)) (fun u=>decide (u=l))
def gradeRow (S:Finset Nat):List Nat := List.ofFn (fun i:Fin 26=>if i.val∈S then 1 else 0)
def grades (P:List Port) := ∀S∈[Finset.range 13,Finset.Ico 13 26],1<ev true P (gradeRow S)
def positive (P:List Port) := ∀p l:Idx,p-l∈ds→ev false P (pointRow p l)=1
def bad (P:List Port) := ∃S:Finset Idx,good S ∧ ev false P (arcRow S)≠0
def posted:Prop := have x1 : Bool → List (Fin (32768 : ℕ)) → List ℕ → ℕ := fun (x1 : Bool) (x2 : List (Fin (32768 : ℕ))) (x3 : List ℕ) =>   (List.foldl         (fun (x4 : List ℕ) (x5 : Fin (32768 : ℕ)) =>           have x6 : ℕ := x4.getD (↑x5 % (128 : ℕ)) (0 : ℕ);           have x7 : ℕ := x4.getD (↑x5 / (128 : ℕ) % (128 : ℕ)) (0 : ℕ);           x4.concat (if ↑x5 < (16384 : ℕ) then bif x1 then x6 + x7 else Min.min x6 x7 else Max.max x6 x7))         ((0 : ℕ) :: (bif x1 then (0 : ℕ) else (1 : ℕ)) :: x3) x2).getD     ((27 : ℕ) + x2.length) (0 : ℕ); have x2 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x3 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → List ℕ := fun (x3 x4 : Fin (13 : ℕ) → Bool) => List.map Bool.toNat (List.ofFn x3 ++ List.ofFn x4); ∀ (x4 : List (Fin (32768 : ℕ))), x4.length ≤ (63 : ℕ) → (∀ x6 ∈ [Finset.range (13 : ℕ), Finset.Ico (13 : ℕ) (26 : ℕ)], (1 : ℕ) < x1 Bool.true x4 (List.ofFn fun (x8 : Fin (26 : ℕ)) => if ↑x8 ∈ x6 then (1 : ℕ) else (0 : ℕ))) → (∀ (x7 x8 : Fin (13 : ℕ)), x7 - x8 ∈ x2 → x1 Bool.false x4 (x3 (fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x7)) fun (x10 : Fin (13 : ℕ)) => Decidable.decide (x10 = x8)) = (1 : ℕ)) → ∃ (x8 : Finset (Fin (13 : ℕ))), (x8.card = (3 : ℕ) ∨ x8.card = (4 : ℕ)) ∧ (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x8 | x10 - x9 ∈ x2}.card ≤ (2 : ℕ)) ∧ x1 Bool.false x4 (x3 (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x2)) ≠ (0 : ℕ)
theorem interface : posted ↔ ∀P:List Port,P.length≤63→ grades P→positive P→bad P := by
  constructor
  · intro all P k d pos
    obtain ⟨S,size,arc,v⟩:=all P k d pos
    exact ⟨S,⟨size,arc⟩,v⟩
  · intro all P k d pos
    obtain ⟨S,⟨size,arc⟩,v⟩:=all P k d pos
    exact ⟨S,size,arc,v⟩
def posDerivative (neg pos grad:List Nat) :=
 ∀r:Nat,neg.getD r 0<pos.getD r 0 → 0<grad.getD r 0
theorem readOther (a:List Nat) (v r:Nat) (ne:r≠a.length):
 (a.concat v).getD r 0=a.getD r 0 := by
 rw [List.concat_eq_append]
 by_cases h:r<a.length
 · exact List.getD_append _ _ _ _ h
 · have h1:a.length≤r:=by omega
   have h2:(a++[v]).length≤r:=by simp;omega
   rw [List.getD_eq_default _ _ h1,List.getD_eq_default _ _ h2]
theorem readEnd (a:List Nat) (v:Nat):(a.concat v).getD a.length 0=v := by
 simp [List.concat_eq_append,List.getD_eq_getElem?_getD,List.getElem?_append_right]
theorem liftDeriv (g:Port) (x y d:List Nat) (hx:x.length=d.length) (hy:y.length=d.length)
 (H:posDerivative x y d):posDerivative (step false x g) (step false y g) (step true d g) := by
 intro r hr
 by_cases last:r=d.length
 · subst r
   unfold step at hr ⊢
   have rd (a:List Nat) (v:Nat) (ha:a.length=d.length) : (a.concat v).getD d.length 0=v :=by rw [←ha];exact readEnd _ _
   rw [rd _ _ hx,rd _ _ hy] at hr
   rw [readEnd]
   let i:=g.val%128
   let j:=g.val/128%128
   have sensitive:x.getD i 0<y.getD i 0 ∨ x.getD j 0<y.getD j 0 := by
    by_contra! no
    by_cases h:g.val<16384
    · exact (Nat.not_lt_of_ge (min_le_min no.1 no.2)) (by simpa [h,i,j] using hr)
    · exact (Nat.not_lt_of_ge (max_le_max no.1 no.2)) (by simpa [h,i,j] using hr)
   by_cases h:g.val<16384 <;> rcases sensitive with s|s
   · have a:=H i s; simpa [h] using (show 0<d.getD i 0+d.getD j 0 by omega)
   · have a:=H j s; simpa [h] using (show 0<d.getD i 0+d.getD j 0 by omega)
   · simpa [h] using (lt_of_lt_of_le (H i s) (le_max_left (d.getD i 0) (d.getD j 0)))
   · simpa [h] using (lt_of_lt_of_le (H j s) (le_max_right (d.getD i 0) (d.getD j 0)))
 · unfold step at hr ⊢
   rw [readOther _ _ _ (by omega),readOther _ _ _ (by omega)] at hr
   rw [readOther _ _ _ last]
   exact H r hr

theorem runDeriv (P:List Port) (x y d:List Nat) (hx:x.length=d.length) (hy:y.length=d.length)
 (H:posDerivative x y d):
 posDerivative (P.foldl (step false) x) (P.foldl (step false) y) (P.foldl (step true) d) := by
 induction P generalizing x y d with
 | nil=>exact H
 | cons g l ih=>
  apply ih _ _ _
  · simp [step,List.concat_eq_append,hx]
  · simp [step,List.concat_eq_append,hy]
  · exact liftDeriv g x y d hx hy H

def triP:Finset Idx:={2,4,6}
def triL:Finset Idx:={0,1,2}
def marks (b:Bool) : Finset Nat := if b then Finset.range 13 else Finset.Ico 13 26
def witness (b:Bool):Finset Idx:= if b then triP else triL
theorem arcW : ∀b:Bool,good (witness b) := by
 change ∀b:Bool,(_ ∨ _) ∧ ∀l:Idx,_;decide +kernel
theorem sampleGrad (b:Bool) :
 posDerivative (seed false (arcRow (witness b))) (seed false (pointRow 0 0)) (seed true (gradeRow (marks b))) := by
 have finite : ∀b:Bool,∀i:Fin 28, (seed false (arcRow (witness b))).getD i.val 0 <
   (seed false (pointRow 0 0)).getD i.val 0 → 0<(seed true (gradeRow (marks b))).getD i.val 0 := by decide +kernel
 intro r h
 by_cases jr:r<28
 · exact finite b ⟨r,jr⟩ h
 · have z1:(seed false (arcRow (witness b))).length=28:=by simp [seed,arcRow,inputs]
   have z2:(seed false (pointRow 0 0)).length=28:=by simp [seed,pointRow,inputs]
   rw [List.getD_eq_default _ _ (by omega : (seed false (arcRow (witness b))).length≤r),
       List.getD_eq_default _ _ (by omega : (seed false (pointRow 0 0)).length≤r)] at h
   omega
theorem gradePositive (P:List Port) (yes:positive P) (no:¬bad P) (b:Bool) :
 0<ev true P (gradeRow (marks b)) := by
 have plus:=yes 0 0 (by decide +kernel)
 have zero:ev false P (arcRow (witness b))=0:=by
  by_contra h; exact no ⟨witness b,arcW b,h⟩
 have h:=runDeriv P _ _ _ (by simp [seed,arcRow,inputs,gradeRow] :
    (seed false (arcRow (witness b))).length=(seed true (gradeRow (marks b))).length)
    (by simp [seed,pointRow,inputs,gradeRow] : (seed false (pointRow 0 0)).length=(seed true (gradeRow (marks b))).length)
    (sampleGrad b)
 exact h (27+P.length) (show ev false P (arcRow (witness b))<ev false P (pointRow 0 0) by omega)
theorem length_fold (b:Bool) (P:List Port) (x:List Nat) :
 (P.foldl (step b) x).length=x.length+P.length := by
 induction P generalizing x with
 | nil => simp
 | cons g ps ih => rw [List.foldl_cons,ih]; simp [step,List.concat_eq_append]; omega
def doubleWord (n:Nat):Port:=Fin.ofNat _ (129*(27+n))
theorem double_step (P:List Port) (n:P.length≤62) (b:Bool) (x:List Nat) (hx:x.length=26) :
 ev b (P++[doubleWord P.length]) x= (if b then (ev b P x + ev b P x) else ev b P x) := by
 let ptr:=27+P.length
 have short:ptr<128:=by dsimp [ptr];omega
 have bounds:129*ptr<16384:=by dsimp [ptr];omega
 have num:(doubleWord P.length).val=129*ptr:=by
  change (129*ptr)%32768=_; exact Nat.mod_eq_of_lt (by omega)
 have mod1:129*ptr%128=ptr:=by omega
 have div:129*ptr/128=ptr:=by omega
 have mod2:129*ptr/128%128=ptr:=by rw [div,Nat.mod_eq_of_lt short]
 have cp (w:List Nat) : step b w (doubleWord P.length)=
     w.concat (if b then w.getD ptr 0+w.getD ptr 0 else w.getD ptr 0) := by
  cases b <;> simp [step,num,mod1,mod2,bounds]
 have ln:(wires b P x).length=28+P.length:=by simp [wires,length_fold,seed,hx]
 have eq : wires b (P++[doubleWord P.length]) x=(wires b P x).concat
   (if b then ev b P x+ev b P x else ev b P x) := by
  simp only [wires,List.foldl_append,List.foldl_cons,List.foldl_nil,cp,ev,ptr]
 change (wires b (P++[doubleWord P.length]) x).getD (27+(P++[doubleWord P.length]).length) 0=_
 rw [eq]
 have ix:27+(P++[doubleWord P.length]).length=(wires b P x).length:=by simp [ln];try omega
 rw [ix,readEnd]

theorem ungraded62 (target:posted) (P:List Port) (n:P.length≤62) (po:positive P):bad P := by
 by_contra no
 let Q:=P++[doubleWord P.length]
 have h : ∀ x:List Nat,x.length=26→ev false Q x=ev false P x :=
  fun x hx=>double_step P n false x hx
 have grade : ∀b:Bool,1<ev true Q (gradeRow (marks b)) := by
  intro b
  have pos:=gradePositive P po no b
  have q:=double_step P n true (gradeRow (marks b)) (by simp [gradeRow])
  change ev true Q (gradeRow (marks b))=ev true P (gradeRow (marks b))+ev true P (gradeRow (marks b)) at q
  omega
 have grd:grades Q := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact grade true
  · exact grade false
 have yes:positive Q:=by
  intro p l f;rw [h _ (by simp [pointRow,inputs])];exact po p l f
 obtain ⟨S,g,v⟩:=interface.mp target Q (by simp [Q];omega) grd yes
 exact no ⟨S,g,by rwa [h _ (by simp [arcRow,inputs])] at v⟩
end PEqualNP.Outside.L_meta_18639
