import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_151.PrivateRows
open PEqualNP.ProofComplexity
abbrev V := Fin 11
def rowOf (x:V) : Fin 4 := ⟨(x.val+1)/3,by have := x.isLt; omega⟩
def colOf (x:V) : Nat := (x.val+1)%3
def bit (w:Nat) (x:V) := w.testBit x.val
def Clean (w:Nat) : Prop := ∀x y:V, x≠y → colOf x=colOf y → bit w x=true → bit w y=false
def Serves (w:Nat) (i:Fin 4) : Prop := ∃ x:V,rowOf x=i ∧ bit w x=true
def Private (w:Nat) (i:Fin 4) : Prop := Clean w ∧ (∀x:V,rowOf x=i → bit w x=false) ∧ ∀j:Fin 4,j≠i→Serves w j
def Wants (mask:Fin 16) (i:Fin 4) : Prop := mask.val.testBit i.val=true
def Small (mask:Fin 16) : Prop := (Finset.univ.filter (fun i:Fin 4=>mask.val.testBit i.val=true)).card≤2
def posRow (i:Fin 4) : Clause V := (Finset.univ.filter (fun x:V=>rowOf x=i)).image (fun x=>(x,true))
def Satisfies (w:Nat) (D:Clause V) := ∃ l∈D,bit w l.1=l.2
def available (mask:Fin 16) (D:Clause V) : Prop := ∀w:Nat,Clean w→(∀j,Wants mask j→Serves w j)→Satisfies w D
def privateValues : Array Nat := #[336,0,336,0,336,644,336,392,392,336,336,560,392,336,336,392,560,336,336,560,336,1064,322,385,385,322,322,0,322,0,322,0,322,546,385,322,322,385,546,322,322,546,322,1057,266,273,273,266,266,518,273,266,266,273,266,0,266,0,266,0,518,266,266,518,266,1029,42,49,49,42,42,70,49,42,42,49,70,42,42,70,42,133,42,0,42,0,42,0]
def extensionValues : Array Nat := #[1,2,4,8,16,32,64,128,256,512,1024,0,0,5,10,17,33,66,129,257,514,1025,5,6,0,0,0,40,68,132,264,516,1028,0,0,0,0,0,42,70,133,266,518,1029,33,34,68,40,48,0,0,0,320,544,1056,0,0,70,42,49,0,0,0,322,546,1057,49,42,0,0,0,0,0,0,336,560,1064,0,0,0,0,0,0,0,0,0,0,0,257,258,516,264,272,544,320,384,0,0,0,0,0,518,266,273,546,322,385,0,0,0,273,266,0,0,0,560,336,392,0,0,0,0,0,0,0,0,0,0,0,0,0,0,385,322,644,392,336,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def privWord (i:Fin 4) (x:V) (b:Bool) : Nat := privateValues[(i.val*11+x.val)*2+(if b then 1 else 0)]!
def extWord (mask:Fin 16) (x:V) : Nat := extensionValues[mask.val*11+x.val]!

instance (w:Nat) : Decidable (Clean w) := inferInstanceAs (Decidable (∀ x y:V, _))
instance (w:Nat) (i:Fin 4) : Decidable (Serves w i) := inferInstanceAs (Decidable (∃ x:V, _))
instance (w:Nat) (i:Fin 4) : Decidable (Private w i) := inferInstanceAs (Decidable (Clean w ∧ _ ∧ _))
instance (mask:Fin 16) (i:Fin 4) : Decidable (Wants mask i) := inferInstanceAs (Decidable (_ = true))
instance (mask:Fin 16) : Decidable (Small mask) := inferInstanceAs (Decidable (_ ≤ 2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem privateWitness : ∀ (i:Fin 4) (x:V) (b:Bool), (x,b)∉posRow i →
    Private (privWord i x b) i ∧ bit (privWord i x b) x=b := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem extensionWitness : ∀ (mask:Fin 16) (v:V), Small mask → ¬Wants mask (rowOf v) →
    Clean (extWord mask v) ∧ (∀j,Wants mask j→Serves (extWord mask v) j) ∧
    ∀ x:V,rowOf x=rowOf v → bit (extWord mask v) x=decide (x=v) := by decide +kernel
theorem firstRead {D:Clause V} (mask:Fin 16) (v:V)
    (small:Small mask) (fresh:¬Wants mask (rowOf v)) (supported:available mask D)
    (nonTaut:(v,true)∉D) :
    ∃ w:Nat,Private w (rowOf v) ∧
      Satisfies w (((posRow (rowOf v)).erase (v,true)) ∪ D.erase (v,false)) := by
  obtain ⟨cle,ss,single⟩ := extensionWitness mask v small fresh
  obtain ⟨⟨x,b⟩,hm,hb⟩ := supported _ cle ss
  have off : (x,b)∉posRow (rowOf v) := by
    intro hp
    obtain ⟨z,hz,hpair⟩ := Finset.mem_image.mp hp
    have e : z=x := congrArg Prod.fst hpair
    have eb : true=b := congrArg Prod.snd hpair
    subst z; subst b
    have hr : rowOf x=rowOf v := (Finset.mem_filter.mp hz).2
    have eq := single x hr
    change bit (extWord mask v) x=true at hb
    rw [hb] at eq
    have xv : x=v := by simpa using eq.symm
    apply nonTaut
    simpa [xv] using hm
  have different : (x,b)≠(v,false) := by
    intro e
    have xv : x=v := congrArg Prod.fst e
    have bv : b=false := congrArg Prod.snd e
    subst x; subst b
    have contra := single v rfl
    change bit (extWord mask v) v=false at hb
    simp [hb] at contra
  obtain ⟨hw,hl⟩ := privateWitness (rowOf v) x b off
  exact ⟨_,hw,⟨(x,b),Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨different,hm⟩),hl⟩⟩
end PEqualNP.Outside.L_pcx_151.PrivateRows
