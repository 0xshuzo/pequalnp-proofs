import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9471.NineBoard
abbrev H := Fin 5
end PEqualNP.Outside.L_meta_9471.NineBoard

namespace PEqualNP.Outside.L_meta_9471.Ledger
open NineBoard
abbrev J := Fin 7
def ty : J→H→Nat := ![![0,3,4,4,4],![1,2,4,4,4],![1,3,3,3,5],![1,3,3,4,4],![2,2,3,3,5],![2,2,3,4,4],![2,3,3,3,4]]
def W : J→H→Nat := ![![17,35,29,29,29],![47,29,25,25,25],![42,26,26,26,23],![43,27,27,23,23],![37,37,19,19,19],![37,37,19,19,19],![42,20,20,20,17]]

def allowance (n:Nat) (t:H→Fin 7) : Nat :=
  if (List.finRange 5).any (fun h => decide ((t h).val<n)) then 15 else min 15 (15-(∑h,(t h).val)+(Finset.univ.filter (fun h=>(t h).val=n)).card*(n*4))
def weight (t:H→Fin 7) := ∑h,24*(6-(t h).val).choose 2
def rank (t:H→Fin 7) (h:H) : H := ⟨((List.finRange 5).filter (fun j=>decide (t j<t h ∨ (t j=t h ∧ j<h)))).length%5,by omega⟩
def family (t:H→Fin 7) : J := ((List.finRange 7).find? (fun i=>decide (∀h,(t h).val=ty i (rank t h)))).getD 0
def classified (t:H→Fin 7) : Prop :=
    347+6*allowance 1 t+6*allowance 2 t≤weight t ∨
    ((∑h,(t h).val)=15 ∧ (∀ h k,rank t h=rank t k → h=k) ∧ ∀h,(t h).val=ty (family t) (rank t h))
instance (t:H→Fin 7) : Decidable (classified t) := by unfold classified; infer_instance
def fee1 (t:Nat) (m:Bool) := 6*(4-(t-(if m then 1 else 0)))
def fee2 (t:Nat) (m:Bool) := 2*(3-(t-(if m then 2 else 1)))
def pairCost (i:J) (m:Finset H) (h a b:H) : Nat :=
  if h≠a ∧ h≠b ∧ a≠b then 3+fee1 (ty i a) (decide (a∈m))+fee2 (ty i b) (decide (b∈m)) else 0
def peak (i:J) (m:Finset H) (h:H) : Nat :=
  Finset.univ.sup (fun a => Finset.univ.sup (fun b => pairCost i m h a b))
theorem posFee (i:J) (m:Finset H) {h a b:H} (ha:h≠a) (hb:h≠b) (ab:a≠b) :
    3+fee1 (ty i a) (decide (a∈m))+fee2 (ty i b) (decide (b∈m)) ≤ peak i m h := by
  have one : pairCost i m h a b ≤ Finset.univ.sup (fun k=>pairCost i m h a k) :=
    Finset.le_sup (f:=fun k=>pairCost i m h a k) (Finset.mem_univ b)
  have two : Finset.univ.sup (fun k=>pairCost i m h a k) ≤ peak i m h :=
    Finset.le_sup (f:=fun j=>Finset.univ.sup (fun k=>pairCost i m h j k)) (Finset.mem_univ a)
  have test : h≠a ∧ h≠b ∧ a≠b := ⟨ha,hb,ab⟩
  simpa only [pairCost,if_pos test] using one.trans two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem rowPrice : ∀i:J, ∀m:Finset H, (∑h∈m,peak i m h) ≤ ∑h∈m,W i h := by decide +kernel
theorem bankPrice : ∀i:J, 32+∑h,ty i h*W i h ≤ ∑h,24*(6-ty i h).choose 2 := by decide +kernel
theorem grid00 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid01 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid02 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid03 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid04 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid05 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid06 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid10 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid11 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid12 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid13 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid14 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid15 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid16 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid20 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid21 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid22 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid23 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid24 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid25 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid26 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid30 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid31 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid32 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid33 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid34 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid35 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid36 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid40 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid41 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid42 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid43 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid44 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid45 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid46 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid50 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid51 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid52 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid53 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid54 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid55 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid56 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid60 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,0,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid61 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,1,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid62 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,2,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid63 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,3,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid64 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,4,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid65 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,5,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid66 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,6,c,d,e]; (∑h,(t h).val)≤15 → classified t := by decide +kernel
theorem grid (t:H→Fin 7) (lim:(∑h,(t h).val)≤15) : classified t := by
  have eq : t=![t 0,t 1,t 2,t 3,t 4] := by funext h; fin_cases h <;> rfl
  rw [eq] at lim ⊢
  generalize e : t 0=a at lim ⊢
  generalize f : t 1=b at lim ⊢
  fin_cases a <;> fin_cases b
  · exact grid00 _ _ _ lim
  · exact grid01 _ _ _ lim
  · exact grid02 _ _ _ lim
  · exact grid03 _ _ _ lim
  · exact grid04 _ _ _ lim
  · exact grid05 _ _ _ lim
  · exact grid06 _ _ _ lim
  · exact grid10 _ _ _ lim
  · exact grid11 _ _ _ lim
  · exact grid12 _ _ _ lim
  · exact grid13 _ _ _ lim
  · exact grid14 _ _ _ lim
  · exact grid15 _ _ _ lim
  · exact grid16 _ _ _ lim
  · exact grid20 _ _ _ lim
  · exact grid21 _ _ _ lim
  · exact grid22 _ _ _ lim
  · exact grid23 _ _ _ lim
  · exact grid24 _ _ _ lim
  · exact grid25 _ _ _ lim
  · exact grid26 _ _ _ lim
  · exact grid30 _ _ _ lim
  · exact grid31 _ _ _ lim
  · exact grid32 _ _ _ lim
  · exact grid33 _ _ _ lim
  · exact grid34 _ _ _ lim
  · exact grid35 _ _ _ lim
  · exact grid36 _ _ _ lim
  · exact grid40 _ _ _ lim
  · exact grid41 _ _ _ lim
  · exact grid42 _ _ _ lim
  · exact grid43 _ _ _ lim
  · exact grid44 _ _ _ lim
  · exact grid45 _ _ _ lim
  · exact grid46 _ _ _ lim
  · exact grid50 _ _ _ lim
  · exact grid51 _ _ _ lim
  · exact grid52 _ _ _ lim
  · exact grid53 _ _ _ lim
  · exact grid54 _ _ _ lim
  · exact grid55 _ _ _ lim
  · exact grid56 _ _ _ lim
  · exact grid60 _ _ _ lim
  · exact grid61 _ _ _ lim
  · exact grid62 _ _ _ lim
  · exact grid63 _ _ _ lim
  · exact grid64 _ _ _ lim
  · exact grid65 _ _ _ lim
  · exact grid66 _ _ _ lim

end PEqualNP.Outside.L_meta_9471.Ledger
