import PEqualNP.Defs
import Mathlib
namespace PEqualNP.Outside.L_meta_9750.MixedCut
abbrev X := Fin 64
def subset (a b : X) := a.val &&& b.val = a.val
instance (a b : X) : Decidable (subset a b) := inferInstanceAs (Decidable (_ = _))
def unionMask (x : X) : Nat := ![0, 34, 49, 51, 24, 58, 57, 59, 44, 46, 61, 63, 60, 62, 61, 63, 22, 54, 55, 55, 30, 62, 63, 63, 62, 62, 63, 63, 62, 62, 63, 63, 11, 43, 59, 59, 27, 59, 59, 59, 47, 47, 63, 63, 63, 63, 63, 63, 31, 63, 63, 63, 31, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] x
def tags (x : X) : Nat := ![294917320878216708096, 295147004472902811649, 294918218093610138824, 295147901674606034121, 294917320878216708098, 295147901674659511491, 294918218093610138826, 295147905179352825851, 295147004473171037380, 295147004473171037381, 295147901674659511502, 295147905179352825855, 295147004473171037382, 295147905179352825847, 295147901674659511502, 295147905179352825855, 295147905179085434884, 295147905179085434885, 295147905179299347661, 295147905179299347661, 295147905179352821766, 295147905179352825847, 295147905179352825855, 295147905179352825855, 295147905179352825847, 295147905179352825847, 295147905179352825855, 295147905179352825855, 295147905179352825847, 295147905179352825847, 295147905179352825855, 295147905179352825855, 295147905179351777288, 295147905179351777289, 295147905179352825851, 295147905179352825851, 295147905179352821770, 295147905179352825851, 295147905179352825851, 295147905179352825851, 295147905179352616141, 295147905179352616141, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352821774, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352821774, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855, 295147905179352825855] x
def decodeBits (i : Fin 32) : Nat := ![0, 18446687778700787712, 18432331678715215872, 18446743854666219468, 18446740762288782528, 18446744073709354188, 18446744060824649664, 18446744073709551612, 18441958926089890440, 18446744073708433100, 18446744000695107464, 18446744073709551598, 18446744069414518472, 18446744073709485772, 18446744069414584264, 18446744073709551614, 0, 18446744072850558156, 18446742978492890880, 18446744073709551564, 18446744073709551612, 18446744073709551612, 18446744073709551612, 18446744073709551612, 18446744073709551598, 18446744073709551598, 18446744073709551598, 18446744073709551598, 18446744073709551614, 18446744073709551614, 18446744073709551614, 18446744073709551614] i
def board (x y : X) := unionMask x &&& y.val != 0
def pos (x : X) (j : Fin 4) := (tags x).testBit j.val
def hi (x y : X) := (tags x).testBit (4+y.val)
def bin4 (b : Fin 4 → Bool) := (if b 0 then 1 else 0)+(if b 1 then 2 else 0)+(if b 2 then 4 else 0)+(if b 3 then 8 else 0)
def read (b : Fin 4 → Bool) (q : Bool) (y : X) := (decodeBits ⟨(bin4 b + (if q then 16 else 0))%32,Nat.mod_lt _ (by decide)⟩).testBit y.val

def Panel (k : ℕ) := ∃ (p : X → Fin k → Bool) (h : X → X → Bool) (dec : (Fin k → Bool) → Bool → X → Bool),
    (∀ a b, subset a b → ∀ i,p a i=true → p b i=true) ∧
    (∀ a b y,subset a b → h a y=true → h b y=true) ∧
    (∀ a y z,subset y z → h a y=true → h a z=true) ∧
    (∀ a b s t y z,(∀ i,a i=true → b i=true) → (s=true → t=true) → subset y z → dec a s y=true → dec b t z=true) ∧
    (∀ a y,dec (p a) (!(h a y)) y=board a y)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem posData : ∀ a b,subset a b → ∀ i,pos a i=true → pos b i=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem hiDataX : ∀ a b y,subset a b → hi a y=true → hi b y=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem hiDataY : ∀ a y z,subset y z → hi a y=true → hi a z=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem readPos : ∀ a b s y,(∀ i,a i=true → b i=true) → read a s y=true → read b s y=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem readNeg : ∀ a s t y,(s=true → t=true) → read a s y=true → read a t y=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem readRight : ∀ a s y z,subset y z → read a s y=true → read a s z=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem fullTable : ∀ a y,read (pos a) (!(hi a y)) y=board a y := by decide +kernel

theorem four : Panel 4 := ⟨pos,hi,read,posData,hiDataX,hiDataY,
  fun a b s t y z hab hst hy h=>readRight b t y z hy (readNeg b s t y hst (readPos a b s y hab h)),fullTable⟩

def chain : Fin 5 → X := ![0, 1, 5, 29, 63]
def query : Fin 4 → X := ![2, 8, 4, 1]
theorem chainData : (∀ i j : Fin 5,i ≤ j → subset (chain i) (chain j)) ∧ ∀ j : Fin 4,
    board (chain j.castSucc) (query j)=false ∧ board (chain j.succ) (query j)=true := by decide +kernel
lemma self (y : X) : subset y y := by simp [subset]
theorem lower {k : Nat} (real : Panel k) : 4 ≤ k := by
  obtain ⟨p,h,dec,pm,hm,_,dm,fit⟩ := real
  have growth (j : Fin 4) : ∃ t,p (chain j.succ) t=true ∧ p (chain j.castSucc) t=false := by
    by_contra! no
    have rel := chainData.1 j.castSucc j.succ (le_of_lt (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
    have hb : (!(h (chain j.succ) (query j)))=true → (!(h (chain j.castSucc) (query j)))=true := by
      intro new
      have hm' := hm _ _ (query j) rel
      cases a : h (chain j.castSucc) (query j) <;> cases b : h (chain j.succ) (query j) <;> simp_all
    have back : ∀ t,p (chain j.succ) t=true → p (chain j.castSucc) t=true := by
      intro t ht
      cases v : p (chain j.castSucc) t with
      | false => exact False.elim (no t ht v)
      | true => rfl
    have prev := dm (p (chain j.succ)) (p (chain j.castSucc))
      (!(h (chain j.succ) (query j))) (!(h (chain j.castSucc) (query j)))
      (query j) (query j) back hb (self (query j)) ((fit _ _).trans (chainData.2 j).2)
    simpa [fit,(chainData.2 j).1] using prev
  choose f yes no using growth
  have distinct : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h := pm _ _ (chainData.1 a.succ b.castSucc (show a.val+1 ≤ b.val by omega)) _ (yes a)
      rw [eq,no b] at h;contradiction
    · have h := pm _ _ (chainData.1 b.succ a.castSucc (show b.val+1 ≤ a.val by omega)) _ (yes b)
      rw [←eq,no a] at h;contradiction
  simpa using Fintype.card_le_of_injective f distinct

def input (x y : X) (i : Fin 12) := if i.val < 6 then x.val.testBit i.val else y.val.testBit (i.val-6)
def literal (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem exactGraph : ∀ x y, literal (input x y)=board x y := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem fourRight : ∀ a y,hi a y=hi a (Fin.ofNat 64 (y.val &&& 58)) := by decide +kernel
end PEqualNP.Outside.L_meta_9750.MixedCut
