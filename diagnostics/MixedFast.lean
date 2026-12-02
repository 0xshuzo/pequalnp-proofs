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
def read (b : Fin 4 → Bool) (q : Bool) (y : X) := (decodeBits ⟨(bin4 b + (if q then 16 else 0)) % 32,Nat.mod_lt _ (by decide)⟩).testBit y.val

def Panel (k : ℕ) := ∃ (p : X → Fin k → Bool) (h : X → X → Bool) (dec : (Fin k → Bool) → Bool → X → Bool),
    (∀ a b, subset a b → ∀ i,p a i=true → p b i=true) ∧
    (∀ a b y,subset a b → h a y=true → h b y=true) ∧
    (∀ a y z,subset y z → h a y=true → h a z=true) ∧
    (∀ a b s t y z,(∀ i,a i=true → b i=true) → (s=true → t=true) → subset y z → dec a s y=true → dec b t z=true) ∧
    (∀ a y,dec (p a) (!(h a y)) y=board a y)
lemma bits_le {a b : Nat} (h : a &&& b = a) (j : Nat) (old : a.testBit j=true) : b.testBit j=true := by
  have t := congrArg (fun z : Nat=>z.testBit j) h
  simp [Nat.testBit_and,old] at t
  exact t

def id (a : Fin 4 → Bool) (q : Bool) : Fin 32 := ⟨(bin4 a+(if q then 16 else 0)) % 32,Nat.mod_lt _ (by decide)⟩
def hcols (y : X) : Nat := ![18441955618964154496, 18441955618964154496, 18441958917499846636, 18441958917499846636, 18441955618964154496, 18441955618964154496, 18441958917499846636, 18441958917499846636, 18446740762289761516, 18446740762289761516, 18446744060824649708, 18446744060824649708, 18446740762289761516, 18446740762289761516, 18446744060824649708, 18446744060824649708, 18446744073708568480, 18446744073708568480, 18446744073709354988, 18446744073709354988, 18446744073708568480, 18446744073708568480, 18446744073709354988, 18446744073709354988, 18446744073709551598, 18446744073709551598, 18446744073709551615, 18446744073709551615, 18446744073709551598, 18446744073709551598, 18446744073709551615, 18446744073709551615, 18446744073709529216, 18446744073709529216, 18446744073709551615, 18446744073709551615, 18446744073709529216, 18446744073709529216, 18446744073709551615, 18446744073709551615, 18446744073709546732, 18446744073709546732, 18446744073709551615, 18446744073709551615, 18446744073709546732, 18446744073709546732, 18446744073709551615, 18446744073709551615, 18446744073709551530, 18446744073709551530, 18446744073709551615, 18446744073709551615, 18446744073709551530, 18446744073709551530, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615] y
def dcols (y : X) : Nat := ![0, 4278224896, 4294617768, 4294639528, 4042293376, 4293953664, 4294638328, 4294639608, 4294757576, 4294770632, 4294901496, 4294901752, 4294769912, 4294770680, 4294901496, 4294901752, 4294757576, 4294770632, 4294901736, 4294901736, 4294769912, 4294770680, 4294901752, 4294901752, 4294770680, 4294770680, 4294901758, 4294901758, 4294770680, 4294770680, 4294901758, 4294901758, 4294617760, 4294639520, 4294639610, 4294639610, 4294638320, 4294639600, 4294639610, 4294639610, 4294901736, 4294901736, 4294901758, 4294901758, 4294901752, 4294901752, 4294901758, 4294901758, 4294901498, 4294901754, 4294901758, 4294901758, 4294901498, 4294901754, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758, 4294901758] y
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rowData : ∀ x z,subset x z → tags x &&& tags z=tags x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem colData : (∀ y z,subset y z → hcols y &&& hcols z = hcols y) ∧
  (∀ x y,(hcols y).testBit x.val=hi x y) ∧
  (∀ y z,subset y z → dcols y &&& dcols z = dcols y) ∧
  (∀ (i : Fin 32) y,(dcols y).testBit i.val=(decodeBits i).testBit y.val) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem decData : (∀ a b s,(∀ i,a i=true → b i=true) → decodeBits (id a s) &&& decodeBits (id b s)=decodeBits (id a s)) ∧
  (∀ a s t,(s=true → t=true) → decodeBits (id a s) &&& decodeBits (id a t)=decodeBits (id a s)) := by decide +kernel

theorem posData : ∀ a b,subset a b → ∀ i,pos a i=true → pos b i=true := fun a b h i=>bits_le (rowData a b h) i.val
theorem hiDataX : ∀ a b y,subset a b → hi a y=true → hi b y=true := fun a b y h=>bits_le (rowData a b h) (4+y.val)
theorem hiDataY : ∀ a y z,subset y z → hi a y=true → hi a z=true := by
  intro a y z h;rw [←colData.2.1,←colData.2.1 a z];exact bits_le (colData.1 y z h) a.val
theorem readPos : ∀ a b s y,(∀ i,a i=true → b i=true) → read a s y=true → read b s y=true := fun a b s y h=>bits_le (decData.1 a b s h) y.val
theorem readNeg : ∀ a s t y,(s=true → t=true) → read a s y=true → read a t y=true := fun a s t y h=>bits_le (decData.2 a s t h) y.val
theorem readRight : ∀ a s y z,subset y z → read a s y=true → read a s z=true := by
  intro a s y z h;change (decodeBits (id a s)).testBit y.val=true → (decodeBits (id a s)).testBit z.val=true
  rw [←colData.2.2.2,←colData.2.2.2 _ z];exact bits_le (colData.2.2.1 y z h) (id a s).val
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
    have prev := dm _ _ _ _ _ _ (fun t ht=>by specialize no t ht;cases hp : p (chain j.castSucc) t <;> simp_all) hb (self (query j)) ((fit _ _).trans (chainData.2 j).2)
    rw [fit,(chainData.2 j).1] at prev;contradiction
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
