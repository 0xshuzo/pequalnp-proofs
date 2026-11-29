import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.TripleCodes
def masks : Array Nat := #[21,38,56,73,82,138,161,196]
def sample : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,32,33,34,36,37,38,40,41,42,48,49,50,52,64,65,66,68,69,70,72,73,74,80,81,84,88,96,98,128,129,130,132,133,134,136,137,144,160,162,164,168,192,193,194,200]
def code (x : Nat) := (List.range 8).foldl (fun acc j =>
  if (x &&& masks[j]!) = 0 then acc else acc + 2^j) 0

def labels : Array Nat := #[0,73,50,123,131,203,179,251,44,109,62,127,175,239,191,255,21,93,55,151,223,183,61,125,63,70,79,118,199,207,247,110,111,126,87,95,119,215,152,217,186,155,219,187,188,253,190,157,221,159,189,222,254,224,233,242,227,235,243,236,237,245,230,246,231,238,248,249,250,252]
set_option maxHeartbeats 0 in
theorem oracle : ∀ i : Fin 70, code sample[i.val]! = labels[i.val]! := by decide +kernel
set_option maxHeartbeats 0 in
theorem distinct : ∀ i j : Fin 70, labels[i.val]! = labels[j.val]! → i = j := by decide +kernel

theorem noSix (enc : Nat → (Fin 6 → Bool)) (readout : (Fin 6 → Bool) → Nat)
    (works : ∀ x, readout (enc x) = code x) : False := by
  let f : Fin 70 → (Fin 6 → Bool) := fun i => enc sample[i.val]!
  have inj : Function.Injective f := by
    intro i j h
    apply distinct
    rw [←oracle i,←oracle j,←works,←works]
    exact congrArg readout h
  have h := Fintype.card_le_of_injective f inj
  norm_num at h

end PEqualNP.Outside.L_meta_9838.TripleCodes
