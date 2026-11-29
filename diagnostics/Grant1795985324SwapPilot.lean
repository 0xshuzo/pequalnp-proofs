import PEqualNP.Defs

namespace SwapBoard9737
variable {X I : Type}
def envelope (target : X → Bool) (swap : X → X) (x : X) : Bool :=
  target x || target (swap x)

theorem symmetricEnvelope (target : X → Bool) (swap : X → X)
    (inv : ∀ x, swap (swap x) = x) (x : X) :
    envelope target swap (swap x) = envelope target swap x := by
  simp [envelope, inv, Bool.or_comm]

theorem minimalEnvelope (target tap : X → Bool) (swap : X → X)
    (upper : ∀ x, target x = true → tap x = true)
    (invariant : ∀ x, tap (swap x) = tap x) (x : X)
    (h : envelope target swap x = true) : tap x = true := by
  cases e : target x with
  | true => exact upper x e
  | false =>
    have v : target (swap x) = true := by simpa [envelope, e] using h
    exact (invariant x).symm.trans (upper _ v)

theorem decoderCollision (target : X → Bool) (swap : I → X → X)
    (tap : I → X → Bool) (decode : (I → Bool) → Bool)
    (upper : ∀ i x, target x = true → tap i x = true)
    (invariant : ∀ i x, tap i (swap i x) = tap i x)
    (correct : ∀ x, decode (fun i => tap i x) = target x)
    (on off : X) (yes : target on = true) (no : target off = false)
    (miss : ∀ i, target (swap i off) = true) : False := by
  have same : (fun i => tap i on) = (fun i => tap i off) := by
    funext i
    exact (upper i on yes).trans ((invariant i off).symm.trans (upper i _ (miss i))).symm
  have e := congrArg decode same
  change decode (fun i => tap i on) = decode (fun i => tap i off) at e
  rw [correct, correct, yes, no] at e
  contradiction

theorem envelopeCover (target : X → Bool) (swap : I → X → X)
    (clean : ∀ x, target x = false → ∃ i, target (swap i x) = false) (x : X) :
    (∀ i, envelope target (swap i) x = true) ↔ target x = true := by
  constructor
  · intro hs
    cases hx : target x with
    | true => rfl
    | false =>
      obtain ⟨i,hi⟩ := clean x hx
      have u := hs i
      simp [envelope,hx,hi] at u
  · intro h i
    simp [envelope,h]
end SwapBoard9737

namespace SwapBoard9737.Physical
abbrev Motion := Fin 144
abbrev Frame := Fin 24
def moves : Array Nat := #[3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144,24576,40960,73728,139264,270336,532480,1056768,2105344,4202496,8396800,16785408,49152,81920,147456,278528,540672,1064960,2113536,4210688,8404992,16793600,98304,163840,294912,557056,1081344,2129920,4227072,8421376,16809984,196608,327680,589824,1114112,2162688,4259840,8454144,16842752,393216,655360,1179648,2228224,4325376,8519680,16908288,786432,1310720,2359296,4456448,8650752,17039360,1572864,2621440,4718592,8912896,17301504,3145728,5242880,9437184,17825792,6291456,10485760,18874368,12582912,20971520,25165824]
def samples : Array Nat := #[58241,727556,7340174,29360696,806931,10559816,17140738,9471013,1585249,2492441,18890962,4469032,1201281,4751910,25249344,16919176,4281090,11010133,2721798,363778,8659241,1077441,4338312,167557]
def labels : Array Nat := #[12531653,3420951,14850493,11539849,10631705,9459377,5408660,11213744,7599002,3818321,4100563,13830787,9110738,6139512,991820,1904092,3105140,15577169,1322101,13419615,8746132,8496662,7093574,14068394,8660638,9832718,10773926,6730883,10430631,4702349,946246,697028,15153556,5409844,4236196,7524108,11542057,4817421,9529895,14211820,14420078,3248958,1191824,2114360,14848541,1773113,12838419,9066200,9339994,6496010,3304616,15777165,598441,13748611,9992520,10267594,7418010,12767525,3886337,14918955,11146720,11454306,4414514,16358436,2192398,6866117,7083591,8490263,14215210,9525473,9800291,7868723,4829387,5071433,10549529,316034,15288786,15571792,5365040,16558560,8243523,11541283,6849393,7776307,5281957,7769861,3252525,6474121,7359849,11367632,2888819,14796307,3759681,2585859,83349,2576949,6323229,3347641,2199641,8478883,5026499,9710225,9044435,11284805,9053925,13437133,10379369,9233545,13488736,1395250,745840,2970086,738886,5007470,2031818,885802,14194770,13021968,14713734,13014054,8501774,13816490,12605002,1977154,3677140,1969268,5841500,674552,1625624,2502806,10038,4655390,1335738,451930,2496416,6371720,3297580,2151884,4664872,1328780,442988,5466276,4320324,1213664]
def adjacency : Array Nat := #[21037056,8527872,17063936,573440,1155072,2310144,4620288,9240576,18481152,3407872,6823936,13647872,27295744]
def detect (s : Nat) : Bool := (List.finRange 13).any fun i =>
  s.testBit i.val && (s &&& adjacency[i.val]! != 0)
def change (p s : Nat) : Nat :=
  let v := s &&& moves[p]!
  if v = 0 ∨ v = moves[p]! then s else s ^^^ moves[p]!
def marked (p j : Nat) : Bool := (labels[p]!).testBit j
def pick (p q : Nat) : Frame :=
  ⟨(labels[p]! &&& labels[q]!).log2 % 24, Nat.mod_lt _ (by decide)⟩
def page (p : Nat) : Prop :=
  (∀ j : Frame, marked p j.val = true → detect (change p samples[j.val]!) = true) ∧
  ∀ q : Motion, marked p (pick p q.val).val = true ∧ marked q.val (pick p q.val).val = true
instance (p : Nat) : Decidable (page p) := by unfold page; infer_instance
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
theorem samplesOff : ∀ j : Frame, detect samples[j.val]! = false := by decide +kernel
theorem sampleOn : detect 65537 = true := by decide +kernel
theorem range0 : ∀ j : Fin 9, page (0 * 9 + j.val) := by decide +kernel
end SwapBoard9737.Physical
