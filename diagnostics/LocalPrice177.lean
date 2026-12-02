import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.LocalPrice
def fails : Array Nat := #[2290649224,2694881440,2852170240,2863267840,3233857728,3422604288,3435921408,4026593280,4042260480,4278190080,33554944,100664832,2516620800,33685504,101056512,2526412800]

def required : Array Nat := #[0,1,4,9]

def optional : Array Nat := #[2,3,5,6,7,8,10,11,12,13,14,15]

def singles : Array Nat := #[2,4,16,256,65536]

def odd : Array Nat := #[2863311530,3435973836,1717986918,4042322160,1515870810,1010580540,2526451350,4278255360,1437226410,869020620,2573637990,267390960,2774181210,3275539260,1771465110,4294901760,1431677610,859032780,2576967270,252702960,2779077210,3284352060,1768527510,16776960,2857719210,3425907660,1721342310,4027518960,1520805210,1019462460,2523490710]


def band (a b : Nat) := a &&& b
def shift (i : Nat) := 2^i
def yn (a i : Nat) := a.testBit i
def combine (f : Nat → Nat) (N : Nat) := (List.range N).foldl (fun w i => w ||| f i) 0
def bad : Nat := 4294901480
def triples : Nat := 4276676736
def validSingleton : Nat := 65814
def requiredMask : Nat := 531
def expanded (s : Nat) : Nat := requiredMask ||| combine (fun i => if yn s i then shift optional[i]! else 0) 12
def failure (active : Nat) := combine (fun i => if yn active i then fails[i]! else 0) 16
def exposed (active omitted : Nat) := band bad (bad ^^^ failure (band active (65535 ^^^ omitted)))
def size (s : Nat) := ((List.range 16).filter (yn s)).length
def full (w : Nat) := odd.all fun o => band o w != 0 && band (4294967295 ^^^ o) w != 0
def withRow (w r : Nat) := (validSingleton ^^^ singles[r]!) ||| w
def tagged (s : Nat) (i : Nat) := yn s i &&
  (let w := exposed s (shift i)
   band w triples != 0 && full (withRow w 3) && full (withRow w 4))
def tags (s : Nat) := combine (fun i => if tagged s i then shift i else 0) 16
def hasPrice (s : Nat) := if failure s != bad then true else if size s >= 8 then true else
  (decide (6 ≤ size s) && tags s != 0 && (size s != 6 || full (exposed s (tags s))))
theorem required_private : ∀ j : Fin 4, ∃ w : Fin 32, yn bad w.val = true ∧
  ∀ i : Fin 16, yn (fails[i.val]!) w.val = decide (i.val = required[j.val]!) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem every_subset : ∀ block : Fin 16, ∀ low : Fin 256, hasPrice (expanded (block.val*256+low.val))=true := by
  intro block
  fin_cases block <;> decide +kernel
end PEqualNP.Outside.L_pcx_177.LocalPrice
