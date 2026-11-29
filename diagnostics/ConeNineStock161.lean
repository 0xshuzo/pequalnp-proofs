import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_161
abbrev W := BitVec 16
def ops (x y : W) : List W := [x &&& y, x ||| y]

abbrev Small := BitVec 4
abbrev allBits : Small := BitVec.allOnes 4
def constant (w : Small) : Prop := w = 0 ∨ w = allBits
instance (w : Small) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → Small) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → Small) (s : Finset W) := ∑ x ∈ s, weight φ x
def atRow (code : Nat) (i : Fin 4) := (code >>> (4*i.val)) % 16
def proj (code : Nat) (w : W) : Small :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 4 => w.getLsbD (atRow code i))).cast List.length_ofFn
def put (bank : BitVec 16) (v : Small) := bank ||| ((1 : BitVec 16) <<< v.toNat)
def board (ws : List Small) : BitVec 16 := ws.foldr (fun v b => put b v) 0
def subStock (u v : BitVec 16) : Bool := (u &&& v) == u
def below (xs : List (BitVec 16)) (s : BitVec 16) := xs.any (subStock s)
def shape (b : Bool) : List Small := if b then [3,12] else [1,14]
def imageTargets (T : List W) (code : Nat) := (T.map (proj code)).toFinset
def gateCredit (ws : List W) (code : Nat) := mass (proj code) ws.toFinset
def projectedStock (ws : List W) (code : Nat) := board (0::allBits::ws.map (proj code))
def stock1_0 : List (BitVec 16) := [49151, 65533]
def stock1_1 : List (BitVec 16) := [43775, 43967, 44975, 48059, 49149, 56797, 62965, 64981, 65365]
def stock1_2 : List (BitVec 16) := [43775, 43965, 44975, 48059, 48597, 56797, 62965, 65365]
def stock1_3 : List (BitVec 16) := [43413, 43775, 44975, 48059, 56797, 62965, 65365]
def stock1_4 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_5 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_6 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_7 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_8 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_9 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_10 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock1_11 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
def stock3_0 : List (BitVec 16) := [61439, 65527]
def stock3_1 : List (BitVec 16) := [44799, 45039, 52991, 53231, 61431, 63475, 63477, 65395, 65397]
def stock3_2 : List (BitVec 16) := [36591, 43775, 44791, 44975, 45031, 52479, 52983, 53199, 53223, 59379, 59381, 61299, 61301, 62451, 62965, 63345, 65331, 65365]
def stock3_3 : List (BitVec 16) := [36583, 42739, 42741, 42979, 42981, 43775, 44659, 44661, 44899, 44901, 44975, 50931, 50933, 51171, 51173, 52479, 52851, 52853, 53091, 53093, 53199, 59249, 62451, 62965, 65331, 65365]
def stock3_4 : List (BitVec 16) := [34531, 34533, 36451, 36453, 42609, 42849, 43775, 44975, 50801, 51041, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_5 : List (BitVec 16) := [34401, 43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_6 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_7 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_8 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_9 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_10 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def stock3_11 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
def floors (b : Bool) : Nat → List (BitVec 16)
  | 0 => if b then stock3_0 else stock1_0
  | 1 => if b then stock3_1 else stock1_1
  | 2 => if b then stock3_2 else stock1_2
  | 3 => if b then stock3_3 else stock1_3
  | 4 => if b then stock3_4 else stock1_4
  | 5 => if b then stock3_5 else stock1_5
  | 6 => if b then stock3_6 else stock1_6
  | 7 => if b then stock3_7 else stock1_7
  | 8 => if b then stock3_8 else stock1_8
  | 9 => if b then stock3_9 else stock1_9
  | 10 => if b then stock3_10 else stock1_10
  | 11 => if b then stock3_11 else stock1_11
  | _ => []
def checkCut (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat) : Bool :=
  decide (imageTargets T code = (shape b).toFinset) &&
   (decide (k < gateCredit ws code) || below (floors b (k-gateCredit ws code)) (projectedStock ws code))
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

def unitSep (i j : Nat) (w : W) := w.getLsbD i && !(w.getLsbD j)
def cover (pairs : List (Nat × Nat)) (ws : List W) : Bool :=
  pairs.all fun ij => ws.any (unitSep ij.1 ij.2)

def finalBank (T ws : List W) : Bool := T.all fun w => ws.contains w

def targets : List W := [855,64680]
def flags : List (Nat × Nat) :=
  ((List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)).filter
    fun ij => targets.any (unitSep ij.1 ij.2)
def sortBank (ws : List W) := ws.insertionSort (fun a b => a.toNat ≤ b.toNat)
def bankLT : List W → List W → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | a::aa,b::bb => decide (a.toNat < b.toNat) || ((a==b) && bankLT aa bb)
inductive Cache where
  | leaf
  | node (src : List W) (tag : Nat) (left right : Cache)
def Cache.contains : Cache → List W → Bool
  | .leaf,_ => false
  | .node src _ l r,ws => if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws
def candidate (T : List W) (flags : List (Nat × Nat)) (k : Nat) (prev : Cache) (ws : List W) :=
  decide (ws.length ≤ k+T.length) && !(ws.contains 0 || ws.contains (BitVec.allOnes 16)) &&
    cover flags ws && (if k=0 then finalBank T ws else !(prev.contains (sortBank ws)))

def moves (ws : List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z => if ws.contains z then [] else (keepChoices a b r).map (z::·)
def zipReject (cut : Nat → List W → Bool) : List Nat → List (List W) → Bool
  | [], [] => true
  | h::hs,w::ws => cut h w && zipReject cut hs ws
  | _,_ => false
namespace Minor0
def minorT := ([65053, 482] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
end Minor0
namespace Minor1
def minorT := ([10, 65525] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
end Minor1
namespace Minor2
def minorT := ([65035, 500] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
end Minor2
namespace Minor3
def minorT := ([65333, 202] : List W)
def minorRaw := ([65295, 240, 65297, 34, 68, 136] : List W)
end Minor3
namespace Minor4
def minorT := ([10, 65525] : List W)
def minorRaw := ([65479, 56, 65481, 18, 36] : List W)
end Minor4
namespace Wide
abbrev allBits : W := BitVec.allOnes 16
def constant (w : W) : Prop := w = 0 ∨ w = allBits
instance (w : W) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → W) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → W) (s : Finset W) := ∑ x ∈ s, weight φ x
def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rectangle (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
def rawPlus (R : List W) := 0 :: (BitVec.allOnes 16) :: R
def onceBank (R : List W) := R ++ (R.flatMap fun a => R.flatMap fun b => ops a b)
def expense (R V : List W) := V.countP fun v => !(R.contains v)
def chartCheck (T A R : List W) (k p m code : Nat) (ws : List W) :=
  let V := ws.map (rectangle m code)
  let U := rawPlus R
  decide (V.length ≤ 16) && decide ((T.map (rectangle m code)).toFinset=A.toFinset) &&
    decide (k + expense U V < p + mass (rectangle m code) ws.toFinset) &&
      V.all fun v => (onceBank U).contains v

end Wide
def cutMain : Nat → Nat → List W → Bool
  | 0, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396156772 ws
  | 1, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123184024 ws
  | 2, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68412936993 ws
  | 3, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396155680 ws
  | 4, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68156744466 ws
  | 5, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123181840 ws
  | 6, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 15363477 ws
  | 7, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 1659558 ws
  | 8, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 12228453 ws
  | 9, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 9020502 ws
  | 10, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3932346705 ws
  | 11, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 68412938085 ws
  | 12, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 311010390 ws
  | 13, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3130553940 ws
  | 14, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 63831639636 ws
  | 15, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 49184909649 ws
  | 16, k, ws => checkCut targets k ws true 21281
  | 17, k, ws => checkCut targets k ws true 21313
  | 18, k, ws => checkCut targets k ws true 21345
  | 19, k, ws => checkCut targets k ws true 30017
  | 20, k, ws => checkCut targets k ws true 21377
  | 21, k, ws => checkCut targets k ws true 21393
  | 22, k, ws => checkCut targets k ws true 21394
  | 23, k, ws => checkCut targets k ws true 21398
  | 24, k, ws => checkCut targets k ws true 30100
  | 25, k, ws => checkCut targets k ws true 30102
  | 26, k, ws => checkCut targets k ws true 41761
  | 27, k, ws => checkCut targets k ws true 41794
  | 28, k, ws => checkCut targets k ws true 41825
  | 29, k, ws => checkCut targets k ws true 41826
  | 30, k, ws => checkCut targets k ws true 42337
  | 31, k, ws => checkCut targets k ws true 41858
  | 32, k, ws => checkCut targets k ws true 42374
  | 33, k, ws => checkCut targets k ws true 42886
  | 34, k, ws => checkCut targets k ws true 41874
  | 35, k, ws => checkCut targets k ws true 42386
  | 36, k, ws => checkCut targets k ws true 42388
  | 37, k, ws => checkCut targets k ws true 42390
  | 38, k, ws => checkCut targets k ws true 42902
  | 39, k, ws => checkCut targets k ws true 46486
  | 40, k, ws => checkCut targets k ws true 47746
  | 41, k, ws => checkCut targets k ws true 47750
  | 42, k, ws => checkCut targets k ws true 49936
  | 43, k, ws => checkCut targets k ws true 49952
  | 44, k, ws => checkCut targets k ws true 50497
  | 45, k, ws => checkCut targets k ws true 50564
  | 46, k, ws => checkCut targets k ws true 50566
  | 47, k, ws => checkCut targets k ws true 51076
  | 48, k, ws => checkCut targets k ws true 51842
  | 49, k, ws => checkCut targets k ws true 51844
  | 50, k, ws => checkCut targets k ws true 51860
  | 51, k, ws => checkCut targets k ws true 54049
  | 52, k, ws => checkCut targets k ws true 54593
  | 53, k, ws => checkCut targets k ws true 54625
  | 54, k, ws => checkCut targets k ws true 55958
  | 55, k, ws => checkCut targets k ws true 58774
  | 56, k, ws => checkCut targets k ws true 60034
  | 57, k, ws => checkCut targets k ws true 60050
  | _, k, ws => false
def limbs64 : List Nat → Nat
  | [] => 0
  | a::t => a + (limbs64 t <<< 64)
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % (2^width)) :: digits width n (x >>> width)
def fieldMenu (i : Nat) : List (Nat × Nat) :=
  (digits 8 (i % 256) (i >>> 8)).map fun q => (q >>> 4,q % 16)
def fieldHints (i : Nat) : List Nat :=
  let remaining := i  >>>  (8 * (1 + i % 256))
  digits 6 (remaining % 256) (remaining >>> 8)
def enoughSpace (T : List W) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun ij => T.any (unitSep ij.1 ij.2)
def nodeTestFields (T : List W) (k : Nat) (prev : Cache)
    (cut : Nat → List W → Bool) (ws : List W) (i : Nat) :=
  let ps := fieldMenu i
  !(finalBank T ws) && enoughSpace T ps &&
    zipReject cut (fieldHints i) ((moves ws).filter (candidate T ps k prev))
def Cache.inspect (p : List W → Nat → Bool) : Cache → Bool
  | .leaf => true
  | .node src tag l r => p src tag && l.inspect p && r.inspect p
def stepTest (ws : List W) (next : List W → Bool) :=
  (pairs ws).any fun (a,b,r) =>
    (ops a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept => next (z::kept)

def audit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache) (ws : List W) (tag : Nat) :=
  if tag=0 then !(finalBank T ws || stepTest ws (candidate T ps k prev))
  else checkCut T (k+1) ws (decide (65536 ≤ tag-1)) ((tag-1) % 65536)
def pairList (T : List W) (m : Nat) :=
  ((List.range m).flatMap fun i => (List.range m).map fun j => (i,j)).filter
    fun ij => T.any (unitSep ij.1 ij.2)
def ps := pairList Minor0.minorT 9
def b0 : Cache := .leaf
def b1 : Cache := .leaf
def b2 : Cache := .leaf
def b3 : Cache := .leaf
def b4 : Cache := (.node [186, 256, 292, 448, 65031, 65113] 86323 (.node [32, 186, 292, 448, 65031, 65113] 86323 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65031, 65497] 86323 (.node [2, 56, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 56, 146, 448, 65113, 65319] 90433 .leaf .leaf) .leaf) (.node [24, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf))) (.node [56, 292, 450, 65031, 65113] 0 (.node [56, 186, 448, 484, 65031, 65113] 86323 (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 292, 448, 506, 65031, 65113] 86323 (.node [56, 292, 448, 450, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [128, 186, 292, 448, 65031, 65113] 86323 (.node [64, 186, 292, 448, 65031, 65113] 86323 (.node [58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [146, 186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))) (.node [186, 292, 448, 65031, 65113, 65145] 86323 (.node [186, 292, 448, 504, 65031, 65113] 86323 (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 484, 65031, 65113] 86323 (.node [186, 292, 448, 466, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65087, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65119] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113, 65319] 90417 (.node [186, 292, 448, 65031, 65113, 65243] 86323 (.node [186, 292, 448, 65031, 65113, 65215] 86323 (.node [186, 292, 448, 65031, 65113, 65175] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65275] 86323 .leaf .leaf)) (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65479] 86323 (.node [186, 292, 448, 65031, 65113, 65405] 86323 .leaf .leaf) .leaf) (.node [186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem layer4 : b4.inspect (audit Minor0.minorT ps 3 b3)=true := by decide +kernel
def b5 : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 448, 65031, 65113] 0 (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 .leaf .leaf) (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf))) (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 (.node [56, 146, 186, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf))) (.node [56, 186, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 .leaf .leaf) (.node [56, 146, 448, 484, 65031, 65113] 86339 .leaf .leaf)) (.node [146, 186, 292, 448, 65031, 65113] 0 (.node [56, 292, 448, 466, 65031, 65113] 86339 .leaf .leaf) (.node [186, 292, 448, 65031, 65113] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem layer5 : b5.inspect (audit Minor0.minorT ps 4 b4)=true := by decide +kernel
def b6 : Cache := (.node [56, 146, 292, 448, 65031, 65113] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem layer6 : b6.inspect (audit Minor0.minorT ps 5 b5)=true := by decide +kernel
def available : List W := [65031, 56, 65113, 146, 292, 448]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem noStartingBank : available.sublists.any (candidate Minor0.minorT ps 6 b6)=false := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sameParent : Wide.chartCheck targets Minor0.minorT available 8 7 9 49184909649 [79, 240, 3840, 4369, 8738, 17476, 61440, 63624]=true := by decide +kernel
end PEqualNP.Outside.L_clb_161
