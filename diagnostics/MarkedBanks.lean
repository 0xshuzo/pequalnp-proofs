import PEqualNP.Defs

namespace PEqualNP.Outside.Marked16920

def raw : List Nat := [43690,52428,61680,65280]
def low : Nat := 30218
def high : Nat := 63226
def bits (word x y : Nat) : Nat := ((word / 2^x) % 2) + 2 * ((word / 2^y) % 2)
def applyOp (mask op x y : Nat) : Nat :=
  if op = 0 then x &&& y else if op = 1 then x ||| y else x ^^^ mask

structure Rule where
  op : Nat
  a : Nat
  b : Nat
  z : Nat

def rules (bank : List Nat) : List Rule := Id.run do
  let ws := raw ++ bank
  let mut out : List Rule := []
  for a in ws do
    let z := applyOp 65535 2 a a
    if bank.contains z then out := ⟨2,a,a,z⟩ :: out
    for b in ws do
      if a < b then
        for op in [0,1] do
          let v := applyOp 65535 op a b
          if v != a && v != b && bank.contains v then out := ⟨op,a,b,v⟩ :: out
  return out

structure Cert where
  marker : Nat
  x : Nat
  y : Nat
  palette : List Nat
  deriving Inhabited

def has (ws : List Nat) (c : Cert) (w h : Nat) : Bool :=
  (c.palette.getD (ws.idxOf w) 0).testBit h

def rawOK (ws : List Nat) (c : Cert) : Bool :=
  ws.all (fun w => has ws c w (bits w c.x c.y))
def closed (bank : List Nat) (c : Cert) : Bool :=
  let ws := raw ++ bank
  (rules bank).all fun r => (List.range 4).all fun i => (List.range 4).all fun j =>
    !(has ws c r.a i && has ws c r.b j) || has ws c r.z (applyOp 3 r.op i j)
def safe (bank : List Nat) (c : Cert) : Bool :=
  let ws := raw ++ bank
  rawOK ws c && (has ws c c.marker 3 && (closed bank c && !(has ws c low (bits high c.x c.y))))

inductive Derives (bank : List Nat) (c : Cert) : Nat → Nat → Prop
  | start {w} (h : w ∈ raw ++ bank) : Derives bank c w (bits w c.x c.y)
  | marked : Derives bank c c.marker 3
  | gate (r : Rule) (hr : r ∈ rules bank) {i j : Nat} (hi : i < 4) (hj : j < 4)
      (pa : Derives bank c r.a i) (pb : Derives bank c r.b j) :
      Derives bank c r.z (applyOp 3 r.op i j)

theorem noRoot {bank : List Nat} {c : Cert} (check : safe bank c = true) :
    ¬ Derives bank c low (bits high c.x c.y) := by
  simp only [safe, Bool.and_eq_true] at check
  obtain ⟨basic, mark, stable, goal⟩ := check
  have invariant {w h : Nat} (d : Derives bank c w h) : has (raw ++ bank) c w h = true := by
    induction d with
    | start hw => exact List.all_eq_true.1 basic _ hw
    | marked => exact mark
    | gate r hr hi hj _ _ ih1 ih2 =>
      have s := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 stable r hr)
        _ (List.mem_range.2 hi)) _ (List.mem_range.2 hj)
      simpa [ih1,ih2] using s
  intro d
  have v := invariant d
  simp [v] at goal

structure Profile where
  bank : List Nat
  cases : List Cert

def groupOK (p : Profile) : Bool :=
  (raw ++ p.bank).all fun w =>
    if (w &&& 32784) = 0 then p.cases.any fun c => c.marker == w && safe p.bank c
    else true

theorem profileSound {p : Profile} (hp : groupOK p = true) {m : Nat}
    (present : m ∈ raw ++ p.bank) (vanishes : m &&& 32784 = 0) :
    ∃ c ∈ p.cases, c.marker = m ∧ ¬ Derives p.bank c low (bits high c.x c.y) := by
  have hm := List.all_eq_true.1 hp _ present
  simp only [vanishes, if_pos] at hm
  obtain ⟨c,hc,h⟩ := List.any_eq_true.1 hm
  obtain ⟨eq,ok⟩ := Bool.and_eq_true.1 h
  exact ⟨c,hc,beq_iff_eq.mp eq,noRoot ok⟩

def p0 : Profile := ⟨[240,255,30218,30479,34816,35056,52224,61098,65274], [⟨30218,11,15,[8,8,4,8,1,1,9,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,1,9,9,9,9,8,8,9]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok0 : groupOK p0 = true := by decide +kernel

def p1 : Profile := ⟨[240,255,30218,30479,34816,35056,52224,64250,65274], [⟨30218,11,15,[8,8,4,8,1,1,9,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,1,9,9,9,9,8,8,9]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok1 : groupOK p1 = true := by decide +kernel

def p2 : Profile := ⟨[240,255,30218,30479,34816,35056,52224,64752,65274], [⟨30218,11,15,[8,8,4,8,1,1,9,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,1,9,9,9,9,8,8,9]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok2 : groupOK p2 = true := by decide +kernel

def p3 : Profile := ⟨[255,30218,30479,34816,35056,35071,52224,64752,65274], [⟨30218,11,15,[8,8,4,8,1,9,1,8,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,9,9,9,9,9,8,8,9]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok3 : groupOK p3 = true := by decide +kernel

def p4 : Profile := ⟨[255,30218,30479,34952,35056,35071,52224,64752,65274], [⟨30218,11,15,[8,8,4,8,1,9,1,8,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,9,9,8,9,9,8,8,9]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok4 : groupOK p4 = true := by decide +kernel

def p5 : Profile := ⟨[522,783,29696,29808,30218,30583,34952,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,1,9,1,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,1,9,1,8,8,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,1,9,1,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,1,9,1,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok5 : groupOK p5 = true := by decide +kernel

def p6 : Profile := ⟨[522,783,29696,29808,30218,34952,35727,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,1,9,8,8,8,9]⟩,⟨29696,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok6 : groupOK p6 = true := by decide +kernel

def p7 : Profile := ⟨[522,783,29696,29936,30218,30719,34816,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,1,9,1,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,9,9,9,9,8,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,1,9,1,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,1,9,1,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok7 : groupOK p7 = true := by decide +kernel

def p8 : Profile := ⟨[522,783,29696,29936,30218,34816,35599,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,9,9,9,9,8,9]⟩,⟨29696,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,9,1,9,1,9,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok8 : groupOK p8 = true := by decide +kernel

def p9 : Profile := ⟨[522,783,29696,30218,30464,30583,34952,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,9,1,1,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,9,1,1,8,8,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,9,1,1,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,9,1,1,8,8,8]⟩,⟨30464,11,15,[8,8,4,8,1,1,9,9,9,1,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok9 : groupOK p9 = true := by decide +kernel

def p10 : Profile := ⟨[522,783,29696,30218,30464,30719,34816,52224,64752], [⟨522,11,15,[8,8,4,8,9,1,9,9,1,1,8,8,8]⟩,⟨783,11,15,[8,8,4,8,9,9,9,9,1,1,8,8,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,9,1,1,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,9,1,1,8,8,8]⟩,⟨30464,11,15,[8,8,4,8,1,1,9,9,9,1,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok10 : groupOK p10 = true := by decide +kernel

def p11 : Profile := ⟨[522,783,29696,30218,30583,34952,52224,64512,64752], [⟨522,11,15,[8,8,4,8,9,1,9,9,1,8,8,8,8]⟩,⟨783,4,4,[1,1,8,1,1,9,1,1,8,1,1,1,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok11 : groupOK p11 = true := by decide +kernel

def p12 : Profile := ⟨[522,783,29696,30218,30583,34952,64512,64752,64764], [⟨522,11,15,[8,8,4,8,9,1,9,9,1,8,8,8,8]⟩,⟨783,4,4,[1,1,8,1,1,9,1,1,8,1,1,9,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok12 : groupOK p12 = true := by decide +kernel

def p13 : Profile := ⟨[522,783,29696,30218,30719,34816,52224,64512,64752], [⟨522,11,15,[8,8,4,8,9,1,9,9,1,8,8,8,8]⟩,⟨783,4,4,[1,1,8,1,1,9,1,1,8,1,1,1,9]⟩,⟨29696,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,9,1,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13 : groupOK p13 = true := by decide +kernel

def p14 : Profile := ⟨[522,783,30218,30719,34816,52224,64512,64752,65034], [⟨522,11,15,[8,8,4,8,9,1,1,1,8,8,8,8,8]⟩,⟨783,4,4,[1,1,8,1,1,9,1,8,1,1,1,9,1]⟩,⟨30218,11,15,[8,8,4,8,1,1,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok14 : groupOK p14 = true := by decide +kernel

def p15 : Profile := ⟨[783,30218,30458,30719,34816,52224,64752,65274,65295], [⟨783,11,15,[8,8,4,8,9,9,9,9,9,8,9,9,8]⟩,⟨30218,11,15,[8,8,4,8,1,9,1,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok15 : groupOK p15 = true := by decide +kernel

def p16 : Profile := ⟨[783,30218,30464,30479,30583,34952,52224,64752,65274], [⟨783,11,15,[8,8,4,8,9,9,9,9,1,8,8,9,9]⟩,⟨30218,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩,⟨30464,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok16 : groupOK p16 = true := by decide +kernel

def p17 : Profile := ⟨[783,30218,30464,30479,30719,34816,52224,64752,65274], [⟨783,11,15,[8,8,4,8,9,9,9,9,1,8,8,9,9]⟩,⟨30218,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩,⟨30464,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,9,9,9,1,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok17 : groupOK p17 = true := by decide +kernel

def p18 : Profile := ⟨[783,30218,30479,30719,34816,52224,64752,65274,65295], [⟨783,11,15,[8,8,4,8,9,9,9,1,8,8,9,9,8]⟩,⟨30218,11,15,[8,8,4,8,1,9,9,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,1,9,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok18 : groupOK p18 = true := by decide +kernel

def p19 : Profile := ⟨[783,30218,30719,34816,52224,64752,65034,65274,65295], [⟨783,11,15,[8,8,4,8,9,1,1,8,8,9,13,13,13]⟩,⟨30218,11,15,[8,8,4,8,1,9,1,8,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok19 : groupOK p19 = true := by decide +kernel

def p20 : Profile := ⟨[2570,3855,30218,30719,34816,34952,64512,64764,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok20 : groupOK p20 = true := by decide +kernel

def p21 : Profile := ⟨[2570,3855,30218,30719,34816,43008,64512,64764,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok21 : groupOK p21 = true := by decide +kernel

def p22 : Profile := ⟨[2570,3855,30218,30719,34816,43520,64512,64764,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok22 : groupOK p22 = true := by decide +kernel

def p23 : Profile := ⟨[2570,3855,30218,30719,34816,52224,52746,61440,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,4,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,4,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,4,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok23 : groupOK p23 = true := by decide +kernel

def p24 : Profile := ⟨[2570,3855,30218,30719,34816,52224,61440,64010,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,4,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,4,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,4,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok24 : groupOK p24 = true := by decide +kernel

def p25 : Profile := ⟨[2570,3855,30218,30719,34816,52224,61440,64512,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,4,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,4,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,4,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok25 : groupOK p25 = true := by decide +kernel

def p26 : Profile := ⟨[2570,3855,30218,30719,34816,52224,64512,64752,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok26 : groupOK p26 = true := by decide +kernel

def p27 : Profile := ⟨[2570,3855,30218,30719,34816,52224,64512,64764,65034], [⟨2570,11,15,[8,8,4,8,10,2,1,1,8,8,8,8,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok27 : groupOK p27 = true := by decide +kernel

def p28 : Profile := ⟨[3594,3855,30218,30719,34816,52224,61098,61440,65034], [⟨3594,11,15,[8,8,4,8,10,2,1,1,8,8,8,4,8]⟩,⟨3855,11,15,[8,8,4,8,10,10,1,1,8,8,8,4,8]⟩,⟨30218,11,15,[8,8,4,8,2,2,9,1,8,8,8,4,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok28 : groupOK p28 = true := by decide +kernel

def p29 : Profile := ⟨[3855,30218,30458,30719,34816,52224,61098,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok29 : groupOK p29 = true := by decide +kernel

def p30 : Profile := ⟨[3855,30218,30458,30719,34816,52224,64250,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok30 : groupOK p30 = true := by decide +kernel

def p31 : Profile := ⟨[3855,30218,30458,30719,34816,52224,64752,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok31 : groupOK p31 = true := by decide +kernel

def p32 : Profile := ⟨[3855,30218,30479,30719,34816,52224,61098,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,2,9,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok32 : groupOK p32 = true := by decide +kernel

def p33 : Profile := ⟨[3855,30218,30479,30719,34816,52224,64250,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,2,9,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok33 : groupOK p33 = true := by decide +kernel

def p34 : Profile := ⟨[3855,30218,30479,30719,34816,52224,64752,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,1,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,1,8,8,8,8,8]⟩,⟨30479,11,15,[8,8,4,8,2,9,9,1,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok34 : groupOK p34 = true := by decide +kernel

def p35 : Profile := ⟨[3855,30218,30719,34816,52224,61098,65034,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,8,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,8,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok35 : groupOK p35 = true := by decide +kernel

def p36 : Profile := ⟨[3855,30218,30719,34816,52224,64010,64250,65034,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,8,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,8,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok36 : groupOK p36 = true := by decide +kernel

def p37 : Profile := ⟨[3855,30218,30719,34816,52224,64250,65034,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,8,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,8,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok37 : groupOK p37 = true := by decide +kernel

def p38 : Profile := ⟨[3855,30218,30719,34816,52224,64752,65034,65274,65295], [⟨3855,11,15,[8,8,4,8,10,1,1,8,8,8,8,8,8]⟩,⟨30218,11,15,[8,8,4,8,2,9,1,8,8,8,8,8,8]⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok38 : groupOK p38 = true := by decide +kernel

def recorded : List Profile := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38]
theorem allOK (p : Profile) (h : p ∈ recorded) : groupOK p = true := by
  simp only [recorded,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
end PEqualNP.Outside.Marked16920
