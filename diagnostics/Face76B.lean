import PEqualNP.Defs

namespace MaskFaces9829

abbrev V := Fin 24
abbrev X := V → Bool
def clamp (m : Nat) (x : X) : X := fun i => m.testBit i.val && x i
def sample (r : Nat) : X := fun i => decide (i.val = r)
def place (x : X) (p q : V) (a b : Bool) : X :=
  Function.update (Function.update x p a) q b
def defeats (f : X → Bool) (p q : V) (a b : Bool) (r : Nat) : Bool :=
  let x := sample r
  (f (place x p q (!a) b) != f (place x p q a (!b))) ||
    (f (place x p q a (!b)) != f (place x p q (!a) (!b)))
def usable (m : Nat) (r : Nat) := r = 24 ∨ m.testBit r = true
def funnel (f : X → Bool) (p q : V) : Prop :=
  ∃ a b, ∀ x, f (place x p q (!a) b) = f (place x p q a (!b)) ∧
    f (place x p q a (!b)) = f (place x p q (!a) (!b))
theorem clamp_sample (m r : Nat) (h : usable m r) : clamp m (sample r) = sample r := by
  funext i
  by_cases hi : i.val = r
  · have good : m.testBit r = true := by
      rcases h with e | e
      · have hb := i.isLt
        omega
      · exact e
    simp [clamp, sample, hi, good]
  · simp [clamp, sample, hi]
theorem clamp_place (m : Nat) (x : X) (p q : V) (a b : Bool)
    (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) :
    clamp m (place x p q a b) = place (clamp m x) p q a b := by
  funext i
  by_cases iq : i = q
  · subst i
    simp [clamp,place,hq]
  · by_cases ip : i = p
    · subst i
      simp [clamp,place,Function.update_of_ne iq,hp]
    · simp [clamp,place,Function.update_of_ne iq,Function.update_of_ne ip]
theorem induced_defeat (f : X → Bool) (m r : Nat) (p q : V) (a b : Bool)
    (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) (hr : usable m r) :
    defeats (fun x => f (clamp m x)) p q a b r = defeats f p q a b r := by
  simp only [defeats,clamp_place m _ p q _ _ hp hq,clamp_sample m r hr]

def Signature (f : X → Bool) (T : V → V → Bool → Bool → Nat) : Prop :=
  ∀ p q a b (r : Fin 25), p ≠ q → (T p q a b).testBit r.val = defeats f p q a b r.val
def Separates (T : V → V → Bool → Bool → Nat) (m : Nat) : Prop :=
  ∀ p q : V, p ≠ q → m.testBit p.val = true → m.testBit q.val = true →
    ∀ a b, ∃ r : Fin 25, usable m r.val ∧ (T p q a b).testBit r.val = true
theorem noFunnel (f : X → Bool) (T : V → V → Bool → Bool → Nat)
    (s : Signature f T) (m : Nat) (good : Separates T m) (p q : V)
    (pq : p ≠ q) (hp : m.testBit p.val = true) (hq : m.testBit q.val = true) :
    ¬ funnel (fun x => f (clamp m x)) p q := by
  rintro ⟨a,b,h⟩
  obtain ⟨r,hr,hit⟩ := good p q pq hp hq a b
  rw [s p q a b r pq, ← induced_defeat f m r.val p q a b hp hq hr] at hit
  obtain ⟨u,v⟩ := h (sample r.val)
  simp [defeats,u,v] at hit


def boardEdges : List (V × V) := [(0,15),(0,21),(0,23),(1,16),(1,22),(2,13),(2,17),(2,23),(3,13),(3,14),(3,18),(4,14),(4,15),(4,19),(5,13),(5,15),(5,16),(5,20),(6,14),(6,16),(6,17),(6,21),(7,15),(7,17),(7,18),(7,22),(8,16),(8,18),(8,19),(8,23),(9,17),(9,19),(9,20),(10,18),(10,20),(10,21),(11,13),(11,19),(11,21),(11,22),(12,14),(12,20),(12,22),(12,23)]
def board (es : List (V × V)) (x : X) := es.any (fun e => x e.1 && x e.2)
def allOn : Nat := 33554431
theorem onBit : ∀ (r : Fin 25), allOn.testBit r.val = true := by decide +kernel
def srcWord (p q : V) (a b : Bool) (i : V) : Nat :=
  if i = q then (if b then allOn else 0) else if i = p then (if a then allOn else 0)
  else 2^i.val
theorem srcBit (p q : V) (a b : Bool) (r : Fin 25) (i : V) :
    (srcWord p q a b i).testBit r.val = place (sample r.val) p q a b i := by
  by_cases hq : i = q
  · subst i
    cases b <;> simp [srcWord,place,onBit]
  · by_cases hp : i = p
    · subst i
      cases a <;> simp [srcWord,place,Function.update_of_ne hq,hq,onBit]
    · simp [srcWord,hp,hq,place,Function.update_of_ne hp,Function.update_of_ne hq,
        Nat.testBit_two_pow,sample,eq_comm]
def word (w : V → Nat) : List (V × V) → Nat
  | [] => 0
  | e :: es => (w e.1 &&& w e.2) ||| word w es
theorem wordBit (w : V → Nat) (x : X) (r : Nat) (hw : ∀ i, (w i).testBit r = x i)
    (es : List (V × V)) : (word w es).testBit r = board es x := by
  induction es with
  | nil => simp [word,board]
  | cons e es ih => simp only [word,Nat.testBit_or,Nat.testBit_and,hw,ih,board,List.any_cons]
def row : V → Nat := ![10518528,4259840,8527872,286720,573440,1155072,2310144,4620288,9240576,1703936,3407872,6823936,13647872,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]
def fast (p q : V) (a b : Bool) : Nat :=
  let bar := 2^p.val ||| 2^q.val
  let left := row p - (row p &&& bar)
  let right := row q - (row q &&& bar)
  if a && b && (row p).testBit q.val then allOn else
    (if a then left else 0) ||| (if b then right else 0)
def sigs (p q : V) (a b : Bool) : Nat :=
  let l := fast p q (!a) b
  let c := fast p q a (!b)
  let h := fast p q (!a) (!b)
  (l ^^^ c) ||| (c ^^^ h)
def EqRow (p : V) : Prop := ∀ q : V, p ≠ q → ∀ a b : Bool,
    fast p q a b = word (srcWord p q a b) boardEdges
instance (p : V) : Decidable (EqRow p) := by unfold EqRow; infer_instance
theorem sigOK (tables : ∀ p, EqRow p) : Signature (board boardEdges) sigs := by
  intro p q a b r sep
  have cast (j k : Bool) : (fast p q j k).testBit r.val =
      board boardEdges (place (sample r.val) p q j k) := by
    rw [tables p q sep j k]
    exact wordBit _ _ _ (srcBit p q j k r) _
  simp only [sigs,Nat.testBit_or,Nat.testBit_xor,cast,defeats]

def probe (m : Nat) (p q : V) (a b : Bool) : Fin 25 :=
  ⟨min 24 ((sigs p q a b &&& (m ||| 16777216)).log2), by omega⟩
def checked (m : Nat) : Prop :=
  ∀ p q : V, p ≠ q → m.testBit p.val = true → m.testBit q.val = true →
    ∀ a b : Bool, let r := probe m p q a b
                  (r.val = 24 ∨ m.testBit r.val = true) ∧ (sigs p q a b).testBit r.val = true
instance (m : Nat) : Decidable (checked m) := by unfold checked; infer_instance
theorem separated (m : Nat) (h : checked m) : Separates sigs m := by
  intro p q sep hp hq a b
  exact ⟨probe m p q a b,h p q sep hp hq a b⟩

set_option maxRecDepth 8192
private theorem row0 : EqRow 0 := by decide +kernel
private theorem row1 : EqRow 1 := by decide +kernel
private theorem row2 : EqRow 2 := by decide +kernel
private theorem row3 : EqRow 3 := by decide +kernel
private theorem row4 : EqRow 4 := by decide +kernel
private theorem row5 : EqRow 5 := by decide +kernel
private theorem row6 : EqRow 6 := by decide +kernel
private theorem row7 : EqRow 7 := by decide +kernel
private theorem row8 : EqRow 8 := by decide +kernel
private theorem row9 : EqRow 9 := by decide +kernel
private theorem row10 : EqRow 10 := by decide +kernel
private theorem row11 : EqRow 11 := by decide +kernel
private theorem row12 : EqRow 12 := by decide +kernel
private theorem row13 : EqRow 13 := by decide +kernel
private theorem row14 : EqRow 14 := by decide +kernel
private theorem row15 : EqRow 15 := by decide +kernel
private theorem row16 : EqRow 16 := by decide +kernel
private theorem row17 : EqRow 17 := by decide +kernel
private theorem row18 : EqRow 18 := by decide +kernel
private theorem row19 : EqRow 19 := by decide +kernel
private theorem row20 : EqRow 20 := by decide +kernel
private theorem row21 : EqRow 21 := by decide +kernel
private theorem row22 : EqRow 22 := by decide +kernel
private theorem row23 : EqRow 23 := by decide +kernel
theorem entire : Signature (board boardEdges) sigs := by
  apply sigOK
  intro p
  fin_cases p
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
private theorem state0 : checked 16777215 := by decide +kernel
private theorem state1 : checked 8388600 := by decide +kernel
private theorem state2 : checked 6258686 := by decide +kernel
private theorem state3 : checked 6258684 := by decide +kernel
private theorem state4 : checked 6257660 := by decide +kernel
private theorem state5 : checked 6258174 := by decide +kernel
private theorem state6 : checked 1997280 := by decide +kernel
private theorem state7 : checked 41120 := by decide +kernel
private theorem state8 : checked 1992052 := by decide +kernel
private theorem state9 : checked 40993 := by decide +kernel
private theorem state10 : checked 24616 := by decide +kernel
private theorem state11 : checked 1998324 := by decide +kernel
private theorem state12 : checked 1997280 := by decide +kernel
private theorem state13 : checked 682068 := by decide +kernel
private theorem state14 : checked 188648 := by decide +kernel
private theorem state15 : checked 6254590 := by decide +kernel
private theorem state16 : checked 680476 := by decide +kernel
private theorem state17 : checked 24588 := by decide +kernel
private theorem state18 : checked 4942430 := by decide +kernel
private theorem state19 : checked 73764 := by decide +kernel
private theorem state20 : checked 4286538 := by decide +kernel
private theorem state21 : checked 4259874 := by decide +kernel
private theorem state22 : checked 73762 := by decide +kernel
private theorem state23 : checked 57400 := by decide +kernel
private theorem state24 : checked 75808 := by decide +kernel
private theorem state25 : checked 73824 := by decide +kernel
private theorem state26 : checked 4290656 := by decide +kernel
private theorem state27 : checked 229600 := by decide +kernel
private theorem state28 : checked 377144 := by decide +kernel
private theorem state29 : checked 715512 := by decide +kernel
private theorem state30 : checked 172196 := by decide +kernel
private theorem state31 : checked 682068 := by decide +kernel
private theorem state32 : checked 188648 := by decide +kernel
private theorem state33 : checked 1992572 := by decide +kernel
private theorem state34 : checked 16777213 := by decide +kernel
private theorem state35 : checked 12517373 := by decide +kernel
private theorem state36 : checked 4128760 := by decide +kernel
private theorem state37 : checked 4124413 := by decide +kernel
private theorem state38 : checked 16773119 := by decide +kernel
private theorem state39 : checked 16772095 := by decide +kernel
private theorem state40 : checked 8384248 := by decide +kernel
private theorem state41 : checked 4124665 := by decide +kernel
private theorem state42 : checked 16772863 := by decide +kernel
private theorem state43 : checked 3057181 := by decide +kernel
private theorem state44 : checked 3057277 := by decide +kernel
private theorem state45 : checked 188572 := by decide +kernel
private theorem state46 : checked 827704 := by decide +kernel
private theorem state47 : checked 188572 := by decide +kernel
private theorem state48 : checked 827704 := by decide +kernel
private theorem state49 : checked 2024120 := by decide +kernel
private theorem state50 : checked 16771071 := by decide +kernel
private theorem state51 : checked 3059357 := by decide +kernel
private theorem state52 : checked 3057533 := by decide +kernel
private theorem state53 : checked 3057181 := by decide +kernel
private theorem state54 : checked 90216 := by decide +kernel
private theorem state55 : checked 3055965 := by decide +kernel
private theorem state56 : checked 4122232 := by decide +kernel
private theorem state57 : checked 12510749 := by decide +kernel
private theorem state58 : checked 7339965 := by decide +kernel
private theorem state59 : checked 8382202 := by decide +kernel
private theorem state60 : checked 1041212 := by decide +kernel
private theorem state61 : checked 4122168 := by decide +kernel
private theorem state62 : checked 12582653 := by decide +kernel
private theorem state63 : checked 12513277 := by decide +kernel
private theorem state64 : checked 3074264 := by decide +kernel
private theorem state65 : checked 12576637 := by decide +kernel
private theorem state66 : checked 12510749 := by decide +kernel
private theorem state67 : checked 680476 := by decide +kernel
private theorem state68 : checked 8384250 := by decide +kernel
private theorem state69 : checked 1024828 := by decide +kernel
private theorem state70 : checked 959420 := by decide +kernel
private theorem state71 : checked 909624 := by decide +kernel
private theorem state72 : checked 12582909 := by decide +kernel
private theorem state73 : checked 12517373 := by decide +kernel
private theorem state74 : checked 12576637 := by decide +kernel
private theorem state75 : checked 12511101 := by decide +kernel
def mask : Fin 76 → Nat := ![16777215,8388600,6258686,6258684,6257660,6258174,1997280,41120,1992052,40993,24616,1998324,1997280,682068,188648,6254590,680476,24588,4942430,73764,4286538,4259874,73762,57400,75808,73824,4290656,229600,377144,715512,172196,682068,188648,1992572,16777213,12517373,4128760,4124413,16773119,16772095,8384248,4124665,16772863,3057181,3057277,188572,827704,188572,827704,2024120,16771071,3059357,3057533,3057181,90216,3055965,4122232,12510749,7339965,8382202,1041212,4122168,12582653,12513277,3074264,12576637,12510749,680476,8384250,1024828,959420,909624,12582909,12517373,12576637,12511101]
theorem allStates (i : Fin 76) : checked (mask i) := by
  fin_cases i
  · exact state0
  · exact state1
  · exact state2
  · exact state3
  · exact state4
  · exact state5
  · exact state6
  · exact state7
  · exact state8
  · exact state9
  · exact state10
  · exact state11
  · exact state12
  · exact state13
  · exact state14
  · exact state15
  · exact state16
  · exact state17
  · exact state18
  · exact state19
  · exact state20
  · exact state21
  · exact state22
  · exact state23
  · exact state24
  · exact state25
  · exact state26
  · exact state27
  · exact state28
  · exact state29
  · exact state30
  · exact state31
  · exact state32
  · exact state33
  · exact state34
  · exact state35
  · exact state36
  · exact state37
  · exact state38
  · exact state39
  · exact state40
  · exact state41
  · exact state42
  · exact state43
  · exact state44
  · exact state45
  · exact state46
  · exact state47
  · exact state48
  · exact state49
  · exact state50
  · exact state51
  · exact state52
  · exact state53
  · exact state54
  · exact state55
  · exact state56
  · exact state57
  · exact state58
  · exact state59
  · exact state60
  · exact state61
  · exact state62
  · exact state63
  · exact state64
  · exact state65
  · exact state66
  · exact state67
  · exact state68
  · exact state69
  · exact state70
  · exact state71
  · exact state72
  · exact state73
  · exact state74
  · exact state75
theorem allPhysicalFaces (i : Fin 76) (p q : V) (pq : p ≠ q) (hp : (mask i).testBit p.val = true) (hq : (mask i).testBit q.val = true) :
    ¬ funnel (fun x => board boardEdges (clamp (mask i) x)) p q :=
  noFunnel _ _ entire _ (separated _ (allStates i)) p q pq hp hq

end MaskFaces9829
