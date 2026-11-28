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
  generalize board boardEdges (place (sample r.val) p q (!a) b) = v
  generalize board boardEdges (place (sample r.val) p q a (!b)) = w
  generalize board boardEdges (place (sample r.val) p q (!a) (!b)) = z
  cases v <;> cases w <;> cases z <;> rfl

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

private theorem datum : EqRow 0 := by decide +kernel
private theorem one : checked 16777215 := by decide +kernel

end MaskFaces9829
