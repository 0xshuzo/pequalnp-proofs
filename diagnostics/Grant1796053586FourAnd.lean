import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.Grant1796053586FourAnd
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev W := BitVec 64

def source (p : BitVec 16) : W :=
  (if p.getLsbD 0 then 255 else 0) |||
  (if p.getLsbD 1 then 65280 else 0) |||
  (if p.getLsbD 2 then 16711680 else 0) |||
  (if p.getLsbD 3 then 4278190080 else 0) |||
  (if p.getLsbD 4 then 1095216660480 else 0) |||
  (if p.getLsbD 5 then 280375465082880 else 0) |||
  (if p.getLsbD 6 then 71776119061217280 else 0) |||
  (if p.getLsbD 7 then 18374686479671623680 else 0) |||
  (if p.getLsbD 8 then 72340172838076673 else 0) |||
  (if p.getLsbD 9 then 144680345676153346 else 0) |||
  (if p.getLsbD 10 then 289360691352306692 else 0) |||
  (if p.getLsbD 11 then 578721382704613384 else 0) |||
  (if p.getLsbD 12 then 1157442765409226768 else 0) |||
  (if p.getLsbD 13 then 2314885530818453536 else 0) |||
  (if p.getLsbD 14 then 4629771061636907072 else 0) |||
  (if p.getLsbD 15 then 9259542123273814144 else 0)

def takeWord (b : Bool) (w : W) : W := if b then w else 0

def output (a b c d e f g : BitVec 16) (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Bool) : W :=
  let x := source a &&& source b
  let y := (source c ||| takeWord s0 x) &&&
    (source d ||| takeWord s1 x)
  let z := (source e ||| takeWord s2 x ||| takeWord s3 y) &&&
    (source f ||| takeWord s4 x ||| takeWord s5 y)
  source g ||| takeWord s6 x ||| takeWord s7 y ||| takeWord s8 z

def target : W := 14500150567228511850
def table (i j : Fin 8) := (14500150567228511850 : ℕ).testBit (8*i.val+j.val)
def samples (k : Fin 64) : Fin 8 × Fin 8 :=
  (⟨k.val / 8, by have := k.isLt; omega⟩, ⟨k.val % 8, by omega⟩)
def isAnd (g : Gate) : Bool := match g.op with | .and => true | _ => false
def rawWords : List W := [255, 65280, 16711680, 4278190080, 1095216660480, 280375465082880, 71776119061217280, 18374686479671623680, 72340172838076673, 144680345676153346, 289360691352306692, 578721382704613384, 1157442765409226768, 2314885530818453536, 4629771061636907072, 9259542123273814144]
theorem rawOK : ∀ i : Fin 64, rawWords.map (fun w => w.getLsbD i.val) =
    oneEach (samples i).1 (samples i).2 := by decide +kernel
theorem outOK : ∀ i : Fin 64, target.getLsbD i.val = table (samples i).1 (samples i).2 := by decide +kernel

def added (P : W → Prop) (x v : W) := ∃ u b, P u ∧ v = u ||| takeWord b x

structure Closed (P : W → Prop) : Prop where
  zero : P 0
  full : P (-1)
  join : ∀ u v, P u → P v → P (u ||| v)

theorem retain {P : W → Prop} {x y : W} (h : P y) : added P x y :=
  ⟨y,false,h,by simp [takeWord]⟩

theorem closed_add {P : W → Prop} (h : Closed P) (x : W) : Closed (added P x) := by
  refine ⟨retain h.zero,retain h.full,?_⟩
  rintro _ _ ⟨a,b,ha,rfl⟩ ⟨c,d,hc,rfl⟩
  refine ⟨a ||| c,b || d,h.join _ _ ha hc,?_⟩
  calc
    _ = (a ||| c) ||| (takeWord b x ||| takeWord d x) := by ac_rfl
    _ = _ := by cases b <;> cases d <;> simp [takeWord]

def attainable (P : W → Prop) : ℕ → W → Prop
  | 0, w => P w
  | k+1, w => ∃ a b, P a ∧ P b ∧ attainable (added P (a &&& b)) k w

theorem pad {P : W → Prop} (c : Closed P) {w} (h : P w) (n : ℕ) : attainable P n w := by
  induction n generalizing P with
  | zero => exact h
  | succ n ih => exact ⟨0,0,c.zero,c.zero,ih (closed_add c _) (retain h)⟩

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def headWord (ws : List W) (g : Gate) : W :=
  match g.inputs with
  | [] => if isAnd g then -1 else 0
  | [i] => ws.getD i 0
  | i::j::_ => if isAnd g then ws.getD i 0 &&& ws.getD j 0 else ws.getD i 0 ||| ws.getD j 0

def stepW (ws : List W) (g : Gate) := ws ++ [headWord ws g]
def evalWords (gs : List Gate) (ws : List W) (o : Nat) := (gs.foldl stepW ws).getD o 0
theorem get_stable (P : W → Prop) (ws : List W) (h0 : P 0) (h : ∀ w ∈ ws, P w) (i : Nat) :
    P (ws.getD i 0) := by
  rcases read_wire ws i with he | hm
  · exact he.symm ▸ h0
  · exact h _ hm

theorem noAndWord (P : W → Prop) (ws : List W) (g : Gate) (hn : isAnd g = false)
    (h0 : P 0) (ho : ∀ x y, P x → P y → P (x ||| y)) (hh : ∀ w ∈ ws, P w) : P (headWord ws g) := by
  have h := get_stable P ws h0 hh
  cases he : g.inputs with
  | nil => simpa [headWord,he,hn] using h0
  | cons i l =>
    cases l with
    | nil => simpa [headWord,he] using h i
    | cons j l => simpa [headWord,he,hn] using ho _ _ (h i) (h j)

theorem appendGood {P : W → Prop} {ws : List W} {g : Gate}
    (hh : ∀ z ∈ ws, P z) (h : P (headWord ws g)) : ∀ z ∈ stepW ws g, P z := by
  intro z hz
  rcases List.mem_append.mp hz with old | last
  · exact hh _ old
  · have e : z = headWord ws g := List.mem_singleton.mp last
    exact e.symm ▸ h

theorem andWord {P : W → Prop} (c : Closed P) (ws : List W) (g : Gate) (ha : isAnd g = true)
    (hh : ∀ v ∈ ws, P v) : ∃ a b, P a ∧ P b ∧ headWord ws g = a &&& b := by
  have h := get_stable P ws c.zero hh
  cases he : g.inputs with
  | nil => exact ⟨-1,-1,c.full,c.full,by simp [headWord,he,ha]⟩
  | cons i l =>
    cases l with
    | nil => exact ⟨_,_,h i,h i,by simp [headWord,he,ha]⟩
    | cons j l => exact ⟨_,_,h i,h j,by simp [headWord,he,ha]⟩

theorem circuit_bound (gs : List Gate) (o : ℕ) (n : ℕ) (hn : gs.countP isAnd ≤ n)
    (P : W → Prop) (c : Closed P) (ws : List W) (hh : ∀ z ∈ ws, P z) :
    attainable P n (evalWords gs ws o) := by
  induction gs generalizing ws n P with
  | nil => exact pad c (get_stable _ ws c.zero hh o) n
  | cons g gs ih =>
    cases e : isAnd g with
    | false =>
      have ht : gs.countP isAnd ≤ n := by simpa [List.countP_cons,e] using hn
      exact ih n ht P c (stepW ws g) (appendGood hh (noAndWord _ ws g e c.zero c.join hh))
    | true =>
      obtain ⟨a,b,ha,hb,hv⟩ := andWord c ws g e hh
      cases n with
      | zero => simp [List.countP_cons,e] at hn
      | succ n =>
        have ht : gs.countP isAnd ≤ n := by simpa [List.countP_cons,e] using hn
        refine ⟨a,b,ha,hb,ih n ht _ (closed_add c _) (stepW ws g) (appendGood (fun z hz => retain (hh z hz)) ?_)⟩
        exact ⟨0,true,c.zero,by simpa [takeWord] using hv⟩

def initial (w : W) := ∃ p : BitVec 16, source p = w

def oracle := ∀ (a b c d e f g : BitVec 16) (i j k l m n o p q : Bool),
  output a b c d e f g i j k l m n o p q ≠ target

theorem exclusions (h : oracle) : ¬ attainable initial 3 target := by
  rintro ⟨a,b,⟨a₀,rfl⟩,⟨b₀,rfl⟩,c,d,
    ⟨c',i,⟨c₀,rfl⟩,rfl⟩,⟨d',j,⟨d₀,rfl⟩,rfl⟩,e,f,
    ⟨e',l,⟨e'',k,⟨e₀,rfl⟩,rfl⟩,rfl⟩,⟨f',n,⟨f'',m,⟨f₀,rfl⟩,rfl⟩,rfl⟩,
    g,q,⟨g',p,⟨g'',o,⟨g₀,rfl⟩,rfl⟩,rfl⟩,eq⟩
  exact h a₀ b₀ c₀ d₀ e₀ f₀ g₀ i j k l m n o p q eq.symm

theorem read_step (ws : List W) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) (k : Fin 64) :
    step (ws.map (bit k)) g = (stepW ws g).map (bit k) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil =>
    rcases hop with rfl | rfl <;> simp [isAnd,step,stepW,headWord,GateOp.eval,bit]
    exact (show ∀ j : Fin 64, (-1 : W)[j.val] = true by decide +kernel) k
  | cons i xs =>
    cases xs with
    | nil =>
      rcases hop with rfl | rfl <;>
        simp only [step, List.map_cons, List.map_nil, read_bit] <;>
        simp [stepW,headWord,GateOp.eval]
    | cons j ys =>
      cases ys with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl <;>
          simp only [step, List.map_cons, List.map_nil, read_bit] <;>
          simp [isAnd,stepW,headWord,GateOp.eval,bit]

theorem eval_rows (gs : List Gate) (mono : ∀ g ∈ gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length ≤ 2)
    (ws : List W) (k : Fin 64) : gs.foldl step (ws.map (bit k)) = (gs.foldl stepW ws).map (bit k) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [read_step ws g (mono g (by simp)) k]
    exact ih (fun t h => mono _ (by simp [h])) _

theorem physical (horacle : oracle) (ready : Closed initial) (hrange : ∀ z ∈ rawWords, initial z)
    (C : Circuit) (hm : Monotone2 C) (hr : Represents table C) : 4 ≤ C.gates.countP isAnd := by
  by_contra small
  have bound := circuit_bound C.gates C.output 3 (by omega) initial ready rawWords hrange
  apply exclusions horacle
  have eq : evalWords C.gates rawWords C.output = target := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let k : Fin 64 := ⟨i,hi⟩
    have rows := eval_rows C.gates (fun g h => hm g h) rawWords k
    have e := congrArg (fun l : List Bool => l.getD C.output false) rows
    rw [read_bit] at e
    have raw : rawWords.map (bit k) = oneEach (samples k).1 (samples k).2 := by
      change rawWords.map (fun w => w[k.val]) = _
      simpa only [BitVec.getLsbD_eq_getElem k.isLt] using rawOK k
    rw [raw] at e
    change C.eval (oneEach (samples k).1 (samples k).2) = bit k (evalWords C.gates rawWords C.output) at e
    rw [hr] at e
    have hw := e.symm.trans (outOK k).symm
    rw [BitVec.getLsbD_eq_getElem k.isLt] at hw
    exact hw
  exact eq ▸ bound

theorem source_join (p q : BitVec 16) : source (p ||| q) = source p ||| source q := by
  unfold source
  bv_decide

theorem initial_closed : Closed initial := by
  refine ⟨⟨0,rfl⟩,⟨65535,rfl⟩,?_⟩
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ⟨p ||| q,source_join p q⟩

theorem initial_raw : ∀ z ∈ rawWords, initial z := by
  intro z hz
  simp only [rawWords,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨16,rfl⟩
  · exact ⟨32,rfl⟩
  · exact ⟨64,rfl⟩
  · exact ⟨128,rfl⟩
  · exact ⟨256,rfl⟩
  · exact ⟨512,rfl⟩
  · exact ⟨1024,rfl⟩
  · exact ⟨2048,rfl⟩
  · exact ⟨4096,rfl⟩
  · exact ⟨8192,rfl⟩
  · exact ⟨16384,rfl⟩
  · exact ⟨32768,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_oracle : oracle := by
  intro a b c d e f g i j k l m n o p q
  unfold output source takeWord target
  bv_decide

theorem four_necessary (C : Circuit) (hm : Monotone2 C) (hr : Represents table C) :
    4 ≤ C.gates.countP isAnd :=
  physical verified_oracle initial_closed initial_raw C hm hr

end PEqualNP.Outside.Grant1796053586FourAnd
