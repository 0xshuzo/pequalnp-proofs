import Std.Tactic.BVDecide
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.Grant135919.Stock
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Word := BitVec 64
def raw : List Word := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def base : List Word := [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615]
def target : Word := 262706171014380
inductive Build (S : Finset Word) : Nat → Word → Prop
  | start {w} : w ∈ base → Build S 0 w
  | weaken {d w} : Build S d w → Build S (d+1) w
  | flip {d w} : Build S d w → ~~~w ∈ S → Build S (d+1) (~~~w)
  | both {d u v} : Build S d u → Build S d v → u &&& v ∈ S → Build S (d+1) (u &&& v)
  | either {d u v} : Build S d u → Build S d v → u ||| v ∈ S → Build S (d+1) (u ||| v)

theorem enlarge {S T : Finset Word} (st : S ⊆ T) {d w} (h : Build S d w) : Build T d w := by
  induction h with
  | start hw => exact .start hw
  | weaken _ ih => exact .weaken ih
  | flip _ mem ih => exact .flip ih (st mem)
  | both _ _ mem ia ib => exact .both ia ib (st mem)
  | either _ _ mem ia ib => exact .either ia ib (st mem)

theorem ins {S : Finset Word} {d w} (z : Word) (h : Build S d w) : Build (insert z S) d w :=
  enlarge (Finset.subset_insert z S) h
def sample (j : Fin 64) (i : Fin 6) : Bool := (raw.getD i.val 0).getLsbD j.val
theorem calibration : ∀ j : Fin 64, (262706171014380 : Nat).testBit (tableIndex (sample j))=target.getLsbD j.val := by decide +kernel

theorem grow {S : Finset Word} {d e : Nat} {w : Word} (h : Build S d w) (hle : d ≤ e) : Build S e w := by
  induction hle with
  | refl => exact h
  | step h' ih => exact Build.weaken ih

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def depthOfGate (ds : List Nat) (g : Gate) := (g.inputs.map (fun i => ds.getD i 0)).foldr max 0 + 1
def depthStep (ds : List Nat) (g : Gate) := ds ++ [depthOfGate ds g]
def Holds (S : Finset Word) (ds : List Nat) (bs : Fin 64 → List Bool) : Prop :=
  ∀ i, ∃ z, Build S (ds.getD i 0) z ∧ ∀ j : Fin 64, z.getLsbD j.val = (bs j).getD i false

theorem ones : ∀j : Fin 64, (18446744073709551615:Word).getLsbD j.val = true := by decide +kernel
theorem gatePrice {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 64 → List Bool) (inv : Holds S ds bs)
    (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ z, Build (insert z S) (depthOfGate ds g) z ∧ ∀ j : Fin 64, z.getLsbD j.val =
      g.op.eval (g.inputs.map fun i => (bs j).getD i false) := by
  rcases g with ⟨op,pins⟩
  change op = .and ∨ op = .or ∨ op = .not at ops
  change pins.length ≤ 2 at arity
  cases pins with
  | nil =>
    rcases ops with rfl | rfl | rfl
    · exact ⟨18446744073709551615, .weaken (.start (by decide)), ones⟩
    · exact ⟨0, .weaken (.start (by decide)), by intro j; simp [GateOp.eval]⟩
    · exact ⟨18446744073709551615, .weaken (.start (by decide)), ones⟩
  | cons a rest =>
    obtain ⟨u,hu,eu⟩ := inv a
    cases rest with
    | nil =>
      rcases ops with rfl | rfl | rfl
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken (ins u hu), by intro j; simpa [GateOp.eval] using eu j⟩
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken (ins u hu), by intro j; simpa [GateOp.eval] using eu j⟩
      · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip (ins (~~~u) hu) (by simp),
          by intro j; simpa [GateOp.eval,j.isLt] using eu j⟩
    | cons b tail =>
      cases tail with
      | cons c tail => simp at arity
      | nil =>
        obtain ⟨v,hv,ev⟩ := inv b
        have ua := grow hu (Nat.le_max_left (ds.getD a 0) (ds.getD b 0))
        have vb := grow hv (Nat.le_max_right (ds.getD a 0) (ds.getD b 0))
        rcases ops with rfl | rfl | rfl
        · exact ⟨u &&& v, by simpa [depthOfGate] using Build.both (ins (u &&& v) ua) (ins (u &&& v) vb) (by simp),
            by
              intro j
              have U := eu j
              have V := ev j
              simp at U V
              simp [GateOp.eval,U,V]⟩
        · exact ⟨u ||| v, by simpa [depthOfGate] using Build.either (ins (u ||| v) ua) (ins (u ||| v) vb) (by simp),
            by
              intro j
              have U := eu j
              have V := ev j
              simp at U V
              simp [GateOp.eval,U,V]⟩
        · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip (ins (~~~u) ua) (by simp),
            by intro j; simpa [GateOp.eval,j.isLt] using eu j⟩

theorem snocD {α : Type} (s : List α) (v d : α) (i : Nat) :
    (s++[v]).getD i d = if i=s.length then v else s.getD i d := by
  rcases lt_trichotomy i s.length with h|h|h
  · rw [if_neg (by omega),List.getD_append _ _ _ _ h]
  · subst i; simp [List.getD_eq_getElem?_getD]
  · rw [if_neg (by omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem extend {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 64 → List Bool)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds S ds bs)
    (good : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ T : Finset Word, T.card ≤ S.card+1 ∧ Holds T (depthStep ds g) (fun j => evalStep (bs j) g) := by
  obtain ⟨z,h,e⟩ := gatePrice g ds bs inv good.1 good.2
  refine ⟨insert z S, Finset.card_insert_le .., ?_⟩
  intro i
  by_cases eq : i = ds.length
  · subst i
    exact ⟨z,by simpa [depthStep,snocD] using h, by intro j; simpa [evalStep,snocD,lens] using e j⟩
  · obtain ⟨w,hw,ew⟩ := inv i
    exact ⟨w,by simpa only [depthStep,snocD,if_neg eq] using ins z hw,
      by intro j; simpa only [evalStep,snocD,lens,if_neg eq] using ew j⟩

theorem finish {S : Finset Word} (gs : List Gate) (ds : List Nat) (bs : Fin 64 → List Bool)
    (good : ∀ g∈gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds S ds bs) :
    ∃ T : Finset Word, T.card ≤ S.card + gs.length ∧ Holds T (gs.foldl depthStep ds) (fun j => gs.foldl evalStep (bs j)) := by
  induction gs generalizing S ds bs with
  | nil => exact ⟨S,by simp,inv⟩
  | cons g tail ih =>
    obtain ⟨T,ts,ht⟩ := extend g ds bs lens inv (good g (List.mem_cons_self ..))
    obtain ⟨U,us,hu⟩ := ih (depthStep ds g) (fun j => evalStep (bs j) g)
      (fun q hq => good q (List.mem_cons_of_mem _ hq)) (by intro j; simp [evalStep,depthStep,lens]) ht
    exact ⟨U,by simp only [List.length_cons]; omega,hu⟩
theorem init : Holds ∅ (List.replicate 6 0) (fun j=>List.ofFn (sample j)) := by
  intro i
  have dep : (List.replicate 6 0).getD i (0:Nat)=0 := by
    by_cases h : i<6
    · interval_cases i <;> rfl
    · rw [List.getD_eq_default _ _ (by simp;omega)]
  rw [dep]
  by_cases h : i<6
  · have hm : ∀ i : Fin 6, raw.getD i.val 0 ∈ base := by decide +kernel
    refine ⟨raw.getD i 0, .start (hm ⟨i,h⟩), ?_⟩
    intro j
    interval_cases i <;> rfl
  · exact ⟨0, .start (by decide), by intro j; rw [List.getD_eq_default _ _ (by simp;omega)]; simp⟩

theorem priced (C : Circuit) (fan : FanInTwo C)
    (rep : ∀x : Fin 6 → Bool, C.eval (List.ofFn x)=(262706171014380 : Nat).testBit (tableIndex x)) :
    ∃ S : Finset Word, S.card ≤ C.size ∧ Build S (C.depth 6) target := by
  obtain ⟨S,hs,h⟩ := finish C.gates (List.replicate 6 0) (fun j => List.ofFn (sample j)) fan (by simp) init
  obtain ⟨w,hw,he⟩ := h C.output
  have eq : w=target := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let j : Fin 64 := ⟨i,hi⟩
    exact (he j).trans ((rep (sample j)).trans (calibration j))
  exact ⟨S,by simpa [Circuit.size] using hs,eq ▸ hw⟩


abbrev Trace := List Word
abbrev Requests := List Trace
def fingerprint (w : Word) : Nat := ((w ^^^ (w >>> 13) ^^^ (w >>> 29) ^^^ (w >>> 48)).toNat % 211)
def req1 (w : Word) : Requests :=
  match fingerprint w with
  | 5 => if w == 0xffffaaaaffffaaaa then [[0xffffaaaaffffaaaa]] else [[]]
  | 12 => if w == 0xfffff0f0fffff0f0 then [[0xfffff0f0fffff0f0]] else [[]]
  | 15 => if w == 0xf0f0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f]] else [[]]
  | 24 => if w == 0xcc00cc00cc00cc00 then [[0xcc00cc00cc00cc00]] else [[]]
  | 26 => if w == 0xff00ff00ff00ff then [[0xff00ff00ff00ff]] else [[]]
  | 28 => if w == 0xffffccccffffcccc then [[0xffffccccffffcccc]] else [[]]
  | 35 => if w == 0xffff0000ffff then [[0xffff0000ffff]] else [[]]
  | 37 => if w == 0xc0c0c0c0c0c0c0c0 then [[0xc0c0c0c0c0c0c0c0]] else [[]]
  | 49 => if w == 0x3333333333333333 then [[0x3333333333333333]] else [[]]
  | 58 => if w == 0xffffffffff00ff00 then [[0xffffffffff00ff00]] else [[]]
  | 65 => if w == 0xfcfcfcfcfcfcfcfc then [[0xfcfcfcfcfcfcfcfc]] else [[]]
  | 66 => if w == 0xa0a0a0a0a0a0a0a0 then [[0xa0a0a0a0a0a0a0a0]] else [[]]
  | 88 => if w == 0xf000f000f000f000 then [[0xf000f000f000f000]] else [[]]
  | 105 => if w == 0xcccc0000cccc0000 then [[0xcccc0000cccc0000]] else if w == 0xffffffff then [[0xffffffff]] else [[]]
  | 123 => if w == 0xffffffffffff0000 then [[0xffffffffffff0000]] else [[]]
  | 127 => if w == 0xffffff00ffffff00 then [[0xffffff00ffffff00]] else [[]]
  | 131 => if w == 0xf0f0f0f000000000 then [[0xf0f0f0f000000000]] else [[]]
  | 133 => if w == 0xffaaffaaffaaffaa then [[0xffaaffaaffaaffaa]] else [[]]
  | 158 => if w == 0xaaaaaaaa00000000 then [[0xaaaaaaaa00000000]] else [[]]
  | 160 => if w == 0xffffffffcccccccc then [[0xffffffffcccccccc]] else [[]]
  | 171 => if w == 0xeeeeeeeeeeeeeeee then [[0xeeeeeeeeeeeeeeee]] else [[]]
  | 179 => if w == 0xff00ff0000000000 then [[0xff00ff0000000000]] else [[]]
  | 180 => if w == 0xffccffccffccffcc then [[0xffccffccffccffcc]] else [[]]
  | 183 => if w == 0xcccccccc00000000 then [[0xcccccccc00000000]] else [[]]
  | 189 => if w == 0xf0f00000f0f00000 then [[0xf0f00000f0f00000]] else [[]]
  | 196 => if w == 0xfffffffff0f0f0f0 then [[0xfffffffff0f0f0f0]] else [[]]
  | 202 => if w == 0xffff000000000000 then [[0xffff000000000000]] else [[]]
  | 207 => if w == 0xff000000ff000000 then [[0xff000000ff000000]] else [[]]
  | 209 => if w == 0xfff0fff0fff0fff0 then [[0xfff0fff0fff0fff0]] else [[]]
  | _ => [[]]
def req2 (w : Word) : Requests :=
  match fingerprint w with
  | 8 => if w == 0xff000000cc000000 then [[0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc]] else [[]]
  | 9 => if w == 0xff00ff00 then [[0xff00ff00,0xffffffff]] else [[]]
  | 12 => if w == 0xffff0000 then [[0xffff0000,0xffffffff]] else [[]]
  | 13 => if w == 0xeeeeeeee then [[0xeeeeeeee,0xffffffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 15 => if w == 0xf0f0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f]] else [[]]
  | 16 => if w == 0xfff0fffffff0ffff then [[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffff0ffff]] else [[]]
  | 22 => if w == 0xfefefefefcfcfcfc then [[0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 24 => if w == 0xcc00cc00cc00cc00 then [[0xcc00cc00cc00cc00]] else [[]]
  | 25 => if w == 0xf0f0f0f0ffffffff then [[0xffffffff,0xf0f0f0f0ffffffff]] else [[]]
  | 29 => if w == 0xff00ff00cc00cc00 then [[0xff00ff00cc00cc00,0xffffffffcccccccc],[0xcc00cc00cc00cc00,0xff00ff0000000000,0xff00ff00cc00cc00]] else if w == 0xff0fff0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xff00ff0000000000,0xff0fff0f0f0f0f0f]] else [[]]
  | 31 => if w == 0xffffcc00cc00cc00 then [[0xcc00cc00cc00cc00,0xffff000000000000,0xffffcc00cc00cc00]] else if w == 0xffffffff0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xffffffff0f0f0f0f]] else [[]]
  | 34 => if w == 0xcc00cc00 then [[0xcc00cc00,0xffffffff,0xcc00cc00cc00cc00]] else [[]]
  | 38 => if w == 0xeeee0000eeee then [[0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 43 => if w == 0xcccccccccc00cc00 then [[0xcccccccccc00cc00,0xffffffffff00ff00],[0xcc00cc00cc00cc00,0xcccccccc00000000,0xcccccccccc00cc00]] else [[]]
  | 51 => if w == 0xeeaaeeaacc00cc00 then [[0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xeeaaeeaacc00cc00]] else [[]]
  | 54 => if w == 0xf0c0f0c0f0c0f0c then [[0xf0c0f0c0f0c0f0c,0xf0f0f0f0f0f0f0f,0xffccffccffccffcc]] else [[]]
  | 59 => if w == 0xffff0000cccc then [[0xffff0000cccc,0xffff0000ffff,0xffffffffcccccccc]] else [[]]
  | 61 => if w == 0xffaaffaa then [[0xffaaffaa,0xffffffff,0xffaaffaaffaaffaa]] else [[]]
  | 62 => if w == 0xffffffffffff then [[0xffffffffffff,0xffff000000000000],[0xffffffff,0xffff0000ffff,0xffffffffffff]] else [[]]
  | 65 => if w == 0xc0c0c0c0ffffffff then [[0xffffffff,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0ffffffff]] else if w == 0xfc000000fc000000 then [[0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000]] else [[]]
  | 67 => if w == 0xcc000000cc000000 then [[0xcc000000cc000000,0xff000000ff000000],[0xcc000000cc000000,0xcc00cc00cc00cc00],[0xcc000000cc000000,0xcccc0000cccc0000]] else [[]]
  | 69 => if w == 0xccc00000ccc00000 then [[0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0]] else if w == 0x3f3f3f3f3f3f3f3f then [[0x3f3f3f3f3f3f3f3f,0xc0c0c0c0c0c0c0c0],[0xf0f0f0f0f0f0f0f,0x3333333333333333,0x3f3f3f3f3f3f3f3f]] else [[]]
  | 72 => if w == 0xf0f0f0f0f0f0000 then [[0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xffffffffffff0000]] else [[]]
  | 75 => if w == 0xf0f0c0c0f0f0c0c then [[0xf0f0c0c0f0f0c0c,0xf0f0f0f0f0f0f0f,0xffffccccffffcccc]] else [[]]
  | 79 => if w == 0xfff0fff0fff0fff then [[0xfff0fff0fff0fff,0xf000f000f000f000],[0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff]] else if w == 0xafafafaf0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xaaaaaaaa00000000,0xafafafaf0f0f0f0f]] else [[]]
  | 84 => if w == 0xfff0fff0 then [[0xfff0fff0,0xffffffff,0xfff0fff0fff0fff0]] else [[]]
  | 87 => if w == 0xf0f00000f0f0 then [[0xf0f00000f0f0,0xffff0000ffff]] else if w == 0xffffffffecececec then [[0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 88 => if w == 0xffffffffff00ffff then [[0xffff0000ffff,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 92 => if w == 0x33333333ffffffff then [[0x33333333ffffffff,0xcccccccc00000000],[0xffffffff,0x3333333333333333,0x33333333ffffffff]] else if w == 0xffff0000f0f0 then [[0xffff0000f0f0,0xffff0000ffff,0xfffffffff0f0f0f0]] else if w == 0xffff0f0f0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xffff000000000000,0xffff0f0f0f0f0f0f]] else [[]]
  | 95 => if w == 0xfcfcfcfcfc00fc00 then [[0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00]] else [[]]
  | 99 => if w == 0xcccc0000cc000000 then [[0xcccc0000cc000000,0xcccc0000cccc0000,0xffffffffff00ff00]] else [[]]
  | 100 => if w == 0xff000000 then [[0xff000000,0xffffffff,0xff000000ff000000]] else if w == 0xf0000000f000000 then [[0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xff000000ff000000]] else [[]]
  | 105 => if w == 0xffffffff then [[0xffffffff]] else [[]]
  | 106 => if w == 0xe0e0e0e0e0e0e0e then [[0xe0e0e0e0e0e0e0e,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else if w == 0xfffffffffcfcfcfc then [[0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xfffffffff0f0f0f0,0xfffffffffcfcfcfc]] else [[]]
  | 111 => if w == 0xf000f000f000f00 then [[0xf000f000f000f00,0xf0f0f0f0f0f0f0f]] else [[]]
  | 112 => if w == 0xfcfcfcfc then [[0xfcfcfcfc,0xffffffff,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 114 => if w == 0xfff0fff0ccc0ccc0 then [[0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc]] else [[]]
  | 116 => if w == 0xf0f0f0f0c0c0c0c then [[0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xffffffffcccccccc]] else if w == 0xf0f0a0a0f0f0a0a then [[0xf0f0a0a0f0f0a0a,0xf0f0f0f0f0f0f0f,0xffffaaaaffffaaaa]] else [[]]
  | 120 => if w == 0xcfcfcfcf0f0f0f0f then [[0xf0f0f0f0f0f0f0f,0xcccccccc00000000,0xcfcfcfcf0f0f0f0f]] else [[]]
  | 121 => if w == 0xc0c0c0c0c0c0c0c then [[0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f]] else [[]]
  | 124 => if w == 0xffffffffcc00cc00 then [[0xcc00cc00cc00cc00,0xffffffffcc00cc00],[0xffffffffcc00cc00,0xffffffffcccccccc,0xffffffffff00ff00]] else [[]]
  | 125 => if w == 0xcccccccc then [[0xcccccccc,0xffffffff]] else if w == 0xffffcccc then [[0xffffcccc,0xffffffff,0xffffccccffffcccc]] else [[]]
  | 128 => if w == 0xfcf0fcf0cc00cc00 then [[0xcc00cc00cc00cc00,0xf0f0f0f000000000,0xfcf0fcf0cc00cc00]] else if w == 0xcccc0000cccc then [[0xcccc0000cccc,0xffff0000ffff]] else [[]]
  | 131 => if w == 0xffccffcc then [[0xffccffcc,0xffffffff,0xffccffccffccffcc]] else [[]]
  | 132 => if w == 0xfcf0fcf0fcf0fcf0 then [[0xcc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0],[0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0]] else [[]]
  | 135 => if w == 0xcc008800cc008800 then [[0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa]] else if w == 0xffffff00 then [[0xffffff00,0xffffffff,0xffffff00ffffff00]] else [[]]
  | 137 => if w == 0xcc00cc00cc000000 then [[0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xffffffffffff0000]] else [[]]
  | 142 => if w == 0xa0a0a0a0ffffffff then [[0xffffffff,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff]] else [[]]
  | 143 => if w == 0xfffffffffffffcfc then [[0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else if w == 0xf0f0f0f0f000f00 then [[0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xffffffffff00ff00]] else [[]]
  | 146 => if w == 0xf000f000ffffffff then [[0xffffffff,0xf000f000f000f000,0xf000f000ffffffff]] else [[]]
  | 147 => if w == 0xff00ffffff00ffff then [[0xffff0000ffff,0xff00ffffff00ffff]] else [[]]
  | 148 => if w == 0xfffff0f0 then [[0xfffff0f0,0xffffffff,0xfffff0f0fffff0f0]] else [[]]
  | 152 => if w == 0xcc00c000cc00c000 then [[0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0]] else [[]]
  | 153 => if w == 0xffff00000000 then [[0xffff00000000,0xffff0000ffff]] else [[]]
  | 156 => if w == 0xc0c00000c0c0000 then [[0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000]] else [[]]
  | 160 => if w == 0xcccc0000 then [[0xcccc0000,0xffffffff,0xcccc0000cccc0000]] else [[]]
  | 163 => if w == 0xfffffffffcf0fcf0 then [[0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0]] else [[]]
  | 164 => if w == 0xf0f00000ffffffff then [[0xffffffff,0xf0f00000f0f00000,0xf0f00000ffffffff]] else if w == 0xccc0ccc0ccc0ccc0 then [[0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0],[0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xccc0ccc0ccc0ccc0]] else [[]]
  | 169 => if w == 0xf0a0f0a0f0a0f0a then [[0xf0a0f0a0f0a0f0a,0xf0f0f0f0f0f0f0f,0xffaaffaaffaaffaa]] else [[]]
  | 170 => if w == 0xff00ffffffffff then [[0xff00ffffffffff,0xff00ff0000000000],[0xffffffff,0xff00ff00ff00ff,0xff00ffffffffff]] else [[]]
  | 178 => if w == 0xc000c000c000c00 then [[0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00]] else [[]]
  | 187 => if w == 0xfcfc0000fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 194 => if w == 0xfc00fc00fc00fc00 then [[0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc],[0xcc00cc00cc00cc00,0xf000f000f000f000,0xfc00fc00fc00fc00]] else [[]]
  | 196 => if w == 0xf0f00000f0f0000 then [[0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f]] else [[]]
  | 204 => if w == 0xeca0eca0eca0eca0 then [[0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xeca0eca0eca0eca0]] else [[]]
  | 205 => if w == 0xffffaaaa then [[0xffffaaaa,0xffffffff,0xffffaaaaffffaaaa]] else [[]]
  | 207 => if w == 0xf0f0f000f0f0f00 then [[0xf0f0f000f0f0f00,0xf0f0f0f0f0f0f0f,0xffffff00ffffff00]] else if w == 0xf0f0f0f then [[0xf0f0f0f,0xfffffffff0f0f0f0],[0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f]] else [[]]
  | 209 => if w == 0xf0fffff0f0fffff then [[0xf0fffff0f0fffff,0xf0f00000f0f00000],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff]] else [[]]
  | 210 => if w == 0xcc00ffffcc00ffff then [[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00ffff]] else if w == 0xfcf0cc00fcf0cc00 then [[0xcc00cc00cc00cc00,0xf0f00000f0f00000,0xfcf0cc00fcf0cc00]] else [[]]
  | _ => [[]]
def req3core (w : Word) : Requests :=
  match fingerprint w with
  | 0 => if w == 0xf0fffff0c0cfcfc then [[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xf0f00000f0f0,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xffffffffcccccccc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xf0fffff0f0fffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xfcfcfcfcfcfcfcfc,0xffffffffcccccccc],[0xffff0000f0f0,0xffff0000ffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cfcfc,0xffffffffcccccccc,0xfffffffff0f0f0f0]] else [[]]
  | 19 => if w == 0xc00eeee0c00eeee then [[0xeeee0000eeee,0xffff0000ffff,0xc000c000c000c00,0xc00eeee0c00eeee,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xeeeeeeeeeeeeeeee]] else [[]]
  | 20 => if w == 0xfefefcfcfcfc then [[0xfefefcfcfcfc,0xffffffffffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc,0xffff000000000000],[0xffffffff,0xfefefcfcfcfc,0xffff0000ffff,0xffffffffffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 22 => if w == 0xeeeeff00ffee then [[0xff00ff00,0xffffffff,0xeeee0000eeee,0xeeeeff00ffee,0xffff0000ffff,0xeeeeeeeeeeeeeeee]] else [[]]
  | 25 => if w == 0xcc00ffffcc00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xcc00ffffcc00ecec,0xcc00ffffcc00ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 27 => if w == 0xeeee0f0fefef then [[0xf0f0f0f,0xeeee0000eeee,0xeeee0f0fefef,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffffffff0f0f0f0],[0xf0f0f0f,0xffffffff,0xeeee0000eeee,0xeeee0f0fefef,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else [[]]
  | 32 => if w == 0xffffffffec00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffec00ecec,0xffffffffecececec,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 37 => if w == 0xc00cc00 then [[0xc00cc00,0xcc00cc00,0xffffffff,0xf0fffff0f0fffff,0xcc00cc00cc00cc00,0xf0f00000f0f00000],[0xc00cc00,0xcc00cc00,0xffffffff,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0xcc00cc00cc00cc00]] else [[]]
  | 43 => if w == 0xfff0fffffcf0fcfc then [[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfff0fffffcf0fcfc,0xfff0fffffff0ffff,0xfffffffffcfcfcfc]] else [[]]
  | 47 => if w == 0xfff0ffffece0ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xfff0fff0fff0fff0,0xfff0ffffece0ecec,0xfff0fffffff0ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 49 => if w == 0xfffffcfcfcfc then [[0xfffffcfcfcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffff000000000000,0xfffffffffcfcfcfc],[0xfffffcfcfcfc,0xffffffffffff,0xffff000000000000,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfffffcfcfcfc,0xffffffffffff,0xffff000000000000,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffffffff,0xffff0000ffff,0xfffffcfcfcfc,0xffffffffffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xfcfcfcfc,0xffffffff,0xffff00000000,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc],[0xfcfcfcfc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0],[0xfcfcfcfc,0xffffffff,0xffff0000cccc,0xffff0000ffff,0xfffffcfcfcfc,0xfcfcfcfcfcfcfcfc,0xffffffffcccccccc]] else [[]]
  | 54 => if w == 0xfcf0fffffcf0fcfc then [[0xffff0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0,0xfcf0fffffcf0fcfc,0xffffffffcccccccc],[0xffff0000cccc,0xffff0000ffff,0xfcf0fcf0fcf0fcf0,0xfcf0fffffcf0fcfc,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xffffffffcccccccc]] else [[]]
  | 55 => if w == 0xc000c000c00 then [[0xc000c000c00,0xffffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffff000000000000],[0xffffffff,0xc000c000c00,0xffff0000ffff,0xffffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00]] else [[]]
  | 62 => if w == 0xfffffffffc00fcfc then [[0xffff0000ffff,0xffffffffcccccccc,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff],[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff],[0xffff0000ffff,0xfffffffff0f0f0f0,0xfffffffffc00fcfc,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 64 => if w == 0xf0fefef0f00efee then [[0xeeee0000eeee,0xffff0000ffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xf0fefef0f00efee,0xeeeeeeeeeeeeeeee,0xffffffffff00ff00]] else [[]]
  | 68 => if w == 0xffffecececec then [[0xffffecececec,0xffffffffffff,0xa0a0a0a0a0a0a0a0,0xffff000000000000,0xffffffffcccccccc,0xffffffffecececec],[0xffffffff,0xffff0000ffff,0xffffecececec,0xffffffffffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else if w == 0xfefefefefc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefc00fcfc,0xfefefefefcfcfcfc,0xffffffffff00ff00,0xffffffffff00ffff]] else [[]]
  | 69 => if w == 0xffffffffcc00fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc,0xffffffffcc00cc00,0xffffffffcc00fcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xffffffffcc00cc00,0xffffffffcc00fcfc,0xffffffffcccccccc,0xffffffffff00ff00]] else [[]]
  | 71 => if w == 0xf0fffff0f0ffcfc then [[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000f0f0,0xffff0000ffff,0xf0f0c0c0f0f0c0c,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xffffccccffffcccc,0xfffffffff0f0f0f0],[0xfcfc0000fcfc,0xffff0000ffff,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0f0ffcfc,0xf0fffff0f0fffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else [[]]
  | 84 => if w == 0xeeeecc00eeee then [[0xcc00cc00,0xffffffff,0xeeee0000eeee,0xeeeecc00eeee,0xffff0000ffff,0xcc00cc00cc00cc00,0xeeeeeeeeeeeeeeee]] else [[]]
  | 98 => if w == 0xc0cffff0c0cfcfc then [[0xffff0000f0f0,0xffff0000ffff,0xc0c0c0c0c0c0c0c,0xc0cffff0c0cfcfc,0xf0f0f0f0f0f0f0f,0xfffffffff0f0f0f0]] else [[]]
  | 99 => if w == 0xeeeefff0fffe then [[0xfff0fff0,0xffffffff,0xeeee0000eeee,0xeeeefff0fffe,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfff0fff0fff0fff0]] else [[]]
  | 103 => if w == 0xf0fffff0c0cecec then [[0xf0fffff0c0cecec,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f00000,0xffffffffcccccccc,0xffffffffecececec],[0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xf0fffff0c0cecec,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0,0xffffffffcccccccc,0xffffffffecececec]] else if w == 0xf00eeee0f00eeee then [[0xeeee0000eeee,0xffff0000ffff,0xf0000000f000000,0xf00eeee0f00eeee,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee,0xff000000ff000000]] else [[]]
  | 105 => if w == 0xc000c00 then [[0xc000c00,0xf0f0f0f,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0],[0xc000c00,0xcc00cc00,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xff00ff00,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f],[0xc000c00,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000c00,0xf0f0f0f,0xcccccccccc00cc00,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xcccccccc,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f],[0xc000c00,0xf0f0f0f,0xff00ff00cc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0],[0xc000c00,0xf0f0f0f,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000c00,0xcccccccc,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcccccccccc00cc00,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xccc0ccc0ccc0ccc0,0xfff0fff0fff0fff0],[0xc000c00,0xf0f0f0f,0xffffffffcc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xfcfcfcfc,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc],[0xc000c00,0xf0f0f0f,0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000c00,0xcc00cc00,0xffffffff,0xfff0fff0fff0fff,0xcc00cc00cc00cc00,0xf000f000f000f000],[0xc000c00,0xfff0fff0,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff0],[0xc000c00,0xcc00cc00,0xffffffff,0x3f3f3f3f3f3f3f3f,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00],[0xc000c00,0xff00ffffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff00ff0000000000],[0xc000c00,0xf0f0f0f,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfc00fc00fc00fc00,0xfcfcfcfcfcfcfcfc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xff00ff00cc00cc00,0xffffffffcccccccc],[0xc000c00,0xff00ff00,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xffffffffcccccccc],[0xc000c00,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0x33333333ffffffff,0xcc00cc00cc00cc00,0xcccccccc00000000],[0xc000c00,0xfff0fff0,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff0,0xffffffffcccccccc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xffffffffcc00cc00,0xffffffffcccccccc,0xffffffffff00ff00],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfff0fff0ccc0ccc0,0xfff0fff0fff0fff0,0xffffffffcccccccc],[0xc000c00,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00],[0xc000c00,0xfcfcfcfc,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc,0xffffffffff00ff00]] else [[]]
  | 111 => if w == 0xcc00fefecc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xcc00fefecc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 130 => if w == 0xeeee0000ecec then [[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0xffffffffecececec],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xaaaaaaaa00000000,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xeeee0000ecec,0xeeee0000eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc]] else [[]]
  | 133 => if w == 0xcc00ffffcc00fcfc then [[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffff0000ffff,0xcc00cc00cc00cc00,0xcc00ffffcc00fcfc,0xcc00ffffcc00ffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc]] else [[]]
  | 134 => if w == 0xeca0ffffeca0ecec then [[0xffff0000cccc,0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xeca0eca0eca0eca0,0xeca0ffffeca0ecec,0xffffffffcccccccc]] else [[]]
  | 135 => if w == 0xfffffffffcfc then [[0xfffffffffcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffff000000000000,0xffffffffffff0000,0xfffffffffffffcfc],[0xfffffffffcfc,0xffffffffffff,0xffff000000000000,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc],[0xfffffffffcfc,0xffffffffffff,0xffff000000000000,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xfffff0f0,0xffffffff,0xffff0000cccc,0xffff0000ffff,0xfffffffffcfc,0xfffff0f0fffff0f0,0xffffffffcccccccc],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xfcfcfcfcfcfcfcfc,0xffffffffffff0000,0xfffffffffffffcfc],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xfffff0f0fffff0f0,0xffffffffcccccccc,0xfffffffffffffcfc],[0xffffcccc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xfffffffffcfc,0xffffccccffffcccc,0xfffffffff0f0f0f0],[0xffffffff,0xffff0000ffff,0xfffffffffcfc,0xffffffffffff,0xffffccccffffcccc,0xfffffffff0f0f0f0,0xfffffffffffffcfc]] else [[]]
  | 136 => if w == 0xc000800 then [[0xc000800,0xf0f0f0f,0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa,0xfffffffff0f0f0f0],[0xc000800,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc008800cc008800,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa],[0xc000800,0xcc00cc00,0xffffffff,0xf0f0a0a0f0f0a0a,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa],[0xc000800,0xffffaaaa,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa]] else [[]]
  | 140 => if w == 0xffffccccfcfc then [[0xcccccccc,0xffffffff,0xffff0000f0f0,0xffff0000ffff,0xffffccccfcfc,0xfffffffff0f0f0f0]] else [[]]
  | 152 => if w == 0xfef0fefefcf0fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfef0fefefcf0fcfc,0xfefefefefcfcfcfc,0xfff0fff0fff0fff0,0xfff0fffffff0ffff]] else [[]]
  | 159 => if w == 0xeeaafefecc00fcfc then [[0xfcfc0000fcfc,0xffff0000ffff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xeeaaeeaacc00cc00,0xeeaafefecc00fcfc,0xfcfcfcfcfcfcfcfc]] else [[]]
  | 164 => if w == 0xff00fffffc00fcfc then [[0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xfffffffffcfcfcfc],[0xffff0000ffff,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xfffffffff0f0f0f0,0xfffffffffcfcfcfc],[0xffff0000ffff,0xff00fffffc00fcfc,0xff00ffffff00ffff,0xffffffffcccccccc,0xfffffffffcfcfcfc]] else [[]]
  | 166 => if w == 0xff00ffffec00ecec then [[0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xff00ffffec00ecec,0xff00ffffff00ffff,0xffffffffcccccccc,0xffffffffecececec]] else [[]]
  | 167 => if w == 0xfffffffffcf0fcfc then [[0xcccc0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc],[0xfcfc0000fcfc,0xffff0000ffff,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc],[0xffff0000cccc,0xffff0000ffff,0xcc00cc00cc00cc00,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xfffffffffcf0fcf0,0xfffffffffcf0fcfc]] else [[]]
  | 179 => if w == 0xf00efee0f00efee then [[0xeeee0000eeee,0xffff0000ffff,0xf000f000f000f00,0xf00efee0f00efee,0xf0f0f0f0f0f0f0f,0xeeeeeeeeeeeeeeee]] else [[]]
  | 181 => if w == 0xe0efefe0c0cfcfc then [[0xe0efefe0c0cfcfc,0xf0fffff0f0fffff,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc],[0xffff0000ffff,0xe0efefe0c0cfcfc,0xf0f0f0f0f0f0f0f,0xf0fffff0f0fffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfefefefefcfcfcfc]] else [[]]
  | 191 => if w == 0xeeeeff00eeee then [[0xff000000,0xffffffff,0xeeee0000eeee,0xeeeeff00eeee,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xff000000ff000000]] else [[]]
  | 198 => if w == 0xc000000 then [[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xff000000ff000000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc000000cc000000,0xcccc0000cccc0000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0],[0xc000000,0xff00ff00,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xcccc0000cc000000,0xcccc0000cccc0000,0xfffffffff0f0f0f0,0xffffffffff00ff00],[0xc000000,0xffff0000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xff000000ff000000],[0xc000000,0xf0f0f0f,0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xfffffffff0f0f0f0,0xffffffffffff0000],[0xc000000,0xcccccccc,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xff000000ff000000],[0xc000000,0xf0f0f0f,0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xfffffffff0f0f0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc000000cc000000,0xcc00cc00cc00cc00],[0xc000000,0xcc00cc00,0xffffffff,0xf0f00000f0f0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00],[0xc000000,0xff000000,0xffffffff,0xc0c0c0c0c0c0c0c,0xf0f0f0f0f0f0f0f,0xff000000ff000000],[0xc000000,0xcccc0000,0xffffffff,0xf000f000f000f00,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xccc00000ccc00000,0xcccc0000cccc0000,0xfff0fff0fff0fff0],[0xc000000,0xfff0fff0,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xfff0fff0fff0fff0],[0xc000000,0xcc00cc00,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xcccc0000cccc0000],[0xc000000,0xfffff0f0,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xff000000cc000000,0xff000000ff000000,0xffffffffcccccccc],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcccc0000cc000000,0xcccc0000cccc0000,0xffffffffff00ff00],[0xc000000,0xcc00cc00,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0f0f,0xff000000ff000000,0xffffffffcccccccc],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xffffffffffff0000],[0xc000000,0xcccc0000,0xffffffff,0xc000c000c000c00,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xcccc0000cccc0000],[0xc000000,0xcccc0000,0xffffffff,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xffffffffff00ff00],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xcc00c000cc00c000,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0],[0xc000000,0xfcfcfcfc,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc,0xff000000ff000000],[0xc000000,0xcc00cc00,0xffffffff,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xcc00cc00cc00cc00,0xffffffffffff0000],[0xc000000,0xf0f0f0f,0xffffffff,0xf0f0f0f0f0f0f0f,0xfc000000fc000000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000],[0xc000000,0xcccc0000,0xffffffff,0xf0000000f000000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xff000000ff000000],[0xc000000,0xff000000,0xffffffff,0xc0c00000c0c0000,0xf0f0f0f0f0f0f0f,0xcccc0000cccc0000,0xff000000ff000000]] else [[]]
  | 204 => if w == 0xfe00fefefc00fcfc then [[0xffff0000ffff,0xaaaaaaaa00000000,0xfcfcfcfcfcfcfcfc,0xfe00fefefc00fcfc,0xfefefefefcfcfcfc,0xff00ffffff00ffff]] else [[]]
  | _ => [[]]
def req3 (w : Word) : Requests :=
  if w &&& target == target || w ||| target == target then req3core w else [[]]
def one : List Word := [0x0,0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000,0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000ffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffff00000000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000,0xffffffffffffffff]
def two : List Word := [0x0,0xffff,0xff00ff,0xf0f0f0f,0x33333333,0x55555555,0x88888888,0xa0a0a0a0,0xaa00aa00,0xaaaa0000,0xaaaaaaaa,0xc0c0c0c0,0xcc00cc00,0xcccc0000,0xcccccccc,0xeeeeeeee,0xf000f000,0xf0f00000,0xf0f0f0f0,0xfafafafa,0xfcfcfcfc,0xff000000,0xff00ff00,0xffaaffaa,0xffccffcc,0xfff0fff0,0xffff0000,0xffffaaaa,0xffffcccc,0xfffff0f0,0xffffff00,0xffffffff,0xff000000ff,0xf0f00000f0f,0x333300003333,0x555500005555,0x888800008888,0xa0a00000a0a0,0xaa000000aa00,0xaaaa00000000,0xaaaa0000aaaa,0xc0c00000c0c0,0xcc000000cc00,0xcccc00000000,0xcccc0000cccc,0xeeee0000eeee,0xf0000000f000,0xf0f000000000,0xf0f00000f0f0,0xfafa0000fafa,0xfcfc0000fcfc,0xff0000000000,0xff000000ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xfff00000fff0,0xffff00000000,0xffff0000aaaa,0xffff0000cccc,0xffff0000f0f0,0xffff0000ff00,0xffff0000ffff,0xffffffffffff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x88008800880088,0xa000a000a000a0,0xaa000000aa0000,0xaa00aa00000000,0xaa00aa00aa00aa,0xc000c000c000c0,0xcc000000cc0000,0xcc00cc00000000,0xcc00cc00cc00cc,0xee00ee00ee00ee,0xf0000000f00000,0xf000f000000000,0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000000000,0xff000000ff0000,0xff00aa00ff00aa,0xff00cc00ff00cc,0xff00f000ff00f0,0xff00ff00000000,0xff00ff00aa00aa,0xff00ff00cc00cc,0xff00ff00f000f0,0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ffffffffff,0xffffff00ffffff,0x303030303030303,0x505050505050505,0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000,0xa0a0a0a00000000,0xa0a0a0a0a0a0a0a,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e,0xf0000000f000000,0xf000f0000000000,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f000000000000,0xf0f00000f0f0000,0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x1111111111111111,0x2020202020202020,0x2200220022002200,0x2222000022220000,0x2222222200000000,0x2222222222222222,0x3000300030003000,0x3030000030300000,0x3030303000000000,0x3030303030303030,0x3232323232323232,0x3300000033000000,0x3300330000000000,0x3300330033003300,0x3322332233223322,0x3330333033303330,0x3333000000000000,0x3333000033330000,0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333300000000,0x3333333322222222,0x3333333330303030,0x3333333333003300,0x3333333333330000,0x3333333333333333,0x33333333ffffffff,0x3333ffff3333ffff,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f,0x4040404040404040,0x4400440044004400,0x4444000044440000,0x4444444400000000,0x4444444444444444,0x5000500050005000,0x5050000050500000,0x5050505000000000,0x5050505050505050,0x5454545454545454,0x5500000055000000,0x5500550000000000,0x5500550055005500,0x5544554455445544,0x5550555055505550,0x5555000000000000,0x5555000055550000,0x5555444455554444,0x5555505055555050,0x5555550055555500,0x5555555500000000,0x5555555544444444,0x5555555550505050,0x5555555555005500,0x5555555555550000,0x5555555555555555,0x55555555ffffffff,0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x5f5f5f5f5f5f5f5f,0x7777777777777777,0x8000800080008000,0x8080000080800000,0x8080808000000000,0x8080808080808080,0x8800000088000000,0x8800880000000000,0x8800880088008800,0x8880888088808880,0x8888000000000000,0x8888000088880000,0x8888808088888080,0x8888880088888800,0x8888888800000000,0x8888888880808080,0x8888888888008800,0x8888888888880000,0x8888888888888888,0x88888888ffffffff,0x8888ffff8888ffff,0x88ff88ff88ff88ff,0x8f8f8f8f8f8f8f8f,0xa0000000a0000000,0xa000a00000000000,0xa000a000a000a000,0xa080a080a080a080,0xa0a0000000000000,0xa0a00000a0a00000,0xa0a08080a0a08080,0xa0a0a000a0a0a000,0xa0a0a0a000000000,0xa0a0a0a080808080,0xa0a0a0a0a000a000,0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff,0xa0a0ffffa0a0ffff,0xa0ffa0ffa0ffa0ff,0xa800a800a800a800,0xa8a80000a8a80000,0xa8a8a8a800000000,0xa8a8a8a8a8a8a8a8,0xaa00000000000000,0xaa000000aa000000,0xaa008800aa008800,0xaa00a000aa00a000,0xaa00aa0000000000,0xaa00aa0088008800,0xaa00aa00a000a000,0xaa00aa00aa000000,0xaa00aa00aa00aa00,0xaa00aa00ffffffff,0xaa00ffffaa00ffff,0xaa880000aa880000,0xaa88aa8800000000,0xaa88aa88aa88aa88,0xaaa00000aaa00000,0xaaa0aaa000000000,0xaaa0aaa0aaa0aaa0,0xaaaa000000000000,0xaaaa000088880000,0xaaaa0000a0a00000,0xaaaa0000aa000000,0xaaaa0000aaaa0000,0xaaaa0000ffffffff,0xaaaa888800000000,0xaaaa8888aaaa8888,0xaaaaa0a000000000,0xaaaaa0a0aaaaa0a0,0xaaaaaa0000000000,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaa88888888,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffffffff,0xaaaaffff0000ffff,0xaaaaffffaaaaffff,0xaaff00ffaaff00ff,0xaaffaaff00ff00ff,0xaaffaaffaaffaaff,0xaf0faf0faf0faf0f,0xafaf0f0fafaf0f0f,0xafafafaf0f0f0f0f,0xafafafafafafafaf,0xb3b3b3b3b3b3b3b3,0xbb33bb33bb33bb33,0xbbbb3333bbbb3333,0xbbbbbbbb33333333,0xbbbbbbbbbbbbbbbb,0xc0000000c0000000,0xc000c00000000000,0xc000c000c000c000,0xc080c080c080c080,0xc0c0000000000000,0xc0c00000c0c00000,0xc0c08080c0c08080,0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0c0c080808080,0xc0c0c0c0c000c000,0xc0c0c0c0c0c00000,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0ffffffff,0xc0c0ffffc0c0ffff,0xc0ffc0ffc0ffc0ff,0xc800c800c800c800,0xc8c80000c8c80000,0xc8c8c8c800000000,0xc8c8c8c8c8c8c8c8,0xcc00000000000000,0xcc000000cc000000,0xcc008800cc008800,0xcc00c000cc00c000,0xcc00cc0000000000,0xcc00cc0088008800,0xcc00cc00c000c000,0xcc00cc00cc000000,0xcc00cc00cc00cc00,0xcc00cc00ffffffff,0xcc00ffffcc00ffff,0xcc880000cc880000,0xcc88cc8800000000,0xcc88cc88cc88cc88,0xccc00000ccc00000,0xccc0ccc000000000,0xccc0ccc0ccc0ccc0,0xcccc000000000000,0xcccc000088880000,0xcccc0000c0c00000,0xcccc0000cc000000,0xcccc0000cccc0000,0xcccc0000ffffffff,0xcccc888800000000,0xcccc8888cccc8888,0xccccc0c000000000,0xccccc0c0ccccc0c0,0xcccccc0000000000,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccc88888888,0xccccccccc0c0c0c0,0xcccccccccc00cc00,0xcccccccccccc0000,0xcccccccccccccccc,0xccccccccffffffff,0xccccffff0000ffff,0xccccffffccccffff,0xccff00ffccff00ff,0xccffccff00ff00ff,0xccffccffccffccff,0xcf0fcf0fcf0fcf0f,0xcfcf0f0fcfcf0f0f,0xcfcfcfcf0f0f0f0f,0xcfcfcfcfcfcfcfcf,0xd5d5d5d5d5d5d5d5,0xdd55dd55dd55dd55,0xdddd5555dddd5555,0xdddddddd55555555,0xdddddddddddddddd,0xe000e000e000e000,0xe0e00000e0e00000,0xe0e0e0e000000000,0xe0e0e0e0e0e0e0e0,0xeac0eac0eac0eac0,0xeaeac0c0eaeac0c0,0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0,0xececa0a0ececa0a0,0xececececa0a0a0a0,0xecececececececec,0xee000000ee000000,0xee00ee0000000000,0xee00ee00ee00ee00,0xeeaacc00eeaacc00,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeeccaa00eeccaa00,0xeecceeccaa00aa00,0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeee000000000000,0xeeee0000eeee0000,0xeeeeaaaacccc0000,0xeeeeaaaaeeeeaaaa,0xeeeeccccaaaa0000,0xeeeecccceeeecccc,0xeeeee0e0eeeee0e0,0xeeeeee00eeeeee00,0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeee00ee00,0xeeeeeeeeeeee0000,0xeeeeeeeeeeeeeeee,0xeeeeeeeeffffffff,0xeeeeffffeeeeffff,0xeeffeeffeeffeeff,0xefefefefefefefef,0xf000000000000000,0xf0000000f0000000,0xf000a000f000a000,0xf000c000f000c000,0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000,0xf000f000f0000000,0xf000f000f000f000,0xf000f000ffffffff,0xf000fffff000ffff,0xf0a00000f0a00000,0xf0a0f0a000000000,0xf0a0f0a0f0a0f0a0,0xf0c00000f0c00000,0xf0c0f0c000000000,0xf0c0f0c0f0c0f0c0,0xf0f0000000000000,0xf0f00000a0a00000,0xf0f00000c0c00000,0xf0f00000f0000000,0xf0f00000f0f00000,0xf0f00000ffffffff,0xf0f0a0a000000000,0xf0f0a0a0f0f0a0a0,0xf0f0c0c000000000,0xf0f0c0c0f0f0c0c0,0xf0f0f00000000000,0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0ffffffff,0xf0f0ffff0000ffff,0xf0f0fffff0f0ffff,0xf0ff00fff0ff00ff,0xf0fff0ff00ff00ff,0xf0fff0fff0fff0ff,0xf333f333f333f333,0xf3f33333f3f33333,0xf3f3f3f333333333,0xf3f3f3f3f3f3f3f3,0xf555f555f555f555,0xf5f55555f5f55555,0xf5f5f5f555555555,0xf5f5f5f5f5f5f5f5,0xf888f888f888f888,0xf8f88888f8f88888,0xf8f8f8f888888888,0xf8f8f8f8f8f8f8f8,0xfa000000fa000000,0xfa00fa0000000000,0xfa00fa00fa00fa00,0xfaaaf000faaaf000,0xfaaafaaaf000f000,0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfaf0aa00faf0aa00,0xfaf0faf0aa00aa00,0xfaf0faf0faf0faf0,0xfafa000000000000,0xfafa0000fafa0000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa,0xfafac8c8fafac8c8,0xfafaf0f0aaaa0000,0xfafaf0f0fafaf0f0,0xfafafa00fafafa00,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafac8c8c8c8,0xfafafafaf0f0f0f0,0xfafafafafa00fa00,0xfafafafafafa0000,0xfafafafafafafafa,0xfafafafaffffffff,0xfafafffffafaffff,0xfafffafffafffaff,0xfbfbfbfbfbfbfbfb,0xfc000000fc000000,0xfc00fc0000000000,0xfc00fc00fc00fc00,0xfca8fca8fca8fca8,0xfcccf000fcccf000,0xfcccfcccf000f000,0xfcccfcccfcccfccc,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00,0xfcf0fcf0fcf0fcf0,0xfcfc000000000000,0xfcfc0000fcfc0000,0xfcfca8a8fcfca8a8,0xfcfcccccf0f00000,0xfcfcccccfcfccccc,0xfcfcf0f0cccc0000,0xfcfcf0f0fcfcf0f0,0xfcfcfc00fcfcfc00,0xfcfcfcfc00000000,0xfcfcfcfca8a8a8a8,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfcfcfc,0xfcfcfcfcffffffff,0xfcfcfffffcfcffff,0xfcfffcfffcfffcff,0xfdfdfdfdfdfdfdfd,0xfeeefeeefeeefeee,0xfefafefafefafefa,0xfefcfefcfefcfefc,0xfefeeeeefefeeeee,0xfefefafafefefafa,0xfefefcfcfefefcfc,0xfefefefeeeeeeeee,0xfefefefefafafafa,0xfefefefefcfcfcfc,0xfefefefefefefefe,0xff00000000000000,0xff000000aa000000,0xff000000cc000000,0xff000000f0000000,0xff000000ff000000,0xff000000ffffffff,0xff00aa0000000000,0xff00aa00ff00aa00,0xff00cc0000000000,0xff00cc00ff00cc00,0xff00f00000000000,0xff00f000ff00f000,0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff000000,0xff00ff00ff00ff00,0xff00ff00ffffffff,0xff00ffff0000ffff,0xff00ffffff00ffff,0xff0f0f0fff0f0f0f,0xff0fff0f0f0f0f0f,0xff0fff0fff0fff0f,0xff333333ff333333,0xff33ff3333333333,0xff33ff33ff33ff33,0xff555555ff555555,0xff55ff5555555555,0xff55ff55ff55ff55,0xff888888ff888888,0xff88ff8888888888,0xff88ff88ff88ff88,0xffa0a0a0ffa0a0a0,0xffa0ffa0a0a0a0a0,0xffa0ffa0ffa0ffa0,0xffaa000000000000,0xffaa0000ffaa0000,0xffaaaaaaff000000,0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaf0a0ffaaf0a0,0xffaaff00aaaa0000,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaacc88cc88,0xffaaffaaf0a0f0a0,0xffaaffaaff00ff00,0xffaaffaaffaa0000,0xffaaffaaffaaffaa,0xffaaffaaffffffff,0xffaaffffffaaffff,0xffafffafffafffaf,0xffbbffbbffbbffbb,0xffc0c0c0ffc0c0c0,0xffc0ffc0c0c0c0c0,0xffc0ffc0ffc0ffc0,0xffcc000000000000,0xffcc0000ffcc0000,0xffccaa88ffccaa88,0xffccccccff000000,0xffccccccffcccccc,0xffccf0c0ffccf0c0,0xffccff00cccc0000,0xffccff00ffccff00,0xffccffcc00000000,0xffccffccaa88aa88,0xffccffcccccccccc,0xffccffccf0c0f0c0,0xffccffccff00ff00,0xffccffccffcc0000,0xffccffccffccffcc,0xffccffccffffffff,0xffccffffffccffff,0xffcfffcfffcfffcf,0xffddffddffddffdd,0xffeaffeaffeaffea,0xffecffecffecffec,0xffeeeeeeffeeeeee,0xffeeffaaffeeffaa,0xffeeffccffeeffcc,0xffeeffeeeeeeeeee,0xffeeffeeffaaffaa,0xffeeffeeffccffcc,0xffeeffeeffeeffee,0xfff0000000000000,0xfff00000fff00000,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0,0xfff0f0f0ff000000,0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0aaa0aaa0,0xfff0fff0ccc0ccc0,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff00000,0xfff0fff0fff0fff0,0xfff0fff0ffffffff,0xfff0fffffff0ffff,0xfff3fff3fff3fff3,0xfff5fff5fff5fff5,0xfff8fff8fff8fff8,0xfffafafafffafafa,0xfffaffaafffaffaa,0xfffafff0fffafff0,0xfffafffafafafafa,0xfffafffaffaaffaa,0xfffafffafff0fff0,0xfffafffafffafffa,0xfffcfcfcfffcfcfc,0xfffcffccfffcffcc,0xfffcfff0fffcfff0,0xfffcfffcfcfcfcfc,0xfffcfffcffccffcc,0xfffcfffcfff0fff0,0xfffcfffcfffcfffc,0xfffefffefffefffe,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ff000000,0xffff0000ffff0000,0xffff0000ffffffff,0xffff00ff00ff00ff,0xffff00ffffff00ff,0xffff0f0f0f0f0f0f,0xffff0f0fffff0f0f,0xffff333333333333,0xffff3333ffff3333,0xffff555555555555,0xffff5555ffff5555,0xffff888888888888,0xffff8888ffff8888,0xffffa0a0a0a0a0a0,0xffffa0a0ffffa0a0,0xffffaa00aa00aa00,0xffffaa00ffffaa00,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaacccc8888,0xffffaaaaf0f0a0a0,0xffffaaaaff00aa00,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffaaaaffffffff,0xffffaaffffffaaff,0xffffafafffffafaf,0xffffbbbbffffbbbb,0xffffc0c0c0c0c0c0,0xffffc0c0ffffc0c0,0xffffcc00cc00cc00,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffccccaaaa8888,0xffffcccccccccccc,0xffffccccf0f0c0c0,0xffffccccff00cc00,0xffffccccffff0000,0xffffccccffffcccc,0xffffccccffffffff,0xffffccffffffccff,0xffffcfcfffffcfcf,0xffffddddffffdddd,0xffffeaeaffffeaea,0xffffececffffecec,0xffffeeaaffffeeaa,0xffffeeccffffeecc,0xffffeeeeeeeeeeee,0xffffeeeeffffaaaa,0xffffeeeeffffcccc,0xffffeeeeffffeeee,0xfffff000f000f000,0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0aaaaa0a0,0xfffff0f0ccccc0c0,0xfffff0f0f0f0f0f0,0xfffff0f0ff00f000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xfffff0f0ffffffff,0xfffff0fffffff0ff,0xfffff3f3fffff3f3,0xfffff5f5fffff5f5,0xfffff8f8fffff8f8,0xfffffaaafffffaaa,0xfffffaf0fffffaf0,0xfffffafafafafafa,0xfffffafaffffaaaa,0xfffffafafffff0f0,0xfffffafafffffafa,0xfffffcccfffffccc,0xfffffcf0fffffcf0,0xfffffcfcfcfcfcfc,0xfffffcfcffffcccc,0xfffffcfcfffff0f0,0xfffffcfcfffffcfc,0xfffffefefffffefe,0xffffff0000000000,0xffffff00aaaaaa00,0xffffff00cccccc00,0xffffff00f0f0f000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00,0xffffff00ffffffff,0xffffff0fffffff0f,0xffffff33ffffff33,0xffffff55ffffff55,0xffffff88ffffff88,0xffffffa0ffffffa0,0xffffffaaffaaffaa,0xffffffaaffffaaaa,0xffffffaaffffff00,0xffffffaaffffffaa,0xffffffc0ffffffc0,0xffffffccffccffcc,0xffffffccffffcccc,0xffffffccffffff00,0xffffffccffffffcc,0xffffffeeffffffee,0xfffffff0fff0fff0,0xfffffff0fffff0f0,0xfffffff0ffffff00,0xfffffff0fffffff0,0xfffffffafffffffa,0xfffffffcfffffffc,0xffffffff00000000,0xffffffff0000ffff,0xffffffff00ff00ff,0xffffffff0f0f0f0f,0xffffffff33333333,0xffffffff55555555,0xffffffff88888888,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffaaaaffff,0xffffffffaaffaaff,0xffffffffafafafaf,0xffffffffbbbbbbbb,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xffffffffccccffff,0xffffffffccffccff,0xffffffffcfcfcfcf,0xffffffffdddddddd,0xffffffffeaeaeaea,0xffffffffecececec,0xffffffffeeaaeeaa,0xffffffffeecceecc,0xffffffffeeeeaaaa,0xffffffffeeeecccc,0xffffffffeeeeeeee,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xfffffffff0f0ffff,0xfffffffff0fff0ff,0xfffffffff3f3f3f3,0xfffffffff5f5f5f5,0xfffffffff8f8f8f8,0xfffffffffaaafaaa,0xfffffffffaf0faf0,0xfffffffffafaaaaa,0xfffffffffafaf0f0,0xfffffffffafafafa,0xfffffffffcccfccc,0xfffffffffcf0fcf0,0xfffffffffcfccccc,0xfffffffffcfcf0f0,0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffff000000,0xffffffffff00ff00,0xffffffffff00ffff,0xffffffffff0fff0f,0xffffffffff33ff33,0xffffffffff55ff55,0xffffffffff88ff88,0xffffffffffa0ffa0,0xffffffffffaaaaaa,0xffffffffffaaff00,0xffffffffffaaffaa,0xffffffffffc0ffc0,0xffffffffffcccccc,0xffffffffffccff00,0xffffffffffccffcc,0xffffffffffeeffee,0xfffffffffff0f0f0,0xfffffffffff0ff00,0xfffffffffff0fff0,0xfffffffffffafffa,0xfffffffffffcfffc,0xffffffffffff0000,0xffffffffffff00ff,0xffffffffffff0f0f,0xffffffffffff3333,0xffffffffffff5555,0xffffffffffff8888,0xffffffffffffa0a0,0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffc0c0,0xffffffffffffcc00,0xffffffffffffcccc,0xffffffffffffeeee,0xfffffffffffff000,0xfffffffffffff0f0,0xfffffffffffffafa,0xfffffffffffffcfc,0xffffffffffffff00,0xffffffffffffffaa,0xffffffffffffffcc,0xfffffffffffffff0,0xffffffffffffffff]
def minHi : List Word := [0xeeee0f0fefef,0xeeeecc00eeee,0xfefefcfcfcfc,0xffffccccfcfc,0xffffecececec,0xfffffff0fffc,0xc00eeee0c00eeee,0xc0cffff0c0cfcfc,0xe0efefe0c0cfcfc,0xf0fffff0c0cecec,0xf0fffff0f00fffc,0xcc00fefecc00fcfc,0xcc00ffffcc00ecec,0xececeeeeecececec,0xeeeeeeeeccccecec]
def maxLo : List Word := [0xc00cc00,0xc000c000c00,0xeeee0000ecec]
def hiFactors : List Word := [0xeeee0f0fefef,0xeeeecc00eeee,0xeeeeff00eeee,0xeeeeff00ffee,0xeeeefff0fffe,0xfefefcfcfcfc,0xffffccccfcfc,0xffffecececec,0xfffffcfcfcfc,0xfffffffffcfc,0xc00eeee0c00eeee,0xc0cffff0c0cfcfc,0xe0efefe0c0cfcfc,0xf00eeee0f00eeee,0xf00efee0f00efee,0xf0fefef0f00efee,0xf0fffff0c0cecec,0xf0fffff0c0cfcfc,0xf0fffff0f0ffcfc,0xcc00fefecc00fcfc,0xcc00ffffcc00ecec,0xcc00ffffcc00fcfc,0xeca0ffffeca0ecec,0xeeaafefecc00fcfc,0xfcf0fffffcf0fcfc,0xfe00fefefc00fcfc,0xfef0fefefcf0fcfc,0xfefefefefc00fcfc,0xff00ffffec00ecec,0xff00fffffc00fcfc,0xfff0ffffece0ecec,0xfff0fffffcf0fcfc,0xffffffffcc00fcfc,0xffffffffec00ecec,0xfffffffffc00fcfc,0xfffffffffcf0fcfc]
def loFactors : List Word := [0xc000000,0xc000800,0xc000c00,0xc00cc00,0xc000c000c00,0xeeee0000ecec]

def needed : Nat → Word → Requests
  | 0,_ => [[]]
  | 1,w => req1 w
  | 2,w => req2 w
  | 3,w => req3 w
  | 4,w => if w == target then [] else [[]]
  | _+5,_ => [[]]
def bank : Nat → List Word
  | 0 => base
  | 1 => one
  | _ => two
def ok3 (w : Word) : Bool :=
  w != target && w != ~~~target &&
  (if w &&& target == target then
    minHi.any (fun m => m &&& w == m) &&
    (!(minHi.any (fun m => w &&& m == target)) || hiFactors.contains w)
   else true) &&
  (if w ||| target == target then
    maxLo.any (fun m => m ||| w == m) &&
    (!(maxLo.any (fun m => w ||| m == target)) || loFactors.contains w)
   else true)

inductive WordTree where
  | nil
  | node (left : WordTree) (key : Word) (right : WordTree)
def WordTree.words : WordTree → List Word
  | .nil => []
  | .node l x r => l.words ++ x :: r.words
def WordTree.has (w : Word) : WordTree → Bool
  | .nil => false
  | .node l x r => if w == x then true else if w < x then l.has w else r.has w
theorem WordTree.sound {w : Word} (t : WordTree) (h : t.has w = true) : w ∈ t.words := by
  induction t with
  | nil => simp [WordTree.has] at h
  | node l x r il ir =>
    by_cases e : w = x
    · simp [e, WordTree.words]
    · by_cases s : w < x
      · exact List.mem_append_left _ (il (by simpa [WordTree.has,e,s] using h))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ir (by simpa [WordTree.has,e,s] using h)))
def tree2 : WordTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 0x0 .nil) 0xffff (.node .nil 0xff00ff .nil)) 0xf0f0f0f (.node (.node .nil 0x33333333 .nil) 0x55555555 .nil)) 0x88888888 (.node (.node (.node .nil 0xa0a0a0a0 .nil) 0xaa00aa00 (.node .nil 0xaaaa0000 .nil)) 0xaaaaaaaa (.node (.node .nil 0xc0c0c0c0 .nil) 0xcc00cc00 .nil))) 0xcccc0000 (.node (.node (.node (.node .nil 0xcccccccc .nil) 0xeeeeeeee (.node .nil 0xf000f000 .nil)) 0xf0f00000 (.node (.node .nil 0xf0f0f0f0 .nil) 0xfafafafa .nil)) 0xfcfcfcfc (.node (.node (.node .nil 0xff000000 .nil) 0xff00ff00 .nil) 0xffaaffaa (.node (.node .nil 0xffccffcc .nil) 0xfff0fff0 .nil)))) 0xffff0000 (.node (.node (.node (.node (.node .nil 0xffffaaaa .nil) 0xffffcccc (.node .nil 0xfffff0f0 .nil)) 0xffffff00 (.node (.node .nil 0xffffffff .nil) 0xff000000ff .nil)) 0xf0f00000f0f (.node (.node (.node .nil 0x333300003333 .nil) 0x555500005555 .nil) 0x888800008888 (.node (.node .nil 0xa0a00000a0a0 .nil) 0xaa000000aa00 .nil))) 0xaaaa00000000 (.node (.node (.node (.node .nil 0xaaaa0000aaaa .nil) 0xc0c00000c0c0 (.node .nil 0xcc000000cc00 .nil)) 0xcccc00000000 (.node (.node .nil 0xcccc0000cccc .nil) 0xeeee0000eeee .nil)) 0xf0000000f000 (.node (.node (.node .nil 0xf0f000000000 .nil) 0xf0f00000f0f0 .nil) 0xfafa0000fafa (.node (.node .nil 0xfcfc0000fcfc .nil) 0xff0000000000 .nil))))) 0xff000000ff00 (.node (.node (.node (.node (.node (.node .nil 0xffaa0000ffaa .nil) 0xffcc0000ffcc (.node .nil 0xfff00000fff0 .nil)) 0xffff00000000 (.node (.node .nil 0xffff0000aaaa .nil) 0xffff0000cccc .nil)) 0xffff0000f0f0 (.node (.node (.node .nil 0xffff0000ff00 .nil) 0xffff0000ffff .nil) 0xffffffffffff (.node (.node .nil 0xf000f000f000f .nil) 0x33003300330033 .nil))) 0x55005500550055 (.node (.node (.node (.node .nil 0x88008800880088 .nil) 0xa000a000a000a0 (.node .nil 0xaa000000aa0000 .nil)) 0xaa00aa00000000 (.node (.node .nil 0xaa00aa00aa00aa .nil) 0xc000c000c000c0 .nil)) 0xcc000000cc0000 (.node (.node (.node .nil 0xcc00cc00000000 .nil) 0xcc00cc00cc00cc .nil) 0xee00ee00ee00ee (.node (.node .nil 0xf0000000f00000 .nil) 0xf000f000000000 .nil)))) 0xf000f000f000f0 (.node (.node (.node (.node (.node .nil 0xfa00fa00fa00fa .nil) 0xfc00fc00fc00fc (.node .nil 0xff000000000000 .nil)) 0xff000000ff0000 (.node (.node .nil 0xff00aa00ff00aa .nil) 0xff00cc00ff00cc .nil)) 0xff00f000ff00f0 (.node (.node (.node .nil 0xff00ff00000000 .nil) 0xff00ff00aa00aa .nil) 0xff00ff00cc00cc (.node (.node .nil 0xff00ff00f000f0 .nil) 0xff00ff00ff0000 .nil))) 0xff00ff00ff00ff (.node (.node (.node (.node .nil 0xff00ffffffffff .nil) 0xffffff00ffffff (.node .nil 0x303030303030303 .nil)) 0x505050505050505 (.node (.node .nil 0x808080808080808 .nil) 0xa000a000a000a00 .nil)) 0xa0a00000a0a0000 (.node (.node (.node .nil 0xa0a0a0a00000000 .nil) 0xa0a0a0a0a0a0a0a .nil) 0xc000c000c000c00 (.node (.node .nil 0xc0c00000c0c0000 .nil) 0xc0c0c0c00000000 .nil)))))) 0xc0c0c0c0c0c0c0c (.node (.node (.node (.node (.node (.node (.node .nil 0xe0e0e0e0e0e0e0e .nil) 0xf0000000f000000 (.node .nil 0xf000f0000000000 .nil)) 0xf000f000f000f00 (.node (.node .nil 0xf0a0f0a0f0a0f0a .nil) 0xf0c0f0c0f0c0f0c .nil)) 0xf0f000000000000 (.node (.node (.node .nil 0xf0f00000f0f0000 .nil) 0xf0f0a0a0f0f0a0a .nil) 0xf0f0c0c0f0f0c0c (.node (.node .nil 0xf0f0f000f0f0f00 .nil) 0xf0f0f0f00000000 .nil))) 0xf0f0f0f0a0a0a0a (.node (.node (.node (.node .nil 0xf0f0f0f0c0c0c0c .nil) 0xf0f0f0f0f000f00 (.node .nil 0xf0f0f0f0f0f0000 .nil)) 0xf0f0f0f0f0f0f0f (.node (.node .nil 0xf0f0f0fffffffff .nil) 0xf0fffff0f0fffff .nil)) 0xfff0fff0fff0fff (.node (.node (.node .nil 0x1111111111111111 .nil) 0x2020202020202020 .nil) 0x2200220022002200 (.node (.node .nil 0x2222000022220000 .nil) 0x2222222200000000 .nil)))) 0x2222222222222222 (.node (.node (.node (.node (.node .nil 0x3000300030003000 .nil) 0x3030000030300000 (.node .nil 0x3030303000000000 .nil)) 0x3030303030303030 (.node (.node .nil 0x3232323232323232 .nil) 0x3300000033000000 .nil)) 0x3300330000000000 (.node (.node (.node .nil 0x3300330033003300 .nil) 0x3322332233223322 .nil) 0x3330333033303330 (.node (.node .nil 0x3333000000000000 .nil) 0x3333000033330000 .nil))) 0x3333222233332222 (.node (.node (.node (.node .nil 0x3333303033333030 .nil) 0x3333330033333300 (.node .nil 0x3333333300000000 .nil)) 0x3333333322222222 (.node (.node .nil 0x3333333330303030 .nil) 0x3333333333003300 .nil)) 0x3333333333330000 (.node (.node (.node .nil 0x3333333333333333 .nil) 0x33333333ffffffff .nil) 0x3333ffff3333ffff (.node (.node .nil 0x33ff33ff33ff33ff .nil) 0x3f3f3f3f3f3f3f3f .nil))))) 0x4040404040404040 (.node (.node (.node (.node (.node (.node .nil 0x4400440044004400 .nil) 0x4444000044440000 (.node .nil 0x4444444400000000 .nil)) 0x4444444444444444 (.node (.node .nil 0x5000500050005000 .nil) 0x5050000050500000 .nil)) 0x5050505000000000 (.node (.node (.node .nil 0x5050505050505050 .nil) 0x5454545454545454 .nil) 0x5500000055000000 (.node (.node .nil 0x5500550000000000 .nil) 0x5500550055005500 .nil))) 0x5544554455445544 (.node (.node (.node (.node .nil 0x5550555055505550 .nil) 0x5555000000000000 (.node .nil 0x5555000055550000 .nil)) 0x5555444455554444 (.node (.node .nil 0x5555505055555050 .nil) 0x5555550055555500 .nil)) 0x5555555500000000 (.node (.node (.node .nil 0x5555555544444444 .nil) 0x5555555550505050 .nil) 0x5555555555005500 (.node (.node .nil 0x5555555555550000 .nil) 0x5555555555555555 .nil)))) 0x55555555ffffffff (.node (.node (.node (.node (.node .nil 0x5555ffff5555ffff .nil) 0x55ff55ff55ff55ff (.node .nil 0x5f5f5f5f5f5f5f5f .nil)) 0x7777777777777777 (.node (.node .nil 0x8000800080008000 .nil) 0x8080000080800000 .nil)) 0x8080808000000000 (.node (.node (.node .nil 0x8080808080808080 .nil) 0x8800000088000000 .nil) 0x8800880000000000 (.node (.node .nil 0x8800880088008800 .nil) 0x8880888088808880 .nil))) 0x8888000000000000 (.node (.node (.node (.node .nil 0x8888000088880000 .nil) 0x8888808088888080 (.node .nil 0x8888880088888800 .nil)) 0x8888888800000000 (.node (.node .nil 0x8888888880808080 .nil) 0x8888888888008800 .nil)) 0x8888888888880000 (.node (.node (.node .nil 0x8888888888888888 .nil) 0x88888888ffffffff .nil) 0x8888ffff8888ffff (.node (.node .nil 0x88ff88ff88ff88ff .nil) 0x8f8f8f8f8f8f8f8f .nil))))))) 0xa0000000a0000000 (.node (.node (.node (.node (.node (.node (.node (.node .nil 0xa000a00000000000 .nil) 0xa000a000a000a000 (.node .nil 0xa080a080a080a080 .nil)) 0xa0a0000000000000 (.node (.node .nil 0xa0a00000a0a00000 .nil) 0xa0a08080a0a08080 .nil)) 0xa0a0a000a0a0a000 (.node (.node (.node .nil 0xa0a0a0a000000000 .nil) 0xa0a0a0a080808080 (.node .nil 0xa0a0a0a0a000a000 .nil)) 0xa0a0a0a0a0a00000 (.node (.node .nil 0xa0a0a0a0a0a0a0a0 .nil) 0xa0a0a0a0ffffffff .nil))) 0xa0a0ffffa0a0ffff (.node (.node (.node (.node .nil 0xa0ffa0ffa0ffa0ff .nil) 0xa800a800a800a800 (.node .nil 0xa8a80000a8a80000 .nil)) 0xa8a8a8a800000000 (.node (.node .nil 0xa8a8a8a8a8a8a8a8 .nil) 0xaa00000000000000 .nil)) 0xaa000000aa000000 (.node (.node (.node .nil 0xaa008800aa008800 .nil) 0xaa00a000aa00a000 .nil) 0xaa00aa0000000000 (.node (.node .nil 0xaa00aa0088008800 .nil) 0xaa00aa00a000a000 .nil)))) 0xaa00aa00aa000000 (.node (.node (.node (.node (.node .nil 0xaa00aa00aa00aa00 .nil) 0xaa00aa00ffffffff (.node .nil 0xaa00ffffaa00ffff .nil)) 0xaa880000aa880000 (.node (.node .nil 0xaa88aa8800000000 .nil) 0xaa88aa88aa88aa88 .nil)) 0xaaa00000aaa00000 (.node (.node (.node .nil 0xaaa0aaa000000000 .nil) 0xaaa0aaa0aaa0aaa0 .nil) 0xaaaa000000000000 (.node (.node .nil 0xaaaa000088880000 .nil) 0xaaaa0000a0a00000 .nil))) 0xaaaa0000aa000000 (.node (.node (.node (.node .nil 0xaaaa0000aaaa0000 .nil) 0xaaaa0000ffffffff (.node .nil 0xaaaa888800000000 .nil)) 0xaaaa8888aaaa8888 (.node (.node .nil 0xaaaaa0a000000000 .nil) 0xaaaaa0a0aaaaa0a0 .nil)) 0xaaaaaa0000000000 (.node (.node (.node .nil 0xaaaaaa00aaaaaa00 .nil) 0xaaaaaaaa00000000 .nil) 0xaaaaaaaa88888888 (.node (.node .nil 0xaaaaaaaaa0a0a0a0 .nil) 0xaaaaaaaaaa00aa00 .nil))))) 0xaaaaaaaaaaaa0000 (.node (.node (.node (.node (.node (.node .nil 0xaaaaaaaaaaaaaaaa .nil) 0xaaaaaaaaffffffff (.node .nil 0xaaaaffff0000ffff .nil)) 0xaaaaffffaaaaffff (.node (.node .nil 0xaaff00ffaaff00ff .nil) 0xaaffaaff00ff00ff .nil)) 0xaaffaaffaaffaaff (.node (.node (.node .nil 0xaf0faf0faf0faf0f .nil) 0xafaf0f0fafaf0f0f .nil) 0xafafafaf0f0f0f0f (.node (.node .nil 0xafafafafafafafaf .nil) 0xb3b3b3b3b3b3b3b3 .nil))) 0xbb33bb33bb33bb33 (.node (.node (.node (.node .nil 0xbbbb3333bbbb3333 .nil) 0xbbbbbbbb33333333 (.node .nil 0xbbbbbbbbbbbbbbbb .nil)) 0xc0000000c0000000 (.node (.node .nil 0xc000c00000000000 .nil) 0xc000c000c000c000 .nil)) 0xc080c080c080c080 (.node (.node (.node .nil 0xc0c0000000000000 .nil) 0xc0c00000c0c00000 .nil) 0xc0c08080c0c08080 (.node (.node .nil 0xc0c0c000c0c0c000 .nil) 0xc0c0c0c000000000 .nil)))) 0xc0c0c0c080808080 (.node (.node (.node (.node (.node .nil 0xc0c0c0c0c000c000 .nil) 0xc0c0c0c0c0c00000 (.node .nil 0xc0c0c0c0c0c0c0c0 .nil)) 0xc0c0c0c0ffffffff (.node (.node .nil 0xc0c0ffffc0c0ffff .nil) 0xc0ffc0ffc0ffc0ff .nil)) 0xc800c800c800c800 (.node (.node (.node .nil 0xc8c80000c8c80000 .nil) 0xc8c8c8c800000000 .nil) 0xc8c8c8c8c8c8c8c8 (.node (.node .nil 0xcc00000000000000 .nil) 0xcc000000cc000000 .nil))) 0xcc008800cc008800 (.node (.node (.node (.node .nil 0xcc00c000cc00c000 .nil) 0xcc00cc0000000000 (.node .nil 0xcc00cc0088008800 .nil)) 0xcc00cc00c000c000 (.node (.node .nil 0xcc00cc00cc000000 .nil) 0xcc00cc00cc00cc00 .nil)) 0xcc00cc00ffffffff (.node (.node (.node .nil 0xcc00ffffcc00ffff .nil) 0xcc880000cc880000 .nil) 0xcc88cc8800000000 (.node (.node .nil 0xcc88cc88cc88cc88 .nil) 0xccc00000ccc00000 .nil)))))) 0xccc0ccc000000000 (.node (.node (.node (.node (.node (.node (.node .nil 0xccc0ccc0ccc0ccc0 .nil) 0xcccc000000000000 (.node .nil 0xcccc000088880000 .nil)) 0xcccc0000c0c00000 (.node (.node .nil 0xcccc0000cc000000 .nil) 0xcccc0000cccc0000 .nil)) 0xcccc0000ffffffff (.node (.node (.node .nil 0xcccc888800000000 .nil) 0xcccc8888cccc8888 .nil) 0xccccc0c000000000 (.node (.node .nil 0xccccc0c0ccccc0c0 .nil) 0xcccccc0000000000 .nil))) 0xcccccc00cccccc00 (.node (.node (.node (.node .nil 0xcccccccc00000000 .nil) 0xcccccccc88888888 (.node .nil 0xccccccccc0c0c0c0 .nil)) 0xcccccccccc00cc00 (.node (.node .nil 0xcccccccccccc0000 .nil) 0xcccccccccccccccc .nil)) 0xccccccccffffffff (.node (.node (.node .nil 0xccccffff0000ffff .nil) 0xccccffffccccffff .nil) 0xccff00ffccff00ff (.node (.node .nil 0xccffccff00ff00ff .nil) 0xccffccffccffccff .nil)))) 0xcf0fcf0fcf0fcf0f (.node (.node (.node (.node (.node .nil 0xcfcf0f0fcfcf0f0f .nil) 0xcfcfcfcf0f0f0f0f (.node .nil 0xcfcfcfcfcfcfcfcf .nil)) 0xd5d5d5d5d5d5d5d5 (.node (.node .nil 0xdd55dd55dd55dd55 .nil) 0xdddd5555dddd5555 .nil)) 0xdddddddd55555555 (.node (.node (.node .nil 0xdddddddddddddddd .nil) 0xe000e000e000e000 .nil) 0xe0e00000e0e00000 (.node (.node .nil 0xe0e0e0e000000000 .nil) 0xe0e0e0e0e0e0e0e0 .nil))) 0xeac0eac0eac0eac0 (.node (.node (.node (.node .nil 0xeaeac0c0eaeac0c0 .nil) 0xeaeaeaeac0c0c0c0 (.node .nil 0xeaeaeaeaeaeaeaea .nil)) 0xeca0eca0eca0eca0 (.node (.node .nil 0xececa0a0ececa0a0 .nil) 0xececececa0a0a0a0 .nil)) 0xecececececececec (.node (.node (.node .nil 0xee000000ee000000 .nil) 0xee00ee0000000000 .nil) 0xee00ee00ee00ee00 (.node (.node .nil 0xeeaacc00eeaacc00 .nil) 0xeeaaeeaacc00cc00 .nil))))) 0xeeaaeeaaeeaaeeaa (.node (.node (.node (.node (.node (.node .nil 0xeeccaa00eeccaa00 .nil) 0xeecceeccaa00aa00 (.node .nil 0xeecceecceecceecc .nil)) 0xeee0eee0eee0eee0 (.node (.node .nil 0xeeee000000000000 .nil) 0xeeee0000eeee0000 .nil)) 0xeeeeaaaacccc0000 (.node (.node (.node .nil 0xeeeeaaaaeeeeaaaa .nil) 0xeeeeccccaaaa0000 .nil) 0xeeeecccceeeecccc (.node (.node .nil 0xeeeee0e0eeeee0e0 .nil) 0xeeeeee00eeeeee00 .nil))) 0xeeeeeeee00000000 (.node (.node (.node (.node .nil 0xeeeeeeeeaaaaaaaa .nil) 0xeeeeeeeecccccccc (.node .nil 0xeeeeeeeee0e0e0e0 .nil)) 0xeeeeeeeeee00ee00 (.node (.node .nil 0xeeeeeeeeeeee0000 .nil) 0xeeeeeeeeeeeeeeee .nil)) 0xeeeeeeeeffffffff (.node (.node (.node .nil 0xeeeeffffeeeeffff .nil) 0xeeffeeffeeffeeff .nil) 0xefefefefefefefef (.node (.node .nil 0xf000000000000000 .nil) 0xf0000000f0000000 .nil)))) 0xf000a000f000a000 (.node (.node (.node (.node (.node .nil 0xf000c000f000c000 .nil) 0xf000f00000000000 (.node .nil 0xf000f000a000a000 .nil)) 0xf000f000c000c000 (.node (.node .nil 0xf000f000f0000000 .nil) 0xf000f000f000f000 .nil)) 0xf000f000ffffffff (.node (.node (.node .nil 0xf000fffff000ffff .nil) 0xf0a00000f0a00000 .nil) 0xf0a0f0a000000000 (.node (.node .nil 0xf0a0f0a0f0a0f0a0 .nil) 0xf0c00000f0c00000 .nil))) 0xf0c0f0c000000000 (.node (.node (.node (.node .nil 0xf0c0f0c0f0c0f0c0 .nil) 0xf0f0000000000000 (.node .nil 0xf0f00000a0a00000 .nil)) 0xf0f00000c0c00000 (.node (.node .nil 0xf0f00000f0000000 .nil) 0xf0f00000f0f00000 .nil)) 0xf0f00000ffffffff (.node (.node (.node .nil 0xf0f0a0a000000000 .nil) 0xf0f0a0a0f0f0a0a0 .nil) 0xf0f0c0c000000000 (.node (.node .nil 0xf0f0c0c0f0f0c0c0 .nil) 0xf0f0f00000000000 .nil)))))))) 0xf0f0f000f0f0f000 (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 0xf0f0f0f000000000 .nil) 0xf0f0f0f0a0a0a0a0 (.node .nil 0xf0f0f0f0c0c0c0c0 .nil)) 0xf0f0f0f0f000f000 (.node (.node .nil 0xf0f0f0f0f0f00000 .nil) 0xf0f0f0f0f0f0f0f0 .nil)) 0xf0f0f0f0ffffffff (.node (.node (.node .nil 0xf0f0ffff0000ffff .nil) 0xf0f0fffff0f0ffff (.node .nil 0xf0ff00fff0ff00ff .nil)) 0xf0fff0ff00ff00ff (.node (.node .nil 0xf0fff0fff0fff0ff .nil) 0xf333f333f333f333 .nil))) 0xf3f33333f3f33333 (.node (.node (.node (.node .nil 0xf3f3f3f333333333 .nil) 0xf3f3f3f3f3f3f3f3 (.node .nil 0xf555f555f555f555 .nil)) 0xf5f55555f5f55555 (.node (.node .nil 0xf5f5f5f555555555 .nil) 0xf5f5f5f5f5f5f5f5 .nil)) 0xf888f888f888f888 (.node (.node (.node .nil 0xf8f88888f8f88888 .nil) 0xf8f8f8f888888888 .nil) 0xf8f8f8f8f8f8f8f8 (.node (.node .nil 0xfa000000fa000000 .nil) 0xfa00fa0000000000 .nil)))) 0xfa00fa00fa00fa00 (.node (.node (.node (.node (.node .nil 0xfaaaf000faaaf000 .nil) 0xfaaafaaaf000f000 (.node .nil 0xfaaafaaafaaafaaa .nil)) 0xfac8fac8fac8fac8 (.node (.node .nil 0xfaf0aa00faf0aa00 .nil) 0xfaf0faf0aa00aa00 .nil)) 0xfaf0faf0faf0faf0 (.node (.node (.node .nil 0xfafa000000000000 .nil) 0xfafa0000fafa0000 .nil) 0xfafaaaaaf0f00000 (.node (.node .nil 0xfafaaaaafafaaaaa .nil) 0xfafac8c8fafac8c8 .nil))) 0xfafaf0f0aaaa0000 (.node (.node (.node (.node .nil 0xfafaf0f0fafaf0f0 .nil) 0xfafafa00fafafa00 (.node .nil 0xfafafafa00000000 .nil)) 0xfafafafaaaaaaaaa (.node (.node .nil 0xfafafafac8c8c8c8 .nil) 0xfafafafaf0f0f0f0 .nil)) 0xfafafafafa00fa00 (.node (.node (.node .nil 0xfafafafafafa0000 .nil) 0xfafafafafafafafa .nil) 0xfafafafaffffffff (.node (.node .nil 0xfafafffffafaffff .nil) 0xfafffafffafffaff .nil))))) 0xfbfbfbfbfbfbfbfb (.node (.node (.node (.node (.node (.node .nil 0xfc000000fc000000 .nil) 0xfc00fc0000000000 (.node .nil 0xfc00fc00fc00fc00 .nil)) 0xfca8fca8fca8fca8 (.node (.node .nil 0xfcccf000fcccf000 .nil) 0xfcccfcccf000f000 .nil)) 0xfcccfcccfcccfccc (.node (.node (.node .nil 0xfcf0cc00fcf0cc00 .nil) 0xfcf0fcf0cc00cc00 .nil) 0xfcf0fcf0fcf0fcf0 (.node (.node .nil 0xfcfc000000000000 .nil) 0xfcfc0000fcfc0000 .nil))) 0xfcfca8a8fcfca8a8 (.node (.node (.node (.node .nil 0xfcfcccccf0f00000 .nil) 0xfcfcccccfcfccccc (.node .nil 0xfcfcf0f0cccc0000 .nil)) 0xfcfcf0f0fcfcf0f0 (.node (.node .nil 0xfcfcfc00fcfcfc00 .nil) 0xfcfcfcfc00000000 .nil)) 0xfcfcfcfca8a8a8a8 (.node (.node (.node .nil 0xfcfcfcfccccccccc .nil) 0xfcfcfcfcf0f0f0f0 .nil) 0xfcfcfcfcfc00fc00 (.node (.node .nil 0xfcfcfcfcfcfc0000 .nil) 0xfcfcfcfcfcfcfcfc .nil)))) 0xfcfcfcfcffffffff (.node (.node (.node (.node (.node .nil 0xfcfcfffffcfcffff .nil) 0xfcfffcfffcfffcff (.node .nil 0xfdfdfdfdfdfdfdfd .nil)) 0xfeeefeeefeeefeee (.node (.node .nil 0xfefafefafefafefa .nil) 0xfefcfefcfefcfefc .nil)) 0xfefeeeeefefeeeee (.node (.node (.node .nil 0xfefefafafefefafa .nil) 0xfefefcfcfefefcfc .nil) 0xfefefefeeeeeeeee (.node (.node .nil 0xfefefefefafafafa .nil) 0xfefefefefcfcfcfc .nil))) 0xfefefefefefefefe (.node (.node (.node (.node .nil 0xff00000000000000 .nil) 0xff000000aa000000 (.node .nil 0xff000000cc000000 .nil)) 0xff000000f0000000 (.node (.node .nil 0xff000000ff000000 .nil) 0xff000000ffffffff .nil)) 0xff00aa0000000000 (.node (.node (.node .nil 0xff00aa00ff00aa00 .nil) 0xff00cc0000000000 .nil) 0xff00cc00ff00cc00 (.node (.node .nil 0xff00f00000000000 .nil) 0xff00f000ff00f000 .nil)))))) 0xff00ff0000000000 (.node (.node (.node (.node (.node (.node (.node .nil 0xff00ff00aa00aa00 .nil) 0xff00ff00cc00cc00 (.node .nil 0xff00ff00f000f000 .nil)) 0xff00ff00ff000000 (.node (.node .nil 0xff00ff00ff00ff00 .nil) 0xff00ff00ffffffff .nil)) 0xff00ffff0000ffff (.node (.node (.node .nil 0xff00ffffff00ffff .nil) 0xff0f0f0fff0f0f0f .nil) 0xff0fff0f0f0f0f0f (.node (.node .nil 0xff0fff0fff0fff0f .nil) 0xff333333ff333333 .nil))) 0xff33ff3333333333 (.node (.node (.node (.node .nil 0xff33ff33ff33ff33 .nil) 0xff555555ff555555 (.node .nil 0xff55ff5555555555 .nil)) 0xff55ff55ff55ff55 (.node (.node .nil 0xff888888ff888888 .nil) 0xff88ff8888888888 .nil)) 0xff88ff88ff88ff88 (.node (.node (.node .nil 0xffa0a0a0ffa0a0a0 .nil) 0xffa0ffa0a0a0a0a0 .nil) 0xffa0ffa0ffa0ffa0 (.node (.node .nil 0xffaa000000000000 .nil) 0xffaa0000ffaa0000 .nil)))) 0xffaaaaaaff000000 (.node (.node (.node (.node (.node .nil 0xffaaaaaaffaaaaaa .nil) 0xffaacc88ffaacc88 (.node .nil 0xffaaf0a0ffaaf0a0 .nil)) 0xffaaff00aaaa0000 (.node (.node .nil 0xffaaff00ffaaff00 .nil) 0xffaaffaa00000000 .nil)) 0xffaaffaaaaaaaaaa (.node (.node (.node .nil 0xffaaffaacc88cc88 .nil) 0xffaaffaaf0a0f0a0 .nil) 0xffaaffaaff00ff00 (.node (.node .nil 0xffaaffaaffaa0000 .nil) 0xffaaffaaffaaffaa .nil))) 0xffaaffaaffffffff (.node (.node (.node (.node .nil 0xffaaffffffaaffff .nil) 0xffafffafffafffaf (.node .nil 0xffbbffbbffbbffbb .nil)) 0xffc0c0c0ffc0c0c0 (.node (.node .nil 0xffc0ffc0c0c0c0c0 .nil) 0xffc0ffc0ffc0ffc0 .nil)) 0xffcc000000000000 (.node (.node (.node .nil 0xffcc0000ffcc0000 .nil) 0xffccaa88ffccaa88 .nil) 0xffccccccff000000 (.node (.node .nil 0xffccccccffcccccc .nil) 0xffccf0c0ffccf0c0 .nil))))) 0xffccff00cccc0000 (.node (.node (.node (.node (.node (.node .nil 0xffccff00ffccff00 .nil) 0xffccffcc00000000 (.node .nil 0xffccffccaa88aa88 .nil)) 0xffccffcccccccccc (.node (.node .nil 0xffccffccf0c0f0c0 .nil) 0xffccffccff00ff00 .nil)) 0xffccffccffcc0000 (.node (.node (.node .nil 0xffccffccffccffcc .nil) 0xffccffccffffffff .nil) 0xffccffffffccffff (.node (.node .nil 0xffcfffcfffcfffcf .nil) 0xffddffddffddffdd .nil))) 0xffeaffeaffeaffea (.node (.node (.node (.node .nil 0xffecffecffecffec .nil) 0xffeeeeeeffeeeeee (.node .nil 0xffeeffaaffeeffaa .nil)) 0xffeeffccffeeffcc (.node (.node .nil 0xffeeffeeeeeeeeee .nil) 0xffeeffeeffaaffaa .nil)) 0xffeeffeeffccffcc (.node (.node (.node .nil 0xffeeffeeffeeffee .nil) 0xfff0000000000000 .nil) 0xfff00000fff00000 (.node (.node .nil 0xfff0aaa0fff0aaa0 .nil) 0xfff0ccc0fff0ccc0 .nil)))) 0xfff0f0f0ff000000 (.node (.node (.node (.node (.node .nil 0xfff0f0f0fff0f0f0 .nil) 0xfff0ff00f0f00000 (.node .nil 0xfff0ff00fff0ff00 .nil)) 0xfff0fff000000000 (.node (.node .nil 0xfff0fff0aaa0aaa0 .nil) 0xfff0fff0ccc0ccc0 .nil)) 0xfff0fff0f0f0f0f0 (.node (.node (.node .nil 0xfff0fff0ff00ff00 .nil) 0xfff0fff0fff00000 .nil) 0xfff0fff0fff0fff0 (.node (.node .nil 0xfff0fff0ffffffff .nil) 0xfff0fffffff0ffff .nil))) 0xfff3fff3fff3fff3 (.node (.node (.node (.node .nil 0xfff5fff5fff5fff5 .nil) 0xfff8fff8fff8fff8 (.node .nil 0xfffafafafffafafa .nil)) 0xfffaffaafffaffaa (.node (.node .nil 0xfffafff0fffafff0 .nil) 0xfffafffafafafafa .nil)) 0xfffafffaffaaffaa (.node (.node (.node .nil 0xfffafffafff0fff0 .nil) 0xfffafffafffafffa .nil) 0xfffcfcfcfffcfcfc (.node (.node .nil 0xfffcffccfffcffcc .nil) 0xfffcfff0fffcfff0 .nil))))))) 0xfffcfffcfcfcfcfc (.node (.node (.node (.node (.node (.node (.node (.node .nil 0xfffcfffcffccffcc .nil) 0xfffcfffcfff0fff0 (.node .nil 0xfffcfffcfffcfffc .nil)) 0xfffefffefffefffe (.node (.node .nil 0xffff000000000000 .nil) 0xffff0000aaaa0000 .nil)) 0xffff0000cccc0000 (.node (.node (.node .nil 0xffff0000f0f00000 .nil) 0xffff0000ff000000 .nil) 0xffff0000ffff0000 (.node (.node .nil 0xffff0000ffffffff .nil) 0xffff00ff00ff00ff .nil))) 0xffff00ffffff00ff (.node (.node (.node (.node .nil 0xffff0f0f0f0f0f0f .nil) 0xffff0f0fffff0f0f (.node .nil 0xffff333333333333 .nil)) 0xffff3333ffff3333 (.node (.node .nil 0xffff555555555555 .nil) 0xffff5555ffff5555 .nil)) 0xffff888888888888 (.node (.node (.node .nil 0xffff8888ffff8888 .nil) 0xffffa0a0a0a0a0a0 .nil) 0xffffa0a0ffffa0a0 (.node (.node .nil 0xffffaa00aa00aa00 .nil) 0xffffaa00ffffaa00 .nil)))) 0xffffaaaa00000000 (.node (.node (.node (.node (.node .nil 0xffffaaaaaaaaaaaa .nil) 0xffffaaaacccc8888 (.node .nil 0xffffaaaaf0f0a0a0 .nil)) 0xffffaaaaff00aa00 (.node (.node .nil 0xffffaaaaffff0000 .nil) 0xffffaaaaffffaaaa .nil)) 0xffffaaaaffffffff (.node (.node (.node .nil 0xffffaaffffffaaff .nil) 0xffffafafffffafaf .nil) 0xffffbbbbffffbbbb (.node (.node .nil 0xffffc0c0c0c0c0c0 .nil) 0xffffc0c0ffffc0c0 .nil))) 0xffffcc00cc00cc00 (.node (.node (.node (.node .nil 0xffffcc00ffffcc00 .nil) 0xffffcccc00000000 (.node .nil 0xffffccccaaaa8888 .nil)) 0xffffcccccccccccc (.node (.node .nil 0xffffccccf0f0c0c0 .nil) 0xffffccccff00cc00 .nil)) 0xffffccccffff0000 (.node (.node (.node .nil 0xffffccccffffcccc .nil) 0xffffccccffffffff .nil) 0xffffccffffffccff (.node (.node .nil 0xffffcfcfffffcfcf .nil) 0xffffddddffffdddd .nil))))) 0xffffeaeaffffeaea (.node (.node (.node (.node (.node (.node .nil 0xffffececffffecec .nil) 0xffffeeaaffffeeaa (.node .nil 0xffffeeccffffeecc .nil)) 0xffffeeeeeeeeeeee (.node (.node .nil 0xffffeeeeffffaaaa .nil) 0xffffeeeeffffcccc .nil)) 0xffffeeeeffffeeee (.node (.node (.node .nil 0xfffff000f000f000 .nil) 0xfffff000fffff000 .nil) 0xfffff0f000000000 (.node (.node .nil 0xfffff0f0aaaaa0a0 .nil) 0xfffff0f0ccccc0c0 .nil))) 0xfffff0f0f0f0f0f0 (.node (.node (.node (.node .nil 0xfffff0f0ff00f000 .nil) 0xfffff0f0ffff0000 (.node .nil 0xfffff0f0fffff0f0 .nil)) 0xfffff0f0ffffffff (.node (.node .nil 0xfffff0fffffff0ff .nil) 0xfffff3f3fffff3f3 .nil)) 0xfffff5f5fffff5f5 (.node (.node (.node .nil 0xfffff8f8fffff8f8 .nil) 0xfffffaaafffffaaa .nil) 0xfffffaf0fffffaf0 (.node (.node .nil 0xfffffafafafafafa .nil) 0xfffffafaffffaaaa .nil)))) 0xfffffafafffff0f0 (.node (.node (.node (.node (.node .nil 0xfffffafafffffafa .nil) 0xfffffcccfffffccc (.node .nil 0xfffffcf0fffffcf0 .nil)) 0xfffffcfcfcfcfcfc (.node (.node .nil 0xfffffcfcffffcccc .nil) 0xfffffcfcfffff0f0 .nil)) 0xfffffcfcfffffcfc (.node (.node (.node .nil 0xfffffefefffffefe .nil) 0xffffff0000000000 .nil) 0xffffff00aaaaaa00 (.node (.node .nil 0xffffff00cccccc00 .nil) 0xffffff00f0f0f000 .nil))) 0xffffff00ff00ff00 (.node (.node (.node (.node .nil 0xffffff00ffff0000 .nil) 0xffffff00ffffff00 (.node .nil 0xffffff00ffffffff .nil)) 0xffffff0fffffff0f (.node (.node .nil 0xffffff33ffffff33 .nil) 0xffffff55ffffff55 .nil)) 0xffffff88ffffff88 (.node (.node (.node .nil 0xffffffa0ffffffa0 .nil) 0xffffffaaffaaffaa .nil) 0xffffffaaffffaaaa (.node (.node .nil 0xffffffaaffffff00 .nil) 0xffffffaaffffffaa .nil)))))) 0xffffffc0ffffffc0 (.node (.node (.node (.node (.node (.node (.node .nil 0xffffffccffccffcc .nil) 0xffffffccffffcccc (.node .nil 0xffffffccffffff00 .nil)) 0xffffffccffffffcc (.node (.node .nil 0xffffffeeffffffee .nil) 0xfffffff0fff0fff0 .nil)) 0xfffffff0fffff0f0 (.node (.node (.node .nil 0xfffffff0ffffff00 .nil) 0xfffffff0fffffff0 .nil) 0xfffffffafffffffa (.node (.node .nil 0xfffffffcfffffffc .nil) 0xffffffff00000000 .nil))) 0xffffffff0000ffff (.node (.node (.node (.node .nil 0xffffffff00ff00ff .nil) 0xffffffff0f0f0f0f (.node .nil 0xffffffff33333333 .nil)) 0xffffffff55555555 (.node (.node .nil 0xffffffff88888888 .nil) 0xffffffffa0a0a0a0 .nil)) 0xffffffffaa00aa00 (.node (.node (.node .nil 0xffffffffaaaa0000 .nil) 0xffffffffaaaaaaaa .nil) 0xffffffffaaaaffff (.node (.node .nil 0xffffffffaaffaaff .nil) 0xffffffffafafafaf .nil)))) 0xffffffffbbbbbbbb (.node (.node (.node (.node (.node .nil 0xffffffffc0c0c0c0 .nil) 0xffffffffcc00cc00 (.node .nil 0xffffffffcccc0000 .nil)) 0xffffffffcccccccc (.node (.node .nil 0xffffffffccccffff .nil) 0xffffffffccffccff .nil)) 0xffffffffcfcfcfcf (.node (.node (.node .nil 0xffffffffdddddddd .nil) 0xffffffffeaeaeaea .nil) 0xffffffffecececec (.node (.node .nil 0xffffffffeeaaeeaa .nil) 0xffffffffeecceecc .nil))) 0xffffffffeeeeaaaa (.node (.node (.node (.node .nil 0xffffffffeeeecccc .nil) 0xffffffffeeeeeeee (.node .nil 0xfffffffff000f000 .nil)) 0xfffffffff0f00000 (.node (.node .nil 0xfffffffff0f0f0f0 .nil) 0xfffffffff0f0ffff .nil)) 0xfffffffff0fff0ff (.node (.node (.node .nil 0xfffffffff3f3f3f3 .nil) 0xfffffffff5f5f5f5 .nil) 0xfffffffff8f8f8f8 (.node (.node .nil 0xfffffffffaaafaaa .nil) 0xfffffffffaf0faf0 .nil))))) 0xfffffffffafaaaaa (.node (.node (.node (.node (.node (.node .nil 0xfffffffffafaf0f0 .nil) 0xfffffffffafafafa (.node .nil 0xfffffffffcccfccc .nil)) 0xfffffffffcf0fcf0 (.node (.node .nil 0xfffffffffcfccccc .nil) 0xfffffffffcfcf0f0 .nil)) 0xfffffffffcfcfcfc (.node (.node (.node .nil 0xfffffffffefefefe .nil) 0xffffffffff000000 .nil) 0xffffffffff00ff00 (.node (.node .nil 0xffffffffff00ffff .nil) 0xffffffffff0fff0f .nil))) 0xffffffffff33ff33 (.node (.node (.node (.node .nil 0xffffffffff55ff55 .nil) 0xffffffffff88ff88 (.node .nil 0xffffffffffa0ffa0 .nil)) 0xffffffffffaaaaaa (.node (.node .nil 0xffffffffffaaff00 .nil) 0xffffffffffaaffaa .nil)) 0xffffffffffc0ffc0 (.node (.node (.node .nil 0xffffffffffcccccc .nil) 0xffffffffffccff00 .nil) 0xffffffffffccffcc (.node (.node .nil 0xffffffffffeeffee .nil) 0xfffffffffff0f0f0 .nil)))) 0xfffffffffff0ff00 (.node (.node (.node (.node (.node .nil 0xfffffffffff0fff0 .nil) 0xfffffffffffafffa (.node .nil 0xfffffffffffcfffc .nil)) 0xffffffffffff0000 (.node (.node .nil 0xffffffffffff00ff .nil) 0xffffffffffff0f0f .nil)) 0xffffffffffff3333 (.node (.node (.node .nil 0xffffffffffff5555 .nil) 0xffffffffffff8888 .nil) 0xffffffffffffa0a0 (.node (.node .nil 0xffffffffffffaa00 .nil) 0xffffffffffffaaaa .nil))) 0xffffffffffffc0c0 (.node (.node (.node (.node .nil 0xffffffffffffcc00 .nil) 0xffffffffffffcccc (.node .nil 0xffffffffffffeeee .nil)) 0xfffffffffffff000 (.node (.node .nil 0xfffffffffffff0f0 .nil) 0xfffffffffffffafa .nil)) 0xfffffffffffffcfc (.node (.node (.node .nil 0xffffffffffffff00 .nil) 0xffffffffffffffaa .nil) 0xffffffffffffffcc (.node (.node .nil 0xfffffffffffffff0 .nil) 0xffffffffffffffff .nil)))))))))
set_option maxRecDepth 10000 in
theorem tree2_words : tree2.words = two := by decide +kernel
theorem tree2_sound {w : Word} (h : tree2.has w = true) : w ∈ two := by rw [← tree2_words]; exact tree2.sound h

def shape : Nat → Word → Bool
  | 0,w => base.contains w
  | 1,w => one.contains w
  | 2,w => tree2.has w
  | 3,w => ok3 w
  | _+4,_ => true

def charge (S : Finset Word) (q : Requests) : Prop :=
  ∃ t ∈ q, ∀ w ∈ t, w ∈ S

def fits (q : Requests) (t : Trace) : Bool :=
  (decide (9 < t.toFinset.card)) || q.any (fun r => r.all (fun w => t.contains w))
def unaryOK (d : Nat) (a z : Word) (added : Trace) : Bool :=
  let q := needed (d+1) z
  if q == [[]] then true else (needed d a).all (fun t => fits q (added++t))
def binaryOK (d : Nat) (a b z : Word) : Bool :=
  let q := needed (d+1) z
  if q == [[]] then true else
    (needed d a).all (fun t => (needed d b).all (fun u => fits q (z::(t++u))))
def U (d : Nat) (a : Word) : Bool :=
  shape (d+1) a && unaryOK d a a [] &&
  shape (d+1) (~~~a) && unaryOK d a (~~~a) [~~~a]
def B (d : Nat) (a b : Word) : Bool :=
  shape (d+1) (a &&& b) && binaryOK d a b (a &&& b) &&
  shape (d+1) (a ||| b) && binaryOK d a b (a ||| b)
def rowCheck (d : Nat) (a : Word) : Bool :=
  U d a && (bank d).all (fun b => B d a b)

section FiniteChecks
set_option Elab.async false
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem tiny0 : base.all (rowCheck 0)=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem tiny1 : one.all (rowCheck 1)=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem finalHi : hiFactors.all (fun a => hiFactors.all (fun b => binaryOK 3 a b (a &&& b)))=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem finalLo : loFactors.all (fun a => loFactors.all (fun b => binaryOK 3 a b (a ||| b)))=true := by decide +kernel
def chunk0 : List Word := [0x0,0xffff,0xff00ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk0OK : chunk0.all (rowCheck 2)=true := by decide +kernel
def chunk3 : List Word := [0xf0f0f0f,0x33333333,0x55555555]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk3OK : chunk3.all (rowCheck 2)=true := by decide +kernel
def chunk6 : List Word := [0x88888888,0xa0a0a0a0,0xaa00aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk6OK : chunk6.all (rowCheck 2)=true := by decide +kernel
def chunk9 : List Word := [0xaaaa0000,0xaaaaaaaa,0xc0c0c0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk9OK : chunk9.all (rowCheck 2)=true := by decide +kernel
def chunk12 : List Word := [0xcc00cc00,0xcccc0000,0xcccccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk12OK : chunk12.all (rowCheck 2)=true := by decide +kernel
def chunk15 : List Word := [0xeeeeeeee,0xf000f000,0xf0f00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk15OK : chunk15.all (rowCheck 2)=true := by decide +kernel
def chunk18 : List Word := [0xf0f0f0f0,0xfafafafa,0xfcfcfcfc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk18OK : chunk18.all (rowCheck 2)=true := by decide +kernel
def chunk21 : List Word := [0xff000000,0xff00ff00,0xffaaffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk21OK : chunk21.all (rowCheck 2)=true := by decide +kernel
def chunk24 : List Word := [0xffccffcc,0xfff0fff0,0xffff0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk24OK : chunk24.all (rowCheck 2)=true := by decide +kernel
def chunk27 : List Word := [0xffffaaaa,0xffffcccc,0xfffff0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk27OK : chunk27.all (rowCheck 2)=true := by decide +kernel
def group0 := chunk0 ++ chunk3 ++ chunk6 ++ chunk9 ++ chunk12 ++ chunk15 ++ chunk18 ++ chunk21 ++ chunk24 ++ chunk27
theorem group0OK : group0.all (rowCheck 2)=true := by
  simp only [group0,List.all_append,chunk0OK,chunk3OK,chunk6OK,chunk9OK,chunk12OK,chunk15OK,chunk18OK,chunk21OK,chunk24OK,chunk27OK,Bool.and_self]
def chunk30 : List Word := [0xffffff00,0xffffffff,0xff000000ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk30OK : chunk30.all (rowCheck 2)=true := by decide +kernel
def chunk33 : List Word := [0xf0f00000f0f,0x333300003333,0x555500005555]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk33OK : chunk33.all (rowCheck 2)=true := by decide +kernel
def chunk36 : List Word := [0x888800008888,0xa0a00000a0a0,0xaa000000aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk36OK : chunk36.all (rowCheck 2)=true := by decide +kernel
def chunk39 : List Word := [0xaaaa00000000,0xaaaa0000aaaa,0xc0c00000c0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk39OK : chunk39.all (rowCheck 2)=true := by decide +kernel
def chunk42 : List Word := [0xcc000000cc00,0xcccc00000000,0xcccc0000cccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk42OK : chunk42.all (rowCheck 2)=true := by decide +kernel
def chunk45 : List Word := [0xeeee0000eeee,0xf0000000f000,0xf0f000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk45OK : chunk45.all (rowCheck 2)=true := by decide +kernel
def chunk48 : List Word := [0xf0f00000f0f0,0xfafa0000fafa,0xfcfc0000fcfc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk48OK : chunk48.all (rowCheck 2)=true := by decide +kernel
def chunk51 : List Word := [0xff0000000000,0xff000000ff00,0xffaa0000ffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk51OK : chunk51.all (rowCheck 2)=true := by decide +kernel
def chunk54 : List Word := [0xffcc0000ffcc,0xfff00000fff0,0xffff00000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk54OK : chunk54.all (rowCheck 2)=true := by decide +kernel
def chunk57 : List Word := [0xffff0000aaaa,0xffff0000cccc,0xffff0000f0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk57OK : chunk57.all (rowCheck 2)=true := by decide +kernel
def group30 := chunk30 ++ chunk33 ++ chunk36 ++ chunk39 ++ chunk42 ++ chunk45 ++ chunk48 ++ chunk51 ++ chunk54 ++ chunk57
theorem group30OK : group30.all (rowCheck 2)=true := by
  simp only [group30,List.all_append,chunk30OK,chunk33OK,chunk36OK,chunk39OK,chunk42OK,chunk45OK,chunk48OK,chunk51OK,chunk54OK,chunk57OK,Bool.and_self]
def chunk60 : List Word := [0xffff0000ff00,0xffff0000ffff,0xffffffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk60OK : chunk60.all (rowCheck 2)=true := by decide +kernel
def chunk63 : List Word := [0xf000f000f000f,0x33003300330033,0x55005500550055]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk63OK : chunk63.all (rowCheck 2)=true := by decide +kernel
def chunk66 : List Word := [0x88008800880088,0xa000a000a000a0,0xaa000000aa0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk66OK : chunk66.all (rowCheck 2)=true := by decide +kernel
def chunk69 : List Word := [0xaa00aa00000000,0xaa00aa00aa00aa,0xc000c000c000c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk69OK : chunk69.all (rowCheck 2)=true := by decide +kernel
def chunk72 : List Word := [0xcc000000cc0000,0xcc00cc00000000,0xcc00cc00cc00cc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk72OK : chunk72.all (rowCheck 2)=true := by decide +kernel
def chunk75 : List Word := [0xee00ee00ee00ee,0xf0000000f00000,0xf000f000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk75OK : chunk75.all (rowCheck 2)=true := by decide +kernel
def chunk78 : List Word := [0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk78OK : chunk78.all (rowCheck 2)=true := by decide +kernel
def chunk81 : List Word := [0xff000000000000,0xff000000ff0000,0xff00aa00ff00aa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk81OK : chunk81.all (rowCheck 2)=true := by decide +kernel
def chunk84 : List Word := [0xff00cc00ff00cc,0xff00f000ff00f0,0xff00ff00000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk84OK : chunk84.all (rowCheck 2)=true := by decide +kernel
def chunk87 : List Word := [0xff00ff00aa00aa,0xff00ff00cc00cc,0xff00ff00f000f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk87OK : chunk87.all (rowCheck 2)=true := by decide +kernel
def group60 := chunk60 ++ chunk63 ++ chunk66 ++ chunk69 ++ chunk72 ++ chunk75 ++ chunk78 ++ chunk81 ++ chunk84 ++ chunk87
theorem group60OK : group60.all (rowCheck 2)=true := by
  simp only [group60,List.all_append,chunk60OK,chunk63OK,chunk66OK,chunk69OK,chunk72OK,chunk75OK,chunk78OK,chunk81OK,chunk84OK,chunk87OK,Bool.and_self]
def chunk90 : List Word := [0xff00ff00ff0000,0xff00ff00ff00ff,0xff00ffffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk90OK : chunk90.all (rowCheck 2)=true := by decide +kernel
def chunk93 : List Word := [0xffffff00ffffff,0x303030303030303,0x505050505050505]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk93OK : chunk93.all (rowCheck 2)=true := by decide +kernel
def chunk96 : List Word := [0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk96OK : chunk96.all (rowCheck 2)=true := by decide +kernel
def chunk99 : List Word := [0xa0a0a0a00000000,0xa0a0a0a0a0a0a0a,0xc000c000c000c00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk99OK : chunk99.all (rowCheck 2)=true := by decide +kernel
def chunk102 : List Word := [0xc0c00000c0c0000,0xc0c0c0c00000000,0xc0c0c0c0c0c0c0c]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk102OK : chunk102.all (rowCheck 2)=true := by decide +kernel
def chunk105 : List Word := [0xe0e0e0e0e0e0e0e,0xf0000000f000000,0xf000f0000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk105OK : chunk105.all (rowCheck 2)=true := by decide +kernel
def chunk108 : List Word := [0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk108OK : chunk108.all (rowCheck 2)=true := by decide +kernel
def chunk111 : List Word := [0xf0f000000000000,0xf0f00000f0f0000,0xf0f0a0a0f0f0a0a]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk111OK : chunk111.all (rowCheck 2)=true := by decide +kernel
def chunk114 : List Word := [0xf0f0c0c0f0f0c0c,0xf0f0f000f0f0f00,0xf0f0f0f00000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk114OK : chunk114.all (rowCheck 2)=true := by decide +kernel
def chunk117 : List Word := [0xf0f0f0f0a0a0a0a,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f000f00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk117OK : chunk117.all (rowCheck 2)=true := by decide +kernel
def group90 := chunk90 ++ chunk93 ++ chunk96 ++ chunk99 ++ chunk102 ++ chunk105 ++ chunk108 ++ chunk111 ++ chunk114 ++ chunk117
theorem group90OK : group90.all (rowCheck 2)=true := by
  simp only [group90,List.all_append,chunk90OK,chunk93OK,chunk96OK,chunk99OK,chunk102OK,chunk105OK,chunk108OK,chunk111OK,chunk114OK,chunk117OK,Bool.and_self]
def chunk120 : List Word := [0xf0f0f0f0f0f0000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk120OK : chunk120.all (rowCheck 2)=true := by decide +kernel
def chunk123 : List Word := [0xf0fffff0f0fffff,0xfff0fff0fff0fff,0x1111111111111111]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk123OK : chunk123.all (rowCheck 2)=true := by decide +kernel
def chunk126 : List Word := [0x2020202020202020,0x2200220022002200,0x2222000022220000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk126OK : chunk126.all (rowCheck 2)=true := by decide +kernel
def chunk129 : List Word := [0x2222222200000000,0x2222222222222222,0x3000300030003000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk129OK : chunk129.all (rowCheck 2)=true := by decide +kernel
def chunk132 : List Word := [0x3030000030300000,0x3030303000000000,0x3030303030303030]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk132OK : chunk132.all (rowCheck 2)=true := by decide +kernel
def chunk135 : List Word := [0x3232323232323232,0x3300000033000000,0x3300330000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk135OK : chunk135.all (rowCheck 2)=true := by decide +kernel
def chunk138 : List Word := [0x3300330033003300,0x3322332233223322,0x3330333033303330]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk138OK : chunk138.all (rowCheck 2)=true := by decide +kernel
def chunk141 : List Word := [0x3333000000000000,0x3333000033330000,0x3333222233332222]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk141OK : chunk141.all (rowCheck 2)=true := by decide +kernel
def chunk144 : List Word := [0x3333303033333030,0x3333330033333300,0x3333333300000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk144OK : chunk144.all (rowCheck 2)=true := by decide +kernel
def chunk147 : List Word := [0x3333333322222222,0x3333333330303030,0x3333333333003300]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk147OK : chunk147.all (rowCheck 2)=true := by decide +kernel
def group120 := chunk120 ++ chunk123 ++ chunk126 ++ chunk129 ++ chunk132 ++ chunk135 ++ chunk138 ++ chunk141 ++ chunk144 ++ chunk147
theorem group120OK : group120.all (rowCheck 2)=true := by
  simp only [group120,List.all_append,chunk120OK,chunk123OK,chunk126OK,chunk129OK,chunk132OK,chunk135OK,chunk138OK,chunk141OK,chunk144OK,chunk147OK,Bool.and_self]
def chunk150 : List Word := [0x3333333333330000,0x3333333333333333,0x33333333ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk150OK : chunk150.all (rowCheck 2)=true := by decide +kernel
def chunk153 : List Word := [0x3333ffff3333ffff,0x33ff33ff33ff33ff,0x3f3f3f3f3f3f3f3f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk153OK : chunk153.all (rowCheck 2)=true := by decide +kernel
def chunk156 : List Word := [0x4040404040404040,0x4400440044004400,0x4444000044440000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk156OK : chunk156.all (rowCheck 2)=true := by decide +kernel
def chunk159 : List Word := [0x4444444400000000,0x4444444444444444,0x5000500050005000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk159OK : chunk159.all (rowCheck 2)=true := by decide +kernel
def chunk162 : List Word := [0x5050000050500000,0x5050505000000000,0x5050505050505050]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk162OK : chunk162.all (rowCheck 2)=true := by decide +kernel
def chunk165 : List Word := [0x5454545454545454,0x5500000055000000,0x5500550000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk165OK : chunk165.all (rowCheck 2)=true := by decide +kernel
def chunk168 : List Word := [0x5500550055005500,0x5544554455445544,0x5550555055505550]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk168OK : chunk168.all (rowCheck 2)=true := by decide +kernel
def chunk171 : List Word := [0x5555000000000000,0x5555000055550000,0x5555444455554444]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk171OK : chunk171.all (rowCheck 2)=true := by decide +kernel
def chunk174 : List Word := [0x5555505055555050,0x5555550055555500,0x5555555500000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk174OK : chunk174.all (rowCheck 2)=true := by decide +kernel
def chunk177 : List Word := [0x5555555544444444,0x5555555550505050,0x5555555555005500]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk177OK : chunk177.all (rowCheck 2)=true := by decide +kernel
def group150 := chunk150 ++ chunk153 ++ chunk156 ++ chunk159 ++ chunk162 ++ chunk165 ++ chunk168 ++ chunk171 ++ chunk174 ++ chunk177
theorem group150OK : group150.all (rowCheck 2)=true := by
  simp only [group150,List.all_append,chunk150OK,chunk153OK,chunk156OK,chunk159OK,chunk162OK,chunk165OK,chunk168OK,chunk171OK,chunk174OK,chunk177OK,Bool.and_self]
def chunk180 : List Word := [0x5555555555550000,0x5555555555555555,0x55555555ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk180OK : chunk180.all (rowCheck 2)=true := by decide +kernel
def chunk183 : List Word := [0x5555ffff5555ffff,0x55ff55ff55ff55ff,0x5f5f5f5f5f5f5f5f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk183OK : chunk183.all (rowCheck 2)=true := by decide +kernel
def chunk186 : List Word := [0x7777777777777777,0x8000800080008000,0x8080000080800000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk186OK : chunk186.all (rowCheck 2)=true := by decide +kernel
def chunk189 : List Word := [0x8080808000000000,0x8080808080808080,0x8800000088000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk189OK : chunk189.all (rowCheck 2)=true := by decide +kernel
def chunk192 : List Word := [0x8800880000000000,0x8800880088008800,0x8880888088808880]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk192OK : chunk192.all (rowCheck 2)=true := by decide +kernel
def chunk195 : List Word := [0x8888000000000000,0x8888000088880000,0x8888808088888080]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk195OK : chunk195.all (rowCheck 2)=true := by decide +kernel
def chunk198 : List Word := [0x8888880088888800,0x8888888800000000,0x8888888880808080]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk198OK : chunk198.all (rowCheck 2)=true := by decide +kernel
def chunk201 : List Word := [0x8888888888008800,0x8888888888880000,0x8888888888888888]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk201OK : chunk201.all (rowCheck 2)=true := by decide +kernel
def chunk204 : List Word := [0x88888888ffffffff,0x8888ffff8888ffff,0x88ff88ff88ff88ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk204OK : chunk204.all (rowCheck 2)=true := by decide +kernel
def chunk207 : List Word := [0x8f8f8f8f8f8f8f8f,0xa0000000a0000000,0xa000a00000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk207OK : chunk207.all (rowCheck 2)=true := by decide +kernel
def group180 := chunk180 ++ chunk183 ++ chunk186 ++ chunk189 ++ chunk192 ++ chunk195 ++ chunk198 ++ chunk201 ++ chunk204 ++ chunk207
theorem group180OK : group180.all (rowCheck 2)=true := by
  simp only [group180,List.all_append,chunk180OK,chunk183OK,chunk186OK,chunk189OK,chunk192OK,chunk195OK,chunk198OK,chunk201OK,chunk204OK,chunk207OK,Bool.and_self]
def chunk210 : List Word := [0xa000a000a000a000,0xa080a080a080a080,0xa0a0000000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk210OK : chunk210.all (rowCheck 2)=true := by decide +kernel
def chunk213 : List Word := [0xa0a00000a0a00000,0xa0a08080a0a08080,0xa0a0a000a0a0a000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk213OK : chunk213.all (rowCheck 2)=true := by decide +kernel
def chunk216 : List Word := [0xa0a0a0a000000000,0xa0a0a0a080808080,0xa0a0a0a0a000a000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk216OK : chunk216.all (rowCheck 2)=true := by decide +kernel
def chunk219 : List Word := [0xa0a0a0a0a0a00000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk219OK : chunk219.all (rowCheck 2)=true := by decide +kernel
def chunk222 : List Word := [0xa0a0ffffa0a0ffff,0xa0ffa0ffa0ffa0ff,0xa800a800a800a800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk222OK : chunk222.all (rowCheck 2)=true := by decide +kernel
def chunk225 : List Word := [0xa8a80000a8a80000,0xa8a8a8a800000000,0xa8a8a8a8a8a8a8a8]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk225OK : chunk225.all (rowCheck 2)=true := by decide +kernel
def chunk228 : List Word := [0xaa00000000000000,0xaa000000aa000000,0xaa008800aa008800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk228OK : chunk228.all (rowCheck 2)=true := by decide +kernel
def chunk231 : List Word := [0xaa00a000aa00a000,0xaa00aa0000000000,0xaa00aa0088008800]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk231OK : chunk231.all (rowCheck 2)=true := by decide +kernel
def chunk234 : List Word := [0xaa00aa00a000a000,0xaa00aa00aa000000,0xaa00aa00aa00aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk234OK : chunk234.all (rowCheck 2)=true := by decide +kernel
def chunk237 : List Word := [0xaa00aa00ffffffff,0xaa00ffffaa00ffff,0xaa880000aa880000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk237OK : chunk237.all (rowCheck 2)=true := by decide +kernel
def group210 := chunk210 ++ chunk213 ++ chunk216 ++ chunk219 ++ chunk222 ++ chunk225 ++ chunk228 ++ chunk231 ++ chunk234 ++ chunk237
theorem group210OK : group210.all (rowCheck 2)=true := by
  simp only [group210,List.all_append,chunk210OK,chunk213OK,chunk216OK,chunk219OK,chunk222OK,chunk225OK,chunk228OK,chunk231OK,chunk234OK,chunk237OK,Bool.and_self]
def chunk240 : List Word := [0xaa88aa8800000000,0xaa88aa88aa88aa88,0xaaa00000aaa00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk240OK : chunk240.all (rowCheck 2)=true := by decide +kernel
def chunk243 : List Word := [0xaaa0aaa000000000,0xaaa0aaa0aaa0aaa0,0xaaaa000000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk243OK : chunk243.all (rowCheck 2)=true := by decide +kernel
def chunk246 : List Word := [0xaaaa000088880000,0xaaaa0000a0a00000,0xaaaa0000aa000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk246OK : chunk246.all (rowCheck 2)=true := by decide +kernel
def chunk249 : List Word := [0xaaaa0000aaaa0000,0xaaaa0000ffffffff,0xaaaa888800000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk249OK : chunk249.all (rowCheck 2)=true := by decide +kernel
def chunk252 : List Word := [0xaaaa8888aaaa8888,0xaaaaa0a000000000,0xaaaaa0a0aaaaa0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk252OK : chunk252.all (rowCheck 2)=true := by decide +kernel
def chunk255 : List Word := [0xaaaaaa0000000000,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk255OK : chunk255.all (rowCheck 2)=true := by decide +kernel
def chunk258 : List Word := [0xaaaaaaaa88888888,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk258OK : chunk258.all (rowCheck 2)=true := by decide +kernel
def chunk261 : List Word := [0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk261OK : chunk261.all (rowCheck 2)=true := by decide +kernel
def chunk264 : List Word := [0xaaaaffff0000ffff,0xaaaaffffaaaaffff,0xaaff00ffaaff00ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk264OK : chunk264.all (rowCheck 2)=true := by decide +kernel
def chunk267 : List Word := [0xaaffaaff00ff00ff,0xaaffaaffaaffaaff,0xaf0faf0faf0faf0f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk267OK : chunk267.all (rowCheck 2)=true := by decide +kernel
def group240 := chunk240 ++ chunk243 ++ chunk246 ++ chunk249 ++ chunk252 ++ chunk255 ++ chunk258 ++ chunk261 ++ chunk264 ++ chunk267
theorem group240OK : group240.all (rowCheck 2)=true := by
  simp only [group240,List.all_append,chunk240OK,chunk243OK,chunk246OK,chunk249OK,chunk252OK,chunk255OK,chunk258OK,chunk261OK,chunk264OK,chunk267OK,Bool.and_self]
def chunk270 : List Word := [0xafaf0f0fafaf0f0f,0xafafafaf0f0f0f0f,0xafafafafafafafaf]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk270OK : chunk270.all (rowCheck 2)=true := by decide +kernel
def chunk273 : List Word := [0xb3b3b3b3b3b3b3b3,0xbb33bb33bb33bb33,0xbbbb3333bbbb3333]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk273OK : chunk273.all (rowCheck 2)=true := by decide +kernel
def chunk276 : List Word := [0xbbbbbbbb33333333,0xbbbbbbbbbbbbbbbb,0xc0000000c0000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk276OK : chunk276.all (rowCheck 2)=true := by decide +kernel
def chunk279 : List Word := [0xc000c00000000000,0xc000c000c000c000,0xc080c080c080c080]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk279OK : chunk279.all (rowCheck 2)=true := by decide +kernel
def chunk282 : List Word := [0xc0c0000000000000,0xc0c00000c0c00000,0xc0c08080c0c08080]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk282OK : chunk282.all (rowCheck 2)=true := by decide +kernel
def chunk285 : List Word := [0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0c0c080808080]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk285OK : chunk285.all (rowCheck 2)=true := by decide +kernel
def chunk288 : List Word := [0xc0c0c0c0c000c000,0xc0c0c0c0c0c00000,0xc0c0c0c0c0c0c0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk288OK : chunk288.all (rowCheck 2)=true := by decide +kernel
def chunk291 : List Word := [0xc0c0c0c0ffffffff,0xc0c0ffffc0c0ffff,0xc0ffc0ffc0ffc0ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk291OK : chunk291.all (rowCheck 2)=true := by decide +kernel
def chunk294 : List Word := [0xc800c800c800c800,0xc8c80000c8c80000,0xc8c8c8c800000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk294OK : chunk294.all (rowCheck 2)=true := by decide +kernel
def chunk297 : List Word := [0xc8c8c8c8c8c8c8c8,0xcc00000000000000,0xcc000000cc000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk297OK : chunk297.all (rowCheck 2)=true := by decide +kernel
def group270 := chunk270 ++ chunk273 ++ chunk276 ++ chunk279 ++ chunk282 ++ chunk285 ++ chunk288 ++ chunk291 ++ chunk294 ++ chunk297
theorem group270OK : group270.all (rowCheck 2)=true := by
  simp only [group270,List.all_append,chunk270OK,chunk273OK,chunk276OK,chunk279OK,chunk282OK,chunk285OK,chunk288OK,chunk291OK,chunk294OK,chunk297OK,Bool.and_self]
def chunk300 : List Word := [0xcc008800cc008800,0xcc00c000cc00c000,0xcc00cc0000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk300OK : chunk300.all (rowCheck 2)=true := by decide +kernel
def chunk303 : List Word := [0xcc00cc0088008800,0xcc00cc00c000c000,0xcc00cc00cc000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk303OK : chunk303.all (rowCheck 2)=true := by decide +kernel
def chunk306 : List Word := [0xcc00cc00cc00cc00,0xcc00cc00ffffffff,0xcc00ffffcc00ffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk306OK : chunk306.all (rowCheck 2)=true := by decide +kernel
def chunk309 : List Word := [0xcc880000cc880000,0xcc88cc8800000000,0xcc88cc88cc88cc88]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk309OK : chunk309.all (rowCheck 2)=true := by decide +kernel
def chunk312 : List Word := [0xccc00000ccc00000,0xccc0ccc000000000,0xccc0ccc0ccc0ccc0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk312OK : chunk312.all (rowCheck 2)=true := by decide +kernel
def chunk315 : List Word := [0xcccc000000000000,0xcccc000088880000,0xcccc0000c0c00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk315OK : chunk315.all (rowCheck 2)=true := by decide +kernel
def chunk318 : List Word := [0xcccc0000cc000000,0xcccc0000cccc0000,0xcccc0000ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk318OK : chunk318.all (rowCheck 2)=true := by decide +kernel
def chunk321 : List Word := [0xcccc888800000000,0xcccc8888cccc8888,0xccccc0c000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk321OK : chunk321.all (rowCheck 2)=true := by decide +kernel
def chunk324 : List Word := [0xccccc0c0ccccc0c0,0xcccccc0000000000,0xcccccc00cccccc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk324OK : chunk324.all (rowCheck 2)=true := by decide +kernel
def chunk327 : List Word := [0xcccccccc00000000,0xcccccccc88888888,0xccccccccc0c0c0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk327OK : chunk327.all (rowCheck 2)=true := by decide +kernel
def group300 := chunk300 ++ chunk303 ++ chunk306 ++ chunk309 ++ chunk312 ++ chunk315 ++ chunk318 ++ chunk321 ++ chunk324 ++ chunk327
theorem group300OK : group300.all (rowCheck 2)=true := by
  simp only [group300,List.all_append,chunk300OK,chunk303OK,chunk306OK,chunk309OK,chunk312OK,chunk315OK,chunk318OK,chunk321OK,chunk324OK,chunk327OK,Bool.and_self]
def chunk330 : List Word := [0xcccccccccc00cc00,0xcccccccccccc0000,0xcccccccccccccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk330OK : chunk330.all (rowCheck 2)=true := by decide +kernel
def chunk333 : List Word := [0xccccccccffffffff,0xccccffff0000ffff,0xccccffffccccffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk333OK : chunk333.all (rowCheck 2)=true := by decide +kernel
def chunk336 : List Word := [0xccff00ffccff00ff,0xccffccff00ff00ff,0xccffccffccffccff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk336OK : chunk336.all (rowCheck 2)=true := by decide +kernel
def chunk339 : List Word := [0xcf0fcf0fcf0fcf0f,0xcfcf0f0fcfcf0f0f,0xcfcfcfcf0f0f0f0f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk339OK : chunk339.all (rowCheck 2)=true := by decide +kernel
def chunk342 : List Word := [0xcfcfcfcfcfcfcfcf,0xd5d5d5d5d5d5d5d5,0xdd55dd55dd55dd55]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk342OK : chunk342.all (rowCheck 2)=true := by decide +kernel
def chunk345 : List Word := [0xdddd5555dddd5555,0xdddddddd55555555,0xdddddddddddddddd]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk345OK : chunk345.all (rowCheck 2)=true := by decide +kernel
def chunk348 : List Word := [0xe000e000e000e000,0xe0e00000e0e00000,0xe0e0e0e000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk348OK : chunk348.all (rowCheck 2)=true := by decide +kernel
def chunk351 : List Word := [0xe0e0e0e0e0e0e0e0,0xeac0eac0eac0eac0,0xeaeac0c0eaeac0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk351OK : chunk351.all (rowCheck 2)=true := by decide +kernel
def chunk354 : List Word := [0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk354OK : chunk354.all (rowCheck 2)=true := by decide +kernel
def chunk357 : List Word := [0xececa0a0ececa0a0,0xececececa0a0a0a0,0xecececececececec]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk357OK : chunk357.all (rowCheck 2)=true := by decide +kernel
def group330 := chunk330 ++ chunk333 ++ chunk336 ++ chunk339 ++ chunk342 ++ chunk345 ++ chunk348 ++ chunk351 ++ chunk354 ++ chunk357
theorem group330OK : group330.all (rowCheck 2)=true := by
  simp only [group330,List.all_append,chunk330OK,chunk333OK,chunk336OK,chunk339OK,chunk342OK,chunk345OK,chunk348OK,chunk351OK,chunk354OK,chunk357OK,Bool.and_self]
def chunk360 : List Word := [0xee000000ee000000,0xee00ee0000000000,0xee00ee00ee00ee00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk360OK : chunk360.all (rowCheck 2)=true := by decide +kernel
def chunk363 : List Word := [0xeeaacc00eeaacc00,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk363OK : chunk363.all (rowCheck 2)=true := by decide +kernel
def chunk366 : List Word := [0xeeccaa00eeccaa00,0xeecceeccaa00aa00,0xeecceecceecceecc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk366OK : chunk366.all (rowCheck 2)=true := by decide +kernel
def chunk369 : List Word := [0xeee0eee0eee0eee0,0xeeee000000000000,0xeeee0000eeee0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk369OK : chunk369.all (rowCheck 2)=true := by decide +kernel
def chunk372 : List Word := [0xeeeeaaaacccc0000,0xeeeeaaaaeeeeaaaa,0xeeeeccccaaaa0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk372OK : chunk372.all (rowCheck 2)=true := by decide +kernel
def chunk375 : List Word := [0xeeeecccceeeecccc,0xeeeee0e0eeeee0e0,0xeeeeee00eeeeee00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk375OK : chunk375.all (rowCheck 2)=true := by decide +kernel
def chunk378 : List Word := [0xeeeeeeee00000000,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk378OK : chunk378.all (rowCheck 2)=true := by decide +kernel
def chunk381 : List Word := [0xeeeeeeeee0e0e0e0,0xeeeeeeeeee00ee00,0xeeeeeeeeeeee0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk381OK : chunk381.all (rowCheck 2)=true := by decide +kernel
def chunk384 : List Word := [0xeeeeeeeeeeeeeeee,0xeeeeeeeeffffffff,0xeeeeffffeeeeffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk384OK : chunk384.all (rowCheck 2)=true := by decide +kernel
def chunk387 : List Word := [0xeeffeeffeeffeeff,0xefefefefefefefef,0xf000000000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk387OK : chunk387.all (rowCheck 2)=true := by decide +kernel
def group360 := chunk360 ++ chunk363 ++ chunk366 ++ chunk369 ++ chunk372 ++ chunk375 ++ chunk378 ++ chunk381 ++ chunk384 ++ chunk387
theorem group360OK : group360.all (rowCheck 2)=true := by
  simp only [group360,List.all_append,chunk360OK,chunk363OK,chunk366OK,chunk369OK,chunk372OK,chunk375OK,chunk378OK,chunk381OK,chunk384OK,chunk387OK,Bool.and_self]
def chunk390 : List Word := [0xf0000000f0000000,0xf000a000f000a000,0xf000c000f000c000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk390OK : chunk390.all (rowCheck 2)=true := by decide +kernel
def chunk393 : List Word := [0xf000f00000000000,0xf000f000a000a000,0xf000f000c000c000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk393OK : chunk393.all (rowCheck 2)=true := by decide +kernel
def chunk396 : List Word := [0xf000f000f0000000,0xf000f000f000f000,0xf000f000ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk396OK : chunk396.all (rowCheck 2)=true := by decide +kernel
def chunk399 : List Word := [0xf000fffff000ffff,0xf0a00000f0a00000,0xf0a0f0a000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk399OK : chunk399.all (rowCheck 2)=true := by decide +kernel
def chunk402 : List Word := [0xf0a0f0a0f0a0f0a0,0xf0c00000f0c00000,0xf0c0f0c000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk402OK : chunk402.all (rowCheck 2)=true := by decide +kernel
def chunk405 : List Word := [0xf0c0f0c0f0c0f0c0,0xf0f0000000000000,0xf0f00000a0a00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk405OK : chunk405.all (rowCheck 2)=true := by decide +kernel
def chunk408 : List Word := [0xf0f00000c0c00000,0xf0f00000f0000000,0xf0f00000f0f00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk408OK : chunk408.all (rowCheck 2)=true := by decide +kernel
def chunk411 : List Word := [0xf0f00000ffffffff,0xf0f0a0a000000000,0xf0f0a0a0f0f0a0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk411OK : chunk411.all (rowCheck 2)=true := by decide +kernel
def chunk414 : List Word := [0xf0f0c0c000000000,0xf0f0c0c0f0f0c0c0,0xf0f0f00000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk414OK : chunk414.all (rowCheck 2)=true := by decide +kernel
def chunk417 : List Word := [0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f0a0a0a0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk417OK : chunk417.all (rowCheck 2)=true := by decide +kernel
def group390 := chunk390 ++ chunk393 ++ chunk396 ++ chunk399 ++ chunk402 ++ chunk405 ++ chunk408 ++ chunk411 ++ chunk414 ++ chunk417
theorem group390OK : group390.all (rowCheck 2)=true := by
  simp only [group390,List.all_append,chunk390OK,chunk393OK,chunk396OK,chunk399OK,chunk402OK,chunk405OK,chunk408OK,chunk411OK,chunk414OK,chunk417OK,Bool.and_self]
def chunk420 : List Word := [0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk420OK : chunk420.all (rowCheck 2)=true := by decide +kernel
def chunk423 : List Word := [0xf0f0f0f0f0f0f0f0,0xf0f0f0f0ffffffff,0xf0f0ffff0000ffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk423OK : chunk423.all (rowCheck 2)=true := by decide +kernel
def chunk426 : List Word := [0xf0f0fffff0f0ffff,0xf0ff00fff0ff00ff,0xf0fff0ff00ff00ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk426OK : chunk426.all (rowCheck 2)=true := by decide +kernel
def chunk429 : List Word := [0xf0fff0fff0fff0ff,0xf333f333f333f333,0xf3f33333f3f33333]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk429OK : chunk429.all (rowCheck 2)=true := by decide +kernel
def chunk432 : List Word := [0xf3f3f3f333333333,0xf3f3f3f3f3f3f3f3,0xf555f555f555f555]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk432OK : chunk432.all (rowCheck 2)=true := by decide +kernel
def chunk435 : List Word := [0xf5f55555f5f55555,0xf5f5f5f555555555,0xf5f5f5f5f5f5f5f5]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk435OK : chunk435.all (rowCheck 2)=true := by decide +kernel
def chunk438 : List Word := [0xf888f888f888f888,0xf8f88888f8f88888,0xf8f8f8f888888888]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk438OK : chunk438.all (rowCheck 2)=true := by decide +kernel
def chunk441 : List Word := [0xf8f8f8f8f8f8f8f8,0xfa000000fa000000,0xfa00fa0000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk441OK : chunk441.all (rowCheck 2)=true := by decide +kernel
def chunk444 : List Word := [0xfa00fa00fa00fa00,0xfaaaf000faaaf000,0xfaaafaaaf000f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk444OK : chunk444.all (rowCheck 2)=true := by decide +kernel
def chunk447 : List Word := [0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfaf0aa00faf0aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk447OK : chunk447.all (rowCheck 2)=true := by decide +kernel
def group420 := chunk420 ++ chunk423 ++ chunk426 ++ chunk429 ++ chunk432 ++ chunk435 ++ chunk438 ++ chunk441 ++ chunk444 ++ chunk447
theorem group420OK : group420.all (rowCheck 2)=true := by
  simp only [group420,List.all_append,chunk420OK,chunk423OK,chunk426OK,chunk429OK,chunk432OK,chunk435OK,chunk438OK,chunk441OK,chunk444OK,chunk447OK,Bool.and_self]
def chunk450 : List Word := [0xfaf0faf0aa00aa00,0xfaf0faf0faf0faf0,0xfafa000000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk450OK : chunk450.all (rowCheck 2)=true := by decide +kernel
def chunk453 : List Word := [0xfafa0000fafa0000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk453OK : chunk453.all (rowCheck 2)=true := by decide +kernel
def chunk456 : List Word := [0xfafac8c8fafac8c8,0xfafaf0f0aaaa0000,0xfafaf0f0fafaf0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk456OK : chunk456.all (rowCheck 2)=true := by decide +kernel
def chunk459 : List Word := [0xfafafa00fafafa00,0xfafafafa00000000,0xfafafafaaaaaaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk459OK : chunk459.all (rowCheck 2)=true := by decide +kernel
def chunk462 : List Word := [0xfafafafac8c8c8c8,0xfafafafaf0f0f0f0,0xfafafafafa00fa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk462OK : chunk462.all (rowCheck 2)=true := by decide +kernel
def chunk465 : List Word := [0xfafafafafafa0000,0xfafafafafafafafa,0xfafafafaffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk465OK : chunk465.all (rowCheck 2)=true := by decide +kernel
def chunk468 : List Word := [0xfafafffffafaffff,0xfafffafffafffaff,0xfbfbfbfbfbfbfbfb]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk468OK : chunk468.all (rowCheck 2)=true := by decide +kernel
def chunk471 : List Word := [0xfc000000fc000000,0xfc00fc0000000000,0xfc00fc00fc00fc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk471OK : chunk471.all (rowCheck 2)=true := by decide +kernel
def chunk474 : List Word := [0xfca8fca8fca8fca8,0xfcccf000fcccf000,0xfcccfcccf000f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk474OK : chunk474.all (rowCheck 2)=true := by decide +kernel
def chunk477 : List Word := [0xfcccfcccfcccfccc,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk477OK : chunk477.all (rowCheck 2)=true := by decide +kernel
def group450 := chunk450 ++ chunk453 ++ chunk456 ++ chunk459 ++ chunk462 ++ chunk465 ++ chunk468 ++ chunk471 ++ chunk474 ++ chunk477
theorem group450OK : group450.all (rowCheck 2)=true := by
  simp only [group450,List.all_append,chunk450OK,chunk453OK,chunk456OK,chunk459OK,chunk462OK,chunk465OK,chunk468OK,chunk471OK,chunk474OK,chunk477OK,Bool.and_self]
def chunk480 : List Word := [0xfcf0fcf0fcf0fcf0,0xfcfc000000000000,0xfcfc0000fcfc0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk480OK : chunk480.all (rowCheck 2)=true := by decide +kernel
def chunk483 : List Word := [0xfcfca8a8fcfca8a8,0xfcfcccccf0f00000,0xfcfcccccfcfccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk483OK : chunk483.all (rowCheck 2)=true := by decide +kernel
def chunk486 : List Word := [0xfcfcf0f0cccc0000,0xfcfcf0f0fcfcf0f0,0xfcfcfc00fcfcfc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk486OK : chunk486.all (rowCheck 2)=true := by decide +kernel
def chunk489 : List Word := [0xfcfcfcfc00000000,0xfcfcfcfca8a8a8a8,0xfcfcfcfccccccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk489OK : chunk489.all (rowCheck 2)=true := by decide +kernel
def chunk492 : List Word := [0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfc0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk492OK : chunk492.all (rowCheck 2)=true := by decide +kernel
def chunk495 : List Word := [0xfcfcfcfcfcfcfcfc,0xfcfcfcfcffffffff,0xfcfcfffffcfcffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk495OK : chunk495.all (rowCheck 2)=true := by decide +kernel
def chunk498 : List Word := [0xfcfffcfffcfffcff,0xfdfdfdfdfdfdfdfd,0xfeeefeeefeeefeee]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk498OK : chunk498.all (rowCheck 2)=true := by decide +kernel
def chunk501 : List Word := [0xfefafefafefafefa,0xfefcfefcfefcfefc,0xfefeeeeefefeeeee]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk501OK : chunk501.all (rowCheck 2)=true := by decide +kernel
def chunk504 : List Word := [0xfefefafafefefafa,0xfefefcfcfefefcfc,0xfefefefeeeeeeeee]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk504OK : chunk504.all (rowCheck 2)=true := by decide +kernel
def chunk507 : List Word := [0xfefefefefafafafa,0xfefefefefcfcfcfc,0xfefefefefefefefe]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk507OK : chunk507.all (rowCheck 2)=true := by decide +kernel
def group480 := chunk480 ++ chunk483 ++ chunk486 ++ chunk489 ++ chunk492 ++ chunk495 ++ chunk498 ++ chunk501 ++ chunk504 ++ chunk507
theorem group480OK : group480.all (rowCheck 2)=true := by
  simp only [group480,List.all_append,chunk480OK,chunk483OK,chunk486OK,chunk489OK,chunk492OK,chunk495OK,chunk498OK,chunk501OK,chunk504OK,chunk507OK,Bool.and_self]
def chunk510 : List Word := [0xff00000000000000,0xff000000aa000000,0xff000000cc000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk510OK : chunk510.all (rowCheck 2)=true := by decide +kernel
def chunk513 : List Word := [0xff000000f0000000,0xff000000ff000000,0xff000000ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk513OK : chunk513.all (rowCheck 2)=true := by decide +kernel
def chunk516 : List Word := [0xff00aa0000000000,0xff00aa00ff00aa00,0xff00cc0000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk516OK : chunk516.all (rowCheck 2)=true := by decide +kernel
def chunk519 : List Word := [0xff00cc00ff00cc00,0xff00f00000000000,0xff00f000ff00f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk519OK : chunk519.all (rowCheck 2)=true := by decide +kernel
def chunk522 : List Word := [0xff00ff0000000000,0xff00ff00aa00aa00,0xff00ff00cc00cc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk522OK : chunk522.all (rowCheck 2)=true := by decide +kernel
def chunk525 : List Word := [0xff00ff00f000f000,0xff00ff00ff000000,0xff00ff00ff00ff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk525OK : chunk525.all (rowCheck 2)=true := by decide +kernel
def chunk528 : List Word := [0xff00ff00ffffffff,0xff00ffff0000ffff,0xff00ffffff00ffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk528OK : chunk528.all (rowCheck 2)=true := by decide +kernel
def chunk531 : List Word := [0xff0f0f0fff0f0f0f,0xff0fff0f0f0f0f0f,0xff0fff0fff0fff0f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk531OK : chunk531.all (rowCheck 2)=true := by decide +kernel
def chunk534 : List Word := [0xff333333ff333333,0xff33ff3333333333,0xff33ff33ff33ff33]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk534OK : chunk534.all (rowCheck 2)=true := by decide +kernel
def chunk537 : List Word := [0xff555555ff555555,0xff55ff5555555555,0xff55ff55ff55ff55]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk537OK : chunk537.all (rowCheck 2)=true := by decide +kernel
def group510 := chunk510 ++ chunk513 ++ chunk516 ++ chunk519 ++ chunk522 ++ chunk525 ++ chunk528 ++ chunk531 ++ chunk534 ++ chunk537
theorem group510OK : group510.all (rowCheck 2)=true := by
  simp only [group510,List.all_append,chunk510OK,chunk513OK,chunk516OK,chunk519OK,chunk522OK,chunk525OK,chunk528OK,chunk531OK,chunk534OK,chunk537OK,Bool.and_self]
def chunk540 : List Word := [0xff888888ff888888,0xff88ff8888888888,0xff88ff88ff88ff88]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk540OK : chunk540.all (rowCheck 2)=true := by decide +kernel
def chunk543 : List Word := [0xffa0a0a0ffa0a0a0,0xffa0ffa0a0a0a0a0,0xffa0ffa0ffa0ffa0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk543OK : chunk543.all (rowCheck 2)=true := by decide +kernel
def chunk546 : List Word := [0xffaa000000000000,0xffaa0000ffaa0000,0xffaaaaaaff000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk546OK : chunk546.all (rowCheck 2)=true := by decide +kernel
def chunk549 : List Word := [0xffaaaaaaffaaaaaa,0xffaacc88ffaacc88,0xffaaf0a0ffaaf0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk549OK : chunk549.all (rowCheck 2)=true := by decide +kernel
def chunk552 : List Word := [0xffaaff00aaaa0000,0xffaaff00ffaaff00,0xffaaffaa00000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk552OK : chunk552.all (rowCheck 2)=true := by decide +kernel
def chunk555 : List Word := [0xffaaffaaaaaaaaaa,0xffaaffaacc88cc88,0xffaaffaaf0a0f0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk555OK : chunk555.all (rowCheck 2)=true := by decide +kernel
def chunk558 : List Word := [0xffaaffaaff00ff00,0xffaaffaaffaa0000,0xffaaffaaffaaffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk558OK : chunk558.all (rowCheck 2)=true := by decide +kernel
def chunk561 : List Word := [0xffaaffaaffffffff,0xffaaffffffaaffff,0xffafffafffafffaf]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk561OK : chunk561.all (rowCheck 2)=true := by decide +kernel
def chunk564 : List Word := [0xffbbffbbffbbffbb,0xffc0c0c0ffc0c0c0,0xffc0ffc0c0c0c0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk564OK : chunk564.all (rowCheck 2)=true := by decide +kernel
def chunk567 : List Word := [0xffc0ffc0ffc0ffc0,0xffcc000000000000,0xffcc0000ffcc0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk567OK : chunk567.all (rowCheck 2)=true := by decide +kernel
def group540 := chunk540 ++ chunk543 ++ chunk546 ++ chunk549 ++ chunk552 ++ chunk555 ++ chunk558 ++ chunk561 ++ chunk564 ++ chunk567
theorem group540OK : group540.all (rowCheck 2)=true := by
  simp only [group540,List.all_append,chunk540OK,chunk543OK,chunk546OK,chunk549OK,chunk552OK,chunk555OK,chunk558OK,chunk561OK,chunk564OK,chunk567OK,Bool.and_self]
def chunk570 : List Word := [0xffccaa88ffccaa88,0xffccccccff000000,0xffccccccffcccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk570OK : chunk570.all (rowCheck 2)=true := by decide +kernel
def chunk573 : List Word := [0xffccf0c0ffccf0c0,0xffccff00cccc0000,0xffccff00ffccff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk573OK : chunk573.all (rowCheck 2)=true := by decide +kernel
def chunk576 : List Word := [0xffccffcc00000000,0xffccffccaa88aa88,0xffccffcccccccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk576OK : chunk576.all (rowCheck 2)=true := by decide +kernel
def chunk579 : List Word := [0xffccffccf0c0f0c0,0xffccffccff00ff00,0xffccffccffcc0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk579OK : chunk579.all (rowCheck 2)=true := by decide +kernel
def chunk582 : List Word := [0xffccffccffccffcc,0xffccffccffffffff,0xffccffffffccffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk582OK : chunk582.all (rowCheck 2)=true := by decide +kernel
def chunk585 : List Word := [0xffcfffcfffcfffcf,0xffddffddffddffdd,0xffeaffeaffeaffea]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk585OK : chunk585.all (rowCheck 2)=true := by decide +kernel
def chunk588 : List Word := [0xffecffecffecffec,0xffeeeeeeffeeeeee,0xffeeffaaffeeffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk588OK : chunk588.all (rowCheck 2)=true := by decide +kernel
def chunk591 : List Word := [0xffeeffccffeeffcc,0xffeeffeeeeeeeeee,0xffeeffeeffaaffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk591OK : chunk591.all (rowCheck 2)=true := by decide +kernel
def chunk594 : List Word := [0xffeeffeeffccffcc,0xffeeffeeffeeffee,0xfff0000000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk594OK : chunk594.all (rowCheck 2)=true := by decide +kernel
def chunk597 : List Word := [0xfff00000fff00000,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk597OK : chunk597.all (rowCheck 2)=true := by decide +kernel
def group570 := chunk570 ++ chunk573 ++ chunk576 ++ chunk579 ++ chunk582 ++ chunk585 ++ chunk588 ++ chunk591 ++ chunk594 ++ chunk597
theorem group570OK : group570.all (rowCheck 2)=true := by
  simp only [group570,List.all_append,chunk570OK,chunk573OK,chunk576OK,chunk579OK,chunk582OK,chunk585OK,chunk588OK,chunk591OK,chunk594OK,chunk597OK,Bool.and_self]
def chunk600 : List Word := [0xfff0f0f0ff000000,0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk600OK : chunk600.all (rowCheck 2)=true := by decide +kernel
def chunk603 : List Word := [0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0aaa0aaa0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk603OK : chunk603.all (rowCheck 2)=true := by decide +kernel
def chunk606 : List Word := [0xfff0fff0ccc0ccc0,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk606OK : chunk606.all (rowCheck 2)=true := by decide +kernel
def chunk609 : List Word := [0xfff0fff0fff00000,0xfff0fff0fff0fff0,0xfff0fff0ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk609OK : chunk609.all (rowCheck 2)=true := by decide +kernel
def chunk612 : List Word := [0xfff0fffffff0ffff,0xfff3fff3fff3fff3,0xfff5fff5fff5fff5]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk612OK : chunk612.all (rowCheck 2)=true := by decide +kernel
def chunk615 : List Word := [0xfff8fff8fff8fff8,0xfffafafafffafafa,0xfffaffaafffaffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk615OK : chunk615.all (rowCheck 2)=true := by decide +kernel
def chunk618 : List Word := [0xfffafff0fffafff0,0xfffafffafafafafa,0xfffafffaffaaffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk618OK : chunk618.all (rowCheck 2)=true := by decide +kernel
def chunk621 : List Word := [0xfffafffafff0fff0,0xfffafffafffafffa,0xfffcfcfcfffcfcfc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk621OK : chunk621.all (rowCheck 2)=true := by decide +kernel
def chunk624 : List Word := [0xfffcffccfffcffcc,0xfffcfff0fffcfff0,0xfffcfffcfcfcfcfc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk624OK : chunk624.all (rowCheck 2)=true := by decide +kernel
def chunk627 : List Word := [0xfffcfffcffccffcc,0xfffcfffcfff0fff0,0xfffcfffcfffcfffc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk627OK : chunk627.all (rowCheck 2)=true := by decide +kernel
def group600 := chunk600 ++ chunk603 ++ chunk606 ++ chunk609 ++ chunk612 ++ chunk615 ++ chunk618 ++ chunk621 ++ chunk624 ++ chunk627
theorem group600OK : group600.all (rowCheck 2)=true := by
  simp only [group600,List.all_append,chunk600OK,chunk603OK,chunk606OK,chunk609OK,chunk612OK,chunk615OK,chunk618OK,chunk621OK,chunk624OK,chunk627OK,Bool.and_self]
def chunk630 : List Word := [0xfffefffefffefffe,0xffff000000000000,0xffff0000aaaa0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk630OK : chunk630.all (rowCheck 2)=true := by decide +kernel
def chunk633 : List Word := [0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ff000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk633OK : chunk633.all (rowCheck 2)=true := by decide +kernel
def chunk636 : List Word := [0xffff0000ffff0000,0xffff0000ffffffff,0xffff00ff00ff00ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk636OK : chunk636.all (rowCheck 2)=true := by decide +kernel
def chunk639 : List Word := [0xffff00ffffff00ff,0xffff0f0f0f0f0f0f,0xffff0f0fffff0f0f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk639OK : chunk639.all (rowCheck 2)=true := by decide +kernel
def chunk642 : List Word := [0xffff333333333333,0xffff3333ffff3333,0xffff555555555555]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk642OK : chunk642.all (rowCheck 2)=true := by decide +kernel
def chunk645 : List Word := [0xffff5555ffff5555,0xffff888888888888,0xffff8888ffff8888]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk645OK : chunk645.all (rowCheck 2)=true := by decide +kernel
def chunk648 : List Word := [0xffffa0a0a0a0a0a0,0xffffa0a0ffffa0a0,0xffffaa00aa00aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk648OK : chunk648.all (rowCheck 2)=true := by decide +kernel
def chunk651 : List Word := [0xffffaa00ffffaa00,0xffffaaaa00000000,0xffffaaaaaaaaaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk651OK : chunk651.all (rowCheck 2)=true := by decide +kernel
def chunk654 : List Word := [0xffffaaaacccc8888,0xffffaaaaf0f0a0a0,0xffffaaaaff00aa00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk654OK : chunk654.all (rowCheck 2)=true := by decide +kernel
def chunk657 : List Word := [0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffaaaaffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk657OK : chunk657.all (rowCheck 2)=true := by decide +kernel
def group630 := chunk630 ++ chunk633 ++ chunk636 ++ chunk639 ++ chunk642 ++ chunk645 ++ chunk648 ++ chunk651 ++ chunk654 ++ chunk657
theorem group630OK : group630.all (rowCheck 2)=true := by
  simp only [group630,List.all_append,chunk630OK,chunk633OK,chunk636OK,chunk639OK,chunk642OK,chunk645OK,chunk648OK,chunk651OK,chunk654OK,chunk657OK,Bool.and_self]
def chunk660 : List Word := [0xffffaaffffffaaff,0xffffafafffffafaf,0xffffbbbbffffbbbb]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk660OK : chunk660.all (rowCheck 2)=true := by decide +kernel
def chunk663 : List Word := [0xffffc0c0c0c0c0c0,0xffffc0c0ffffc0c0,0xffffcc00cc00cc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk663OK : chunk663.all (rowCheck 2)=true := by decide +kernel
def chunk666 : List Word := [0xffffcc00ffffcc00,0xffffcccc00000000,0xffffccccaaaa8888]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk666OK : chunk666.all (rowCheck 2)=true := by decide +kernel
def chunk669 : List Word := [0xffffcccccccccccc,0xffffccccf0f0c0c0,0xffffccccff00cc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk669OK : chunk669.all (rowCheck 2)=true := by decide +kernel
def chunk672 : List Word := [0xffffccccffff0000,0xffffccccffffcccc,0xffffccccffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk672OK : chunk672.all (rowCheck 2)=true := by decide +kernel
def chunk675 : List Word := [0xffffccffffffccff,0xffffcfcfffffcfcf,0xffffddddffffdddd]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk675OK : chunk675.all (rowCheck 2)=true := by decide +kernel
def chunk678 : List Word := [0xffffeaeaffffeaea,0xffffececffffecec,0xffffeeaaffffeeaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk678OK : chunk678.all (rowCheck 2)=true := by decide +kernel
def chunk681 : List Word := [0xffffeeccffffeecc,0xffffeeeeeeeeeeee,0xffffeeeeffffaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk681OK : chunk681.all (rowCheck 2)=true := by decide +kernel
def chunk684 : List Word := [0xffffeeeeffffcccc,0xffffeeeeffffeeee,0xfffff000f000f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk684OK : chunk684.all (rowCheck 2)=true := by decide +kernel
def chunk687 : List Word := [0xfffff000fffff000,0xfffff0f000000000,0xfffff0f0aaaaa0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk687OK : chunk687.all (rowCheck 2)=true := by decide +kernel
def group660 := chunk660 ++ chunk663 ++ chunk666 ++ chunk669 ++ chunk672 ++ chunk675 ++ chunk678 ++ chunk681 ++ chunk684 ++ chunk687
theorem group660OK : group660.all (rowCheck 2)=true := by
  simp only [group660,List.all_append,chunk660OK,chunk663OK,chunk666OK,chunk669OK,chunk672OK,chunk675OK,chunk678OK,chunk681OK,chunk684OK,chunk687OK,Bool.and_self]
def chunk690 : List Word := [0xfffff0f0ccccc0c0,0xfffff0f0f0f0f0f0,0xfffff0f0ff00f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk690OK : chunk690.all (rowCheck 2)=true := by decide +kernel
def chunk693 : List Word := [0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xfffff0f0ffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk693OK : chunk693.all (rowCheck 2)=true := by decide +kernel
def chunk696 : List Word := [0xfffff0fffffff0ff,0xfffff3f3fffff3f3,0xfffff5f5fffff5f5]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk696OK : chunk696.all (rowCheck 2)=true := by decide +kernel
def chunk699 : List Word := [0xfffff8f8fffff8f8,0xfffffaaafffffaaa,0xfffffaf0fffffaf0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk699OK : chunk699.all (rowCheck 2)=true := by decide +kernel
def chunk702 : List Word := [0xfffffafafafafafa,0xfffffafaffffaaaa,0xfffffafafffff0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk702OK : chunk702.all (rowCheck 2)=true := by decide +kernel
def chunk705 : List Word := [0xfffffafafffffafa,0xfffffcccfffffccc,0xfffffcf0fffffcf0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk705OK : chunk705.all (rowCheck 2)=true := by decide +kernel
def chunk708 : List Word := [0xfffffcfcfcfcfcfc,0xfffffcfcffffcccc,0xfffffcfcfffff0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk708OK : chunk708.all (rowCheck 2)=true := by decide +kernel
def chunk711 : List Word := [0xfffffcfcfffffcfc,0xfffffefefffffefe,0xffffff0000000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk711OK : chunk711.all (rowCheck 2)=true := by decide +kernel
def chunk714 : List Word := [0xffffff00aaaaaa00,0xffffff00cccccc00,0xffffff00f0f0f000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk714OK : chunk714.all (rowCheck 2)=true := by decide +kernel
def chunk717 : List Word := [0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk717OK : chunk717.all (rowCheck 2)=true := by decide +kernel
def group690 := chunk690 ++ chunk693 ++ chunk696 ++ chunk699 ++ chunk702 ++ chunk705 ++ chunk708 ++ chunk711 ++ chunk714 ++ chunk717
theorem group690OK : group690.all (rowCheck 2)=true := by
  simp only [group690,List.all_append,chunk690OK,chunk693OK,chunk696OK,chunk699OK,chunk702OK,chunk705OK,chunk708OK,chunk711OK,chunk714OK,chunk717OK,Bool.and_self]
def chunk720 : List Word := [0xffffff00ffffffff,0xffffff0fffffff0f,0xffffff33ffffff33]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk720OK : chunk720.all (rowCheck 2)=true := by decide +kernel
def chunk723 : List Word := [0xffffff55ffffff55,0xffffff88ffffff88,0xffffffa0ffffffa0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk723OK : chunk723.all (rowCheck 2)=true := by decide +kernel
def chunk726 : List Word := [0xffffffaaffaaffaa,0xffffffaaffffaaaa,0xffffffaaffffff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk726OK : chunk726.all (rowCheck 2)=true := by decide +kernel
def chunk729 : List Word := [0xffffffaaffffffaa,0xffffffc0ffffffc0,0xffffffccffccffcc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk729OK : chunk729.all (rowCheck 2)=true := by decide +kernel
def chunk732 : List Word := [0xffffffccffffcccc,0xffffffccffffff00,0xffffffccffffffcc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk732OK : chunk732.all (rowCheck 2)=true := by decide +kernel
def chunk735 : List Word := [0xffffffeeffffffee,0xfffffff0fff0fff0,0xfffffff0fffff0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk735OK : chunk735.all (rowCheck 2)=true := by decide +kernel
def chunk738 : List Word := [0xfffffff0ffffff00,0xfffffff0fffffff0,0xfffffffafffffffa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk738OK : chunk738.all (rowCheck 2)=true := by decide +kernel
def chunk741 : List Word := [0xfffffffcfffffffc,0xffffffff00000000,0xffffffff0000ffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk741OK : chunk741.all (rowCheck 2)=true := by decide +kernel
def chunk744 : List Word := [0xffffffff00ff00ff,0xffffffff0f0f0f0f,0xffffffff33333333]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk744OK : chunk744.all (rowCheck 2)=true := by decide +kernel
def chunk747 : List Word := [0xffffffff55555555,0xffffffff88888888,0xffffffffa0a0a0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk747OK : chunk747.all (rowCheck 2)=true := by decide +kernel
def group720 := chunk720 ++ chunk723 ++ chunk726 ++ chunk729 ++ chunk732 ++ chunk735 ++ chunk738 ++ chunk741 ++ chunk744 ++ chunk747
theorem group720OK : group720.all (rowCheck 2)=true := by
  simp only [group720,List.all_append,chunk720OK,chunk723OK,chunk726OK,chunk729OK,chunk732OK,chunk735OK,chunk738OK,chunk741OK,chunk744OK,chunk747OK,Bool.and_self]
def chunk750 : List Word := [0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffaaaaaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk750OK : chunk750.all (rowCheck 2)=true := by decide +kernel
def chunk753 : List Word := [0xffffffffaaaaffff,0xffffffffaaffaaff,0xffffffffafafafaf]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk753OK : chunk753.all (rowCheck 2)=true := by decide +kernel
def chunk756 : List Word := [0xffffffffbbbbbbbb,0xffffffffc0c0c0c0,0xffffffffcc00cc00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk756OK : chunk756.all (rowCheck 2)=true := by decide +kernel
def chunk759 : List Word := [0xffffffffcccc0000,0xffffffffcccccccc,0xffffffffccccffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk759OK : chunk759.all (rowCheck 2)=true := by decide +kernel
def chunk762 : List Word := [0xffffffffccffccff,0xffffffffcfcfcfcf,0xffffffffdddddddd]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk762OK : chunk762.all (rowCheck 2)=true := by decide +kernel
def chunk765 : List Word := [0xffffffffeaeaeaea,0xffffffffecececec,0xffffffffeeaaeeaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk765OK : chunk765.all (rowCheck 2)=true := by decide +kernel
def chunk768 : List Word := [0xffffffffeecceecc,0xffffffffeeeeaaaa,0xffffffffeeeecccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk768OK : chunk768.all (rowCheck 2)=true := by decide +kernel
def chunk771 : List Word := [0xffffffffeeeeeeee,0xfffffffff000f000,0xfffffffff0f00000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk771OK : chunk771.all (rowCheck 2)=true := by decide +kernel
def chunk774 : List Word := [0xfffffffff0f0f0f0,0xfffffffff0f0ffff,0xfffffffff0fff0ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk774OK : chunk774.all (rowCheck 2)=true := by decide +kernel
def chunk777 : List Word := [0xfffffffff3f3f3f3,0xfffffffff5f5f5f5,0xfffffffff8f8f8f8]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk777OK : chunk777.all (rowCheck 2)=true := by decide +kernel
def group750 := chunk750 ++ chunk753 ++ chunk756 ++ chunk759 ++ chunk762 ++ chunk765 ++ chunk768 ++ chunk771 ++ chunk774 ++ chunk777
theorem group750OK : group750.all (rowCheck 2)=true := by
  simp only [group750,List.all_append,chunk750OK,chunk753OK,chunk756OK,chunk759OK,chunk762OK,chunk765OK,chunk768OK,chunk771OK,chunk774OK,chunk777OK,Bool.and_self]
def chunk780 : List Word := [0xfffffffffaaafaaa,0xfffffffffaf0faf0,0xfffffffffafaaaaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk780OK : chunk780.all (rowCheck 2)=true := by decide +kernel
def chunk783 : List Word := [0xfffffffffafaf0f0,0xfffffffffafafafa,0xfffffffffcccfccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk783OK : chunk783.all (rowCheck 2)=true := by decide +kernel
def chunk786 : List Word := [0xfffffffffcf0fcf0,0xfffffffffcfccccc,0xfffffffffcfcf0f0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk786OK : chunk786.all (rowCheck 2)=true := by decide +kernel
def chunk789 : List Word := [0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffff000000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk789OK : chunk789.all (rowCheck 2)=true := by decide +kernel
def chunk792 : List Word := [0xffffffffff00ff00,0xffffffffff00ffff,0xffffffffff0fff0f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk792OK : chunk792.all (rowCheck 2)=true := by decide +kernel
def chunk795 : List Word := [0xffffffffff33ff33,0xffffffffff55ff55,0xffffffffff88ff88]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk795OK : chunk795.all (rowCheck 2)=true := by decide +kernel
def chunk798 : List Word := [0xffffffffffa0ffa0,0xffffffffffaaaaaa,0xffffffffffaaff00]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk798OK : chunk798.all (rowCheck 2)=true := by decide +kernel
def chunk801 : List Word := [0xffffffffffaaffaa,0xffffffffffc0ffc0,0xffffffffffcccccc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk801OK : chunk801.all (rowCheck 2)=true := by decide +kernel
def chunk804 : List Word := [0xffffffffffccff00,0xffffffffffccffcc,0xffffffffffeeffee]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk804OK : chunk804.all (rowCheck 2)=true := by decide +kernel
def chunk807 : List Word := [0xfffffffffff0f0f0,0xfffffffffff0ff00,0xfffffffffff0fff0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk807OK : chunk807.all (rowCheck 2)=true := by decide +kernel
def group780 := chunk780 ++ chunk783 ++ chunk786 ++ chunk789 ++ chunk792 ++ chunk795 ++ chunk798 ++ chunk801 ++ chunk804 ++ chunk807
theorem group780OK : group780.all (rowCheck 2)=true := by
  simp only [group780,List.all_append,chunk780OK,chunk783OK,chunk786OK,chunk789OK,chunk792OK,chunk795OK,chunk798OK,chunk801OK,chunk804OK,chunk807OK,Bool.and_self]
def chunk810 : List Word := [0xfffffffffffafffa,0xfffffffffffcfffc,0xffffffffffff0000]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk810OK : chunk810.all (rowCheck 2)=true := by decide +kernel
def chunk813 : List Word := [0xffffffffffff00ff,0xffffffffffff0f0f,0xffffffffffff3333]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk813OK : chunk813.all (rowCheck 2)=true := by decide +kernel
def chunk816 : List Word := [0xffffffffffff5555,0xffffffffffff8888,0xffffffffffffa0a0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk816OK : chunk816.all (rowCheck 2)=true := by decide +kernel
def chunk819 : List Word := [0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffc0c0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk819OK : chunk819.all (rowCheck 2)=true := by decide +kernel
def chunk822 : List Word := [0xffffffffffffcc00,0xffffffffffffcccc,0xffffffffffffeeee]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk822OK : chunk822.all (rowCheck 2)=true := by decide +kernel
def chunk825 : List Word := [0xfffffffffffff000,0xfffffffffffff0f0,0xfffffffffffffafa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk825OK : chunk825.all (rowCheck 2)=true := by decide +kernel
def chunk828 : List Word := [0xfffffffffffffcfc,0xffffffffffffff00,0xffffffffffffffaa]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk828OK : chunk828.all (rowCheck 2)=true := by decide +kernel
def chunk831 : List Word := [0xffffffffffffffcc,0xfffffffffffffff0,0xffffffffffffffff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem chunk831OK : chunk831.all (rowCheck 2)=true := by decide +kernel
def group810 := chunk810 ++ chunk813 ++ chunk816 ++ chunk819 ++ chunk822 ++ chunk825 ++ chunk828 ++ chunk831
theorem group810OK : group810.all (rowCheck 2)=true := by
  simp only [group810,List.all_append,chunk810OK,chunk813OK,chunk816OK,chunk819OK,chunk822OK,chunk825OK,chunk828OK,chunk831OK,Bool.and_self]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem tiny2 : two.all (rowCheck 2)=true := by
  change (group0 ++ group30 ++ group60 ++ group90 ++ group120 ++ group150 ++ group180 ++ group210 ++ group240 ++ group270 ++ group300 ++ group330 ++ group360 ++ group390 ++ group420 ++ group450 ++ group480 ++ group510 ++ group540 ++ group570 ++ group600 ++ group630 ++ group660 ++ group690 ++ group720 ++ group750 ++ group780 ++ group810).all (rowCheck 2)=true
  simp only [List.all_append,group0OK,group30OK,group60OK,group90OK,group120OK,group150OK,group180OK,group210OK,group240OK,group270OK,group300OK,group330OK,group360OK,group390OK,group420OK,group450OK,group480OK,group510OK,group540OK,group570OK,group600OK,group630OK,group660OK,group690OK,group720OK,group750OK,group780OK,group810OK,Bool.and_self]

end FiniteChecks

theorem fits_sound {S : Finset Word} (cap : S.card ≤ 9) {q t}
    (ok : fits q t = true) (cover : ∀ w ∈ t, w ∈ S) : charge S q := by
  have sub : t.toFinset ⊆ S := by intro w hw; exact cover w (by simpa using hw)
  have size := (Finset.card_le_card sub).trans cap
  have h : q.any (fun r => r.all (fun w => t.contains w)) = true := by
    simpa [fits,show ¬9 < t.toFinset.card by omega] using ok
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp h
  exact ⟨r,hr,fun w hw => cover w (List.contains_iff_mem.mp (List.all_eq_true.mp hr' w hw))⟩

theorem charge_unit (S : Finset Word) : charge S [[]] := ⟨[],by simp,by simp⟩

theorem unary_sound {S : Finset Word} (cap : S.card ≤ 9) {d a z extra}
    (ok : unaryOK d a z extra = true) (pa : charge S (needed d a))
    (fresh : ∀ w ∈ extra, w ∈ S) : charge S (needed (d+1) z) := by
  by_cases eq : needed (d+1) z = [[]]
  · rw [eq]; exact charge_unit S
  have allgood : (needed d a).all (fun t => fits (needed (d+1) z) (extra++t)) = true := by
    simpa [unaryOK,eq] using ok
  obtain ⟨t,ht,st⟩ := pa
  exact fits_sound cap (List.all_eq_true.mp allgood t ht) (by
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · exact fresh w hh
    · exact st w hh)

theorem binary_sound {S : Finset Word} (cap : S.card ≤ 9) {d a b z}
    (ok : binaryOK d a b z = true) (pa : charge S (needed d a)) (pb : charge S (needed d b))
    (fresh : z ∈ S) : charge S (needed (d+1) z) := by
  by_cases eq : needed (d+1) z = [[]]
  · rw [eq]; exact charge_unit S
  have allgood : (needed d a).all (fun t => (needed d b).all (fun u =>
      fits (needed (d+1) z) (z::(t++u)))) = true := by simpa [binaryOK,eq] using ok
  obtain ⟨t,ht,st⟩ := pa
  obtain ⟨u,hu,su⟩ := pb
  exact fits_sound cap (List.all_eq_true.mp (List.all_eq_true.mp allgood t ht) u hu) (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact fresh
    rcases List.mem_append.mp hw with hh|hh
    · exact st w hh
    · exact su w hh)

theorem hitHi {a b : Word} (ha : ok3 a = true) (hb : ok3 b = true)
    (eq : a &&& b = target) : a ∈ hiFactors := by
  have hx : a &&& target = target := by rw [←eq]; simp [←BitVec.and_assoc]
  have hy : b &&& target = target := by rw [←eq,BitVec.and_comm b (a &&& b)]; simp [BitVec.and_assoc]
  simp only [ok3,Bool.and_eq_true,hx,hy,beq_self_eq_true,if_true] at ha hb
  obtain ⟨m,hm,hm'⟩ := List.any_eq_true.mp hb.1.2.1
  have hh : minHi.all (fun w => w &&& target == target) = true := by decide +kernel
  have mm : m &&& target = target := beq_iff_eq.mp (List.all_eq_true.mp hh m hm)
  have mb : m &&& b = m := beq_iff_eq.mp hm'
  have matchEq : a &&& m = target := by bv_decide
  have hex : minHi.any (fun w => a &&& w == target)=true := List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr matchEq⟩
  apply List.contains_iff_mem.mp
  simpa only [hex,Bool.not_true,Bool.false_or] using ha.1.2.2

theorem hitLo {a b : Word} (ha : ok3 a = true) (hb : ok3 b = true)
    (eq : a ||| b = target) : a ∈ loFactors := by
  have hx : a ||| target = target := by rw [←eq]; simp [←BitVec.or_assoc]
  have hy : b ||| target = target := by rw [←eq,BitVec.or_comm b (a ||| b)]; simp [BitVec.or_assoc]
  simp only [ok3,Bool.and_eq_true,hx,hy,beq_self_eq_true,if_true] at ha hb
  obtain ⟨m,hm,hm'⟩ := List.any_eq_true.mp hb.2.1
  have hh : maxLo.all (fun w => w ||| target == target) = true := by decide +kernel
  have mm : m ||| target = target := beq_iff_eq.mp (List.all_eq_true.mp hh m hm)
  have mb : m ||| b = m := beq_iff_eq.mp hm'
  have matchEq : a ||| m = target := by bv_decide
  have hex : maxLo.any (fun w => a ||| w == target)=true := List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr matchEq⟩
  apply List.contains_iff_mem.mp
  simpa only [hex,Bool.not_true,Bool.false_or] using ha.2.2

section Certificate
variable (c0 : base.all (rowCheck 0)=true)
  (c1 : one.all (rowCheck 1)=true) (c2 : two.all (rowCheck 2)=true)
  (ch : hiFactors.all (fun a => hiFactors.all (fun b => binaryOK 3 a b (a &&& b)))=true)
  (cl : loFactors.all (fun a => loFactors.all (fun b => binaryOK 3 a b (a ||| b)))=true)

include c0 c1 c2 ch cl
theorem steps {d : Nat} {a b : Word} (ha : shape d a = true) (hb : shape d b = true) :
    U d a=true ∧ B d a b=true := by
  have fromBank (k : Nat) (allgood : (bank k).all (rowCheck k)=true)
      (aa : a∈bank k) (bb : b∈bank k) : U k a=true ∧ B k a b=true := by
    have row := List.all_eq_true.mp allgood a aa
    simp only [rowCheck,Bool.and_eq_true] at row
    exact ⟨row.1,List.all_eq_true.mp row.2 b bb⟩
  match d with
  | 0 => exact fromBank 0 c0 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 1 => exact fromBank 1 c1 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 2 => exact fromBank 2 c2 (tree2_sound ha) (tree2_sound hb)
  | 3 =>
    change ok3 a=true at ha
    change ok3 b=true at hb
    have copy := ha
    simp only [ok3,Bool.and_eq_true,bne_iff_ne] at copy
    have nz : a ≠ target := copy.1.1.1
    have nc : ~~~a ≠ target := by intro h; have h' := congrArg (fun w : Word=> ~~~w) h; exact copy.1.1.2 (by simpa using h')
    have A : binaryOK 3 a b (a &&& b) = true := by
      by_cases h : a &&& b = target
      · exact List.all_eq_true.mp (List.all_eq_true.mp ch a (hitHi ha hb h)) b (hitHi hb ha (by simpa [BitVec.and_comm] using h))
      · simp [binaryOK,needed,h]
    have O : binaryOK 3 a b (a ||| b) = true := by
      by_cases h : a ||| b = target
      · exact List.all_eq_true.mp (List.all_eq_true.mp cl a (hitLo ha hb h)) b (hitLo hb ha (by simpa [BitVec.or_comm] using h))
      · simp [binaryOK,needed,h]
    exact ⟨by simp [U,shape,unaryOK,needed,nz,nc],by simp [B,shape,A,O]⟩
  | k+4 => simp [U,B,shape,unaryOK,binaryOK,needed,Nat.add_assoc]

theorem invariant {S : Finset Word} (cap : S.card ≤ 9) {d w} (hw : Build S d w) :
    shape d w = true ∧ charge S (needed d w) := by
  induction hw with
  | start h => exact ⟨List.contains_iff_mem.mpr h,charge_unit S⟩
  | weaken _ ih =>
    have t := (steps c0 c1 c2 ch cl ih.1 ih.1).1
    simp only [U,Bool.and_eq_true] at t
    exact ⟨t.1.1.1,unary_sound cap t.1.1.2 ih.2 (by simp)⟩
  | flip _ m ih =>
    have t := (steps c0 c1 c2 ch cl ih.1 ih.1).1
    simp only [U,Bool.and_eq_true] at t
    exact ⟨t.1.2,unary_sound cap t.2 ih.2 (by simpa using m)⟩
  | both _ _ m ia ib =>
    have t := (steps c0 c1 c2 ch cl ia.1 ib.1).2
    simp only [B,Bool.and_eq_true] at t
    exact ⟨t.1.1.1,binary_sound cap t.1.1.2 ia.2 ib.2 m⟩
  | either _ _ m ia ib =>
    have t := (steps c0 c1 c2 ch cl ia.1 ib.1).2
    simp only [B,Bool.and_eq_true] at t
    exact ⟨t.1.2,binary_sound cap t.2 ia.2 ib.2 m⟩

theorem reject {S : Finset Word} (cap : S.card ≤ 9) (h : Build S 4 target) : False := by
  have t := (invariant c0 c1 c2 ch cl cap h).2
  simpa [needed,charge] using t
end Certificate

theorem lower (C : Circuit) (fan : FanInTwo C) (dep : C.depth 6 ≤ 4)
    (rep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
       (262706171014380 : Nat).testBit (tableIndex x)) : 10 ≤ C.size := by
  by_contra! h
  obtain ⟨S,hs,hb⟩ := priced C fan rep
  exact reject tiny0 tiny1 tiny2 finalHi finalLo (by omega : S.card ≤ 9) (grow hb dep)

theorem negative : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 8 ∧ C.depth 6 ≤ 4 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (262706171014380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C,fan,_,size,dep,rep⟩
  have p := lower C fan dep rep
  omega
end PEqualNP.Outside.Grant135919.Stock
