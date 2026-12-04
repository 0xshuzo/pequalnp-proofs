import Std.Tactic.BVDecide
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.Grant135919.Stock
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Word := BitVec 10
def raw : List Word := [984, 741, 150, 984, 736, 768]
def base : List Word := [0, 150, 736, 741, 768, 984, 1023]
def target : Word := 341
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
def sample (j : Fin 10) (i : Fin 6) : Bool := (raw.getD i.val 0).getLsbD j.val
theorem calibration : ∀ j : Fin 10, (262706171014380 : Nat).testBit (tableIndex (sample j))=target.getLsbD j.val := by decide +kernel

theorem grow {S : Finset Word} {d e : Nat} {w : Word} (h : Build S d w) (hle : d ≤ e) : Build S e w := by
  induction hle with
  | refl => exact h
  | step h' ih => exact Build.weaken ih

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def depthOfGate (ds : List Nat) (g : Gate) := (g.inputs.map (fun i => ds.getD i 0)).foldr max 0 + 1
def depthStep (ds : List Nat) (g : Gate) := ds ++ [depthOfGate ds g]
def Holds (S : Finset Word) (ds : List Nat) (bs : Fin 10 → List Bool) : Prop :=
  ∀ i, ∃ z, Build S (ds.getD i 0) z ∧ ∀ j : Fin 10, z.getLsbD j.val = (bs j).getD i false

theorem ones : ∀j : Fin 10, (1023:Word).getLsbD j.val = true := by decide +kernel
theorem gatePrice {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 10 → List Bool) (inv : Holds S ds bs)
    (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ z, Build (insert z S) (depthOfGate ds g) z ∧ ∀ j : Fin 10, z.getLsbD j.val =
      g.op.eval (g.inputs.map fun i => (bs j).getD i false) := by
  rcases g with ⟨op,pins⟩
  change op = .and ∨ op = .or ∨ op = .not at ops
  change pins.length ≤ 2 at arity
  cases pins with
  | nil =>
    rcases ops with rfl | rfl | rfl
    · exact ⟨1023, .weaken (.start (by decide)), ones⟩
    · exact ⟨0, .weaken (.start (by decide)), by intro j; simp [GateOp.eval]⟩
    · exact ⟨1023, .weaken (.start (by decide)), ones⟩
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

theorem extend {S : Finset Word} (g : Gate) (ds : List Nat) (bs : Fin 10 → List Bool)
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

theorem finish {S : Finset Word} (gs : List Gate) (ds : List Nat) (bs : Fin 10 → List Bool)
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
    let j : Fin 10 := ⟨i,hi⟩
    exact (he j).trans ((rep (sample j)).trans (calibration j))
  exact ⟨S,by simpa [Circuit.size] using hs,eq ▸ hw⟩


abbrev Trace := List Word
abbrev Requests := List Trace
def fingerprint (w : Word) : Nat := ((w ^^^ (w >>> 13) ^^^ (w >>> 29) ^^^ (w >>> 48)).toNat % 211)
def req1 (w : Word) : Requests :=
  match fingerprint w with
  | 29 => if w == 0x369 then [[0x369]] else [[]]
  | 39 => if w == 0x27 then [[0x27]] else [[]]
  | 44 => if w == 0xff then [[0xff]] else [[]]
  | 71 => if w == 0x11a then [[0x11a]] else if w == 0x2c0 then [[0x2c0]] else [[]]
  | 74 => if w == 0x396 then [[0x396]] else [[]]
  | 76 => if w == 0x11f then [[0x11f]] else [[]]
  | 90 => if w == 0x200 then [[0x200]] else [[]]
  | 125 => if w == 0x2f6 then [[0x2f6]] else [[]]
  | 126 => if w == 0x2f7 then [[0x2f7]] else [[]]
  | 128 => if w == 0x80 then [[0x80]] else [[]]
  | 132 => if w == 0x84 then [[0x84]] else [[]]
  | 144 => if w == 0x90 then [[0x90]] else [[]]
  | 146 => if w == 0x3de then [[0x3de]] else [[]]
  | 148 => if w == 0x3e0 then [[0x3e0]] else [[]]
  | 153 => if w == 0x3e5 then [[0x3e5]] else [[]]
  | 172 => if w == 0x3f8 then [[0x3f8]] else [[]]
  | 177 => if w == 0x3fd then [[0x3fd]] else [[]]
  | _ => [[]]
def req2 (w : Word) : Requests :=
  match fingerprint w with
  | 5 => if w == 0x5 then [[0x5,0x11f]] else if w == 0xd8 then [[0xd8,0xff]] else [[]]
  | 7 => if w == 0x280 then [[0x280,0x396],[0x80,0x200,0x280]] else if w == 0x7 then [[0x7,0x3f8],[0x7,0x27,0x11f]] else [[]]
  | 11 => if w == 0xde then [[0xde,0xff,0x3de]] else [[]]
  | 13 => if w == 0xe0 then [[0xe0,0xff]] else [[]]
  | 16 => if w == 0x10 then [[0x10,0x90,0x11f],[0x10,0x90,0x11a]] else [[]]
  | 18 => if w == 0xe5 then [[0xe5,0xff]] else [[]]
  | 20 => if w == 0x360 then [[0x360,0x369,0x3e0]] else [[]]
  | 21 => if w == 0x361 then [[0x361,0x369,0x3e5]] else [[]]
  | 22 => if w == 0x16 then [[0x16,0x11f]] else [[]]
  | 23 => if w == 0x17 then [[0x17,0x11f,0x2f7]] else [[]]
  | 28 => if w == 0x368 then [[0x368,0x369,0x3f8]] else [[]]
  | 29 => if w == 0x369 then [[0x369]] else [[]]
  | 31 => if w == 0x1f then [[0x1f,0x3e0],[0x1f,0xff,0x11f]] else [[]]
  | 35 => if w == 0x36f then [[0x90,0x36f],[0x27,0x369,0x36f]] else if w == 0xf6 then [[0xf6,0xff,0x2f6]] else [[]]
  | 36 => if w == 0xf7 then [[0xf7,0xff,0x2f7]] else [[]]
  | 37 => if w == 0xf8 then [[0xf8,0xff,0x3f8]] else [[]]
  | 42 => if w == 0xfd then [[0xfd,0xff,0x3fd]] else [[]]
  | 44 => if w == 0xff then [[0xff]] else [[]]
  | 45 => if w == 0x100 then [[0x100,0x11a],[0x100,0x11f]] else [[]]
  | 47 => if w == 0x37b then [[0x84,0x37b],[0x11a,0x369,0x37b]] else [[]]
  | 50 => if w == 0x105 then [[0x105,0x11f,0x3e5]] else [[]]
  | 51 => if w == 0x37f then [[0x80,0x37f],[0x11f,0x369,0x37f]] else [[]]
  | 54 => if w == 0x109 then [[0x109,0x2f6],[0x109,0x11f,0x369]] else [[]]
  | 63 => if w == 0x112 then [[0x112,0x11a,0x396]] else [[]]
  | 67 => if w == 0x116 then [[0x116,0x11f,0x396]] else [[]]
  | 71 => if w == 0x2c0 then [[0x2c0]] else [[]]
  | 74 => if w == 0x11d then [[0x11d,0x11f,0x3fd]] else [[]]
  | 75 => if w == 0x11e then [[0x11e,0x11f,0x3de]] else if w == 0x2c4 then [[0x2c4,0x3de],[0x84,0x2c0,0x2c4]] else [[]]
  | 76 => if w == 0x11f then [[0x11f]] else [[]]
  | 87 => if w == 0x2d0 then [[0x2d0,0x2f7],[0x2d0,0x2f6],[0x90,0x2c0,0x2d0]] else [[]]
  | 89 => if w == 0x1ff then [[0x1ff,0x200],[0xff,0x11a,0x1ff],[0xff,0x11f,0x1ff]] else [[]]
  | 93 => if w == 0x2d6 then [[0x2c0,0x2d6],[0x2d6,0x2f7,0x3de],[0x2d6,0x2f6,0x3de]] else [[]]
  | 105 => if w == 0x69 then [[0x69,0x396],[0x69,0xff,0x369]] else [[]]
  | 107 => if w == 0x3b7 then [[0x27,0x396,0x3b7]] else [[]]
  | 108 => if w == 0x13f then [[0x13f,0x2c0],[0x27,0x11a,0x13f],[0x27,0x11f,0x13f]] else [[]]
  | 116 => if w == 0x3c0 then [[0x3c0,0x3e0],[0x3c0,0x3e5],[0x2c0,0x3c0]] else [[]]
  | 120 => if w == 0x3c4 then [[0x3c4,0x3de,0x3e5]] else [[]]
  | 138 => if w == 0x3d6 then [[0x2c0,0x396,0x3d6]] else [[]]
  | 147 => if w == 0x3df then [[0x11f,0x3df]] else [[]]
  | 154 => if w == 0x240 then [[0x240,0x2c0,0x369]] else [[]]
  | 166 => if w == 0x31f then [[0x11f,0x31f]] else [[]]
  | 169 => if w == 0x3f5 then [[0x90,0x3e5,0x3f5]] else [[]]
  | 171 => if w == 0x3f7 then [[0x3e5,0x3f7],[0x2f7,0x3f7],[0x396,0x3f7]] else [[]]
  | 186 => if w == 0x260 then [[0x260,0x369]] else [[]]
  | 187 => if w == 0x261 then [[0x261,0x369]] else [[]]
  | 192 => if w == 0xc0 then [[0xc0,0xff,0x2c0]] else [[]]
  | 204 => if w == 0x19f then [[0x11f,0x19f]] else [[]]
  | 207 => if w == 0x348 then [[0x348,0x369]] else [[]]
  | _ => [[]]
def req3 (w : Word) : Requests :=
  match fingerprint w with
  | 17 => if w == 0x35d then [[0x11d,0x11f,0x348,0x35d,0x369,0x3fd],[0x11d,0x11f,0x240,0x2c0,0x35d,0x369,0x3fd]] else [[]]
  | 19 => if w == 0x35f then [[0x11f,0x348,0x35f,0x369],[0x80,0x11f,0x35f,0x37f,0x3df],[0x11f,0x35f,0x369,0x37f,0x3df],[0x1f,0x348,0x35f,0x369,0x3e0],[0x11f,0x240,0x2c0,0x35f,0x369]] else [[]]
  | 41 => if w == 0x375 then [[0x80,0x90,0x375,0x37f,0x3e5,0x3f5],[0x90,0x11f,0x369,0x375,0x37f,0x3e5,0x3f5]] else [[]]
  | 43 => if w == 0x377 then [[0x80,0x377,0x37f,0x396,0x3f7],[0x80,0x2f7,0x377,0x37f,0x3f7],[0x80,0x377,0x37f,0x3e5,0x3f7],[0x116,0x11f,0x261,0x369,0x377,0x396],[0x11f,0x369,0x377,0x37f,0x3e5,0x3f7],[0x11f,0x2f7,0x369,0x377,0x37f,0x3f7],[0x11f,0x369,0x377,0x37f,0x396,0x3f7],[0x16,0x11f,0x361,0x369,0x377,0x3e5],[0x116,0x11f,0x361,0x369,0x377,0x396,0x3e5],[0x17,0x11f,0x2f7,0x360,0x369,0x377,0x3e0],[0x17,0x11f,0x2f7,0x361,0x369,0x377,0x3e5]] else [[]]
  | 55 => if w == 0x1dd then [[0xd8,0xff,0x105,0x11f,0x1dd,0x3e5],[0xd8,0xff,0x11d,0x11f,0x1dd,0x3fd],[0xc0,0xff,0x11d,0x11f,0x1dd,0x2c0,0x3fd]] else [[]]
  | 57 => if w == 0x1df then [[0xd8,0xff,0x11f,0x1df],[0xff,0x11f,0x1df,0x1ff,0x3df],[0xde,0xff,0x11f,0x1df,0x3de],[0xc0,0xff,0x11f,0x1df,0x2c0],[0x11f,0x1df,0x1ff,0x200,0x3df],[0xde,0xff,0x109,0x1df,0x2f6,0x3de]] else [[]]
  | 64 => if w == 0x40 then [[0x40,0x69,0x2c0,0x396],[0x40,0x69,0x2d0,0x2f7,0x396],[0x40,0x69,0x396,0x3c0,0x3e5],[0x40,0x69,0x396,0x3c0,0x3e0],[0x40,0x69,0x2c4,0x396,0x3de],[0x40,0xc0,0xff,0x2c0,0x369],[0x40,0xe5,0xff,0x348,0x369],[0x40,0xff,0x240,0x2c0,0x369],[0x40,0xd8,0xff,0x261,0x369],[0x40,0x69,0xff,0x2c0,0x369],[0x40,0xd8,0xff,0x260,0x369],[0x40,0xe0,0xff,0x348,0x369],[0x40,0x69,0x2d0,0x2f6,0x396],[0x40,0x69,0xff,0x2d0,0x2f7,0x369],[0x40,0x1ff,0x200,0x240,0x2c0,0x369],[0x40,0x69,0x2d6,0x2f6,0x396,0x3de],[0x40,0xf6,0xff,0x2f6,0x348,0x369],[0x40,0xf7,0xff,0x2f7,0x348,0x369],[0x40,0x90,0xc0,0xff,0x2c0,0x36f],[0x40,0x69,0xff,0x369,0x3c0,0x3e0],[0x40,0xd8,0xff,0x360,0x369,0x3e0],[0x40,0x69,0x396,0x3c4,0x3de,0x3e5],[0x40,0x69,0xff,0x2d0,0x2f6,0x369],[0x40,0x69,0x2d6,0x2f7,0x396,0x3de],[0x40,0xde,0xff,0x261,0x369,0x3de],[0x40,0x84,0xc0,0xff,0x2c0,0x37b],[0x40,0xd8,0xff,0x361,0x369,0x3e5],[0x40,0x80,0xc0,0xff,0x2c0,0x37f],[0x40,0x69,0xff,0x369,0x3c0,0x3e5],[0x40,0xde,0xff,0x260,0x369,0x3de],[0x40,0x69,0xff,0x2c4,0x369,0x3de],[0x40,0x69,0xff,0x2d6,0x2f7,0x369,0x3de],[0x40,0xde,0xff,0x361,0x369,0x3de,0x3e5],[0x40,0xde,0xff,0x360,0x369,0x3de,0x3e0],[0x40,0x69,0xff,0x369,0x3c4,0x3de,0x3e5],[0x40,0x69,0xff,0x2d6,0x2f6,0x369,0x3de]] else [[]]
  | 66 => if w == 0x115 then [[0x90,0x115,0x11f,0x3e5,0x3f5],[0x115,0x11d,0x11f,0x396,0x3f7,0x3fd],[0x115,0x11d,0x11f,0x3e5,0x3f7,0x3fd],[0x10,0x90,0x105,0x115,0x11f,0x3e5],[0x115,0x11d,0x11f,0x2f7,0x3f7,0x3fd],[0x27,0x115,0x11d,0x11f,0x396,0x3b7,0x3fd]] else [[]]
  | 79 => if w == 0x1f5 then [[0x90,0x1f5,0x1ff,0x200,0x3e5,0x3f5],[0x90,0xff,0x11f,0x1f5,0x1ff,0x3e5,0x3f5],[0x90,0xff,0x11a,0x1f5,0x1ff,0x3e5,0x3f5]] else [[]]
  | 81 => if w == 0x1f7 then [[0x1f7,0x1ff,0x200,0x2f7,0x3f7],[0x1f7,0x1ff,0x200,0x396,0x3f7],[0x1f7,0x1ff,0x200,0x3e5,0x3f7],[0xff,0x11f,0x1f7,0x1ff,0x3e5,0x3f7],[0xff,0x11a,0x1f7,0x1ff,0x3e5,0x3f7],[0xff,0x11a,0x1f7,0x1ff,0x2f7,0x3f7],[0xf7,0xff,0x100,0x11a,0x1f7,0x2f7],[0xe5,0xff,0x112,0x11a,0x1f7,0x396],[0xe5,0xff,0x116,0x11f,0x1f7,0x396],[0xff,0x11a,0x1f7,0x1ff,0x396,0x3f7],[0xff,0x11f,0x1f7,0x1ff,0x2f7,0x3f7],[0xf7,0xff,0x100,0x11f,0x1f7,0x2f7],[0xff,0x11f,0x1f7,0x1ff,0x396,0x3f7],[0xf7,0xff,0x112,0x11a,0x1f7,0x2f7,0x396],[0xf7,0xff,0x105,0x11f,0x1f7,0x2f7,0x3e5],[0xf7,0xff,0x116,0x11f,0x1f7,0x2f7,0x396],[0xf6,0xff,0x105,0x11f,0x1f7,0x2f6,0x3e5]] else [[]]
  | 137 => if w == 0x3d5 then [[0x105,0x11f,0x2d0,0x2f7,0x3d5,0x3e5],[0x105,0x11f,0x2d0,0x2f6,0x3d5,0x3e5],[0x90,0x11f,0x3d5,0x3df,0x3e5,0x3f5],[0x90,0x105,0x11f,0x2c0,0x2d0,0x3d5,0x3e5]] else [[]]
  | 139 => if w == 0x3d7 then [[0x11f,0x396,0x3d7,0x3df,0x3f7],[0x11f,0x3d7,0x3df,0x3e5,0x3f7],[0x11f,0x2f7,0x3d7,0x3df,0x3f7],[0x105,0x11f,0x2c0,0x2d6,0x3d7,0x3e5],[0x5,0x11f,0x2c0,0x396,0x3d6,0x3d7],[0x7,0x2c0,0x396,0x3d6,0x3d7,0x3f8],[0x17,0x11f,0x2f7,0x3c0,0x3d7,0x3e0],[0x17,0x11f,0x2c0,0x2f7,0x3c0,0x3d7],[0x17,0x11f,0x2f7,0x3c0,0x3d7,0x3e5],[0x17,0x11f,0x2f7,0x3c4,0x3d7,0x3de,0x3e5],[0x105,0x11f,0x2d6,0x2f7,0x3d7,0x3de,0x3e5],[0x17,0x11f,0x2c0,0x2f7,0x396,0x3d6,0x3d7],[0x105,0x11f,0x2c0,0x396,0x3d6,0x3d7,0x3e5],[0x105,0x11f,0x2d6,0x2f6,0x3d7,0x3de,0x3e5],[0x7,0x27,0x11f,0x2c0,0x396,0x3d6,0x3d7]] else [[]]
  | 170 => if w == 0x17d then [[0x69,0x11d,0x11f,0x17d,0x396,0x3fd],[0x69,0xff,0x11d,0x11f,0x17d,0x369,0x3fd]] else [[]]
  | 172 => if w == 0x17f then [[0x17f,0x280,0x396],[0x80,0x17f,0x200,0x280],[0x69,0x11f,0x17f,0x396],[0x80,0x17f,0x1ff,0x200,0x37f],[0x69,0x13f,0x17f,0x2c0,0x396],[0x69,0xff,0x11f,0x17f,0x369],[0x80,0xff,0x11f,0x17f,0x1ff,0x37f],[0x80,0xff,0x11a,0x17f,0x1ff,0x37f],[0x69,0xff,0x13f,0x17f,0x2c0,0x369],[0x11f,0x17f,0x1ff,0x200,0x369,0x37f],[0x27,0x69,0x11a,0x13f,0x17f,0x396],[0xff,0x11f,0x17f,0x1ff,0x369,0x37f],[0x27,0x69,0xff,0x11a,0x13f,0x17f,0x369]] else [[]]
  | _ => [[]]
def one : List Word := [0x0,0x27,0x80,0x84,0x90,0x96,0xff,0x11a,0x11f,0x200,0x2c0,0x2e0,0x2e5,0x2f6,0x2f7,0x300,0x369,0x396,0x3d8,0x3de,0x3e0,0x3e5,0x3f8,0x3fd,0x3ff]
def two : List Word := [0x0,0x2,0x4,0x5,0x6,0x7,0x10,0x12,0x16,0x17,0x1a,0x1f,0x20,0x21,0x25,0x26,0x27,0x69,0x80,0x84,0x90,0x94,0x96,0xa7,0xb7,0xc0,0xd8,0xde,0xe0,0xe5,0xf6,0xf7,0xf8,0xfd,0xff,0x100,0x105,0x108,0x109,0x112,0x116,0x118,0x11a,0x11d,0x11e,0x11f,0x13f,0x19a,0x19e,0x19f,0x1ff,0x200,0x227,0x240,0x260,0x261,0x280,0x284,0x290,0x296,0x2c0,0x2c4,0x2d0,0x2d6,0x2e0,0x2e4,0x2e5,0x2e7,0x2f0,0x2f4,0x2f5,0x2f6,0x2f7,0x2ff,0x300,0x31a,0x31f,0x327,0x348,0x360,0x361,0x368,0x369,0x36f,0x37b,0x37f,0x380,0x384,0x390,0x394,0x396,0x39e,0x39f,0x3b7,0x3c0,0x3c4,0x3d6,0x3d8,0x3da,0x3dc,0x3de,0x3df,0x3e0,0x3e4,0x3e5,0x3e7,0x3e9,0x3ed,0x3f0,0x3f5,0x3f6,0x3f7,0x3f8,0x3f9,0x3fa,0x3fc,0x3fd,0x3fe,0x3ff]
def minHi : List Word := [0x17d,0x1dd,0x1f5,0x35d,0x375,0x3d5]
def maxLo : List Word := [0x40,0x115]
def hiFactors : List Word := [0x17d,0x17f,0x1dd,0x1df,0x1f5,0x1f7,0x35d,0x35f,0x375,0x377,0x3d5,0x3d7]
def loFactors : List Word := [0x40,0x115]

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
def shape : Nat → Word → Bool
  | 0,w => base.contains w
  | 1,w => one.contains w
  | 2,w => two.contains w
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
def block0 : List Word := [0x0,0x2,0x4,0x5,0x6,0x7,0x10,0x12,0x16,0x17,0x1a,0x1f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check0 : block0.all (rowCheck 2)=true := by decide +kernel
def block12 : List Word := [0x20,0x21,0x25,0x26,0x27,0x69,0x80,0x84,0x90,0x94,0x96,0xa7]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check12 : block12.all (rowCheck 2)=true := by decide +kernel
def block24 : List Word := [0xb7,0xc0,0xd8,0xde,0xe0,0xe5,0xf6,0xf7,0xf8,0xfd,0xff,0x100]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check24 : block24.all (rowCheck 2)=true := by decide +kernel
def block36 : List Word := [0x105,0x108,0x109,0x112,0x116,0x118,0x11a,0x11d,0x11e,0x11f,0x13f,0x19a]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check36 : block36.all (rowCheck 2)=true := by decide +kernel
def block48 : List Word := [0x19e,0x19f,0x1ff,0x200,0x227,0x240,0x260,0x261,0x280,0x284,0x290,0x296]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check48 : block48.all (rowCheck 2)=true := by decide +kernel
def block60 : List Word := [0x2c0,0x2c4,0x2d0,0x2d6,0x2e0,0x2e4,0x2e5,0x2e7,0x2f0,0x2f4,0x2f5,0x2f6]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check60 : block60.all (rowCheck 2)=true := by decide +kernel
def block72 : List Word := [0x2f7,0x2ff,0x300,0x31a,0x31f,0x327,0x348,0x360,0x361,0x368,0x369,0x36f]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check72 : block72.all (rowCheck 2)=true := by decide +kernel
def block84 : List Word := [0x37b,0x37f,0x380,0x384,0x390,0x394,0x396,0x39e,0x39f,0x3b7,0x3c0,0x3c4]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check84 : block84.all (rowCheck 2)=true := by decide +kernel
def block96 : List Word := [0x3d6,0x3d8,0x3da,0x3dc,0x3de,0x3df,0x3e0,0x3e4,0x3e5,0x3e7,0x3e9,0x3ed]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check96 : block96.all (rowCheck 2)=true := by decide +kernel
def block108 : List Word := [0x3f0,0x3f5,0x3f6,0x3f7,0x3f8,0x3f9,0x3fa,0x3fc,0x3fd,0x3fe,0x3ff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check108 : block108.all (rowCheck 2)=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem tiny2 : two.all (rowCheck 2)=true := by
  change (block0 ++ block12 ++ block24 ++ block36 ++ block48 ++ block60 ++ block72 ++ block84 ++ block96 ++ block108).all (rowCheck 2)=true
  simp only [List.all_append,check0,check12,check24,check36,check48,check60,check72,check84,check96,check108,Bool.and_self]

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
  | 2 => exact fromBank 2 c2 (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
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
