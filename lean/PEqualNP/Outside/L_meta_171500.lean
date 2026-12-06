import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171500_aux

open CircuitLowerBounds
abbrev T := BitVec 7
def goal : T := 89
def initial : List T := [0,127,3,12,112,21,40,66]
def bit (a : T) : Nat := 1 <<< a.toNat
def pair (a b : T) : Nat := bit (a &&& b) ||| bit (a ||| b)
def pairs (w : List T) (z : T) : Nat :=
  w.foldr (fun a m => pair a z ||| m) (bit z)
def initPairs : Nat := initial.foldr (fun a m => pairs initial a ||| m) 0
def enemies (a : T) : Nat := (#[618970019642690137449562112, 928455029464035206174343168, 0, 0, 0, 0, 0, 0, 621387871281919395798974464, 932081806922879093698461696, 0, 0, 0, 0, 0, 0, 618979464375655876739989504, 928469196563483815109984256, 0, 0, 0, 0, 0, 0, 621397352908373282508505088, 932096029362559923762757632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137483116544, 928455029464035206224674816, 0, 0, 0, 0, 0, 0, 621387871281919395832659968, 932081806922879093748989952, 0, 0, 0, 0, 0, 0, 618979464375655876773544448, 928469196563483815160316672, 0, 0, 0, 0, 0, 0, 621397352908373282542191106, 225968759336361276072995731717235081987, 0, 45193751867209630012655172386174271488, 0, 13292279960944008827251521290051256320, 0, 2658455992188801765450304258010251264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52612451669628661683212779520, 0, 10522490333925732336642555904, 0, 3094850098213450687247810560, 0, 618970019642690137449562112] : Array Nat)[a.toNat]?.getD 0
def initEnemies : Nat := initial.foldr (fun a m => enemies a ||| m) (bit goal)
def results (w : List T) : List T :=
  w.flatMap fun a => w.flatMap fun b => [a &&& b, a ||| b]
def fresh (w : List T) : List T :=
  ((results w).eraseDups).filter fun z => !(w.contains z)
def verify : Nat → List T → Nat → Nat → Bool
  | 0,_,m,d => m &&& d == 0
  | n+1,w,m,d => verify n w m d && (fresh w).all (fun z =>
      verify n (z::w) (m ||| pairs w z) (d ||| enemies z))

def choice (a b z : T) : Prop := z = a &&& b ∨ z = a ||| b
def listed (w : List T) (z : T) : Prop := ∃ a ∈ w, ∃ b ∈ w, choice a b z
def Safe : Nat → List T → Prop
  | 0,w => goal ∉ w
  | n+1,w => Safe n w ∧ ∀ z, listed w z → z ∉ w → Safe n (z::w)

def Carries (m : Nat) (z : T) : Prop := m.testBit z.toNat = true
def PairInv (w : List T) (m : Nat) : Prop := ∀ z, listed w z → Carries m z
def EnemyInv (w : List T) (d : Nat) : Prop :=
  Carries d goal ∧ ∀ a ∈ w, ∀ b, choice a b goal → Carries d b

theorem bit_self (z : T) : Carries (bit z) z := by simp [Carries, bit, Nat.testBit_shiftLeft]
theorem left_or {m n : Nat} {z : T} (h : Carries m z) : Carries (m ||| n) z := by
  simp [Carries, Nat.testBit_or, show m.testBit z.toNat = true from h]
theorem right_or {m n : Nat} {z : T} (h : Carries n z) : Carries (m ||| n) z := by
  simp [Carries, Nat.testBit_or, show n.testBit z.toNat = true from h]
theorem pair_good (a b z : T) (h : choice a b z) : Carries (pair a b) z := by
  rcases h with rfl | rfl
  · exact left_or (bit_self _)
  · exact right_or (bit_self _)
theorem swap {a b z : T} (h : choice a b z) : choice b a z := by
  simpa [choice, BitVec.and_comm b a, BitVec.or_comm b a] using h
theorem fold_has {w : List T} {f : T → Nat} {k : Nat} {z a : T} (ha : a ∈ w) (h : Carries (f a) z) :
    Carries (w.foldr (fun b m => f b ||| m) k) z := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact left_or h
    · exact right_or (ih ha)
theorem fold_base (w : List T) (f : T → Nat) {k : Nat} {z : T} (h : Carries k z) :
    Carries (w.foldr (fun b m => f b ||| m) k) z := by
  induction w with
  | nil => exact h
  | cons b w ih => exact right_or ih
set_option maxHeartbeats 0 in
theorem enemy_good : ∀ a b : T, choice a b goal → Carries (enemies a) b := by
  unfold choice Carries
  decide +kernel
theorem pair_start : PairInv initial initPairs := by
  rintro z ⟨a,ha,b,hb,h⟩
  apply fold_has (f := pairs initial) (k := 0) ha
  exact fold_has (f := fun t => pair t a) hb (pair_good _ _ _ (swap h))
theorem enemy_start : EnemyInv initial initEnemies := by
  exact ⟨fold_base _ _ (bit_self _), fun a ha b h => fold_has ha (enemy_good a b h)⟩
theorem pairs_extend {w : List T} {m : Nat} (hm : PairInv w m) (x : T) :
    PairInv (x::w) (m ||| pairs w x) := by
  rintro z ⟨a,ha,b,hb,h⟩
  rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
  · subst a
    subst b
    have hz : z = x := by simpa [choice] using h
    subst z
    exact right_or (fold_base _ _ (bit_self x))
  · subst a
    exact right_or (fold_has (f := fun t => pair t x) hb (pair_good _ _ _ (swap h)))
  · subst b
    exact right_or (fold_has (f := fun t => pair t x) ha (pair_good _ _ _ h))
  · exact left_or (hm z ⟨a,ha,b,hb,h⟩)
theorem enemies_extend {w : List T} {d : Nat} (hd : EnemyInv w d) (x : T) :
    EnemyInv (x::w) (d ||| enemies x) := by
  refine ⟨left_or hd.1, ?_⟩
  intro a ha b h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact right_or (enemy_good _ _ h)
  · exact left_or (hd.2 a ha b h)
theorem listed_self {w : List T} {a : T} (ha : a ∈ w) : listed w a :=
  ⟨a,ha,a,ha,Or.inl (by simp)⟩
theorem safe2 {w : List T} {m d : Nat} (hm : PairInv w m) (hd : EnemyInv w d)
    (hz : m &&& d = 0) : Safe 2 w := by
  have incompatible (a : T) (ha : listed w a) (hb : Carries d a) : False := by
    have := congrArg (fun x : Nat => x.testBit a.toNat) hz
    simp [Nat.testBit_and, show m.testBit a.toNat = true from hm _ ha,
      show d.testBit a.toNat = true from hb] at this
  have old : goal ∉ w := fun hg => incompatible _ (listed_self hg) hd.1
  have forbidden (x : T) (hx : listed w x) : goal ∉ x::w := by
    rintro h
    rcases List.mem_cons.mp h with rfl | h
    · exact incompatible _ hx hd.1
    · exact old h
  refine ⟨⟨old, fun x hx _ => forbidden x hx⟩, ?_⟩
  intro x hx _
  refine ⟨forbidden _ hx, ?_⟩
  rintro y ⟨a,ha,b,hb,hab⟩ _ h
  rcases List.mem_cons.mp h with rfl | h
  · rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · subst a
      subst b
      have eq : goal = x := by simpa [choice] using hab
      exact forbidden x hx (List.mem_cons.mpr (Or.inl eq))
    · subst a
      exact incompatible _ hx (hd.2 _ hb _ (swap hab))
    · subst b
      exact incompatible _ hx (hd.2 _ ha _ hab)
    · exact incompatible _ ⟨a,ha,b,hb,hab⟩ hd.1
  · exact forbidden _ hx h
theorem valid {n : Nat} {w : List T} {m d : Nat} (hm : PairInv w m) (hd : EnemyInv w d)
    (hv : verify n w m d = true) : Safe (n+2) w := by
  induction n generalizing w m d with
  | zero => exact safe2 hm hd (by simpa [verify] using hv)
  | succ n ih =>
    simp only [verify, Bool.and_eq_true, List.all_eq_true] at hv
    refine ⟨ih hm hd hv.1, ?_⟩
    rintro z ⟨a,ha,b,hb,h⟩ hn
    have hmem : z ∈ fresh w := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_eraseDups.mpr ?_, by simpa using hn⟩
      apply List.mem_flatMap.mpr
      refine ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, ?_⟩⟩
      simpa [choice] using h
    exact ih (pairs_extend hm _) (enemies_extend hd _) (hv.2 z hmem)

def isAnd : GateOp → Bool
  | .and => true
  | _ => false
def signal (w : List T) (g : Gate) : T :=
  match g.inputs with
  | [] => if isAnd g.op then 127 else 0
  | [i] => w.getD i 0
  | i::j::_ => if isAnd g.op then w.getD i 0 &&& w.getD j 0 else w.getD i 0 ||| w.getD j 0
def run (gs : List Gate) (w : List T) := gs.foldl (fun u g => u ++ [signal u g]) w
def supported (w pool : List T) := ∀ a ∈ w, a ∈ pool
theorem read_supported {w pool : List T} (hw : supported w pool) (h0 : (0:T) ∈ pool) (i : Nat) :
    w.getD i 0 ∈ pool := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hw _ (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ i)] using h0

theorem signal_listed {w pool : List T} (hw : supported w pool)
    (h0 : (0:T) ∈ pool) (h1 : (127:T) ∈ pool) (g : Gate) : listed pool (signal w g) := by
  have rd := read_supported hw h0
  cases g with
  | mk op ins =>
    cases ins with
    | nil =>
      simp only [signal]
      split <;> apply listed_self <;> assumption
    | cons i tail =>
      cases tail with
      | nil => exact listed_self (rd i)
      | cons j tail =>
        refine ⟨_, rd i, _, rd j, ?_⟩
        simp only [signal]
        split <;> simp [choice]

theorem safe_old {n : Nat} {pool : List T} (h : Safe n pool) : goal ∉ pool := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem excludes (gs : List Gate) {n : Nat} {pool w : List T} (hs : Safe n pool)
    (hw : supported w pool) (h0 : (0:T) ∈ pool) (h1 : (127:T) ∈ pool) (hlen : gs.length ≤ n) :
    goal ∉ run gs w := by
  induction gs generalizing n pool w with
  | nil => exact fun hm => safe_old hs (hw _ hm)
  | cons g gs ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have hl : gs.length ≤ n := by simpa using hlen
      let z := signal w g
      change goal ∉ run gs (w ++ [z])
      by_cases hz : z ∈ pool
      · apply ih hs.1 _ h0 h1 hl
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hw _ ha
        · exact (List.mem_singleton.mp ha) ▸ hz
      · apply ih (hs.2 z (signal_listed hw h0 h1 g) hz) _ (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h1) hl
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_cons_of_mem _ (hw _ ha)
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha))

def project (i : Fin 7) (x : T) := x.getLsbD i.val
theorem mapped_read (i : Fin 7) (w : List T) (j : Nat) :
    project i (w.getD j 0) = (w.map (project i)).getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? <;> simp [project]
theorem signal_spec (i : Fin 7) (w : List T) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    project i (signal w g) = g.op.eval (g.inputs.map fun j => (w.map (project i)).getD j false) := by
  obtain ⟨op,ins⟩ := g
  rcases hg with ⟨hop,hlen⟩
  change op = .and ∨ op = .or at hop
  have one : project i 127 = true := by revert i; decide
  have zero : project i 0 = false := by simp [project]
  have projAnd (a b : T) : project i (a &&& b) = (project i a && project i b) := BitVec.getLsbD_and
  have projOr (a b : T) : project i (a ||| b) = (project i a || project i b) := BitVec.getLsbD_or
  have rd (a : Nat) : project i ((w[a]?).getD 0) = (Option.map (project i) w[a]?).getD false := by
    cases w[a]? <;> simp [project]
  rcases hop with rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;>
    simp_all [signal, isAnd, GateOp.eval, List.all, List.any]

theorem run_spec (i : Fin 7) (gs : List Gate) (w : List T)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (run gs w).map (project i) =
      gs.foldl (fun u (g : Gate) => u ++ [g.op.eval (g.inputs.map fun j => u.getD j false)]) (w.map (project i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [run, List.foldl_cons]
    rw [← run]
    rw [ih _ (fun g' h => hg g' (List.mem_cons_of_mem _ h))]
    simp [signal_spec i w g (hg g (by simp))]

def wires : List T := [0,0,3,12,112,21,40,66,0,0]
def row : Fin 7 → Fin 5 := ![2,2,3,3,4,4,4]
def col : Fin 7 → Fin 5 := ![0,2,0,1,0,1,2]
theorem samples : ∀ i : Fin 7, wires.map (project i) = Represents.oneEach (row i) (col i) := by decide +kernel
theorem answers : ∀ i : Fin 7, project i goal = (5309440 : Nat).testBit (5*(row i).val+(col i).val) := by decide +kernel

theorem contradiction (cert : Safe 5 initial) (C : Circuit) (hc : MetaComplexity.Monotone2 C)
    (hl : C.size ≤ 5) (hf : Represents.Represents (fun u v : Fin 5 => (5309440 : Nat).testBit (5*u.val+v.val)) C) : False := by
  let out := (run C.gates wires).getD C.output 0
  have equiv (i : Fin 7) : project i out = C.eval (Represents.oneEach (row i) (col i)) := by
    change project i ((run C.gates wires).getD C.output 0) = _
    rw [mapped_read, run_spec i C.gates wires hc, samples]
    rfl
  have e : out = goal := BitVec.eq_of_getLsbD_eq fun i hi =>
    (equiv ⟨i,hi⟩).trans ((hf _ _).trans (answers ⟨i,hi⟩).symm)
  have incl : supported wires initial := by
    intro a ha
    simp [wires] at ha
    simp [initial]
    tauto
  have absent := excludes C.gates cert incl (by decide) (by decide) hl
  have hg : goal ≠ (0 : T) := by decide
  by_cases h : C.output < (run C.gates wires).length
  · have hm : out ∈ run C.gates wires := by
      dsimp [out]
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    exact absent (e ▸ hm)
  · have zero : out = 0 := by
      simp [out, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (run C.gates wires).length ≤ C.output)]
    exact hg (e.symm.trans zero)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem skipCert : verify 2 initial initPairs initEnemies = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert0 : verify 2 (15 :: initial) (initPairs ||| pairs initial 15) (initEnemies ||| enemies 15) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert1 : verify 2 (115 :: initial) (initPairs ||| pairs initial 115) (initEnemies ||| enemies 115) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert2 : verify 2 (1 :: initial) (initPairs ||| pairs initial 1) (initEnemies ||| enemies 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert3 : verify 2 (23 :: initial) (initPairs ||| pairs initial 23) (initEnemies ||| enemies 23) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert4 : verify 2 (43 :: initial) (initPairs ||| pairs initial 43) (initEnemies ||| enemies 43) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert5 : verify 2 (2 :: initial) (initPairs ||| pairs initial 2) (initEnemies ||| enemies 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert6 : verify 2 (67 :: initial) (initPairs ||| pairs initial 67) (initEnemies ||| enemies 67) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert7 : verify 2 (124 :: initial) (initPairs ||| pairs initial 124) (initEnemies ||| enemies 124) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert8 : verify 2 (4 :: initial) (initPairs ||| pairs initial 4) (initEnemies ||| enemies 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert9 : verify 2 (29 :: initial) (initPairs ||| pairs initial 29) (initEnemies ||| enemies 29) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert10 : verify 2 (8 :: initial) (initPairs ||| pairs initial 8) (initEnemies ||| enemies 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert11 : verify 2 (44 :: initial) (initPairs ||| pairs initial 44) (initEnemies ||| enemies 44) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert12 : verify 2 (78 :: initial) (initPairs ||| pairs initial 78) (initEnemies ||| enemies 78) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert13 : verify 2 (16 :: initial) (initPairs ||| pairs initial 16) (initEnemies ||| enemies 16) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert14 : verify 2 (117 :: initial) (initPairs ||| pairs initial 117) (initEnemies ||| enemies 117) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert15 : verify 2 (32 :: initial) (initPairs ||| pairs initial 32) (initEnemies ||| enemies 32) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert16 : verify 2 (120 :: initial) (initPairs ||| pairs initial 120) (initEnemies ||| enemies 120) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert17 : verify 2 (64 :: initial) (initPairs ||| pairs initial 64) (initEnemies ||| enemies 64) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert18 : verify 2 (114 :: initial) (initPairs ||| pairs initial 114) (initEnemies ||| enemies 114) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert19 : verify 2 (61 :: initial) (initPairs ||| pairs initial 61) (initEnemies ||| enemies 61) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert20 : verify 2 (87 :: initial) (initPairs ||| pairs initial 87) (initEnemies ||| enemies 87) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert21 : verify 2 (106 :: initial) (initPairs ||| pairs initial 106) (initEnemies ||| enemies 106) = true := by decide +kernel
theorem checked : verify 3 initial initPairs initEnemies = true := by
  change (_ && _) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨skipCert, ?_⟩
  have split : fresh initial = [15, 115, 1, 23, 43, 2, 67, 124, 4, 29, 8, 44, 78, 16, 117, 32, 120, 64, 114, 61, 87, 106] := by decide +kernel
  rw [split]
  simp only [List.all_cons, List.all_nil, Bool.and_true, cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21]

end PEqualNP.Outside.L_meta_171500_aux

open PEqualNP.Outside.L_meta_171500_aux in
theorem PEqualNP.Outside.L_meta_171500 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (5309440 : ℕ).testBit (5 * u.val + v.val)) 5)) := by
  rintro ⟨C, hc, hl, hf⟩
  exact contradiction (valid pair_start enemy_start checked) C hc hl hf
