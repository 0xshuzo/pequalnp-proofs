import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135923_Refutation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Word := BitVec 10
def target : Word := 203
def raw : List Word := [257,26,576,18,924,992]
def base : List Word := [0,18,26,257,576,924,992,1023]
def one : List Word := [0,16,18,24,26,31,99,256,257,275,283,447,512,576,594,602,766,833,896,924,925,926,988,992,993,997,1005,1010,1018,1020,1023]
def two : List Word := [0,1,2,3,5,8,13,16,18,19,24,26,27,28,29,30,31,35,64,65,66,96,97,98,99,115,123,127,190,256,257,265,272,273,274,275,280,281,282,283,287,355,371,379,384,412,413,414,416,417,421,429,434,442,444,447,511,512,528,530,536,538,543,576,584,592,594,600,602,607,611,627,635,640,668,670,732,736,740,748,754,762,764,766,767,768,769,787,795,832,833,849,850,851,857,858,859,863,867,896,897,900,901,908,909,912,914,915,920,922,923,924,925,926,927,959,960,961,964,972,976,978,984,986,988,989,990,991,992,993,995,996,997,999,1000,1004,1005,1007,1008,1009,1010,1011,1013,1015,1016,1017,1018,1019,1020,1021,1022,1023]
def lo : List Word := [0,1,2,3,8,9,10,11,64,65,66,67,72,73,74,128]
def hi : List Word := [255,479,495,507,511,735,751,763,767,975,987,991,1003,1007,1019,1023]
def ok3 (w : Word) : Bool :=
  ((w &&& target != target) || hi.contains w) &&
  ((w ||| target != target) || lo.contains w) &&
  (w != ~~~target) && (w != target)

def permitted : Nat → Word → Bool
  | 0,w => base.contains w
  | 1,w => one.contains w
  | 2,w => two.contains w
  | 3,w => ok3 w
  | 4,w => w != target
  | _+5,_ => true

inductive Build : Nat → Word → Prop
  | start {w} : w∈base → Build 0 w
  | weaken {d w} : Build d w → Build (d+1) w
  | flip {d w} : Build d w → Build (d+1) (~~~w)
  | both {d u v} : Build d u → Build d v → Build (d+1) (u &&& v)
  | either {d u v} : Build d u → Build d v → Build (d+1) (u ||| v)

def sample (j : Fin 10) (i : Fin 6) : Bool := (raw.getD i.val 0).getLsbD j.val
theorem grow {d e : Nat} {w : Word} (h : Build d w) (hle : d ≤ e) : Build e w := by
  induction hle with
  | refl => exact h
  | step h' ih => exact Build.weaken ih

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def depthOfGate (ds : List Nat) (g : Gate) := (g.inputs.map (fun i => ds.getD i 0)).foldr max 0 + 1
def depthStep (ds : List Nat) (g : Gate) := ds ++ [depthOfGate ds g]
def Holds (ds : List Nat) (bs : Fin 10 → List Bool) : Prop :=
  ∀ i, ∃ z, Build (ds.getD i 0) z ∧ ∀ j : Fin 10, z.getLsbD j.val = (bs j).getD i false

theorem ones : ∀j : Fin 10, (1023:Word).getLsbD j.val = true := by decide +kernel
theorem gatePrice (g : Gate) (ds : List Nat) (bs : Fin 10 → List Bool) (inv : Holds ds bs)
    (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ z, Build (depthOfGate ds g) z ∧ ∀ j : Fin 10, z.getLsbD j.val =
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
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken hu, by intro j; simp [GateOp.eval,eu j]⟩
      · exact ⟨u, by simpa [depthOfGate] using Build.weaken hu, by intro j; simp [GateOp.eval,eu j]⟩
      · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip hu,
          by intro j; simp [GateOp.eval,BitVec.getLsbD_not,j.isLt,eu j]⟩
    | cons b tail =>
      cases tail with
      | cons c tail => simp at arity
      | nil =>
        obtain ⟨v,hv,ev⟩ := inv b
        have ua := grow hu (Nat.le_max_left (ds.getD a 0) (ds.getD b 0))
        have vb := grow hv (Nat.le_max_right (ds.getD a 0) (ds.getD b 0))
        rcases ops with rfl | rfl | rfl
        · exact ⟨u &&& v, by simpa [depthOfGate] using Build.both ua vb,
            by intro j; simp [GateOp.eval,eu j,ev j]⟩
        · exact ⟨u ||| v, by simpa [depthOfGate] using Build.either ua vb,
            by intro j; simp [GateOp.eval,eu j,ev j]⟩
        · exact ⟨~~~u, by simpa [depthOfGate] using Build.flip ua,
            by intro j; simp [GateOp.eval,BitVec.getLsbD_not,j.isLt,eu j]⟩

theorem snocD {α : Type} (s : List α) (v d : α) (i : Nat) :
    (s++[v]).getD i d = if i=s.length then v else s.getD i d := by
  rcases lt_trichotomy i s.length with h|h|h
  · rw [if_neg (by omega),List.getD_append _ _ _ _ h]
  · subst i; simp [List.getD_eq_getElem?_getD]
  · rw [if_neg (by omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem extend (g : Gate) (ds : List Nat) (bs : Fin 10 → List Bool)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds ds bs)
    (good : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Holds (depthStep ds g) (fun j => evalStep (bs j) g) := by
  intro i
  by_cases eq : i = ds.length
  · subst i
    obtain ⟨z,h,e⟩ := gatePrice g ds bs inv good.1 good.2
    exact ⟨z,by simpa [depthStep,snocD] using h, by intro j; simpa [evalStep,snocD,lens] using e j⟩
  · obtain ⟨z,h,e⟩ := inv i
    exact ⟨z,by simpa [depthStep,snocD,eq] using h, by intro j; simpa [evalStep,snocD,lens,eq] using e j⟩

theorem finish (gs : List Gate) (ds : List Nat) (bs : Fin 10 → List Bool)
    (good : ∀ g∈gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lens : ∀ j, (bs j).length = ds.length) (inv : Holds ds bs) :
    Holds (gs.foldl depthStep ds) (fun j => gs.foldl evalStep (bs j)) := by
  induction gs generalizing ds bs with
  | nil => exact inv
  | cons g tail ih =>
    exact ih (depthStep ds g) (fun j => evalStep (bs j) g)
      (fun q hq => good q (List.mem_cons_of_mem _ hq))
      (by intro j; simp [evalStep,depthStep,lens])
      (extend g ds bs lens inv (good g (List.mem_cons_self ..)))

theorem init : Holds (List.replicate 6 0) (fun j=>List.ofFn (sample j)) := by
  intro i
  have dep : (List.replicate 6 0).getD i (0:Nat)=0 := by
    by_cases h : i<6
    · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
    · rw [List.getD_eq_default _ _ (by simp;omega)]
  rw [dep]
  by_cases h : i<6
  · have hm : ∀ i : Fin 6, raw.getD i.val 0 ∈ base := by decide +kernel
    refine ⟨raw.getD i 0, .start (hm ⟨i,h⟩), ?_⟩
    intro j
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp [sample]
  · exact ⟨0, .start (by decide), by intro j; rw [List.getD_eq_default _ _ (by simp;omega)]; simp⟩

theorem priced (C : Circuit) (fan : FanInTwo C) :
    ∃ w, Build (C.depth 6) w ∧ ∀j : Fin 10, w.getLsbD j.val = C.eval (List.ofFn (sample j)) :=
  finish C.gates (List.replicate 6 0) (fun j => List.ofFn (sample j)) fan (by simp) init C.output

end PEqualNP.Outside.L_meta_135923_Refutation
