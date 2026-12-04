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

def closed (bank : List Word) (p : Word → Bool) : Bool :=
  bank.all (fun a => p a && p (~~~a) && bank.all (fun b=>p (a &&& b) && p (a ||| b)))
theorem first : closed base (permitted 1)=true := by decide +kernel
theorem second : closed one (permitted 2)=true := by decide +kernel
theorem third : closed two (permitted 3)=true := by decide +kernel
theorem finalAnd : hi.all (fun a=>hi.all (fun b=>(a &&& b)!=target))=true := by decide +kernel
theorem finalOr : lo.all (fun a=>lo.all (fun b=>(a ||| b)!=target))=true := by decide +kernel

theorem fourth (a b : Word) (ha : ok3 a=true) (hb : ok3 b=true) :
    a≠target ∧ ~~~a≠target ∧ (a &&& b)≠target ∧ (a ||| b)≠target := by
  simp only [ok3,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,List.contains_iff_mem] at ha hb
  refine ⟨ha.2,?_,?_,?_⟩
  · intro hn
    have hh := congrArg (fun w : Word=> ~~~w) hn
    exact ha.1.2 (by simpa using hh)
  · intro eq
    have suba : a &&& target=target := by rw [←eq]; simp [←BitVec.and_assoc]
    have subb : b &&& target=target := by rw [←eq]; simp [BitVec.and_left_comm]
    have h := List.all_eq_true.mp (List.all_eq_true.mp finalAnd a (ha.1.1.1.resolve_left (by simpa using suba))) b
      (hb.1.1.1.resolve_left (by simpa using subb))
    simpa [eq] using h
  · intro eq
    have suba : a ||| target=target := by rw [←eq]; simp [←BitVec.or_assoc]
    have subb : b ||| target=target := by rw [←eq]; simp [BitVec.or_left_comm]
    have h := List.all_eq_true.mp (List.all_eq_true.mp finalOr a (ha.1.1.2.resolve_left (by simpa using suba))) b
      (hb.1.1.2.resolve_left (by simpa using subb))
    simpa [eq] using h

theorem applyClosed {s : List Word} {p : Word → Bool} (h : closed s p=true)
    {a b : Word} (ha : a∈s) (hb : b∈s) :
    p a=true ∧ p (~~~a)=true ∧ p (a &&& b)=true ∧ p (a ||| b)=true := by
  have one := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true] at one
  exact ⟨one.1.1,one.1.2,(by simpa only [Bool.and_eq_true] using List.all_eq_true.mp one.2 b hb)⟩

theorem step {d : Nat} {a b : Word} (ha : permitted d a=true) (hb : permitted d b=true) :
    permitted (d+1) a=true ∧ permitted (d+1) (~~~a)=true ∧
    permitted (d+1) (a &&& b)=true ∧ permitted (d+1) (a ||| b)=true := by
  match d with
  | 0 => exact applyClosed first (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 1 => exact applyClosed second (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 2 => exact applyClosed third (List.contains_iff_mem.mp ha) (List.contains_iff_mem.mp hb)
  | 3 => simpa only [permitted,bne_iff_ne] using fourth a b ha hb
  | n+4 => simp [permitted,Nat.add_assoc]

theorem sound {d : Nat} {w : Word} (h : Build d w) : permitted d w=true := by
  induction h with
  | start hw => exact List.contains_iff_mem.mpr hw
  | weaken _ ih => exact (step ih ih).1
  | flip _ ih => exact (step ih ih).2.1
  | both _ _ ia ib => exact (step ia ib).2.2.1
  | either _ _ ia ib => exact (step ia ib).2.2.2

theorem reject : ¬Build 4 target := by
  intro h
  have p := sound h
  simp [permitted] at p

def sample (j : Fin 10) (i : Fin 6) : Bool := (raw.getD i.val 0).getLsbD j.val
theorem calibration : ∀ j : Fin 10, (1688841270657022 : Nat).testBit (tableIndex (sample j))=target.getLsbD j.val := by decide +kernel

end PEqualNP.Outside.L_meta_135923_Refutation
