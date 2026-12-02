import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750_aux.Weak

abbrev Dom := Array Nat
abbrev Val := Fin 32
def profiles : Array Nat := #[0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63]
def initial : Dom := #[65537,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,131074,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,524296,4294967295,4294967295,4294967295,8388736,2147516416]
def table : Array (Array Nat) := #[#[4294967294,4294967293,4294967291,4294967287,4294967279,4294967263,4294967231,4294967167,4294967039,4294966783,4294966271,4294965247,4294963199,4294959103,4294950911,4294934527,4294901759,4294836223,4294705151,4294443007,4293918719,4292870143,4290772991,4286578687,4278190079,4261412863,4227858431,4160749567,4026531839,3758096383,3221225471,2147483647],#[4294967294,2863311528,3435973832,2290649216,4042322144,2694881408,3233857664,2155905024,4278255104,2852169728,3422603264,2281734144,4026589184,2684387328,3221258240,2147483648,4294836224,2863136768,3435659264,2290089984,4041211904,2692743168,3229614080,2147483648,4261412864,2818572288,3355443200,2147483648,3758096384,2147483648,2147483648,0],#[0,1,1,7,1,19,21,127,1,259,261,1807,273,4915,5461,32767,1,65539,65541,458767,65553,1245235,1376341,8323327,65793,16974595,17106181,118427407,17895697,322122547,357913941,2147483647]]
def relation (i j : Nat) : Nat :=
  let x := profiles[i]?.getD 0
  let y := profiles[j]?.getD 0
  if x &&& y = x then 1 else if x &&& y = y then 2 else 0

def allowed (r v : Nat) : Nat := ((table[r]?.getD #[])[v]?).getD 0
def filter (r domain other : Nat) (vs : List Nat) : Nat :=
  vs.foldl (fun acc v => if domain.testBit v && (allowed r v &&& other != 0)
    then acc ||| (1 <<< v) else acc) 0
def arc (d : Dom) (ij : Nat × Nat) : Dom :=
  let i := ij.1
  let j := ij.2
  d.setIfInBounds i (filter (relation i j) (d[i]?.getD 0) (d[j]?.getD 0) (List.range 32))
def branch (d : Dom) (i : Nat) (fn : Nat → Dom → Bool) : Bool :=
  (List.range 32).all (fun v => !(d[i]?.getD 0).testBit v ||
    fn v (d.setIfInBounds i (1 <<< v)))

end PEqualNP.Outside.L_meta_9750_aux.Weak
namespace PEqualNP.Outside.L_meta_9750_aux.Weak
abbrev Label := Fin 23 → Fin 32
def Admits (d : Dom) (z : Label) := ∀ i : Fin 23, (d[i.val]?.getD 0).testBit (z i).val = true
def Compatible (z : Label) := ∀ i j : Fin 23, i ≠ j → (allowed (relation i.val j.val) (z i).val).testBit (z j).val = true
def Sat (d : Dom) := ∃ z, Compatible z ∧ Admits d z
lemma onebit (a : Nat) : (1 <<< a).testBit a=true := by simp [Nat.one_shiftLeft,Nat.testBit_two_pow]
lemma hit (x y b : ℕ) (hx : x.testBit b=true) (hy : y.testBit b=true) : x &&& y ≠ 0 := by
  intro eq
  have t := congrArg (fun w : Nat=>w.testBit b) eq
  simp [Nat.testBit_and,hx,hy] at t
lemma kept (r dom other a : ℕ) (ha : a < 32) (old : dom.testBit a=true) (pair : allowed r a &&& other ≠ 0) :
    (filter r dom other (List.range 32)).testBit a=true := by
  let add (acc v : Nat) := if dom.testBit v && (allowed r v &&& other != 0) then acc ||| (1 <<< v) else acc
  have keep (vs : List Nat) (acc : Nat) (h : acc.testBit a=true ∨ a ∈ vs) : (vs.foldl add acc).testBit a=true := by
    induction vs generalizing acc with
    | nil => simpa using h
    | cons v vs ih =>
      simp only [List.foldl_cons]
      apply ih
      by_cases eq : v=a
      · subst v;left;simp [add,old,pair,Nat.testBit_or,onebit]
      · rcases h with p | p
        · left;unfold add;split <;> simp [Nat.testBit_or,p]
        · right;exact (List.mem_cons.mp p).resolve_left (Ne.symm eq)
  exact keep _ 0 (Or.inr (List.mem_range.mpr ha))
lemma update {d : Dom} {z : Label} (hd : Admits d z) (i : Fin 23) (val : Nat) (h : val.testBit (z i).val=true) :
    Admits (d.setIfInBounds i.val val) z := by
  intro a
  have ai : a.val < d.size := by
    by_contra hn
    have no : d[a.val]?=none := Array.getElem?_eq_none (by omega)
    have hp := hd a
    rw [no] at hp;simp at hp
  have ii : i.val < d.size := by
    by_contra hn
    have no : d[i.val]?=none := Array.getElem?_eq_none (by omega)
    have hp := hd i
    rw [no] at hp;simp at hp
  by_cases eq : i=a
  · subst a;simpa [Array.setIfInBounds,ii] using h
  · have ne : i.val≠a.val := fun h=>eq (Fin.ext h)
    simpa [Array.setIfInBounds,ii,ne,Ne.symm ne] using hd a
lemma arc_valid {d : Dom} {z : Label} (c : Compatible z) (hd : Admits d z) (ij : Nat×Nat)
    (clean : ij.1 < 23 ∧ ij.2 < 23 ∧ ij.1≠ij.2) : Admits (arc d ij) z := by
  let i : Fin 23 := ⟨ij.1,clean.1⟩
  let j : Fin 23 := ⟨ij.2,clean.2.1⟩
  have neq : i≠j := fun e=>clean.2.2 (congrArg Fin.val e)
  exact update hd i _ (kept _ _ _ (z i).val (z i).isLt (hd i) (hit _ _ (z j).val (c i j neq) (hd j)))
lemma fold_valid (ops : List (Nat×Nat)) (clean : ∀ a ∈ ops,a.1 < 23 ∧ a.2 < 23 ∧ a.1≠a.2) (d : Dom) (s : Sat d) : Sat (ops.foldl arc d) := by
  obtain ⟨z,c,init⟩ := s
  refine ⟨z,c,?_⟩
  induction ops generalizing d with
  | nil => exact init
  | cons a ops ih => exact ih (fun q h=>clean q (List.mem_cons_of_mem _ h)) _ (arc_valid c init a (clean a (by simp)))
lemma empty_reject (i : Fin 23) (d : Dom) (h : d[i.val]?.getD 0 == 0) : ¬Sat d := by
  rintro ⟨z,c,mem⟩
  have e := mem i
  rw [beq_iff_eq.mp h] at e;simp at e
lemma branch_reject (i : Fin 23) (d : Dom) (f : Nat→Dom→Bool)
    (reject : ∀ v w,f v w=true → ¬Sat w) (h : branch d i.val f=true) : ¬Sat d := by
  rintro ⟨z,c,mem⟩
  let v := (z i).val
  have choose := List.all_eq_true.mp h v (List.mem_range.mpr (z i).isLt)
  have allowed' := mem i
  have ch : f v (d.setIfInBounds i.val (1 <<< v))=true := by simpa [v,allowed'] using choose
  exact reject v _ ch ⟨z,c,update mem i _ (onebit v)⟩
end PEqualNP.Outside.L_meta_9750_aux.Weak
namespace PEqualNP.Outside.L_meta_9750_aux.Weak
def step424 (d : Dom) : Bool :=
  let s := [(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(5,2),(6,0),(6,3),(6,4),(7,0),(8,0),(8,1),(9,0),(9,7),(10,0),(10,7),(11,0),(11,8),(12,0),(12,7),(13,0),(13,7),(14,0),(14,2),(15,0),(15,13),(16,0),(16,3),(17,0),(18,0),(18,4),(19,0),(19,3),(19,17),(20,0),(20,3),(20,9),(20,16),(20,19),(21,0),(22,0),(1,7),(2,7),(3,7),(4,3),(4,17),(5,3),(5,17),(6,3),(6,5),(6,21),(8,17),(9,3),(10,9),(11,9),(11,21),(12,3),(12,9),(13,10),(13,12),(14,10),(14,17)].foldl arc d
  s[14]?.getD 0 == 0
def step423 (d : Dom) : Bool :=
  let s := [(1,7),(2,7),(3,7),(4,7),(5,7),(6,5),(8,7),(9,7),(10,7),(11,7),(11,8),(12,7),(13,7),(14,7),(15,7),(15,13),(16,7),(17,7),(18,7),(18,8),(19,7),(19,17),(20,17),(20,19),(21,7),(22,7),(1,8),(2,14),(4,17),(4,18),(5,17),(6,17),(6,21),(8,17),(9,10),(10,17),(11,10),(11,21),(12,13),(13,10),(13,17),(14,10),(14,17)].foldl arc d
  s[14]?.getD 0 == 0
def step422 (d : Dom) : Bool :=
  let s := [(4,3),(5,3),(6,3),(6,4),(16,3),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step421 (d : Dom) : Bool :=
  let s := [(1,3),(2,3),(4,3),(5,3),(6,3),(6,4),(8,3),(8,4),(9,3),(10,3),(10,5),(11,4),(11,5),(11,6),(12,3),(13,3),(13,4),(14,3),(14,5),(15,4),(15,5),(15,6),(16,3),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step420 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(2,14),(8,14),(8,15),(12,8),(13,8),(13,15)].foldl arc d
  s[13]?.getD 0 == 0
def step419 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15),(1,11),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step418 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step417 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step416 (d : Dom) : Bool :=
  let s := [(1,2),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step417 e
    | 10 => step418 e
    | _ => false)
def step415 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 2 => step416 e
    | 6 => step419 e
    | _ => false)
def step414 (d : Dom) : Bool :=
  let s := [(8,16),(13,16),(20,16),(1,8),(11,20),(12,13),(15,20),(2,15),(9,11),(10,11),(14,15)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step415 e
    | 5 => step420 e
    | _ => false)
def step413 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step412 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step411 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11),(2,15),(14,2),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step412 e
    | 20 => step413 e
    | _ => false)
def step410 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step409 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step408 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step409 e
    | 20 => step410 e
    | _ => false)
def step407 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step406 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step405 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step404 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 6 => step405 e
    | 20 => step406 e
    | _ => false)
def step403 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step404 e
    | 5 => step407 e
    | _ => false)
def step402 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2)].foldl arc d
  branch s 8 (fun v e => match v with
    | 3 => step403 e
    | 11 => step408 e
    | _ => false)
def step401 (d : Dom) : Bool :=
  let s := [(1,16),(12,16),(1,12),(8,1),(11,1),(9,11),(10,11)].foldl arc d
  branch s 1 (fun v e => match v with
    | 2 => step402 e
    | 10 => step411 e
    | _ => false)
def step400 (d : Dom) : Bool :=
  let s := [(20,5),(9,20),(10,9),(11,9),(12,20),(13,12),(15,12),(16,12),(19,9)].foldl arc d
  branch s 16 (fun v e => match v with
    | 24 => step401 e
    | 25 => step414 e
    | _ => false)
def step399 (d : Dom) : Bool :=
  let s := [(9,19),(10,9),(10,19),(11,9),(11,10),(14,10),(14,19),(15,10),(15,11),(20,9),(1,11),(8,11),(9,10),(9,14)].foldl arc d
  s[9]?.getD 0 == 0
def step398 (d : Dom) : Bool :=
  let s := [(9,19),(10,9),(11,9),(12,9),(13,12),(15,12),(16,12),(20,9),(20,12)].foldl arc d
  s[20]?.getD 0 == 0
def step397 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(9,5),(10,9),(11,10),(14,2),(15,2),(19,5),(20,9)].foldl arc d
  branch s 19 (fun v e => match v with
    | 18 => step398 e
    | 21 => step399 e
    | _ => false)
def step396 (d : Dom) : Bool :=
  let s := [(8,12),(11,8),(13,12),(15,13),(16,12),(20,12),(8,13),(8,16)].foldl arc d
  s[8]?.getD 0 == 0
def step395 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(16,1),(16,8)].foldl arc d
  s[16]?.getD 0 == 0
def step394 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step393 (d : Dom) : Bool :=
  let s := [(1,12),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 10 => step394 e
    | 24 => step395 e
    | _ => false)
def step392 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(10,9),(11,9),(12,2),(13,12),(14,2),(15,2),(15,12),(16,5),(19,5),(20,12),(1,2),(8,1),(11,1),(12,15),(13,15)].foldl arc d
  branch s 12 (fun v e => match v with
    | 8 => step393 e
    | 9 => step396 e
    | _ => false)
def step391 (d : Dom) : Bool :=
  let s := [(1,4),(6,4),(16,4),(20,4),(20,6),(2,6),(5,6),(12,16),(19,20),(9,19)].foldl arc d
  branch s 5 (fun v e => match v with
    | 18 => step392 e
    | 20 => step397 e
    | 22 => step400 e
    | _ => false)
def step390 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15),(12,13),(14,10),(14,15)].foldl arc d
  s[14]?.getD 0 == 0
def step389 (d : Dom) : Bool :=
  let s := [(5,2),(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(13,10),(13,11)].foldl arc d
  s[13]?.getD 0 == 0
def step388 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step387 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step386 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step385 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 2 => step386 e
    | 6 => step387 e
    | _ => false)
def step384 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step385 e
    | 11 => step388 e
    | _ => false)
def step383 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step382 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step381 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step380 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 2 => step381 e
    | 6 => step382 e
    | _ => false)
def step379 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step380 e
    | 11 => step383 e
    | _ => false)
def step378 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9)].foldl arc d
  branch s 5 (fun v e => match v with
    | 20 => step379 e
    | 21 => step384 e
    | _ => false)
def step377 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12),(20,12)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step378 e
    | 5 => step389 e
    | _ => false)
def step376 (d : Dom) : Bool :=
  let s := [(1,4),(6,1),(6,4),(8,1),(8,4),(11,1),(11,6),(13,4),(15,6),(16,4),(20,6),(1,8),(2,6),(2,15),(5,2),(5,6),(9,11),(9,20),(10,11),(12,13),(12,16),(14,2),(14,15),(15,2),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step377 e
    | 9 => step390 e
    | _ => false)
def step375 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(19,9),(20,19),(5,19),(6,20),(16,5),(16,6)].foldl arc d
  s[16]?.getD 0 == 0
def step374 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(14,2),(15,2),(15,14),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step373 (d : Dom) : Bool :=
  let s := [(12,2),(13,12),(15,12),(15,13),(16,12),(20,12),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step372 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2),(14,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 2 => step373 e
    | 6 => step374 e
    | _ => false)
def step371 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(16,8),(20,11),(2,15),(6,11),(9,11),(9,20),(10,9),(10,11),(12,13),(12,16),(14,15),(19,9),(19,20),(20,9),(2,6),(5,6)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step372 e
    | 20 => step375 e
    | _ => false)
def step370 (d : Dom) : Bool :=
  let s := [(12,13),(15,12),(16,12),(16,13)].foldl arc d
  s[16]?.getD 0 == 0
def step369 (d : Dom) : Bool :=
  let s := [(10,13),(12,13),(14,13),(15,12),(16,12),(20,12),(2,12),(2,15),(5,2),(6,2),(9,12),(9,20),(10,15),(14,10),(14,15)].foldl arc d
  s[14]?.getD 0 == 0
def step368 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,8),(15,11),(9,11),(10,11),(12,13),(14,15),(2,14)].foldl arc d
  branch s 13 (fun v e => match v with
    | 3 => step369 e
    | 25 => step370 e
    | _ => false)
def step367 (d : Dom) : Bool :=
  let s := [(2,12),(9,12),(13,12),(15,12),(16,12),(16,13)].foldl arc d
  s[16]?.getD 0 == 0
def step366 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step365 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9),(5,9),(5,10)].foldl arc d
  s[5]?.getD 0 == 0
def step364 (d : Dom) : Bool :=
  let s := [(13,12),(15,12),(15,13),(16,12),(20,12),(20,16),(2,15),(6,16),(6,20),(9,20),(11,13),(11,15),(14,15),(19,20),(2,6),(5,2),(5,6),(9,11),(10,9),(10,11),(14,2),(19,9)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step365 e
    | 5 => step366 e
    | _ => false)
def step363 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)].foldl arc d
  s[5]?.getD 0 == 0
def step362 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step361 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step360 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2),(14,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 5 => step361 e
    | 6 => step362 e
    | _ => false)
def step359 (d : Dom) : Bool :=
  let s := [(15,13),(11,15),(9,11),(10,11)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step360 e
    | 20 => step363 e
    | _ => false)
def step358 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)].foldl arc d
  s[5]?.getD 0 == 0
def step357 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step356 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step355 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 5 => step356 e
    | 6 => step357 e
    | _ => false)
def step354 (d : Dom) : Bool :=
  let s := [(10,14),(15,14),(9,10),(11,15)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step355 e
    | 20 => step358 e
    | _ => false)
def step353 (d : Dom) : Bool :=
  let s := [(6,5),(10,5),(11,6),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step352 (d : Dom) : Bool :=
  let s := [(9,5),(10,9),(11,9),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step351 (d : Dom) : Bool :=
  let s := [(2,14),(9,2),(10,9),(11,9),(19,9),(20,19),(5,19),(6,20)].foldl arc d
  branch s 5 (fun v e => match v with
    | 20 => step352 e
    | 21 => step353 e
    | _ => false)
def step350 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 14 (fun v e => match v with
    | 5 => step351 e
    | 7 => step354 e
    | _ => false)
def step349 (d : Dom) : Bool :=
  let s := [(2,12),(5,2),(6,2),(9,12),(10,9),(11,9),(13,12),(14,2),(15,2),(15,12),(16,12),(19,9),(20,9),(20,12),(2,15),(9,20),(14,15),(19,20)].foldl arc d
  branch s 13 (fun v e => match v with
    | 3 => step350 e
    | 11 => step359 e
    | _ => false)
def step348 (d : Dom) : Bool :=
  let s := [(12,8)].foldl arc d
  branch s 12 (fun v e => match v with
    | 2 => step349 e
    | 10 => step364 e
    | 17 => step367 e
    | _ => false)
def step347 (d : Dom) : Bool :=
  let s := [(1,4),(6,1),(8,1),(11,1),(12,1),(12,4),(13,12),(15,13),(16,4),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step348 e
    | 11 => step368 e
    | 25 => step371 e
    | _ => false)
def step346 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step345 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step344 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step345 e
    | 20 => step346 e
    | _ => false)
def step343 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step342 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step341 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step340 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 6 => step341 e
    | 20 => step342 e
    | _ => false)
def step339 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step340 e
    | 5 => step343 e
    | _ => false)
def step338 (d : Dom) : Bool :=
  let s := [(6,5),(19,5),(20,6),(9,19),(12,20),(16,20)].foldl arc d
  branch s 8 (fun v e => match v with
    | 3 => step339 e
    | 11 => step344 e
    | _ => false)
def step337 (d : Dom) : Bool :=
  let s := [(20,6),(9,20),(14,9),(15,14),(15,20)].foldl arc d
  s[15]?.getD 0 == 0
def step336 (d : Dom) : Bool :=
  let s := [(19,6),(20,19),(9,19),(14,9),(14,19)].foldl arc d
  s[14]?.getD 0 == 0
def step335 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(10,9),(11,10),(14,10),(15,11),(19,5),(20,9),(12,15),(13,15)].foldl arc d
  branch s 6 (fun v e => match v with
    | 22 => step336 e
    | 30 => step337 e
    | _ => false)
def step334 (d : Dom) : Bool :=
  let s := [(1,4),(2,1),(5,2),(6,1),(6,2),(8,1),(9,1),(10,9),(11,1),(11,9),(12,1),(13,12),(14,2),(15,2),(15,12),(16,4),(19,4),(20,9),(20,12),(2,6),(5,6),(9,11),(10,11)].foldl arc d
  branch s 5 (fun v e => match v with
    | 20 => step335 e
    | 22 => step338 e
    | _ => false)
def step333 (d : Dom) : Bool :=
  let s := [(1,3),(2,3),(4,1),(4,3),(5,2),(5,3),(6,3),(6,4),(6,5),(8,1),(9,3),(10,9),(11,8),(11,10),(12,3),(13,12),(14,2),(15,13),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,16),(20,19),(1,4),(2,5),(9,19),(12,16)].foldl arc d
  branch s 4 (fun v e => match v with
    | 18 => step334 e
    | 24 => step347 e
    | 25 => step376 e
    | 26 => step391 e
    | _ => false)
def step332 (d : Dom) : Bool :=
  let s := [(1,3),(2,3),(4,3),(5,3),(6,3),(6,4),(8,3),(8,4),(9,3),(10,3),(10,5),(11,4),(11,5),(11,6),(12,3),(13,3),(13,4),(14,3),(14,5),(15,4),(15,5),(15,6),(16,3),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step331 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(2,14),(8,14),(8,15),(12,8),(13,8),(13,15)].foldl arc d
  s[13]?.getD 0 == 0
def step330 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15),(1,11),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step329 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step328 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step327 (d : Dom) : Bool :=
  let s := [(1,2),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step328 e
    | 24 => step329 e
    | _ => false)
def step326 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step327 e
    | 20 => step330 e
    | _ => false)
def step325 (d : Dom) : Bool :=
  let s := [(8,16),(13,16),(20,16),(1,8),(11,20),(12,13),(15,20),(2,15),(9,11),(10,11),(14,15)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step326 e
    | 5 => step331 e
    | _ => false)
def step324 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step323 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step322 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11),(2,15),(14,2),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step323 e
    | 6 => step324 e
    | _ => false)
def step321 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step320 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step319 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step320 e
    | 6 => step321 e
    | _ => false)
def step318 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step317 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step316 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step315 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 6 => step316 e
    | 20 => step317 e
    | _ => false)
def step314 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step315 e
    | 5 => step318 e
    | _ => false)
def step313 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2)].foldl arc d
  branch s 8 (fun v e => match v with
    | 17 => step314 e
    | 25 => step319 e
    | _ => false)
def step312 (d : Dom) : Bool :=
  let s := [(1,16),(12,16),(1,12),(8,1),(11,1),(9,11),(10,11)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step313 e
    | 24 => step322 e
    | _ => false)
def step311 (d : Dom) : Bool :=
  let s := [(20,5),(9,20),(10,9),(11,9),(12,20),(13,12),(15,12),(16,12),(19,9)].foldl arc d
  branch s 16 (fun v e => match v with
    | 10 => step312 e
    | 11 => step325 e
    | _ => false)
def step310 (d : Dom) : Bool :=
  let s := [(8,12),(11,8),(13,12),(15,13),(16,12),(20,12),(8,13),(8,16)].foldl arc d
  s[8]?.getD 0 == 0
def step309 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step308 (d : Dom) : Bool :=
  let s := [(8,1),(11,1),(16,1),(16,8)].foldl arc d
  s[16]?.getD 0 == 0
def step307 (d : Dom) : Bool :=
  let s := [(1,12),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 10 => step308 e
    | 24 => step309 e
    | _ => false)
def step306 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(10,9),(11,9),(12,2),(13,12),(14,2),(15,2),(15,12),(16,5),(19,5),(20,12),(1,2),(8,1),(11,1),(12,15),(13,15)].foldl arc d
  branch s 12 (fun v e => match v with
    | 8 => step307 e
    | 9 => step310 e
    | _ => false)
def step305 (d : Dom) : Bool :=
  let s := [(9,19),(10,9),(11,9),(12,9),(13,12),(15,12),(16,12),(20,9),(20,12)].foldl arc d
  s[20]?.getD 0 == 0
def step304 (d : Dom) : Bool :=
  let s := [(9,19),(10,9),(10,19),(11,9),(11,10),(14,10),(14,19),(15,10),(15,11),(20,9),(1,11),(8,11),(9,10),(9,14)].foldl arc d
  s[9]?.getD 0 == 0
def step303 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(9,5),(10,9),(11,10),(14,2),(15,2),(19,5),(20,9)].foldl arc d
  branch s 19 (fun v e => match v with
    | 7 => step304 e
    | 18 => step305 e
    | _ => false)
def step302 (d : Dom) : Bool :=
  let s := [(1,4),(6,4),(16,4),(20,4),(20,6),(2,6),(5,6),(12,16),(19,20),(9,19)].foldl arc d
  branch s 5 (fun v e => match v with
    | 6 => step303 e
    | 18 => step306 e
    | 22 => step311 e
    | _ => false)
def step301 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step300 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step299 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step300 e
    | 6 => step301 e
    | _ => false)
def step298 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step297 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step296 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(19,2),(19,14)].foldl arc d
  s[19]?.getD 0 == 0
def step295 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 6 => step296 e
    | 20 => step297 e
    | _ => false)
def step294 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step295 e
    | 5 => step298 e
    | _ => false)
def step293 (d : Dom) : Bool :=
  let s := [(6,5),(19,5),(20,6),(9,19),(12,20),(16,20)].foldl arc d
  branch s 8 (fun v e => match v with
    | 17 => step294 e
    | 25 => step299 e
    | _ => false)
def step292 (d : Dom) : Bool :=
  let s := [(20,6),(9,20),(14,9),(15,14),(15,20)].foldl arc d
  s[15]?.getD 0 == 0
def step291 (d : Dom) : Bool :=
  let s := [(19,6),(20,19),(9,19),(14,9),(14,19)].foldl arc d
  s[14]?.getD 0 == 0
def step290 (d : Dom) : Bool :=
  let s := [(2,5),(9,2),(10,9),(11,10),(14,10),(15,11),(19,5),(20,9),(12,15),(13,15)].foldl arc d
  branch s 6 (fun v e => match v with
    | 22 => step291 e
    | 30 => step292 e
    | _ => false)
def step289 (d : Dom) : Bool :=
  let s := [(1,4),(2,1),(5,2),(6,1),(6,2),(8,1),(9,1),(10,9),(11,1),(11,9),(12,1),(13,12),(14,2),(15,2),(15,12),(16,4),(19,4),(20,9),(20,12),(2,6),(5,6),(9,11),(10,11)].foldl arc d
  branch s 5 (fun v e => match v with
    | 6 => step290 e
    | 22 => step293 e
    | _ => false)
def step288 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15),(12,13),(14,10),(14,15)].foldl arc d
  s[14]?.getD 0 == 0
def step287 (d : Dom) : Bool :=
  let s := [(5,2),(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(13,10),(13,11)].foldl arc d
  s[13]?.getD 0 == 0
def step286 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step285 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step284 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step283 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step284 e
    | 20 => step285 e
    | _ => false)
def step282 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step283 e
    | 25 => step286 e
    | _ => false)
def step281 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step280 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step279 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step278 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step279 e
    | 20 => step280 e
    | _ => false)
def step277 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step278 e
    | 25 => step281 e
    | _ => false)
def step276 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9)].foldl arc d
  branch s 5 (fun v e => match v with
    | 6 => step277 e
    | 7 => step282 e
    | _ => false)
def step275 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12),(20,12)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step276 e
    | 5 => step287 e
    | _ => false)
def step274 (d : Dom) : Bool :=
  let s := [(1,4),(6,1),(6,4),(8,1),(8,4),(11,1),(11,6),(13,4),(15,6),(16,4),(20,6),(1,8),(2,6),(2,15),(5,2),(5,6),(9,11),(9,20),(10,11),(12,13),(12,16),(14,2),(14,15),(15,2),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step275 e
    | 9 => step288 e
    | _ => false)
def step273 (d : Dom) : Bool :=
  let s := [(10,13),(12,13),(14,13),(15,12),(16,12),(20,12),(2,12),(2,15),(5,2),(6,2),(9,12),(9,20),(10,15),(14,10),(14,15)].foldl arc d
  s[14]?.getD 0 == 0
def step272 (d : Dom) : Bool :=
  let s := [(12,13),(15,12),(16,12),(16,13)].foldl arc d
  s[16]?.getD 0 == 0
def step271 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,8),(15,11),(9,11),(10,11),(12,13),(14,15),(2,14)].foldl arc d
  branch s 13 (fun v e => match v with
    | 11 => step272 e
    | 17 => step273 e
    | _ => false)
def step270 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(19,9),(20,19),(5,19),(6,20),(16,5),(16,6)].foldl arc d
  s[16]?.getD 0 == 0
def step269 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(14,2),(15,2),(15,14),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step268 (d : Dom) : Bool :=
  let s := [(12,2),(13,12),(15,12),(15,13),(16,12),(20,12),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step267 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2),(14,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step268 e
    | 20 => step269 e
    | _ => false)
def step266 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(16,8),(20,11),(2,15),(6,11),(9,11),(9,20),(10,9),(10,11),(12,13),(12,16),(14,15),(19,9),(19,20),(20,9),(2,6),(5,6)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step267 e
    | 6 => step270 e
    | _ => false)
def step265 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step264 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9),(5,9),(5,10)].foldl arc d
  s[5]?.getD 0 == 0
def step263 (d : Dom) : Bool :=
  let s := [(13,12),(15,12),(15,13),(16,12),(20,12),(20,16),(2,15),(6,16),(6,20),(9,20),(11,13),(11,15),(14,15),(19,20),(2,6),(5,2),(5,6),(9,11),(10,9),(10,11),(14,2),(19,9)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step264 e
    | 5 => step265 e
    | _ => false)
def step262 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)].foldl arc d
  s[5]?.getD 0 == 0
def step261 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step260 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step259 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2),(14,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 5 => step260 e
    | 20 => step261 e
    | _ => false)
def step258 (d : Dom) : Bool :=
  let s := [(15,13),(11,15),(9,11),(10,11)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step259 e
    | 6 => step262 e
    | _ => false)
def step257 (d : Dom) : Bool :=
  let s := [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)].foldl arc d
  s[5]?.getD 0 == 0
def step256 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(19,5),(20,5),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step255 (d : Dom) : Bool :=
  let s := [(5,2),(6,2),(10,2),(10,5)].foldl arc d
  s[10]?.getD 0 == 0
def step254 (d : Dom) : Bool :=
  let s := [(2,9),(5,2),(6,2)].foldl arc d
  branch s 2 (fun v e => match v with
    | 5 => step255 e
    | 20 => step256 e
    | _ => false)
def step253 (d : Dom) : Bool :=
  let s := [(10,14),(15,14),(9,10),(11,15)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step254 e
    | 6 => step257 e
    | _ => false)
def step252 (d : Dom) : Bool :=
  let s := [(6,5),(10,5),(11,6),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step251 (d : Dom) : Bool :=
  let s := [(9,5),(10,9),(11,9),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step250 (d : Dom) : Bool :=
  let s := [(2,14),(9,2),(10,9),(11,9),(19,9),(20,19),(5,19),(6,20)].foldl arc d
  branch s 5 (fun v e => match v with
    | 6 => step251 e
    | 7 => step252 e
    | _ => false)
def step249 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 14 (fun v e => match v with
    | 5 => step250 e
    | 21 => step253 e
    | _ => false)
def step248 (d : Dom) : Bool :=
  let s := [(2,12),(5,2),(6,2),(9,12),(10,9),(11,9),(13,12),(14,2),(15,2),(15,12),(16,12),(19,9),(20,9),(20,12),(2,15),(9,20),(14,15),(19,20)].foldl arc d
  branch s 13 (fun v e => match v with
    | 17 => step249 e
    | 25 => step258 e
    | _ => false)
def step247 (d : Dom) : Bool :=
  let s := [(2,12),(9,12),(13,12),(15,12),(16,12),(16,13)].foldl arc d
  s[16]?.getD 0 == 0
def step246 (d : Dom) : Bool :=
  let s := [(12,8)].foldl arc d
  branch s 12 (fun v e => match v with
    | 3 => step247 e
    | 16 => step248 e
    | 24 => step263 e
    | _ => false)
def step245 (d : Dom) : Bool :=
  let s := [(1,4),(6,1),(8,1),(11,1),(12,1),(12,4),(13,12),(15,13),(16,4),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step246 e
    | 11 => step266 e
    | 25 => step271 e
    | _ => false)
def step244 (d : Dom) : Bool :=
  let s := [(1,3),(2,3),(4,1),(4,3),(5,2),(5,3),(6,3),(6,4),(6,5),(8,1),(9,3),(10,9),(11,8),(11,10),(12,3),(13,12),(14,2),(15,13),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,16),(20,19),(1,4),(2,5),(9,19),(12,16)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step245 e
    | 11 => step274 e
    | 18 => step289 e
    | 26 => step302 e
    | _ => false)
def step243 (d : Dom) : Bool :=
  let s := [(4,17),(5,17),(6,17),(8,17),(10,17),(11,17),(13,17),(14,17),(15,17),(16,17),(18,17),(19,17),(20,17),(21,17),(22,17),(1,8),(1,18),(2,14),(4,18),(6,21),(8,18),(9,10),(11,21),(12,13),(12,18),(13,18),(15,21),(16,18),(18,21),(20,18),(20,21),(1,18),(4,18),(6,18),(8,1),(8,18),(11,18),(12,18),(13,12),(13,18),(15,18),(16,18)].foldl arc d
  branch s 3 (fun v e => match v with
    | 2 => step244 e
    | 3 => step332 e
    | 16 => step333 e
    | 17 => step421 e
    | 18 => step422 e
    | _ => false)
def step242 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step241 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step240 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step239 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step240 e
    | 12 => step241 e
    | _ => false)
def step238 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step239 e
    | 6 => step242 e
    | _ => false)
def step237 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step236 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step235 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step234 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step235 e
    | 12 => step236 e
    | _ => false)
def step233 (d : Dom) : Bool :=
  let s := [(11,10),(14,10),(15,11),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step234 e
    | 6 => step237 e
    | _ => false)
def step232 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step231 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step230 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step229 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step230 e
    | 12 => step231 e
    | _ => false)
def step228 (d : Dom) : Bool :=
  let s := [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step229 e
    | 20 => step232 e
    | _ => false)
def step227 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step226 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step225 (d : Dom) : Bool :=
  let s := [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step226 e
    | 12 => step227 e
    | _ => false)
def step224 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 16 (fun v e => match v with
    | 10 => step225 e
    | 11 => step228 e
    | _ => false)
def step223 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 10 (fun v e => match v with
    | 17 => step224 e
    | 21 => step233 e
    | _ => false)
def step222 (d : Dom) : Bool :=
  let s := [(8,19),(9,19),(10,9),(10,19),(11,9),(11,19),(13,19),(14,19),(15,19),(16,19),(18,19),(20,9),(20,19),(1,8),(1,11),(2,14),(8,11),(9,10),(11,20),(12,13),(12,16),(12,20),(13,12),(15,12),(15,20),(16,12),(16,20),(18,12),(18,20),(1,11),(1,18),(4,1),(4,18),(8,1),(8,11),(8,18),(12,18),(13,12),(13,18),(15,12),(16,12),(16,18)].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step223 e
    | 17 => step238 e
    | _ => false)
def step221 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step220 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step219 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step218 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step219 e
    | 12 => step220 e
    | _ => false)
def step217 (d : Dom) : Bool :=
  let s := [(11,10),(14,10),(15,11),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step218 e
    | 6 => step221 e
    | _ => false)
def step216 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step215 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step214 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step213 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step214 e
    | 12 => step215 e
    | _ => false)
def step212 (d : Dom) : Bool :=
  let s := [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step213 e
    | 20 => step216 e
    | _ => false)
def step211 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step210 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step209 (d : Dom) : Bool :=
  let s := [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step210 e
    | 12 => step211 e
    | _ => false)
def step208 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 16 (fun v e => match v with
    | 10 => step209 e
    | 11 => step212 e
    | _ => false)
def step207 (d : Dom) : Bool :=
  let s := [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(10,11),(12,18),(13,18),(16,12),(16,18)].foldl arc d
  branch s 10 (fun v e => match v with
    | 17 => step208 e
    | 21 => step217 e
    | _ => false)
def step206 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step205 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step204 (d : Dom) : Bool :=
  let s := [(4,20),(12,20),(16,12),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,18),(15,18),(2,15),(10,11),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step205 e
    | 12 => step206 e
    | _ => false)
def step203 (d : Dom) : Bool :=
  let s := [(1,19),(2,19),(4,19),(9,19),(10,9),(11,9),(12,9),(12,19),(13,12),(15,13),(16,12),(18,4),(20,9),(20,16),(1,9),(1,11),(2,9),(8,1),(8,11),(11,1),(12,20),(13,12),(14,2),(15,2),(15,12),(15,13),(16,12),(16,20),(18,12),(13,15)].foldl arc d
  branch s 20 (fun v e => match v with
    | 26 => step204 e
    | 27 => step207 e
    | _ => false)
def step202 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step201 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step200 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step199 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step200 e
    | 24 => step201 e
    | _ => false)
def step198 (d : Dom) : Bool :=
  let s := [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step199 e
    | 18 => step202 e
    | _ => false)
def step197 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step196 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step195 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step194 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step195 e
    | 24 => step196 e
    | _ => false)
def step193 (d : Dom) : Bool :=
  let s := [(11,10),(14,10),(15,11),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step194 e
    | 18 => step197 e
    | _ => false)
def step192 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step191 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step190 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step189 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step190 e
    | 24 => step191 e
    | _ => false)
def step188 (d : Dom) : Bool :=
  let s := [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step189 e
    | 20 => step192 e
    | _ => false)
def step187 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step186 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step185 (d : Dom) : Bool :=
  let s := [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step186 e
    | 24 => step187 e
    | _ => false)
def step184 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 16 (fun v e => match v with
    | 10 => step185 e
    | 11 => step188 e
    | _ => false)
def step183 (d : Dom) : Bool :=
  let s := [(2,9),(14,2),(15,2)].foldl arc d
  branch s 10 (fun v e => match v with
    | 5 => step184 e
    | 21 => step193 e
    | _ => false)
def step182 (d : Dom) : Bool :=
  let s := [(8,19),(9,19),(10,9),(10,19),(11,9),(11,19),(13,19),(14,19),(15,19),(16,19),(18,19),(20,9),(20,19),(1,8),(1,11),(2,14),(8,11),(9,10),(11,20),(12,13),(12,16),(12,20),(13,12),(15,12),(15,20),(16,12),(16,20),(18,12),(18,20),(1,11),(1,18),(4,1),(4,18),(8,1),(8,11),(8,18),(12,18),(13,12),(13,18),(15,12),(16,12),(16,18)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step183 e
    | 5 => step198 e
    | _ => false)
def step181 (d : Dom) : Bool :=
  let s := [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step180 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step179 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step178 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step179 e
    | 24 => step180 e
    | _ => false)
def step177 (d : Dom) : Bool :=
  let s := [(11,10),(14,10),(15,11),(2,14)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step178 e
    | 18 => step181 e
    | _ => false)
def step176 (d : Dom) : Bool :=
  let s := [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)].foldl arc d
  s[12]?.getD 0 == 0
def step175 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step174 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(8,12),(8,13)].foldl arc d
  s[8]?.getD 0 == 0
def step173 (d : Dom) : Bool :=
  let s := [(1,2),(4,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step174 e
    | 24 => step175 e
    | _ => false)
def step172 (d : Dom) : Bool :=
  let s := [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step173 e
    | 20 => step176 e
    | _ => false)
def step171 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step170 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step169 (d : Dom) : Bool :=
  let s := [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step170 e
    | 24 => step171 e
    | _ => false)
def step168 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 16 (fun v e => match v with
    | 10 => step169 e
    | 11 => step172 e
    | _ => false)
def step167 (d : Dom) : Bool :=
  let s := [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(10,11),(12,18),(13,18),(16,12),(16,18)].foldl arc d
  branch s 10 (fun v e => match v with
    | 5 => step168 e
    | 21 => step177 e
    | _ => false)
def step166 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step165 (d : Dom) : Bool :=
  let s := [(2,1),(14,2),(15,2),(10,14),(11,14),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step164 (d : Dom) : Bool :=
  let s := [(4,20),(12,20),(16,12),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,18),(15,18),(2,15),(10,11),(13,15),(14,15)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step165 e
    | 24 => step166 e
    | _ => false)
def step163 (d : Dom) : Bool :=
  let s := [(1,19),(2,19),(4,19),(9,19),(10,9),(11,9),(12,9),(12,19),(13,12),(15,13),(16,12),(18,4),(20,9),(20,16),(1,9),(1,11),(2,9),(8,1),(8,11),(11,1),(12,20),(13,12),(14,2),(15,2),(15,12),(15,13),(16,12),(16,20),(18,12),(13,15)].foldl arc d
  branch s 20 (fun v e => match v with
    | 14 => step164 e
    | 15 => step167 e
    | _ => false)
def step162 (d : Dom) : Bool :=
  let s := [(2,5),(6,5),(19,5),(20,5),(20,6),(1,6),(4,6),(9,19)].foldl arc d
  branch s 19 (fun v e => match v with
    | 6 => step163 e
    | 7 => step182 e
    | 18 => step203 e
    | 19 => step222 e
    | _ => false)
def step161 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(13,11),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,9),(12,10),(12,13),(13,8),(13,10)].foldl arc d
  s[13]?.getD 0 == 0
def step160 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(16,4),(18,13),(20,18),(11,18),(12,20),(13,11),(16,12),(16,20),(19,20),(8,11),(9,11),(9,13),(10,11),(10,13)].foldl arc d
  s[10]?.getD 0 == 0
def step159 (d : Dom) : Bool :=
  let s := [(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(9,10),(19,9),(20,9)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step160 e
    | 11 => step161 e
    | _ => false)
def step158 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step157 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step156 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step155 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step154 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step155 e
    | 20 => step156 e
    | _ => false)
def step153 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step154 e
    | 13 => step157 e
    | _ => false)
def step152 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(16,20),(19,20),(9,11),(9,19),(10,11),(12,16)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step153 e
    | 9 => step158 e
    | _ => false)
def step151 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step150 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step149 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step148 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step149 e
    | 20 => step150 e
    | _ => false)
def step147 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,18),(11,18),(12,20),(16,12),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,16)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step148 e
    | 13 => step151 e
    | _ => false)
def step146 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9),(20,9)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step147 e
    | 11 => step152 e
    | _ => false)
def step145 (d : Dom) : Bool :=
  let s := [(2,5),(4,5),(6,2),(6,5),(8,5),(10,5),(11,5),(11,6),(13,5),(14,2),(14,5),(15,2),(15,5),(15,6),(16,5),(18,5),(18,6),(19,5),(20,5),(20,6),(1,4),(1,6),(1,8),(1,18),(2,14),(4,1),(4,6),(4,18),(8,1),(8,18),(9,10),(9,19),(11,1),(12,13),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,1)].foldl arc d
  branch s 2 (fun v e => match v with
    | 16 => step146 e
    | 17 => step159 e
    | _ => false)
def step144 (d : Dom) : Bool :=
  let s := [(4,10),(8,10),(9,10),(11,9),(12,9),(16,10),(18,11),(19,9),(19,10)].foldl arc d
  s[19]?.getD 0 == 0
def step143 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step142 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step141 (d : Dom) : Bool :=
  let s := [(4,8),(18,8),(1,4),(6,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step142 e
    | 10 => step143 e
    | _ => false)
def step140 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step139 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,9),(11,10),(16,10),(18,10),(18,11),(19,9),(19,10),(20,9),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(16,12),(16,18),(16,20),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step140 e
    | 11 => step141 e
    | _ => false)
def step138 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step137 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step136 (d : Dom) : Bool :=
  let s := [(4,8),(18,8),(1,4),(6,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step137 e
    | 10 => step138 e
    | _ => false)
def step135 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step134 (d : Dom) : Bool :=
  let s := [(18,11),(20,11),(1,18),(4,18),(8,1),(8,18),(12,18),(12,20),(13,18),(16,18),(16,20),(19,20)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step135 e
    | 11 => step136 e
    | _ => false)
def step133 (d : Dom) : Bool :=
  let s := [(1,11),(8,1),(8,11),(12,8),(13,8),(13,11),(18,13),(1,8),(4,18),(6,18),(12,1),(12,13),(16,12),(20,12),(4,6),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step132 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,8),(11,9),(12,9),(12,10),(13,10),(16,12),(18,8),(19,9),(20,9),(20,12),(1,9),(1,11),(4,1),(6,4),(8,1),(8,11),(12,20),(16,12)].foldl arc d
  branch s 11 (fun v e => match v with
    | 13 => step133 e
    | 15 => step134 e
    | _ => false)
def step131 (d : Dom) : Bool :=
  let s := [(10,14),(11,14),(15,14),(9,10),(11,15),(12,15),(13,15)].foldl arc d
  branch s 10 (fun v e => match v with
    | 5 => step132 e
    | 7 => step139 e
    | 19 => step144 e
    | _ => false)
def step130 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)].foldl arc d
  s[12]?.getD 0 == 0
def step129 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(11,8),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step128 (d : Dom) : Bool :=
  let s := [(12,1),(16,12),(20,16),(4,12),(4,16)].foldl arc d
  s[4]?.getD 0 == 0
def step127 (d : Dom) : Bool :=
  let s := [(1,9),(4,1),(6,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step128 e
    | 12 => step129 e
    | _ => false)
def step126 (d : Dom) : Bool :=
  let s := [(8,13),(16,13),(18,13),(20,18),(1,8),(9,20),(11,18),(12,16),(19,20),(8,11),(10,11),(1,8),(9,10)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step127 e
    | 20 => step130 e
    | _ => false)
def step125 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(11,1),(11,8),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step124 (d : Dom) : Bool :=
  let s := [(9,1),(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step123 (d : Dom) : Bool :=
  let s := [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,4),(9,20),(11,18),(16,20),(19,20),(1,11),(8,1),(8,11),(10,11),(1,8),(9,10)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step124 e
    | 12 => step125 e
    | _ => false)
def step122 (d : Dom) : Bool :=
  let s := [(4,14),(8,14),(10,14),(11,10),(13,14),(15,14),(16,14),(18,15),(19,14),(20,15),(1,4),(1,18),(4,18),(6,15),(8,18),(9,19),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,12),(20,12),(1,6),(4,6)].foldl arc d
  branch s 13 (fun v e => match v with
    | 9 => step123 e
    | 11 => step126 e
    | _ => false)
def step121 (d : Dom) : Bool :=
  let s := [(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)].foldl arc d
  s[12]?.getD 0 == 0
def step120 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step119 (d : Dom) : Bool :=
  let s := [(12,1),(16,12),(20,16),(4,12),(4,16)].foldl arc d
  s[4]?.getD 0 == 0
def step118 (d : Dom) : Bool :=
  let s := [(1,9),(4,1),(6,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step119 e
    | 12 => step120 e
    | _ => false)
def step117 (d : Dom) : Bool :=
  let s := [(16,13),(18,13),(20,18),(9,20),(12,16),(19,20)].foldl arc d
  branch s 9 (fun v e => match v with
    | 4 => step118 e
    | 20 => step121 e
    | _ => false)
def step116 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step115 (d : Dom) : Bool :=
  let s := [(9,1),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step114 (d : Dom) : Bool :=
  let s := [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,20),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step115 e
    | 12 => step116 e
    | _ => false)
def step113 (d : Dom) : Bool :=
  let s := [(6,15),(18,15),(1,6),(1,18),(4,6),(4,18),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 13 (fun v e => match v with
    | 9 => step114 e
    | 11 => step117 e
    | _ => false)
def step112 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step111 (d : Dom) : Bool :=
  let s := [(9,1),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step110 (d : Dom) : Bool :=
  let s := [(8,15),(12,15),(13,15),(1,8),(1,13),(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,18),(16,20),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 4 => step111 e
    | 12 => step112 e
    | _ => false)
def step109 (d : Dom) : Bool :=
  let s := [(9,10),(11,10),(15,10),(15,11),(1,11),(8,11),(12,15),(13,12),(13,15),(16,12),(18,12),(20,12)].foldl arc d
  branch s 15 (fun v e => match v with
    | 25 => step110 e
    | 27 => step113 e
    | _ => false)
def step108 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step107 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step106 (d : Dom) : Bool :=
  let s := [(4,8),(13,8),(18,8),(1,4),(6,18),(12,13),(15,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step107 e
    | 10 => step108 e
    | _ => false)
def step105 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(15,13),(16,12),(18,13),(20,16),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step104 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,10),(16,10),(18,10),(18,11),(19,10),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(15,12),(16,12),(16,18),(16,20),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step105 e
    | 11 => step106 e
    | _ => false)
def step103 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step102 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)].foldl arc d
  s[12]?.getD 0 == 0
def step101 (d : Dom) : Bool :=
  let s := [(8,19),(20,19),(1,8),(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step102 e
    | 24 => step103 e
    | _ => false)
def step100 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step99 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)].foldl arc d
  s[12]?.getD 0 == 0
def step98 (d : Dom) : Bool :=
  let s := [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step99 e
    | 24 => step100 e
    | _ => false)
def step97 (d : Dom) : Bool :=
  let s := [(4,20),(12,20),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,8),(13,18),(15,8),(15,11),(15,18)].foldl arc d
  s[15]?.getD 0 == 0
def step96 (d : Dom) : Bool :=
  let s := [(1,19),(8,1)].foldl arc d
  branch s 20 (fun v e => match v with
    | 14 => step97 e
    | 15 => step98 e
    | _ => false)
def step95 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(20,6),(12,20),(16,20),(19,20)].foldl arc d
  branch s 19 (fun v e => match v with
    | 6 => step96 e
    | 7 => step101 e
    | _ => false)
def step94 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8)].foldl arc d
  s[13]?.getD 0 == 0
def step93 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12),(20,16),(8,13),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step92 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step93 e
    | 9 => step94 e
    | _ => false)
def step91 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,16),(20,18),(8,13),(11,13),(11,15),(11,18)].foldl arc d
  s[11]?.getD 0 == 0
def step90 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(8,1),(15,6),(18,6),(1,18),(4,18),(8,18),(12,15),(12,18),(13,15),(13,18),(16,18)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step91 e
    | 11 => step92 e
    | _ => false)
def step89 (d : Dom) : Bool :=
  let s := [(13,12),(15,12),(16,12),(18,12),(20,18),(8,13),(8,18),(11,13),(11,15),(11,18)].foldl arc d
  s[11]?.getD 0 == 0
def step88 (d : Dom) : Bool :=
  let s := [(8,12),(11,8),(16,12),(20,12),(8,16),(11,20),(13,16),(15,11),(18,15),(18,20)].foldl arc d
  s[18]?.getD 0 == 0
def step87 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(8,1),(12,4),(16,4),(16,6),(18,16),(20,16),(1,4),(12,1),(12,16),(13,12),(15,13)].foldl arc d
  branch s 12 (fun v e => match v with
    | 9 => step88 e
    | 12 => step89 e
    | _ => false)
def step86 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,8),(12,9),(12,10),(13,10),(15,12),(16,12),(18,8),(20,12),(1,9),(4,1),(6,4)].foldl arc d
  branch s 6 (fun v e => match v with
    | 26 => step87 e
    | 27 => step90 e
    | 30 => step95 e
    | _ => false)
def step85 (d : Dom) : Bool :=
  let s := [(1,14),(4,1),(8,1),(9,14),(10,9),(11,9),(12,14),(13,12),(16,12),(19,9),(20,9)].foldl arc d
  branch s 10 (fun v e => match v with
    | 5 => step86 e
    | 7 => step104 e
    | 21 => step109 e
    | _ => false)
def step84 (d : Dom) : Bool :=
  let s := [(1,5),(2,5),(4,5),(6,2),(6,4),(9,2),(9,5),(10,9),(11,10),(12,2),(12,5),(13,12),(14,2),(15,2),(15,13),(16,5),(18,4),(19,5),(20,9),(20,16),(1,2),(1,6),(4,6),(8,1),(12,15),(13,15)].foldl arc d
  branch s 14 (fun v e => match v with
    | 17 => step85 e
    | 19 => step122 e
    | 21 => step131 e
    | _ => false)
def step83 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(13,11),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,9),(12,10),(12,13),(13,8),(13,10)].foldl arc d
  s[13]?.getD 0 == 0
def step82 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(16,4),(18,13),(20,18),(11,18),(12,20),(13,11),(16,12),(16,20),(19,20),(8,11),(9,11),(9,13),(10,11),(10,13)].foldl arc d
  s[10]?.getD 0 == 0
def step81 (d : Dom) : Bool :=
  let s := [(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(9,10),(19,9),(20,9)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step82 e
    | 11 => step83 e
    | _ => false)
def step80 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step79 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step78 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step77 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step76 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step77 e
    | 20 => step78 e
    | _ => false)
def step75 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step76 e
    | 25 => step79 e
    | _ => false)
def step74 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(16,20),(19,20),(9,11),(9,19),(10,11),(12,16)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step75 e
    | 9 => step80 e
    | _ => false)
def step73 (d : Dom) : Bool :=
  let s := [(11,8),(13,8),(15,11),(10,13),(10,15)].foldl arc d
  s[10]?.getD 0 == 0
def step72 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(14,10),(15,10),(15,11)].foldl arc d
  s[15]?.getD 0 == 0
def step71 (d : Dom) : Bool :=
  let s := [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step70 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step71 e
    | 20 => step72 e
    | _ => false)
def step69 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,18),(11,18),(12,20),(16,12),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,16)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step70 e
    | 25 => step73 e
    | _ => false)
def step68 (d : Dom) : Bool :=
  let s := [(9,2),(10,9),(11,9),(19,9),(20,9)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step69 e
    | 11 => step74 e
    | _ => false)
def step67 (d : Dom) : Bool :=
  let s := [(2,5),(4,5),(6,2),(6,5),(8,5),(10,5),(11,5),(11,6),(13,5),(14,2),(14,5),(15,2),(15,5),(15,6),(16,5),(18,5),(18,6),(19,5),(20,5),(20,6),(1,4),(1,6),(1,8),(1,18),(2,14),(4,1),(4,6),(4,18),(8,1),(8,18),(9,10),(9,19),(11,1),(12,13),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,1)].foldl arc d
  branch s 2 (fun v e => match v with
    | 4 => step68 e
    | 5 => step81 e
    | _ => false)
def step66 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step65 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step64 (d : Dom) : Bool :=
  let s := [(4,8),(18,8),(1,4),(6,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step65 e
    | 10 => step66 e
    | _ => false)
def step63 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step62 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,9),(11,10),(16,10),(18,10),(18,11),(19,9),(19,10),(20,9),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(16,12),(16,18),(16,20),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step63 e
    | 11 => step64 e
    | _ => false)
def step61 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step60 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step59 (d : Dom) : Bool :=
  let s := [(4,8),(18,8),(1,4),(6,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step60 e
    | 10 => step61 e
    | _ => false)
def step58 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step57 (d : Dom) : Bool :=
  let s := [(18,11),(20,11),(1,18),(4,18),(8,1),(8,18),(12,18),(12,20),(13,18),(16,18),(16,20),(19,20)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step58 e
    | 11 => step59 e
    | _ => false)
def step56 (d : Dom) : Bool :=
  let s := [(1,11),(8,1),(8,11),(12,8),(13,8),(13,11),(18,13),(1,8),(4,18),(6,18),(12,1),(12,13),(16,12),(20,12),(4,6),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step55 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,8),(11,9),(12,9),(12,10),(13,10),(16,12),(18,8),(19,9),(20,9),(20,12),(1,9),(1,11),(4,1),(6,4),(8,1),(8,11),(12,20),(16,12)].foldl arc d
  branch s 11 (fun v e => match v with
    | 25 => step56 e
    | 27 => step57 e
    | _ => false)
def step54 (d : Dom) : Bool :=
  let s := [(4,10),(8,10),(9,10),(11,9),(12,9),(16,10),(18,11),(19,9),(19,10)].foldl arc d
  s[19]?.getD 0 == 0
def step53 (d : Dom) : Bool :=
  let s := [(10,14),(11,14),(15,14),(9,10),(11,15),(12,15),(13,15)].foldl arc d
  branch s 10 (fun v e => match v with
    | 7 => step54 e
    | 17 => step55 e
    | 19 => step62 e
    | _ => false)
def step52 (d : Dom) : Bool :=
  let s := [(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)].foldl arc d
  s[12]?.getD 0 == 0
def step51 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(11,8),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step50 (d : Dom) : Bool :=
  let s := [(12,1),(16,12),(20,16),(4,12),(4,16)].foldl arc d
  s[4]?.getD 0 == 0
def step49 (d : Dom) : Bool :=
  let s := [(1,9),(4,1),(6,1),(8,1),(11,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step50 e
    | 24 => step51 e
    | _ => false)
def step48 (d : Dom) : Bool :=
  let s := [(8,13),(16,13),(18,13),(20,18),(1,8),(9,20),(11,18),(12,16),(19,20),(8,11),(10,11),(1,8),(9,10)].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step49 e
    | 20 => step52 e
    | _ => false)
def step47 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(11,1),(11,8),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step46 (d : Dom) : Bool :=
  let s := [(9,1),(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step45 (d : Dom) : Bool :=
  let s := [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,4),(9,20),(11,18),(16,20),(19,20),(1,11),(8,1),(8,11),(10,11),(1,8),(9,10)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step46 e
    | 24 => step47 e
    | _ => false)
def step44 (d : Dom) : Bool :=
  let s := [(4,14),(8,14),(10,14),(11,10),(13,14),(15,14),(16,14),(18,15),(19,14),(20,15),(1,4),(1,18),(4,18),(6,15),(8,18),(9,19),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,12),(20,12),(1,6),(4,6)].foldl arc d
  branch s 13 (fun v e => match v with
    | 9 => step45 e
    | 11 => step48 e
    | _ => false)
def step43 (d : Dom) : Bool :=
  let s := [(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)].foldl arc d
  s[12]?.getD 0 == 0
def step42 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step41 (d : Dom) : Bool :=
  let s := [(12,1),(16,12),(20,16),(4,12),(4,16)].foldl arc d
  s[4]?.getD 0 == 0
def step40 (d : Dom) : Bool :=
  let s := [(1,9),(4,1),(6,1),(8,1)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step41 e
    | 24 => step42 e
    | _ => false)
def step39 (d : Dom) : Bool :=
  let s := [(16,13),(18,13),(20,18),(9,20),(12,16),(19,20)].foldl arc d
  branch s 9 (fun v e => match v with
    | 16 => step40 e
    | 20 => step43 e
    | _ => false)
def step38 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step37 (d : Dom) : Bool :=
  let s := [(9,1),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step36 (d : Dom) : Bool :=
  let s := [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,20),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step37 e
    | 24 => step38 e
    | _ => false)
def step35 (d : Dom) : Bool :=
  let s := [(6,15),(18,15),(1,6),(1,18),(4,6),(4,18),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 13 (fun v e => match v with
    | 9 => step36 e
    | 11 => step39 e
    | _ => false)
def step34 (d : Dom) : Bool :=
  let s := [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)].foldl arc d
  s[20]?.getD 0 == 0
def step33 (d : Dom) : Bool :=
  let s := [(9,1),(19,9),(20,9),(6,19),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step32 (d : Dom) : Bool :=
  let s := [(8,15),(12,15),(13,15),(1,8),(1,13),(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,18),(16,20),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 16 => step33 e
    | 24 => step34 e
    | _ => false)
def step31 (d : Dom) : Bool :=
  let s := [(9,10),(11,10),(15,10),(15,11),(1,11),(8,11),(12,15),(13,12),(13,15),(16,12),(18,12),(20,12)].foldl arc d
  branch s 15 (fun v e => match v with
    | 13 => step32 e
    | 15 => step35 e
    | _ => false)
def step30 (d : Dom) : Bool :=
  let s := [(4,1),(6,4),(16,1),(16,4)].foldl arc d
  s[16]?.getD 0 == 0
def step29 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(20,12),(4,16),(6,16),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step28 (d : Dom) : Bool :=
  let s := [(4,8),(13,8),(18,8),(1,4),(6,18),(12,13),(15,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step29 e
    | 10 => step30 e
    | _ => false)
def step27 (d : Dom) : Bool :=
  let s := [(1,8),(12,1),(13,8),(15,13),(16,12),(18,13),(20,16),(4,16),(6,16),(6,18),(6,20)].foldl arc d
  s[6]?.getD 0 == 0
def step26 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,10),(16,10),(18,10),(18,11),(19,10),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(15,12),(16,12),(16,18),(16,20),(20,12)].foldl arc d
  branch s 8 (fun v e => match v with
    | 9 => step27 e
    | 11 => step28 e
    | _ => false)
def step25 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step24 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)].foldl arc d
  s[12]?.getD 0 == 0
def step23 (d : Dom) : Bool :=
  let s := [(8,19),(20,19),(1,8),(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step24 e
    | 12 => step25 e
    | _ => false)
def step22 (d : Dom) : Bool :=
  let s := [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)].foldl arc d
  s[18]?.getD 0 == 0
def step21 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)].foldl arc d
  s[12]?.getD 0 == 0
def step20 (d : Dom) : Bool :=
  let s := [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step21 e
    | 12 => step22 e
    | _ => false)
def step19 (d : Dom) : Bool :=
  let s := [(4,20),(12,20),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,8),(13,18),(15,8),(15,11),(15,18)].foldl arc d
  s[15]?.getD 0 == 0
def step18 (d : Dom) : Bool :=
  let s := [(1,19),(8,1)].foldl arc d
  branch s 20 (fun v e => match v with
    | 26 => step19 e
    | 27 => step20 e
    | _ => false)
def step17 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(20,6),(12,20),(16,20),(19,20)].foldl arc d
  branch s 19 (fun v e => match v with
    | 18 => step18 e
    | 19 => step23 e
    | _ => false)
def step16 (d : Dom) : Bool :=
  let s := [(8,1),(11,8),(13,1),(13,8)].foldl arc d
  s[13]?.getD 0 == 0
def step15 (d : Dom) : Bool :=
  let s := [(12,1),(13,12),(15,12),(16,12),(20,16),(8,13),(11,13),(11,15)].foldl arc d
  s[11]?.getD 0 == 0
def step14 (d : Dom) : Bool :=
  let s := [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(19,20)].foldl arc d
  branch s 1 (fun v e => match v with
    | 8 => step15 e
    | 9 => step16 e
    | _ => false)
def step13 (d : Dom) : Bool :=
  let s := [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,16),(20,18),(8,13),(11,13),(11,15),(11,18)].foldl arc d
  s[11]?.getD 0 == 0
def step12 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(8,1),(15,6),(18,6),(1,18),(4,18),(8,18),(12,15),(12,18),(13,15),(13,18),(16,18)].foldl arc d
  branch s 4 (fun v e => match v with
    | 10 => step13 e
    | 11 => step14 e
    | _ => false)
def step11 (d : Dom) : Bool :=
  let s := [(13,12),(15,12),(16,12),(18,12),(20,18),(8,13),(8,18),(11,13),(11,15),(11,18)].foldl arc d
  s[11]?.getD 0 == 0
def step10 (d : Dom) : Bool :=
  let s := [(8,12),(11,8),(16,12),(20,12),(8,16),(11,20),(13,16),(15,11),(18,15),(18,20)].foldl arc d
  s[18]?.getD 0 == 0
def step9 (d : Dom) : Bool :=
  let s := [(1,6),(4,6),(8,1),(12,4),(16,4),(16,6),(18,16),(20,16),(1,4),(12,1),(12,16),(13,12),(15,13)].foldl arc d
  branch s 12 (fun v e => match v with
    | 9 => step10 e
    | 24 => step11 e
    | _ => false)
def step8 (d : Dom) : Bool :=
  let s := [(8,10),(9,10),(11,8),(12,9),(12,10),(13,10),(15,12),(16,12),(18,8),(20,12),(1,9),(4,1),(6,4)].foldl arc d
  branch s 6 (fun v e => match v with
    | 14 => step9 e
    | 15 => step12 e
    | 30 => step17 e
    | _ => false)
def step7 (d : Dom) : Bool :=
  let s := [(1,14),(4,1),(8,1),(9,14),(10,9),(11,9),(12,14),(13,12),(16,12),(19,9),(20,9)].foldl arc d
  branch s 10 (fun v e => match v with
    | 17 => step8 e
    | 19 => step26 e
    | 21 => step31 e
    | _ => false)
def step6 (d : Dom) : Bool :=
  let s := [(1,5),(2,5),(4,5),(6,2),(6,4),(9,2),(9,5),(10,9),(11,10),(12,2),(12,5),(13,12),(14,2),(15,2),(15,13),(16,5),(18,4),(19,5),(20,9),(20,16),(1,2),(1,6),(4,6),(8,1),(12,15),(13,15)].foldl arc d
  branch s 14 (fun v e => match v with
    | 5 => step7 e
    | 7 => step44 e
    | 21 => step53 e
    | _ => false)
def step5 (d : Dom) : Bool :=
  let s := [(6,21),(11,21),(15,21),(18,21),(20,21),(22,21),(1,18),(4,18),(8,18),(12,18),(13,18),(16,18)].foldl arc d
  branch s 5 (fun v e => match v with
    | 6 => step6 e
    | 7 => step67 e
    | 18 => step84 e
    | 19 => step145 e
    | 22 => step162 e
    | _ => false)
def step4 (d : Dom) : Bool :=
  let s := [(2,21),(4,21),(5,2),(5,21),(6,2),(6,21),(8,21),(9,5),(9,21),(10,9),(10,21),(11,9),(11,21),(12,5),(12,10),(13,10),(13,21),(14,2),(14,10),(14,21)].foldl arc d
  s[14]?.getD 0 == 0
def step3 (d : Dom) : Bool :=
  let s := [(1,17),(2,17),(3,17),(4,3),(4,17),(5,3),(5,17),(6,3),(6,5),(8,17),(9,3),(9,17),(10,9),(11,9),(12,3),(12,17),(13,12),(14,17),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,9),(1,3),(2,3)].foldl arc d
  branch s 21 (fun v e => match v with
    | 7 => step4 e
    | 23 => step5 e
    | _ => false)
def step2 (d : Dom) : Bool :=
  let s := [(1,7),(2,7),(3,7),(4,3),(5,3),(6,3),(9,7),(12,7),(16,3),(19,3),(20,3)].foldl arc d
  branch s 17 (fun v e => match v with
    | 3 => step3 e
    | 19 => step243 e
    | _ => false)
def step1 (d : Dom) : Bool :=
  let s := [].foldl arc d
  branch s 7 (fun v e => match v with
    | 1 => step2 e
    | 17 => step423 e
    | _ => false)
def step0 (d : Dom) : Bool :=
  let s := [(1,0),(1,4),(2,0),(2,5),(2,21),(3,0),(3,4),(3,17),(4,0),(4,1),(4,3),(4,6),(5,0),(5,2),(5,3),(5,6),(5,21),(6,0),(6,1),(6,3),(6,4),(6,22),(8,0),(8,1),(8,7),(8,11),(9,0),(9,10),(9,21),(10,0),(10,7),(10,11),(10,21),(11,0),(11,1),(11,7),(11,8),(11,22),(12,0),(12,13),(13,0),(13,7),(13,15),(14,0),(14,2),(14,7),(14,15),(14,21),(15,0),(15,2),(15,7),(15,13),(15,22),(16,0),(16,3),(16,18),(18,0),(18,1),(18,3),(18,4),(18,7),(18,17),(18,22),(19,0),(19,3),(19,20),(19,21),(20,0),(20,3),(20,16),(20,22),(1,4),(1,18),(2,5),(4,6),(4,18),(8,11),(9,10),(12,13),(12,18),(13,15),(16,18),(1,4),(12,13)].foldl arc d
  branch s 0 (fun v e => match v with
    | 0 => step1 e
    | 16 => step424 e
    | _ => false)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem numerical : step0 initial = true := by decide +kernel
theorem proof424 (d : Dom) (h : step424 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(5,2),(6,0),(6,3),(6,4),(7,0),(8,0),(8,1),(9,0),(9,7),(10,0),(10,7),(11,0),(11,8),(12,0),(12,7),(13,0),(13,7),(14,0),(14,2),(15,0),(15,13),(16,0),(16,3),(17,0),(18,0),(18,4),(19,0),(19,3),(19,17),(20,0),(20,3),(20,9),(20,16),(20,19),(21,0),(22,0),(1,7),(2,7),(3,7),(4,3),(4,17),(5,3),(5,17),(6,3),(6,5),(6,21),(8,17),(9,3),(10,9),(11,9),(11,21),(12,3),(12,9),(13,10),(13,12),(14,10),(14,17)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof423 (d : Dom) (h : step423 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,7),(2,7),(3,7),(4,7),(5,7),(6,5),(8,7),(9,7),(10,7),(11,7),(11,8),(12,7),(13,7),(14,7),(15,7),(15,13),(16,7),(17,7),(18,7),(18,8),(19,7),(19,17),(20,17),(20,19),(21,7),(22,7),(1,8),(2,14),(4,17),(4,18),(5,17),(6,17),(6,21),(8,17),(9,10),(10,17),(11,10),(11,21),(12,13),(13,10),(13,17),(14,10),(14,17)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof422 (d : Dom) (h : step422 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,3),(5,3),(6,3),(6,4),(16,3),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof421 (d : Dom) (h : step421 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,3),(2,3),(4,3),(5,3),(6,3),(6,4),(8,3),(8,4),(9,3),(10,3),(10,5),(11,4),(11,5),(11,6),(12,3),(13,3),(13,4),(14,3),(14,5),(15,4),(15,5),(15,6),(16,3),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof420 (d : Dom) (h : step420 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(2,14),(8,14),(8,15),(12,8),(13,8),(13,15)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof419 (d : Dom) (h : step419 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15),(1,11),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof418 (d : Dom) (h : step418 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof417 (d : Dom) (h : step417 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof416 (d : Dom) (h : step416 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step417 e
    | 10 => step418 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof417 w hw
    · exact proof418 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof415 (d : Dom) (h : step415 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step416 e
    | 6 => step419 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof416 w hw
    · exact proof419 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof414 (d : Dom) (h : step414 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,16),(13,16),(20,16),(1,8),(11,20),(12,13),(15,20),(2,15),(9,11),(10,11),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step415 e
    | 5 => step420 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof415 w hw
    · exact proof420 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof413 (d : Dom) (h : step413 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof412 (d : Dom) (h : step412 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof411 (d : Dom) (h : step411 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11),(2,15),(14,2),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step412 e
    | 20 => step413 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof412 w hw
    · exact proof413 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof410 (d : Dom) (h : step410 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof409 (d : Dom) (h : step409 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof408 (d : Dom) (h : step408 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step409 e
    | 20 => step410 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof409 w hw
    · exact proof410 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof407 (d : Dom) (h : step407 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof406 (d : Dom) (h : step406 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof405 (d : Dom) (h : step405 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof404 (d : Dom) (h : step404 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step405 e
    | 20 => step406 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof405 w hw
    · exact proof406 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof403 (d : Dom) (h : step403 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step404 e
    | 5 => step407 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof404 w hw
    · exact proof407 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof402 (d : Dom) (h : step402 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step403 e
    | 11 => step408 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof403 w hw
    · exact proof408 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof401 (d : Dom) (h : step401 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,16),(12,16),(1,12),(8,1),(11,1),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step402 e
    | 10 => step411 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof402 w hw
    · exact proof411 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof400 (d : Dom) (h : step400 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(20,5),(9,20),(10,9),(11,9),(12,20),(13,12),(15,12),(16,12),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 24 => step401 e
    | 25 => step414 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof401 w hw
    · exact proof414 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof399 (d : Dom) (h : step399 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,19),(10,9),(10,19),(11,9),(11,10),(14,10),(14,19),(15,10),(15,11),(20,9),(1,11),(8,11),(9,10),(9,14)] (by decide +kernel) d sd
  exact empty_reject ⟨9,by decide⟩ _ h upto
theorem proof398 (d : Dom) (h : step398 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,19),(10,9),(11,9),(12,9),(13,12),(15,12),(16,12),(20,9),(20,12)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof397 (d : Dom) (h : step397 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(9,5),(10,9),(11,10),(14,2),(15,2),(19,5),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 18 => step398 e
    | 21 => step399 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof398 w hw
    · exact proof399 w hw
    · contradiction
  exact branch_reject ⟨19,by decide⟩ _ f ok h upto
theorem proof396 (d : Dom) (h : step396 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,12),(11,8),(13,12),(15,13),(16,12),(20,12),(8,13),(8,16)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof395 (d : Dom) (h : step395 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(16,1),(16,8)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof394 (d : Dom) (h : step394 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof393 (d : Dom) (h : step393 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,12),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step394 e
    | 24 => step395 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof394 w hw
    · exact proof395 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof392 (d : Dom) (h : step392 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(10,9),(11,9),(12,2),(13,12),(14,2),(15,2),(15,12),(16,5),(19,5),(20,12),(1,2),(8,1),(11,1),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step393 e
    | 9 => step396 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof393 w hw
    · exact proof396 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof391 (d : Dom) (h : step391 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,4),(16,4),(20,4),(20,6),(2,6),(5,6),(12,16),(19,20),(9,19)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 18 => step392 e
    | 20 => step397 e
    | 22 => step400 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof392 w hw
    · exact proof397 w hw
    · exact proof400 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof390 (d : Dom) (h : step390 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15),(12,13),(14,10),(14,15)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof389 (d : Dom) (h : step389 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(13,10),(13,11)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof388 (d : Dom) (h : step388 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof387 (d : Dom) (h : step387 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof386 (d : Dom) (h : step386 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof385 (d : Dom) (h : step385 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step386 e
    | 6 => step387 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof386 w hw
    · exact proof387 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof384 (d : Dom) (h : step384 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step385 e
    | 11 => step388 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof385 w hw
    · exact proof388 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof383 (d : Dom) (h : step383 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof382 (d : Dom) (h : step382 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof381 (d : Dom) (h : step381 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof380 (d : Dom) (h : step380 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step381 e
    | 6 => step382 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof381 w hw
    · exact proof382 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof379 (d : Dom) (h : step379 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step380 e
    | 11 => step383 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof380 w hw
    · exact proof383 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof378 (d : Dom) (h : step378 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 20 => step379 e
    | 21 => step384 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof379 w hw
    · exact proof384 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof377 (d : Dom) (h : step377 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step378 e
    | 5 => step389 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof378 w hw
    · exact proof389 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof376 (d : Dom) (h : step376 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,1),(6,4),(8,1),(8,4),(11,1),(11,6),(13,4),(15,6),(16,4),(20,6),(1,8),(2,6),(2,15),(5,2),(5,6),(9,11),(9,20),(10,11),(12,13),(12,16),(14,2),(14,15),(15,2),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step377 e
    | 9 => step390 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof377 w hw
    · exact proof390 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof375 (d : Dom) (h : step375 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(19,9),(20,19),(5,19),(6,20),(16,5),(16,6)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof374 (d : Dom) (h : step374 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(14,2),(15,2),(15,14),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof373 (d : Dom) (h : step373 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,2),(13,12),(15,12),(15,13),(16,12),(20,12),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof372 (d : Dom) (h : step372 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2),(14,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step373 e
    | 6 => step374 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof373 w hw
    · exact proof374 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof371 (d : Dom) (h : step371 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(16,8),(20,11),(2,15),(6,11),(9,11),(9,20),(10,9),(10,11),(12,13),(12,16),(14,15),(19,9),(19,20),(20,9),(2,6),(5,6)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step372 e
    | 20 => step375 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof372 w hw
    · exact proof375 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof370 (d : Dom) (h : step370 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,13),(15,12),(16,12),(16,13)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof369 (d : Dom) (h : step369 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,13),(12,13),(14,13),(15,12),(16,12),(20,12),(2,12),(2,15),(5,2),(6,2),(9,12),(9,20),(10,15),(14,10),(14,15)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof368 (d : Dom) (h : step368 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,8),(15,11),(9,11),(10,11),(12,13),(14,15),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step369 e
    | 25 => step370 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof369 w hw
    · exact proof370 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof367 (d : Dom) (h : step367 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,12),(9,12),(13,12),(15,12),(16,12),(16,13)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof366 (d : Dom) (h : step366 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof365 (d : Dom) (h : step365 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9),(5,9),(5,10)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof364 (d : Dom) (h : step364 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,12),(15,12),(15,13),(16,12),(20,12),(20,16),(2,15),(6,16),(6,20),(9,20),(11,13),(11,15),(14,15),(19,20),(2,6),(5,2),(5,6),(9,11),(10,9),(10,11),(14,2),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step365 e
    | 5 => step366 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof365 w hw
    · exact proof366 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof363 (d : Dom) (h : step363 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof362 (d : Dom) (h : step362 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof361 (d : Dom) (h : step361 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof360 (d : Dom) (h : step360 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2),(14,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step361 e
    | 6 => step362 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof361 w hw
    · exact proof362 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof359 (d : Dom) (h : step359 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(15,13),(11,15),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step360 e
    | 20 => step363 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof360 w hw
    · exact proof363 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof358 (d : Dom) (h : step358 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof357 (d : Dom) (h : step357 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof356 (d : Dom) (h : step356 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof355 (d : Dom) (h : step355 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step356 e
    | 6 => step357 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof356 w hw
    · exact proof357 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof354 (d : Dom) (h : step354 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,14),(15,14),(9,10),(11,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step355 e
    | 20 => step358 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof355 w hw
    · exact proof358 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof353 (d : Dom) (h : step353 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,5),(10,5),(11,6),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof352 (d : Dom) (h : step352 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,5),(10,9),(11,9),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof351 (d : Dom) (h : step351 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,14),(9,2),(10,9),(11,9),(19,9),(20,19),(5,19),(6,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 20 => step352 e
    | 21 => step353 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof352 w hw
    · exact proof353 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof350 (d : Dom) (h : step350 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step351 e
    | 7 => step354 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof351 w hw
    · exact proof354 w hw
    · contradiction
  exact branch_reject ⟨14,by decide⟩ _ f ok h upto
theorem proof349 (d : Dom) (h : step349 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,12),(5,2),(6,2),(9,12),(10,9),(11,9),(13,12),(14,2),(15,2),(15,12),(16,12),(19,9),(20,9),(20,12),(2,15),(9,20),(14,15),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step350 e
    | 11 => step359 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof350 w hw
    · exact proof359 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof348 (d : Dom) (h : step348 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,8)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step349 e
    | 10 => step364 e
    | 17 => step367 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof349 w hw
    · exact proof364 w hw
    · exact proof367 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof347 (d : Dom) (h : step347 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,1),(8,1),(11,1),(12,1),(12,4),(13,12),(15,13),(16,4),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step348 e
    | 11 => step368 e
    | 25 => step371 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof348 w hw
    · exact proof368 w hw
    · exact proof371 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof346 (d : Dom) (h : step346 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof345 (d : Dom) (h : step345 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof344 (d : Dom) (h : step344 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step345 e
    | 20 => step346 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof345 w hw
    · exact proof346 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof343 (d : Dom) (h : step343 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof342 (d : Dom) (h : step342 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof341 (d : Dom) (h : step341 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof340 (d : Dom) (h : step340 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step341 e
    | 20 => step342 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof341 w hw
    · exact proof342 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof339 (d : Dom) (h : step339 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step340 e
    | 5 => step343 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof340 w hw
    · exact proof343 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof338 (d : Dom) (h : step338 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,5),(19,5),(20,6),(9,19),(12,20),(16,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step339 e
    | 11 => step344 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof339 w hw
    · exact proof344 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof337 (d : Dom) (h : step337 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(20,6),(9,20),(14,9),(15,14),(15,20)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof336 (d : Dom) (h : step336 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(19,6),(20,19),(9,19),(14,9),(14,19)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof335 (d : Dom) (h : step335 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(10,9),(11,10),(14,10),(15,11),(19,5),(20,9),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 22 => step336 e
    | 30 => step337 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof336 w hw
    · exact proof337 w hw
    · contradiction
  exact branch_reject ⟨6,by decide⟩ _ f ok h upto
theorem proof334 (d : Dom) (h : step334 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(2,1),(5,2),(6,1),(6,2),(8,1),(9,1),(10,9),(11,1),(11,9),(12,1),(13,12),(14,2),(15,2),(15,12),(16,4),(19,4),(20,9),(20,12),(2,6),(5,6),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 20 => step335 e
    | 22 => step338 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof335 w hw
    · exact proof338 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof333 (d : Dom) (h : step333 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,3),(2,3),(4,1),(4,3),(5,2),(5,3),(6,3),(6,4),(6,5),(8,1),(9,3),(10,9),(11,8),(11,10),(12,3),(13,12),(14,2),(15,13),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,16),(20,19),(1,4),(2,5),(9,19),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 18 => step334 e
    | 24 => step347 e
    | 25 => step376 e
    | 26 => step391 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof334 w hw
    · exact proof347 w hw
    · exact proof376 w hw
    · exact proof391 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof332 (d : Dom) (h : step332 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,3),(2,3),(4,3),(5,3),(6,3),(6,4),(8,3),(8,4),(9,3),(10,3),(10,5),(11,4),(11,5),(11,6),(12,3),(13,3),(13,4),(14,3),(14,5),(15,4),(15,5),(15,6),(16,3),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof331 (d : Dom) (h : step331 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(2,14),(8,14),(8,15),(12,8),(13,8),(13,15)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof330 (d : Dom) (h : step330 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15),(1,11),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof329 (d : Dom) (h : step329 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof328 (d : Dom) (h : step328 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof327 (d : Dom) (h : step327 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step328 e
    | 24 => step329 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof328 w hw
    · exact proof329 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof326 (d : Dom) (h : step326 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step327 e
    | 20 => step330 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof327 w hw
    · exact proof330 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof325 (d : Dom) (h : step325 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,16),(13,16),(20,16),(1,8),(11,20),(12,13),(15,20),(2,15),(9,11),(10,11),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step326 e
    | 5 => step331 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof326 w hw
    · exact proof331 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof324 (d : Dom) (h : step324 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof323 (d : Dom) (h : step323 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof322 (d : Dom) (h : step322 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11),(2,15),(14,2),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step323 e
    | 6 => step324 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof323 w hw
    · exact proof324 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof321 (d : Dom) (h : step321 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof320 (d : Dom) (h : step320 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof319 (d : Dom) (h : step319 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step320 e
    | 6 => step321 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof320 w hw
    · exact proof321 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof318 (d : Dom) (h : step318 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof317 (d : Dom) (h : step317 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof316 (d : Dom) (h : step316 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof315 (d : Dom) (h : step315 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step316 e
    | 20 => step317 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof316 w hw
    · exact proof317 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof314 (d : Dom) (h : step314 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step315 e
    | 5 => step318 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof315 w hw
    · exact proof318 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof313 (d : Dom) (h : step313 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step314 e
    | 25 => step319 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof314 w hw
    · exact proof319 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof312 (d : Dom) (h : step312 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,16),(12,16),(1,12),(8,1),(11,1),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step313 e
    | 24 => step322 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof313 w hw
    · exact proof322 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof311 (d : Dom) (h : step311 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(20,5),(9,20),(10,9),(11,9),(12,20),(13,12),(15,12),(16,12),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step312 e
    | 11 => step325 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof312 w hw
    · exact proof325 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof310 (d : Dom) (h : step310 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,12),(11,8),(13,12),(15,13),(16,12),(20,12),(8,13),(8,16)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof309 (d : Dom) (h : step309 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof308 (d : Dom) (h : step308 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,1),(16,1),(16,8)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof307 (d : Dom) (h : step307 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,12),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step308 e
    | 24 => step309 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof308 w hw
    · exact proof309 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof306 (d : Dom) (h : step306 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(10,9),(11,9),(12,2),(13,12),(14,2),(15,2),(15,12),(16,5),(19,5),(20,12),(1,2),(8,1),(11,1),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step307 e
    | 9 => step310 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof307 w hw
    · exact proof310 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof305 (d : Dom) (h : step305 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,19),(10,9),(11,9),(12,9),(13,12),(15,12),(16,12),(20,9),(20,12)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof304 (d : Dom) (h : step304 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,19),(10,9),(10,19),(11,9),(11,10),(14,10),(14,19),(15,10),(15,11),(20,9),(1,11),(8,11),(9,10),(9,14)] (by decide +kernel) d sd
  exact empty_reject ⟨9,by decide⟩ _ h upto
theorem proof303 (d : Dom) (h : step303 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(9,5),(10,9),(11,10),(14,2),(15,2),(19,5),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 7 => step304 e
    | 18 => step305 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof304 w hw
    · exact proof305 w hw
    · contradiction
  exact branch_reject ⟨19,by decide⟩ _ f ok h upto
theorem proof302 (d : Dom) (h : step302 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,4),(16,4),(20,4),(20,6),(2,6),(5,6),(12,16),(19,20),(9,19)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step303 e
    | 18 => step306 e
    | 22 => step311 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof303 w hw
    · exact proof306 w hw
    · exact proof311 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof301 (d : Dom) (h : step301 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof300 (d : Dom) (h : step300 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(14,9),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof299 (d : Dom) (h : step299 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step300 e
    | 6 => step301 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof300 w hw
    · exact proof301 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof298 (d : Dom) (h : step298 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(19,9),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof297 (d : Dom) (h : step297 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof296 (d : Dom) (h : step296 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(19,2),(19,14)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof295 (d : Dom) (h : step295 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step296 e
    | 20 => step297 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof296 w hw
    · exact proof297 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof294 (d : Dom) (h : step294 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step295 e
    | 5 => step298 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof295 w hw
    · exact proof298 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof293 (d : Dom) (h : step293 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,5),(19,5),(20,6),(9,19),(12,20),(16,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step294 e
    | 25 => step299 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof294 w hw
    · exact proof299 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof292 (d : Dom) (h : step292 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(20,6),(9,20),(14,9),(15,14),(15,20)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof291 (d : Dom) (h : step291 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(19,6),(20,19),(9,19),(14,9),(14,19)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof290 (d : Dom) (h : step290 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(9,2),(10,9),(11,10),(14,10),(15,11),(19,5),(20,9),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 22 => step291 e
    | 30 => step292 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof291 w hw
    · exact proof292 w hw
    · contradiction
  exact branch_reject ⟨6,by decide⟩ _ f ok h upto
theorem proof289 (d : Dom) (h : step289 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(2,1),(5,2),(6,1),(6,2),(8,1),(9,1),(10,9),(11,1),(11,9),(12,1),(13,12),(14,2),(15,2),(15,12),(16,4),(19,4),(20,9),(20,12),(2,6),(5,6),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step290 e
    | 22 => step293 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof290 w hw
    · exact proof293 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof288 (d : Dom) (h : step288 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15),(12,13),(14,10),(14,15)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof287 (d : Dom) (h : step287 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(13,10),(13,11)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof286 (d : Dom) (h : step286 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof285 (d : Dom) (h : step285 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof284 (d : Dom) (h : step284 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof283 (d : Dom) (h : step283 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step284 e
    | 20 => step285 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof284 w hw
    · exact proof285 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof282 (d : Dom) (h : step282 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step283 e
    | 25 => step286 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof283 w hw
    · exact proof286 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof281 (d : Dom) (h : step281 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof280 (d : Dom) (h : step280 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof279 (d : Dom) (h : step279 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof278 (d : Dom) (h : step278 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step279 e
    | 20 => step280 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof279 w hw
    · exact proof280 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof277 (d : Dom) (h : step277 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step278 e
    | 25 => step281 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof278 w hw
    · exact proof281 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof276 (d : Dom) (h : step276 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step277 e
    | 7 => step282 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof277 w hw
    · exact proof282 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof275 (d : Dom) (h : step275 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step276 e
    | 5 => step287 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof276 w hw
    · exact proof287 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof274 (d : Dom) (h : step274 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,1),(6,4),(8,1),(8,4),(11,1),(11,6),(13,4),(15,6),(16,4),(20,6),(1,8),(2,6),(2,15),(5,2),(5,6),(9,11),(9,20),(10,11),(12,13),(12,16),(14,2),(14,15),(15,2),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step275 e
    | 9 => step288 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof275 w hw
    · exact proof288 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof273 (d : Dom) (h : step273 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,13),(12,13),(14,13),(15,12),(16,12),(20,12),(2,12),(2,15),(5,2),(6,2),(9,12),(9,20),(10,15),(14,10),(14,15)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof272 (d : Dom) (h : step272 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,13),(15,12),(16,12),(16,13)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof271 (d : Dom) (h : step271 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,8),(15,11),(9,11),(10,11),(12,13),(14,15),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 11 => step272 e
    | 17 => step273 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof272 w hw
    · exact proof273 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof270 (d : Dom) (h : step270 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(19,9),(20,19),(5,19),(6,20),(16,5),(16,6)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof269 (d : Dom) (h : step269 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(14,2),(15,2),(15,14),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof268 (d : Dom) (h : step268 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,2),(13,12),(15,12),(15,13),(16,12),(20,12),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof267 (d : Dom) (h : step267 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2),(14,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step268 e
    | 20 => step269 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof268 w hw
    · exact proof269 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof266 (d : Dom) (h : step266 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(16,8),(20,11),(2,15),(6,11),(9,11),(9,20),(10,9),(10,11),(12,13),(12,16),(14,15),(19,9),(19,20),(20,9),(2,6),(5,6)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step267 e
    | 6 => step270 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof267 w hw
    · exact proof270 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof265 (d : Dom) (h : step265 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof264 (d : Dom) (h : step264 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9),(5,9),(5,10)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof263 (d : Dom) (h : step263 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,12),(15,12),(15,13),(16,12),(20,12),(20,16),(2,15),(6,16),(6,20),(9,20),(11,13),(11,15),(14,15),(19,20),(2,6),(5,2),(5,6),(9,11),(10,9),(10,11),(14,2),(19,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step264 e
    | 5 => step265 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof264 w hw
    · exact proof265 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof262 (d : Dom) (h : step262 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof261 (d : Dom) (h : step261 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof260 (d : Dom) (h : step260 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof259 (d : Dom) (h : step259 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2),(14,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step260 e
    | 20 => step261 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof260 w hw
    · exact proof261 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof258 (d : Dom) (h : step258 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(15,13),(11,15),(9,11),(10,11)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step259 e
    | 6 => step262 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof259 w hw
    · exact proof262 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof257 (d : Dom) (h : step257 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,9),(6,5),(10,9),(11,9),(19,9),(20,19),(5,10),(5,19)] (by decide +kernel) d sd
  exact empty_reject ⟨5,by decide⟩ _ h upto
theorem proof256 (d : Dom) (h : step256 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(19,5),(20,5),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof255 (d : Dom) (h : step255 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(5,2),(6,2),(10,2),(10,5)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof254 (d : Dom) (h : step254 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(5,2),(6,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step255 e
    | 20 => step256 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof255 w hw
    · exact proof256 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof253 (d : Dom) (h : step253 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,14),(15,14),(9,10),(11,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step254 e
    | 6 => step257 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof254 w hw
    · exact proof257 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof252 (d : Dom) (h : step252 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,5),(10,5),(11,6),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof251 (d : Dom) (h : step251 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,5),(10,9),(11,9),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof250 (d : Dom) (h : step250 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,14),(9,2),(10,9),(11,9),(19,9),(20,19),(5,19),(6,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step251 e
    | 7 => step252 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof251 w hw
    · exact proof252 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof249 (d : Dom) (h : step249 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step250 e
    | 21 => step253 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof250 w hw
    · exact proof253 w hw
    · contradiction
  exact branch_reject ⟨14,by decide⟩ _ f ok h upto
theorem proof248 (d : Dom) (h : step248 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,12),(5,2),(6,2),(9,12),(10,9),(11,9),(13,12),(14,2),(15,2),(15,12),(16,12),(19,9),(20,9),(20,12),(2,15),(9,20),(14,15),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step249 e
    | 25 => step258 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof249 w hw
    · exact proof258 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof247 (d : Dom) (h : step247 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,12),(9,12),(13,12),(15,12),(16,12),(16,13)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof246 (d : Dom) (h : step246 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,8)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step247 e
    | 16 => step248 e
    | 24 => step263 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof247 w hw
    · exact proof248 w hw
    · exact proof263 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof245 (d : Dom) (h : step245 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(6,1),(8,1),(11,1),(12,1),(12,4),(13,12),(15,13),(16,4),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step246 e
    | 11 => step266 e
    | 25 => step271 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof246 w hw
    · exact proof266 w hw
    · exact proof271 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof244 (d : Dom) (h : step244 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,3),(2,3),(4,1),(4,3),(5,2),(5,3),(6,3),(6,4),(6,5),(8,1),(9,3),(10,9),(11,8),(11,10),(12,3),(13,12),(14,2),(15,13),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,16),(20,19),(1,4),(2,5),(9,19),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step245 e
    | 11 => step274 e
    | 18 => step289 e
    | 26 => step302 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof245 w hw
    · exact proof274 w hw
    · exact proof289 w hw
    · exact proof302 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof243 (d : Dom) (h : step243 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,17),(5,17),(6,17),(8,17),(10,17),(11,17),(13,17),(14,17),(15,17),(16,17),(18,17),(19,17),(20,17),(21,17),(22,17),(1,8),(1,18),(2,14),(4,18),(6,21),(8,18),(9,10),(11,21),(12,13),(12,18),(13,18),(15,21),(16,18),(18,21),(20,18),(20,21),(1,18),(4,18),(6,18),(8,1),(8,18),(11,18),(12,18),(13,12),(13,18),(15,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 2 => step244 e
    | 3 => step332 e
    | 16 => step333 e
    | 17 => step421 e
    | 18 => step422 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof244 w hw
    · exact proof332 w hw
    · exact proof333 w hw
    · exact proof421 w hw
    · exact proof422 w hw
    · contradiction
  exact branch_reject ⟨3,by decide⟩ _ f ok h upto
theorem proof242 (d : Dom) (h : step242 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof241 (d : Dom) (h : step241 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof240 (d : Dom) (h : step240 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof239 (d : Dom) (h : step239 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step240 e
    | 12 => step241 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof240 w hw
    · exact proof241 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof238 (d : Dom) (h : step238 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step239 e
    | 6 => step242 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof239 w hw
    · exact proof242 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof237 (d : Dom) (h : step237 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof236 (d : Dom) (h : step236 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof235 (d : Dom) (h : step235 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof234 (d : Dom) (h : step234 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step235 e
    | 12 => step236 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof235 w hw
    · exact proof236 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof233 (d : Dom) (h : step233 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,10),(14,10),(15,11),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step234 e
    | 6 => step237 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof234 w hw
    · exact proof237 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof232 (d : Dom) (h : step232 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof231 (d : Dom) (h : step231 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof230 (d : Dom) (h : step230 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof229 (d : Dom) (h : step229 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step230 e
    | 12 => step231 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof230 w hw
    · exact proof231 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof228 (d : Dom) (h : step228 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step229 e
    | 20 => step232 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof229 w hw
    · exact proof232 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof227 (d : Dom) (h : step227 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof226 (d : Dom) (h : step226 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof225 (d : Dom) (h : step225 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step226 e
    | 12 => step227 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof226 w hw
    · exact proof227 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof224 (d : Dom) (h : step224 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step225 e
    | 11 => step228 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof225 w hw
    · exact proof228 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof223 (d : Dom) (h : step223 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step224 e
    | 21 => step233 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof224 w hw
    · exact proof233 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof222 (d : Dom) (h : step222 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,19),(9,19),(10,9),(10,19),(11,9),(11,19),(13,19),(14,19),(15,19),(16,19),(18,19),(20,9),(20,19),(1,8),(1,11),(2,14),(8,11),(9,10),(11,20),(12,13),(12,16),(12,20),(13,12),(15,12),(15,20),(16,12),(16,20),(18,12),(18,20),(1,11),(1,18),(4,1),(4,18),(8,1),(8,11),(8,18),(12,18),(13,12),(13,18),(15,12),(16,12),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step223 e
    | 17 => step238 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof223 w hw
    · exact proof238 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof221 (d : Dom) (h : step221 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof220 (d : Dom) (h : step220 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof219 (d : Dom) (h : step219 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof218 (d : Dom) (h : step218 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step219 e
    | 12 => step220 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof219 w hw
    · exact proof220 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof217 (d : Dom) (h : step217 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,10),(14,10),(15,11),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step218 e
    | 6 => step221 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof218 w hw
    · exact proof221 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof216 (d : Dom) (h : step216 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof215 (d : Dom) (h : step215 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof214 (d : Dom) (h : step214 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof213 (d : Dom) (h : step213 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step214 e
    | 12 => step215 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof214 w hw
    · exact proof215 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof212 (d : Dom) (h : step212 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step213 e
    | 20 => step216 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof213 w hw
    · exact proof216 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof211 (d : Dom) (h : step211 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof210 (d : Dom) (h : step210 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof209 (d : Dom) (h : step209 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step210 e
    | 12 => step211 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof210 w hw
    · exact proof211 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof208 (d : Dom) (h : step208 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step209 e
    | 11 => step212 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof209 w hw
    · exact proof212 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof207 (d : Dom) (h : step207 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(10,11),(12,18),(13,18),(16,12),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step208 e
    | 21 => step217 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof208 w hw
    · exact proof217 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof206 (d : Dom) (h : step206 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof205 (d : Dom) (h : step205 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof204 (d : Dom) (h : step204 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,20),(12,20),(16,12),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,18),(15,18),(2,15),(10,11),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step205 e
    | 12 => step206 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof205 w hw
    · exact proof206 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof203 (d : Dom) (h : step203 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,19),(2,19),(4,19),(9,19),(10,9),(11,9),(12,9),(12,19),(13,12),(15,13),(16,12),(18,4),(20,9),(20,16),(1,9),(1,11),(2,9),(8,1),(8,11),(11,1),(12,20),(13,12),(14,2),(15,2),(15,12),(15,13),(16,12),(16,20),(18,12),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 26 => step204 e
    | 27 => step207 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof204 w hw
    · exact proof207 w hw
    · contradiction
  exact branch_reject ⟨20,by decide⟩ _ f ok h upto
theorem proof202 (d : Dom) (h : step202 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof201 (d : Dom) (h : step201 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof200 (d : Dom) (h : step200 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof199 (d : Dom) (h : step199 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step200 e
    | 24 => step201 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof200 w hw
    · exact proof201 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof198 (d : Dom) (h : step198 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,10),(14,9),(14,10),(15,11),(15,14),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step199 e
    | 18 => step202 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof199 w hw
    · exact proof202 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof197 (d : Dom) (h : step197 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof196 (d : Dom) (h : step196 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof195 (d : Dom) (h : step195 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof194 (d : Dom) (h : step194 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step195 e
    | 24 => step196 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof195 w hw
    · exact proof196 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof193 (d : Dom) (h : step193 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,10),(14,10),(15,11),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step194 e
    | 18 => step197 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof194 w hw
    · exact proof197 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof192 (d : Dom) (h : step192 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof191 (d : Dom) (h : step191 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof190 (d : Dom) (h : step190 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof189 (d : Dom) (h : step189 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step190 e
    | 24 => step191 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof190 w hw
    · exact proof191 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof188 (d : Dom) (h : step188 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step189 e
    | 20 => step192 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof189 w hw
    · exact proof192 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof187 (d : Dom) (h : step187 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof186 (d : Dom) (h : step186 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof185 (d : Dom) (h : step185 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step186 e
    | 24 => step187 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof186 w hw
    · exact proof187 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof184 (d : Dom) (h : step184 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step185 e
    | 11 => step188 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof185 w hw
    · exact proof188 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof183 (d : Dom) (h : step183 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,9),(14,2),(15,2)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step184 e
    | 21 => step193 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof184 w hw
    · exact proof193 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof182 (d : Dom) (h : step182 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,19),(9,19),(10,9),(10,19),(11,9),(11,19),(13,19),(14,19),(15,19),(16,19),(18,19),(20,9),(20,19),(1,8),(1,11),(2,14),(8,11),(9,10),(11,20),(12,13),(12,16),(12,20),(13,12),(15,12),(15,20),(16,12),(16,20),(18,12),(18,20),(1,11),(1,18),(4,1),(4,18),(8,1),(8,11),(8,18),(12,18),(13,12),(13,18),(15,12),(16,12),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step183 e
    | 5 => step198 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof183 w hw
    · exact proof198 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof181 (d : Dom) (h : step181 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,2),(14,2),(15,2),(18,15),(1,18),(4,18),(8,1),(8,18),(12,1),(12,4),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof180 (d : Dom) (h : step180 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(13,8),(15,8),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof179 (d : Dom) (h : step179 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof178 (d : Dom) (h : step178 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step179 e
    | 24 => step180 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof179 w hw
    · exact proof180 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof177 (d : Dom) (h : step177 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,10),(14,10),(15,11),(2,14)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step178 e
    | 18 => step181 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof178 w hw
    · exact proof181 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof176 (d : Dom) (h : step176 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(14,2),(15,2),(11,14),(11,15),(1,11),(4,1),(8,1),(8,11),(12,1),(12,8)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof175 (d : Dom) (h : step175 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof174 (d : Dom) (h : step174 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(8,12),(8,13)] (by decide +kernel) d sd
  exact empty_reject ⟨8,by decide⟩ _ h upto
theorem proof173 (d : Dom) (h : step173 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,2),(4,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step174 e
    | 24 => step175 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof174 w hw
    · exact proof175 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof172 (d : Dom) (h : step172 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,16),(18,16),(12,13),(15,18),(2,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step173 e
    | 20 => step176 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof173 w hw
    · exact proof176 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof171 (d : Dom) (h : step171 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof170 (d : Dom) (h : step170 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof169 (d : Dom) (h : step169 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(15,18),(2,15),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step170 e
    | 24 => step171 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof170 w hw
    · exact proof171 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof168 (d : Dom) (h : step168 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step169 e
    | 11 => step172 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof169 w hw
    · exact proof172 w hw
    · contradiction
  exact branch_reject ⟨16,by decide⟩ _ f ok h upto
theorem proof167 (d : Dom) (h : step167 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(10,11),(12,18),(13,18),(16,12),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step168 e
    | 21 => step177 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof168 w hw
    · exact proof177 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof166 (d : Dom) (h : step166 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof165 (d : Dom) (h : step165 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,1),(14,2),(15,2),(10,14),(11,14),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof164 (d : Dom) (h : step164 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,20),(12,20),(16,12),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,18),(15,18),(2,15),(10,11),(13,15),(14,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step165 e
    | 24 => step166 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof165 w hw
    · exact proof166 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof163 (d : Dom) (h : step163 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,19),(2,19),(4,19),(9,19),(10,9),(11,9),(12,9),(12,19),(13,12),(15,13),(16,12),(18,4),(20,9),(20,16),(1,9),(1,11),(2,9),(8,1),(8,11),(11,1),(12,20),(13,12),(14,2),(15,2),(15,12),(15,13),(16,12),(16,20),(18,12),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 14 => step164 e
    | 15 => step167 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof164 w hw
    · exact proof167 w hw
    · contradiction
  exact branch_reject ⟨20,by decide⟩ _ f ok h upto
theorem proof162 (d : Dom) (h : step162 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(6,5),(19,5),(20,5),(20,6),(1,6),(4,6),(9,19)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step163 e
    | 7 => step182 e
    | 18 => step203 e
    | 19 => step222 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof163 w hw
    · exact proof182 w hw
    · exact proof203 w hw
    · exact proof222 w hw
    · contradiction
  exact branch_reject ⟨19,by decide⟩ _ f ok h upto
theorem proof161 (d : Dom) (h : step161 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(13,11),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,9),(12,10),(12,13),(13,8),(13,10)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof160 (d : Dom) (h : step160 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(16,4),(18,13),(20,18),(11,18),(12,20),(13,11),(16,12),(16,20),(19,20),(8,11),(9,11),(9,13),(10,11),(10,13)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof159 (d : Dom) (h : step159 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(9,10),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step160 e
    | 11 => step161 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof160 w hw
    · exact proof161 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof158 (d : Dom) (h : step158 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof157 (d : Dom) (h : step157 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof156 (d : Dom) (h : step156 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof155 (d : Dom) (h : step155 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof154 (d : Dom) (h : step154 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step155 e
    | 20 => step156 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof155 w hw
    · exact proof156 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof153 (d : Dom) (h : step153 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step154 e
    | 13 => step157 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof154 w hw
    · exact proof157 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof152 (d : Dom) (h : step152 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(16,20),(19,20),(9,11),(9,19),(10,11),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step153 e
    | 9 => step158 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof153 w hw
    · exact proof158 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof151 (d : Dom) (h : step151 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof150 (d : Dom) (h : step150 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof149 (d : Dom) (h : step149 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof148 (d : Dom) (h : step148 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step149 e
    | 20 => step150 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof149 w hw
    · exact proof150 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof147 (d : Dom) (h : step147 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,18),(11,18),(12,20),(16,12),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step148 e
    | 13 => step151 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof148 w hw
    · exact proof151 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof146 (d : Dom) (h : step146 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step147 e
    | 11 => step152 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof147 w hw
    · exact proof152 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof145 (d : Dom) (h : step145 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(4,5),(6,2),(6,5),(8,5),(10,5),(11,5),(11,6),(13,5),(14,2),(14,5),(15,2),(15,5),(15,6),(16,5),(18,5),(18,6),(19,5),(20,5),(20,6),(1,4),(1,6),(1,8),(1,18),(2,14),(4,1),(4,6),(4,18),(8,1),(8,18),(9,10),(9,19),(11,1),(12,13),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step146 e
    | 17 => step159 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof146 w hw
    · exact proof159 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof144 (d : Dom) (h : step144 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,10),(8,10),(9,10),(11,9),(12,9),(16,10),(18,11),(19,9),(19,10)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof143 (d : Dom) (h : step143 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof142 (d : Dom) (h : step142 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof141 (d : Dom) (h : step141 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(18,8),(1,4),(6,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step142 e
    | 10 => step143 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof142 w hw
    · exact proof143 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof140 (d : Dom) (h : step140 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof139 (d : Dom) (h : step139 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,9),(11,10),(16,10),(18,10),(18,11),(19,9),(19,10),(20,9),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(16,12),(16,18),(16,20),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step140 e
    | 11 => step141 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof140 w hw
    · exact proof141 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof138 (d : Dom) (h : step138 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof137 (d : Dom) (h : step137 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof136 (d : Dom) (h : step136 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(18,8),(1,4),(6,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step137 e
    | 10 => step138 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof137 w hw
    · exact proof138 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof135 (d : Dom) (h : step135 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof134 (d : Dom) (h : step134 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(18,11),(20,11),(1,18),(4,18),(8,1),(8,18),(12,18),(12,20),(13,18),(16,18),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step135 e
    | 11 => step136 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof135 w hw
    · exact proof136 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof133 (d : Dom) (h : step133 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,11),(8,1),(8,11),(12,8),(13,8),(13,11),(18,13),(1,8),(4,18),(6,18),(12,1),(12,13),(16,12),(20,12),(4,6),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof132 (d : Dom) (h : step132 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,8),(11,9),(12,9),(12,10),(13,10),(16,12),(18,8),(19,9),(20,9),(20,12),(1,9),(1,11),(4,1),(6,4),(8,1),(8,11),(12,20),(16,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 13 => step133 e
    | 15 => step134 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof133 w hw
    · exact proof134 w hw
    · contradiction
  exact branch_reject ⟨11,by decide⟩ _ f ok h upto
theorem proof131 (d : Dom) (h : step131 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,14),(11,14),(15,14),(9,10),(11,15),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step132 e
    | 7 => step139 e
    | 19 => step144 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof132 w hw
    · exact proof139 w hw
    · exact proof144 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof130 (d : Dom) (h : step130 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof129 (d : Dom) (h : step129 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(11,8),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof128 (d : Dom) (h : step128 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(16,12),(20,16),(4,12),(4,16)] (by decide +kernel) d sd
  exact empty_reject ⟨4,by decide⟩ _ h upto
theorem proof127 (d : Dom) (h : step127 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,9),(4,1),(6,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step128 e
    | 12 => step129 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof128 w hw
    · exact proof129 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof126 (d : Dom) (h : step126 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(16,13),(18,13),(20,18),(1,8),(9,20),(11,18),(12,16),(19,20),(8,11),(10,11),(1,8),(9,10)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step127 e
    | 20 => step130 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof127 w hw
    · exact proof130 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof125 (d : Dom) (h : step125 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(11,1),(11,8),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof124 (d : Dom) (h : step124 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof123 (d : Dom) (h : step123 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,4),(9,20),(11,18),(16,20),(19,20),(1,11),(8,1),(8,11),(10,11),(1,8),(9,10)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step124 e
    | 12 => step125 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof124 w hw
    · exact proof125 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof122 (d : Dom) (h : step122 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,14),(8,14),(10,14),(11,10),(13,14),(15,14),(16,14),(18,15),(19,14),(20,15),(1,4),(1,18),(4,18),(6,15),(8,18),(9,19),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,12),(20,12),(1,6),(4,6)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step123 e
    | 11 => step126 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof123 w hw
    · exact proof126 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof121 (d : Dom) (h : step121 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof120 (d : Dom) (h : step120 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof119 (d : Dom) (h : step119 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(16,12),(20,16),(4,12),(4,16)] (by decide +kernel) d sd
  exact empty_reject ⟨4,by decide⟩ _ h upto
theorem proof118 (d : Dom) (h : step118 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,9),(4,1),(6,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step119 e
    | 12 => step120 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof119 w hw
    · exact proof120 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof117 (d : Dom) (h : step117 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(16,13),(18,13),(20,18),(9,20),(12,16),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step118 e
    | 20 => step121 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof118 w hw
    · exact proof121 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof116 (d : Dom) (h : step116 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof115 (d : Dom) (h : step115 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof114 (d : Dom) (h : step114 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step115 e
    | 12 => step116 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof115 w hw
    · exact proof116 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof113 (d : Dom) (h : step113 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,15),(18,15),(1,6),(1,18),(4,6),(4,18),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step114 e
    | 11 => step117 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof114 w hw
    · exact proof117 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof112 (d : Dom) (h : step112 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof111 (d : Dom) (h : step111 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof110 (d : Dom) (h : step110 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,15),(12,15),(13,15),(1,8),(1,13),(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,18),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step111 e
    | 12 => step112 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof111 w hw
    · exact proof112 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof109 (d : Dom) (h : step109 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,10),(11,10),(15,10),(15,11),(1,11),(8,11),(12,15),(13,12),(13,15),(16,12),(18,12),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 25 => step110 e
    | 27 => step113 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof110 w hw
    · exact proof113 w hw
    · contradiction
  exact branch_reject ⟨15,by decide⟩ _ f ok h upto
theorem proof108 (d : Dom) (h : step108 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof107 (d : Dom) (h : step107 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof106 (d : Dom) (h : step106 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(13,8),(18,8),(1,4),(6,18),(12,13),(15,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step107 e
    | 10 => step108 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof107 w hw
    · exact proof108 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof105 (d : Dom) (h : step105 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(15,13),(16,12),(18,13),(20,16),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof104 (d : Dom) (h : step104 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,10),(16,10),(18,10),(18,11),(19,10),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(15,12),(16,12),(16,18),(16,20),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step105 e
    | 11 => step106 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof105 w hw
    · exact proof106 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof103 (d : Dom) (h : step103 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof102 (d : Dom) (h : step102 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof101 (d : Dom) (h : step101 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,19),(20,19),(1,8),(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step102 e
    | 24 => step103 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof102 w hw
    · exact proof103 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof100 (d : Dom) (h : step100 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof99 (d : Dom) (h : step99 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof98 (d : Dom) (h : step98 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step99 e
    | 24 => step100 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof99 w hw
    · exact proof100 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof97 (d : Dom) (h : step97 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,20),(12,20),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,8),(13,18),(15,8),(15,11),(15,18)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof96 (d : Dom) (h : step96 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,19),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 14 => step97 e
    | 15 => step98 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof97 w hw
    · exact proof98 w hw
    · contradiction
  exact branch_reject ⟨20,by decide⟩ _ f ok h upto
theorem proof95 (d : Dom) (h : step95 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(20,6),(12,20),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step96 e
    | 7 => step101 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof96 w hw
    · exact proof101 w hw
    · contradiction
  exact branch_reject ⟨19,by decide⟩ _ f ok h upto
theorem proof94 (d : Dom) (h : step94 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof93 (d : Dom) (h : step93 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12),(20,16),(8,13),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof92 (d : Dom) (h : step92 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step93 e
    | 9 => step94 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof93 w hw
    · exact proof94 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof91 (d : Dom) (h : step91 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,16),(20,18),(8,13),(11,13),(11,15),(11,18)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof90 (d : Dom) (h : step90 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(8,1),(15,6),(18,6),(1,18),(4,18),(8,18),(12,15),(12,18),(13,15),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step91 e
    | 11 => step92 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof91 w hw
    · exact proof92 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof89 (d : Dom) (h : step89 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,12),(15,12),(16,12),(18,12),(20,18),(8,13),(8,18),(11,13),(11,15),(11,18)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof88 (d : Dom) (h : step88 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,12),(11,8),(16,12),(20,12),(8,16),(11,20),(13,16),(15,11),(18,15),(18,20)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof87 (d : Dom) (h : step87 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(8,1),(12,4),(16,4),(16,6),(18,16),(20,16),(1,4),(12,1),(12,16),(13,12),(15,13)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step88 e
    | 12 => step89 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof88 w hw
    · exact proof89 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof86 (d : Dom) (h : step86 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,8),(12,9),(12,10),(13,10),(15,12),(16,12),(18,8),(20,12),(1,9),(4,1),(6,4)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 26 => step87 e
    | 27 => step90 e
    | 30 => step95 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof87 w hw
    · exact proof90 w hw
    · exact proof95 w hw
    · contradiction
  exact branch_reject ⟨6,by decide⟩ _ f ok h upto
theorem proof85 (d : Dom) (h : step85 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,14),(4,1),(8,1),(9,14),(10,9),(11,9),(12,14),(13,12),(16,12),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step86 e
    | 7 => step104 e
    | 21 => step109 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof86 w hw
    · exact proof104 w hw
    · exact proof109 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof84 (d : Dom) (h : step84 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,5),(2,5),(4,5),(6,2),(6,4),(9,2),(9,5),(10,9),(11,10),(12,2),(12,5),(13,12),(14,2),(15,2),(15,13),(16,5),(18,4),(19,5),(20,9),(20,16),(1,2),(1,6),(4,6),(8,1),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step85 e
    | 19 => step122 e
    | 21 => step131 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof85 w hw
    · exact proof122 w hw
    · exact proof131 w hw
    · contradiction
  exact branch_reject ⟨14,by decide⟩ _ f ok h upto
theorem proof83 (d : Dom) (h : step83 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(13,11),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,9),(12,10),(12,13),(13,8),(13,10)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof82 (d : Dom) (h : step82 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(16,4),(18,13),(20,18),(11,18),(12,20),(13,11),(16,12),(16,20),(19,20),(8,11),(9,11),(9,13),(10,11),(10,13)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof81 (d : Dom) (h : step81 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,2),(11,10),(14,2),(15,14),(10,14),(11,15),(9,10),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step82 e
    | 11 => step83 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof82 w hw
    · exact proof83 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof80 (d : Dom) (h : step80 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8),(15,11),(15,13),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof79 (d : Dom) (h : step79 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof78 (d : Dom) (h : step78 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof77 (d : Dom) (h : step77 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof76 (d : Dom) (h : step76 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step77 e
    | 20 => step78 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof77 w hw
    · exact proof78 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof75 (d : Dom) (h : step75 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step76 e
    | 25 => step79 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof76 w hw
    · exact proof79 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof74 (d : Dom) (h : step74 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(16,20),(19,20),(9,11),(9,19),(10,11),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step75 e
    | 9 => step80 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof75 w hw
    · exact proof80 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof73 (d : Dom) (h : step73 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,8),(13,8),(15,11),(10,13),(10,15)] (by decide +kernel) d sd
  exact empty_reject ⟨10,by decide⟩ _ h upto
theorem proof72 (d : Dom) (h : step72 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(14,10),(15,10),(15,11)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof71 (d : Dom) (h : step71 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,9),(13,12),(15,12),(16,12),(20,12),(20,16),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof70 (d : Dom) (h : step70 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step71 e
    | 20 => step72 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof71 w hw
    · exact proof72 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof69 (d : Dom) (h : step69 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,18),(11,18),(12,20),(16,12),(16,20),(19,20),(8,11),(9,11),(9,19),(10,11),(12,16)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step70 e
    | 25 => step73 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof70 w hw
    · exact proof73 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof68 (d : Dom) (h : step68 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,2),(10,9),(11,9),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step69 e
    | 11 => step74 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof69 w hw
    · exact proof74 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof67 (d : Dom) (h : step67 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,5),(4,5),(6,2),(6,5),(8,5),(10,5),(11,5),(11,6),(13,5),(14,2),(14,5),(15,2),(15,5),(15,6),(16,5),(18,5),(18,6),(19,5),(20,5),(20,6),(1,4),(1,6),(1,8),(1,18),(2,14),(4,1),(4,6),(4,18),(8,1),(8,18),(9,10),(9,19),(11,1),(12,13),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 4 => step68 e
    | 5 => step81 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof68 w hw
    · exact proof81 w hw
    · contradiction
  exact branch_reject ⟨2,by decide⟩ _ f ok h upto
theorem proof66 (d : Dom) (h : step66 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof65 (d : Dom) (h : step65 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof64 (d : Dom) (h : step64 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(18,8),(1,4),(6,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step65 e
    | 10 => step66 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof65 w hw
    · exact proof66 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof63 (d : Dom) (h : step63 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof62 (d : Dom) (h : step62 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,9),(11,10),(16,10),(18,10),(18,11),(19,9),(19,10),(20,9),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(16,12),(16,18),(16,20),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step63 e
    | 11 => step64 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof63 w hw
    · exact proof64 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof61 (d : Dom) (h : step61 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof60 (d : Dom) (h : step60 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof59 (d : Dom) (h : step59 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(18,8),(1,4),(6,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step60 e
    | 10 => step61 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof60 w hw
    · exact proof61 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof58 (d : Dom) (h : step58 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(16,12),(18,12),(20,12),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof57 (d : Dom) (h : step57 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(18,11),(20,11),(1,18),(4,18),(8,1),(8,18),(12,18),(12,20),(13,18),(16,18),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step58 e
    | 11 => step59 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof58 w hw
    · exact proof59 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof56 (d : Dom) (h : step56 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,11),(8,1),(8,11),(12,8),(13,8),(13,11),(18,13),(1,8),(4,18),(6,18),(12,1),(12,13),(16,12),(20,12),(4,6),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof55 (d : Dom) (h : step55 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,8),(11,9),(12,9),(12,10),(13,10),(16,12),(18,8),(19,9),(20,9),(20,12),(1,9),(1,11),(4,1),(6,4),(8,1),(8,11),(12,20),(16,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 25 => step56 e
    | 27 => step57 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof56 w hw
    · exact proof57 w hw
    · contradiction
  exact branch_reject ⟨11,by decide⟩ _ f ok h upto
theorem proof54 (d : Dom) (h : step54 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,10),(8,10),(9,10),(11,9),(12,9),(16,10),(18,11),(19,9),(19,10)] (by decide +kernel) d sd
  exact empty_reject ⟨19,by decide⟩ _ h upto
theorem proof53 (d : Dom) (h : step53 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,14),(11,14),(15,14),(9,10),(11,15),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 7 => step54 e
    | 17 => step55 e
    | 19 => step62 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof54 w hw
    · exact proof55 w hw
    · exact proof62 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof52 (d : Dom) (h : step52 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof51 (d : Dom) (h : step51 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(11,8),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof50 (d : Dom) (h : step50 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(16,12),(20,16),(4,12),(4,16)] (by decide +kernel) d sd
  exact empty_reject ⟨4,by decide⟩ _ h upto
theorem proof49 (d : Dom) (h : step49 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,9),(4,1),(6,1),(8,1),(11,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step50 e
    | 24 => step51 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof50 w hw
    · exact proof51 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof48 (d : Dom) (h : step48 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(16,13),(18,13),(20,18),(1,8),(9,20),(11,18),(12,16),(19,20),(8,11),(10,11),(1,8),(9,10)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step49 e
    | 20 => step52 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof49 w hw
    · exact proof52 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof47 (d : Dom) (h : step47 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(11,1),(11,8),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof46 (d : Dom) (h : step46 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(10,9),(11,9),(11,10),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof45 (d : Dom) (h : step45 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,4),(9,20),(11,18),(16,20),(19,20),(1,11),(8,1),(8,11),(10,11),(1,8),(9,10)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step46 e
    | 24 => step47 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof46 w hw
    · exact proof47 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof44 (d : Dom) (h : step44 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,14),(8,14),(10,14),(11,10),(13,14),(15,14),(16,14),(18,15),(19,14),(20,15),(1,4),(1,18),(4,18),(6,15),(8,18),(9,19),(12,15),(12,16),(12,18),(13,12),(13,15),(13,18),(16,12),(16,18),(18,12),(20,12),(1,6),(4,6)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step45 e
    | 11 => step48 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof45 w hw
    · exact proof48 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof43 (d : Dom) (h : step43 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(19,9),(20,9),(6,19),(6,20),(1,6),(4,1),(4,6),(8,1),(12,1),(12,4)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof42 (d : Dom) (h : step42 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof41 (d : Dom) (h : step41 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(16,12),(20,16),(4,12),(4,16)] (by decide +kernel) d sd
  exact empty_reject ⟨4,by decide⟩ _ h upto
theorem proof40 (d : Dom) (h : step40 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,9),(4,1),(6,1),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step41 e
    | 24 => step42 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof41 w hw
    · exact proof42 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof39 (d : Dom) (h : step39 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(16,13),(18,13),(20,18),(9,20),(12,16),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step40 e
    | 20 => step43 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof40 w hw
    · exact proof43 w hw
    · contradiction
  exact branch_reject ⟨9,by decide⟩ _ f ok h upto
theorem proof38 (d : Dom) (h : step38 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof37 (d : Dom) (h : step37 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof36 (d : Dom) (h : step36 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step37 e
    | 24 => step38 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof37 w hw
    · exact proof38 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof35 (d : Dom) (h : step35 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,15),(18,15),(1,6),(1,18),(4,6),(4,18),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step36 e
    | 11 => step39 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof36 w hw
    · exact proof39 w hw
    · contradiction
  exact branch_reject ⟨13,by decide⟩ _ f ok h upto
theorem proof34 (d : Dom) (h : step34 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,1),(8,1),(16,4),(20,4),(20,6)] (by decide +kernel) d sd
  exact empty_reject ⟨20,by decide⟩ _ h upto
theorem proof33 (d : Dom) (h : step33 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,1),(19,9),(20,9),(6,19),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof32 (d : Dom) (h : step32 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,15),(12,15),(13,15),(1,8),(1,13),(8,13),(12,13),(18,8),(20,18),(1,12),(4,1),(6,1),(9,20),(16,18),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 16 => step33 e
    | 24 => step34 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof33 w hw
    · exact proof34 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof31 (d : Dom) (h : step31 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(9,10),(11,10),(15,10),(15,11),(1,11),(8,11),(12,15),(13,12),(13,15),(16,12),(18,12),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 13 => step32 e
    | 15 => step35 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof32 w hw
    · exact proof35 w hw
    · contradiction
  exact branch_reject ⟨15,by decide⟩ _ f ok h upto
theorem proof30 (d : Dom) (h : step30 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(6,4),(16,1),(16,4)] (by decide +kernel) d sd
  exact empty_reject ⟨16,by decide⟩ _ h upto
theorem proof29 (d : Dom) (h : step29 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(20,12),(4,16),(6,16),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof28 (d : Dom) (h : step28 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,8),(13,8),(18,8),(1,4),(6,18),(12,13),(15,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step29 e
    | 10 => step30 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof29 w hw
    · exact proof30 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof27 (d : Dom) (h : step27 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,8),(12,1),(13,8),(15,13),(16,12),(18,13),(20,16),(4,16),(6,16),(6,18),(6,20)] (by decide +kernel) d sd
  exact empty_reject ⟨6,by decide⟩ _ h upto
theorem proof26 (d : Dom) (h : step26 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,10),(16,10),(18,10),(18,11),(19,10),(20,10),(20,11),(1,8),(1,11),(1,18),(4,1),(4,18),(6,1),(8,1),(8,11),(8,18),(9,19),(12,16),(12,18),(12,20),(13,12),(13,18),(15,12),(16,12),(16,18),(16,20),(20,12)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step27 e
    | 11 => step28 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof27 w hw
    · exact proof28 w hw
    · contradiction
  exact branch_reject ⟨8,by decide⟩ _ f ok h upto
theorem proof25 (d : Dom) (h : step25 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof24 (d : Dom) (h : step24 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof23 (d : Dom) (h : step23 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,19),(20,19),(1,8),(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step24 e
    | 12 => step25 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof24 w hw
    · exact proof25 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof22 (d : Dom) (h : step22 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,1),(8,1),(11,1),(13,8),(15,8),(15,11),(18,1),(18,15)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof21 (d : Dom) (h : step21 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,13),(16,12),(18,13),(13,16),(15,18),(8,13),(11,15),(12,8),(12,13)] (by decide +kernel) d sd
  exact empty_reject ⟨12,by decide⟩ _ h upto
theorem proof20 (d : Dom) (h : step20 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(11,20),(18,20),(1,11),(1,18),(4,18),(8,11),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step21 e
    | 12 => step22 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof21 w hw
    · exact proof22 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof19 (d : Dom) (h : step19 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(4,20),(12,20),(16,20),(1,4),(1,16),(4,16),(12,16),(18,4),(1,12),(8,1),(11,1),(13,8),(13,18),(15,8),(15,11),(15,18)] (by decide +kernel) d sd
  exact empty_reject ⟨15,by decide⟩ _ h upto
theorem proof18 (d : Dom) (h : step18 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,19),(8,1)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 26 => step19 e
    | 27 => step20 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof19 w hw
    · exact proof20 w hw
    · contradiction
  exact branch_reject ⟨20,by decide⟩ _ f ok h upto
theorem proof17 (d : Dom) (h : step17 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(20,6),(12,20),(16,20),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 18 => step18 e
    | 19 => step23 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof18 w hw
    · exact proof23 w hw
    · contradiction
  exact branch_reject ⟨19,by decide⟩ _ f ok h upto
theorem proof16 (d : Dom) (h : step16 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,1),(11,8),(13,1),(13,8)] (by decide +kernel) d sd
  exact empty_reject ⟨13,by decide⟩ _ h upto
theorem proof15 (d : Dom) (h : step15 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(12,1),(13,12),(15,12),(16,12),(20,16),(8,13),(11,13),(11,15)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof14 (d : Dom) (h : step14 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,4),(16,4),(18,4),(20,18),(1,8),(11,18),(12,16),(19,20)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 8 => step15 e
    | 9 => step16 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof15 w hw
    · exact proof16 w hw
    · contradiction
  exact branch_reject ⟨1,by decide⟩ _ f ok h upto
theorem proof13 (d : Dom) (h : step13 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,4),(12,1),(13,12),(15,13),(16,4),(18,13),(20,16),(20,18),(8,13),(11,13),(11,15),(11,18)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof12 (d : Dom) (h : step12 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(8,1),(15,6),(18,6),(1,18),(4,18),(8,18),(12,15),(12,18),(13,15),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 10 => step13 e
    | 11 => step14 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof13 w hw
    · exact proof14 w hw
    · contradiction
  exact branch_reject ⟨4,by decide⟩ _ f ok h upto
theorem proof11 (d : Dom) (h : step11 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(13,12),(15,12),(16,12),(18,12),(20,18),(8,13),(8,18),(11,13),(11,15),(11,18)] (by decide +kernel) d sd
  exact empty_reject ⟨11,by decide⟩ _ h upto
theorem proof10 (d : Dom) (h : step10 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,12),(11,8),(16,12),(20,12),(8,16),(11,20),(13,16),(15,11),(18,15),(18,20)] (by decide +kernel) d sd
  exact empty_reject ⟨18,by decide⟩ _ h upto
theorem proof9 (d : Dom) (h : step9 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,6),(4,6),(8,1),(12,4),(16,4),(16,6),(18,16),(20,16),(1,4),(12,1),(12,16),(13,12),(15,13)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 9 => step10 e
    | 24 => step11 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof10 w hw
    · exact proof11 w hw
    · contradiction
  exact branch_reject ⟨12,by decide⟩ _ f ok h upto
theorem proof8 (d : Dom) (h : step8 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(8,10),(9,10),(11,8),(12,9),(12,10),(13,10),(15,12),(16,12),(18,8),(20,12),(1,9),(4,1),(6,4)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 14 => step9 e
    | 15 => step12 e
    | 30 => step17 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof9 w hw
    · exact proof12 w hw
    · exact proof17 w hw
    · contradiction
  exact branch_reject ⟨6,by decide⟩ _ f ok h upto
theorem proof7 (d : Dom) (h : step7 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,14),(4,1),(8,1),(9,14),(10,9),(11,9),(12,14),(13,12),(16,12),(19,9),(20,9)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 17 => step8 e
    | 19 => step26 e
    | 21 => step31 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof8 w hw
    · exact proof26 w hw
    · exact proof31 w hw
    · contradiction
  exact branch_reject ⟨10,by decide⟩ _ f ok h upto
theorem proof6 (d : Dom) (h : step6 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,5),(2,5),(4,5),(6,2),(6,4),(9,2),(9,5),(10,9),(11,10),(12,2),(12,5),(13,12),(14,2),(15,2),(15,13),(16,5),(18,4),(19,5),(20,9),(20,16),(1,2),(1,6),(4,6),(8,1),(12,15),(13,15)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 5 => step7 e
    | 7 => step44 e
    | 21 => step53 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof7 w hw
    · exact proof44 w hw
    · exact proof53 w hw
    · contradiction
  exact branch_reject ⟨14,by decide⟩ _ f ok h upto
theorem proof5 (d : Dom) (h : step5 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(6,21),(11,21),(15,21),(18,21),(20,21),(22,21),(1,18),(4,18),(8,18),(12,18),(13,18),(16,18)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 6 => step6 e
    | 7 => step67 e
    | 18 => step84 e
    | 19 => step145 e
    | 22 => step162 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof6 w hw
    · exact proof67 w hw
    · exact proof84 w hw
    · exact proof145 w hw
    · exact proof162 w hw
    · contradiction
  exact branch_reject ⟨5,by decide⟩ _ f ok h upto
theorem proof4 (d : Dom) (h : step4 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(2,21),(4,21),(5,2),(5,21),(6,2),(6,21),(8,21),(9,5),(9,21),(10,9),(10,21),(11,9),(11,21),(12,5),(12,10),(13,10),(13,21),(14,2),(14,10),(14,21)] (by decide +kernel) d sd
  exact empty_reject ⟨14,by decide⟩ _ h upto
theorem proof3 (d : Dom) (h : step3 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,17),(2,17),(3,17),(4,3),(4,17),(5,3),(5,17),(6,3),(6,5),(8,17),(9,3),(9,17),(10,9),(11,9),(12,3),(12,17),(13,12),(14,17),(15,14),(16,3),(16,12),(19,3),(19,9),(20,3),(20,9),(1,3),(2,3)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 7 => step4 e
    | 23 => step5 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof4 w hw
    · exact proof5 w hw
    · contradiction
  exact branch_reject ⟨21,by decide⟩ _ f ok h upto
theorem proof2 (d : Dom) (h : step2 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,7),(2,7),(3,7),(4,3),(5,3),(6,3),(9,7),(12,7),(16,3),(19,3),(20,3)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 3 => step3 e
    | 19 => step243 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof3 w hw
    · exact proof243 w hw
    · contradiction
  exact branch_reject ⟨17,by decide⟩ _ f ok h upto
theorem proof1 (d : Dom) (h : step1 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 1 => step2 e
    | 17 => step423 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof2 w hw
    · exact proof423 w hw
    · contradiction
  exact branch_reject ⟨7,by decide⟩ _ f ok h upto
theorem proof0 (d : Dom) (h : step0 d = true) : ¬ Sat d := by
  intro sd
  have upto := fold_valid [(1,0),(1,4),(2,0),(2,5),(2,21),(3,0),(3,4),(3,17),(4,0),(4,1),(4,3),(4,6),(5,0),(5,2),(5,3),(5,6),(5,21),(6,0),(6,1),(6,3),(6,4),(6,22),(8,0),(8,1),(8,7),(8,11),(9,0),(9,10),(9,21),(10,0),(10,7),(10,11),(10,21),(11,0),(11,1),(11,7),(11,8),(11,22),(12,0),(12,13),(13,0),(13,7),(13,15),(14,0),(14,2),(14,7),(14,15),(14,21),(15,0),(15,2),(15,7),(15,13),(15,22),(16,0),(16,3),(16,18),(18,0),(18,1),(18,3),(18,4),(18,7),(18,17),(18,22),(19,0),(19,3),(19,20),(19,21),(20,0),(20,3),(20,16),(20,22),(1,4),(1,18),(2,5),(4,6),(4,18),(8,11),(9,10),(12,13),(12,18),(13,15),(16,18),(1,4),(12,13)] (by decide +kernel) d sd
  let f (v : Nat) (e : Dom) := match v with
    | 0 => step1 e
    | 16 => step424 e
    | _ => false
  have ok (v : Nat) (w : Dom) (hw : f v w=true) : ¬Sat w := by
    unfold f at hw
    split at hw
    · exact proof1 w hw
    · exact proof424 w hw
    · contradiction
  exact branch_reject ⟨0,by decide⟩ _ f ok h upto
theorem impossible : ¬ Sat initial := proof0 initial numerical
end PEqualNP.Outside.L_meta_9750_aux.Weak
namespace PEqualNP.Outside.L_meta_9750_aux.Ferrers
abbrev Row := Fin 23
abbrev Bit := Fin 5
abbrev Col := Fin 6
def profile (r : Row) : Nat := ![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] r
def sub (i j : Row) := profile i &&& profile j == profile i
def chain (i : Fin 5) : Row := ![0,7,17,21,22] i
inductive Atom
  | p (i : Row) (t : Bit)
  | h (i : Row) (q : Col)
  | d (i j : Row)
  | s (i j : Row) (t : Bit)
  deriving DecidableEq
def idx : Atom → Nat
  | .p i t => 1+i.val*5+t.val
  | .h i q => 116+i.val*6+q.val
  | .d i j => 254+i.val*23+j.val
  | .s i j t => 783+(i.val*23+j.val)*5+t.val
abbrev Lit := Bool × Atom
def enc (l : Lit) : Nat := 2*idx l.2+(if l.1 then 0 else 1)
inductive Rule
  | pm (i j : Row) (t : Bit)
  | hm (i j : Row) (q : Col)
  | yes (i j : Row) (t : Bit)
  | no (i j : Row) (t : Bit)
  | lo (i j : Row) (q : Col)
  | hi (i j : Row) (q : Col)
  | forward (i j : Row) (q : Col)
  | backward (i j : Row) (q : Col)
  | pin (s : Fin 5) (t : Fin 4)
  deriving DecidableEq
def choices (i j : Row) : List Lit :=
  (List.finRange 5).map (fun t => (true, Atom.s i j t))
def lits : Rule → List Lit
  | .pm i j t => [(false,.p i t),(true,.p j t)]
  | .hm i j q => [(false,.h i q),(true,.h j q)]
  | .yes i j t => [(false,.s i j t),(true,.p i t)]
  | .no i j t => [(false,.s i j t),(false,.p j t)]
  | .lo i j q => choices i j ++ [(false,.h i q)]
  | .hi i j q => choices i j ++ [(true,.h j q)]
  | .forward i j q => [(false,.d i j),(false,.h i q),(true,.h j q)]
  | .backward i j q => [(true,.d i j),(false,.h j q),(true,.h i q)]
  | .pin s t => [(decide (t.val<s.val),.p (chain s) t.castSucc)]
def valid : Rule → Bool
  | .pm i j _ | .hm i j _ => sub i j
  | .lo i j q | .hi i j q => (profile i).testBit q.val && !(profile j).testBit q.val
  | _ => true
def formula (rs : List Rule) := rs.map (fun r => (lits r).map enc)
def Ordered (h : Row → Col → Bool) (i j : Row) := ∀ q, h i q=true → h j q=true
instance (h : Row → Col → Bool) (i j : Row) : Decidable (Ordered h i j) :=
  inferInstanceAs (Decidable (∀ q : Col, h i q = true → h j q = true))
structure Data where
  p : Row → Bit → Bool
  h : Row → Col → Bool
  pm : ∀ i j, sub i j=true → ∀ t, p i t=true → p j t=true
  hm : ∀ i j, sub i j=true → ∀ q, h i q=true → h j q=true
  nested : ∀ i j, Ordered h i j ∨ Ordered h j i
  force : ∀ i j q, (profile i).testBit q.val=true → (profile j).testBit q.val=false →
    (∀ t, p i t=true → p j t=true) → h i q=false ∧ h j q=true
  anchor : ∀ s (t : Fin 4), p (chain s) t.castSucc=decide (t.val<s.val)
abbrev Raw := Fin 64
def leRaw (a b : Raw) : Prop := a.val &&& b.val = a.val
instance (a b : Raw) : Decidable (leRaw a b) := inferInstanceAs (Decidable (_ = _))
def repr (i : Row) : Raw := ![0,32,16,4,36,20,52,1,33,8,9,41,2,3,17,19,6,5,39,12,14,29,63] i
def assignment (x : Raw) (q : Col) (i : Fin 12) := if i.val<6 then x.val.testBit i.val else decide (i.val=6+q.val)
def target (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
theorem repsOkay : (∀ i j, sub i j=true → leRaw (repr i) (repr j)) ∧
  ∀ i q, target (assignment (repr i) q) = (profile i).testBit q.val := by decide +kernel
def probe (j : Fin 4) : Col := ![1,3,2,0] j
theorem stepsOkay : (∀ i j : Fin 5, i ≤ j → sub (chain i) (chain j)=true) ∧
  ∀ t : Fin 4, (profile (chain t.succ)).testBit (probe t).val=true ∧
    (profile (chain t.castSucc)).testBit (probe t).val=false := by decide +kernel
theorem fill : ∀ f : Fin 4 → Fin 5, Function.Injective f → ∃ z, ∀ t : Fin 5, t=z ∨ ∃ j,f j=t := by decide +kernel

/-- This interface grants all right-singleton-specific monotone decoders and arbitrary increasing source features. -/
structure Interface where
  pos : Raw → Bit → Bool
  rail : Raw → Col → Bool
  read : (Bit → Bool) → Bool → Col → Bool
  pm : ∀ x z,leRaw x z → ∀ t,pos x t=true → pos z t=true
  hm : ∀ x z,leRaw x z → ∀ q,rail x q=true → rail z q=true
  nested : ∀ x z, (∀ q,rail x q=true → rail z q=true) ∨ (∀ q,rail z q=true → rail x q=true)
  mono : ∀ a b s t q, (∀ v,a v=true → b v=true) → (s=true → t=true) →
    read a s q=true → read b t q=true
  fit : ∀ x q,read (pos x) (!(rail x q)) q=target (assignment x q)

theorem toData (v : Interface) : Nonempty Data := by
  let p (i : Row) := v.pos (repr i)
  let h (i : Row) := v.rail (repr i)
  have pm (i j : Row) (s : sub i j=true) := v.pm _ _ (repsOkay.1 i j s)
  have hm (i j : Row) (s : sub i j=true) := v.hm _ _ (repsOkay.1 i j s)
  have fit (i : Row) (q : Col) : v.read (p i) (!(h i q)) q=(profile i).testBit q.val :=
    (v.fit _ q).trans (repsOkay.2 i q)
  have forced (i j : Row) (q : Col) (one : (profile i).testBit q.val=true)
      (zero : (profile j).testBit q.val=false) (le : ∀ t,p i t=true → p j t=true) :
      h i q=false ∧ h j q=true := by
    have deny (a : (!(h i q))=true → (!(h j q))=true) : False := by
      have clash := v.mono _ _ _ _ q le a ((fit i q).trans one)
      rw [fit,zero] at clash;contradiction
    cases a : h i q <;> cases b : h j q <;> simp_all
  have grow (t : Fin 4) : ∃ a,p (chain t.succ) a=true ∧ p (chain t.castSucc) a=false := by
    by_contra ng
    have ord (a : Bit) (ha : p (chain t.succ) a=true) : p (chain t.castSucc) a=true := by
      cases eq : p (chain t.castSucc) a with
      | true => rfl
      | false => exact False.elim (ng ⟨a,ha,eq⟩)
    have step := stepsOkay.2 t
    have bad := forced _ _ (probe t) step.1 step.2 ord
    have rev := hm _ _ (stepsOkay.1 t.castSucc t.succ (le_of_lt (Fin.castSucc_lt_succ))) (probe t) bad.2
    change h (chain t.succ) (probe t)=true at rev
    rw [bad.1] at rev;contradiction
  choose f one zero using grow
  have levels (s : Fin 5) (t : Fin 4) : p (chain s) (f t)=decide (t.val<s.val) := by
    by_cases test : t.val<s.val
    · simp only [test,decide_true]
      exact pm _ _ (stepsOkay.1 t.succ s (show t.val+1 ≤ s.val by omega)) _ (one t)
    · simp only [test,decide_false]
      cases eq : p (chain s) (f t) with
      | false => rfl
      | true =>
        have c := pm _ _ (stepsOkay.1 s t.castSucc (show s.val ≤ t.val by omega)) _ eq
        change p (chain t.castSucc) (f t)=true at c
        rw [zero t] at c;contradiction
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have c := levels b.castSucc a;rw [eq,zero b] at c;simpa [lt] using c
    · have c := levels a.castSucc b;rw [←eq,zero a] at c;simpa [gt] using c
  obtain ⟨sp,full⟩ := fill f inj
  let perm : Bit → Bit := ![f 0,f 1,f 2,f 3,sp]
  have first (j : Fin 4) : perm j.castSucc=f j := by fin_cases j <;> rfl
  have sur (i : Bit) : ∃ j,perm j=i := by
    rcases full i with eq|⟨j,eq⟩
    · exact ⟨4,eq.symm⟩
    · exact ⟨j.castSucc,(first j).trans eq⟩
  refine ⟨⟨fun i j=>p i (perm j),h,fun i j s t=>pm i j s (perm t),hm,fun i j=>v.nested _ _,?_,?_⟩⟩
  · intro i j q one zero order
    apply forced i j q one zero
    intro t; obtain ⟨a,rfl⟩ := sur t; exact order a
  · intro s t;rw [first];exact levels s t
end PEqualNP.Outside.L_meta_9750_aux.Ferrers
namespace PEqualNP.Outside.L_meta_9750_aux.Weak
open PEqualNP.Outside.L_meta_9750_aux.Ferrers
def word (p : Bit → Bool) : Fin 32 :=
  ⟨((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0))%32,Nat.mod_lt _ (by decide)⟩
theorem bits : ∀ (p : Bit → Bool) (t : Bit), (word p).val.testBit t.val=p t := by decide +kernel
theorem tabData : ∀ a b : Fin 32,a≠b →
    (allowed 0 a.val).testBit b.val=true ∧
    ((∀ t : Bit,a.val.testBit t.val=true → b.val.testBit t.val=true) → (allowed 1 a.val).testBit b.val=true) ∧
    ((∀ t : Bit,b.val.testBit t.val=true → a.val.testBit t.val=true) → (allowed 2 a.val).testBit b.val=true) := by decide +kernel
theorem relData : ∀ i j : Row,
  relation i.val j.val = (if sub i j then 1 else if sub j i then 2 else 0) := by decide +kernel
theorem initData : ∀ (i : Row) (a : Fin 32),
  (∀ s : Fin 5, chain s=i → ∀ t : Fin 4,a.val.testBit t.castSucc.val=decide (t.val<s.val)) →
    (initial[i.val]?.getD 0).testBit a.val=true := by decide +kernel
theorem normalized_collision (p : Row → Bit → Bool)
    (pm : ∀ i j,sub i j=true → ∀ t,p i t=true → p j t=true)
    (anchor : ∀ s (t : Fin 4),p (chain s) t.castSucc=decide (t.val<s.val)) : ¬ Function.Injective p := by
  intro inj
  let z (i : Row) := word (p i)
  apply impossible
  refine ⟨z,?_,?_⟩
  · intro i j ij
    have ne : z i≠z j := by
      intro eq; apply ij; apply inj; funext t
      exact (bits _ t).symm.trans ((congrArg (fun w : Fin 32 => w.val.testBit t.val) eq).trans (bits _ t))
    have go (a b : Row) (le : sub a b=true) (t : Bit) :
        (z a).val.testBit t.val=true → (z b).val.testBit t.val=true := by
      simpa only [z,bits] using pm a b le t
    have td := tabData (z i) (z j) ne
    rw [relData]
    cases a : sub i j <;> cases b : sub j i <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      first | exact td.1 | exact td.2.1 (go i j a) | exact td.2.2 (go j i b)
  · intro i
    apply initData
    rintro s rfl t
    exact (bits _ t.castSucc).trans (anchor s t)
theorem finiteProfiles :
    (∀ i j : Row, sub i j=false → ∃ q : Col, (profile i).testBit q.val=true ∧ (profile j).testBit q.val=false) ∧
    (∀ i j : Row, sub i j=true → sub j i=true → i=j) := by decide +kernel
theorem noInterface (v : Interface) : False := by
  obtain ⟨m⟩ := toData v
  apply normalized_collision m.p m.pm m.anchor
  intro i j eq
  have reflect (a b : Row) (same : m.p a=m.p b) (le : Ordered m.h a b) : sub b a=true := by
    cases s : sub b a with
    | true => rfl
    | false =>
      obtain ⟨q,hb,ha⟩ := finiteProfiles.1 b a s
      have forced := m.force b a q hb ha (fun t h=>by rw [same];exact h)
      have clash := le q forced.2
      rw [forced.1] at clash;contradiction
  rcases m.nested i j with ij|ji
  · have s := reflect i j eq ij
    exact finiteProfiles.2 i j (reflect j i eq.symm (m.hm j i s)) s
  · have s := reflect j i eq.symm ji
    exact finiteProfiles.2 i j s (reflect i j eq (m.hm i j s))
end PEqualNP.Outside.L_meta_9750_aux.Weak
