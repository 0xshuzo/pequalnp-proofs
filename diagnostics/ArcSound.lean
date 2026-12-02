import PEqualNP.Defs
namespace ShoreTrace9750

abbrev Dom := Array Nat
abbrev Val := Fin 64
def profiles : Array Nat := #[0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63]
def initial : Dom := #[281479271743489,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,562958543486978,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,2251834173947912,18446744073709551615,18446744073709551615,18446744073709551615,36029346783166592,9223512776490647552]
def table : Array (Array Nat) := #[#[18446744065119617024,18446744057961338196,18446744048798741298,18446744006994392944,18446743996652785422,18446743851971338060,18446743705403473706,18446742976336985856,18446742965624701182,18446740759437595900,18446738551253971706,18446727514328887536,18446725304970841838,18446687776888802508,18446650246927690410,18446462600880259072,18446462590142971902,18445899633031184380,18445336673915174906,18442521882343309296,18441958922048700398,18432388628157890508,18422818332381740970,18374966857267478272,18374403896610062078,18229723552376749308,18085043206163725050,17361641478990917872,17216961131704151790,14757395256820157644,12297829380325550762,0,0,6148914686941549909,3689348810446943027,8608480537666353015,1085102588276182799,6872316338012905311,4557430798604517183,9187201404974890879,71777209999622399,6196765055036380671,3746769465191117823,8646753987682334719,1152656445263515647,6917331993331982335,4611451454157176831,9223090564025516031,281466386841599,6148820850496110591,3689292494835810303,8606660296166604799,1085085958162874367,6867144785071702015,4551731480081989631,9151594820421025791,71775010976432127,6124047754021830655,3673524398595244031,8138269442254569471,1076060067226189823,5534023220287504383,3074457343828688895,2147483647],#[18446744069414584318,12297829373883099816,14757395241787772104,9838263471618689152,17361641412418924768,11574427516653314176,13889312910032814208,9259541573518000128,18374965759903333888,12249975707253385216,14699969089485457408,9799973528928288768,17294068863733915648,11529355786241212416,13835198795991777280,9223372039002259456,18446181128050966528,12297078785398276096,14756044182515089408,9835861588467253248,17356872967927103488,11565243845780176896,13871086855530741760,9223372039002259456,18302628889895108608,12105675801190465536,14411518810941030400,9223372039002259456,16140901068253954048,9223372039002259456,9223372039002259456,0,18446744065119617024,12297829371019788288,14757395238351798272,9838263469328039936,17361641408376602624,11574427513958432768,13889312906798956544,9259541571362095104,18374965755625078784,12249975704401215488,14699969086062854144,9799973526646554624,17294068859707326464,11529355783556825088,13835198792770519040,9223372036854775808,18446181123756130304,12297078782535139328,14756044179079430144,9835861586177163264,17356872963885891584,11565243843087433728,13871086852301127680,9223372036854775808,18302628885633695744,12105675798371893248,14411518807585587200,9223372036854775808,16140901064495857664,9223372036854775808,9223372036854775808,0],#[0,1,1,7,1,19,21,127,1,259,261,1807,273,4915,5461,32767,1,65539,65541,458767,65553,1245235,1376341,8323327,65793,16974595,17106181,118427407,17895697,322122547,357913941,2147483647,0,4294967297,4294967297,30064771079,4294967297,81604378643,90194313237,545460846719,4294967297,1112396529923,1120986464517,7761005905679,1172526072081,21109764264755,23454816408917,140733193420799,4294967297,281487861678083,281496451612677,1970389261942799,281547991220241,5348243602079795,5911339584520277,35748417267237119,282578783371521,72905330404819715,73470487971562757,508641840133508879,76861433372021009,1383505804991345459,1537228671735387477,9223372034707292159]]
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
  d.setIfInBounds i (filter (relation i j) (d[i]?.getD 0) (d[j]?.getD 0) (List.range 64))
def branch (d : Dom) (i : Nat) (fn : Nat → Dom → Bool) : Bool :=
  (List.range 64).all (fun v => !(d[i]?.getD 0).testBit v ||
    fn v (d.setIfInBounds i (1 <<< v)))

end ShoreTrace9750
namespace ShoreTrace9750
abbrev Label := Fin 23 → Fin 64
def Admits (d : Dom) (z : Label) := ∀ i : Fin 23, (d[i.val]?.getD 0).testBit (z i).val = true
def Compatible (z : Label) := ∀ i j : Fin 23, i ≠ j → (allowed (relation i.val j.val) (z i).val).testBit (z j).val = true
def Sat (d : Dom) := ∃ z, Compatible z ∧ Admits d z
lemma onebit (a : Nat) : (1 <<< a).testBit a=true := by simp [Nat.one_shiftLeft,Nat.testBit_two_pow]
lemma hit (x y b : ℕ) (hx : x.testBit b=true) (hy : y.testBit b=true) : x &&& y ≠ 0 := by
  intro eq
  have t := congrArg (fun w : Nat=>w.testBit b) eq
  simp [Nat.testBit_and,hx,hy] at t
lemma kept (r dom other a : ℕ) (ha : a < 64) (old : dom.testBit a=true) (pair : allowed r a &&& other ≠ 0) :
    (filter r dom other (List.range 64)).testBit a=true := by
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
end ShoreTrace9750
