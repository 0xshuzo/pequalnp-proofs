import PEqualNP.Defs

namespace Shore9750

def leMask (x y : Nat) : Prop := x &&& y = x

def Panel (X Q : Type) (leX : X → X → Prop) (F : X → Q → Bool) (k : Nat) : Prop :=
  ∃ (pos : X → Fin k → Bool) (high : X → Bool)
    (read : (Fin k → Bool) → Bool → Q → Bool),
    (∀ x y, leX x y → ∀ i, pos x i = true → pos y i = true) ∧
    (∀ x y, leX x y → high x = true → high y = true) ∧
    (∀ a b s t q, (∀ i, a i = true → b i = true) →
      (s = true → t = true) → read a s q = true → read b t q = true) ∧
    (∀ x q, read (pos x) (!(high x)) q = F x q)

theorem separation {X Q : Type} {k : Nat} {leX : X → X → Prop} {F : X → Q → Bool}
    (H : Panel X Q leX F k) :
    ∃ (pos : X → Fin k → Bool) (high : X → Bool),
      (∀ x y, leX x y → ∀ i, pos x i = true → pos y i = true) ∧
      (∀ x y, leX x y → high x = true → high y = true) ∧
      ∀ x y q, F x q = true → F y q = false →
        (high x = true ∨ high y = false) → ∃ i, pos x i = true ∧ pos y i = false := by
  classical
  obtain ⟨p,h,read,pm,hm,rm,ev⟩ := H
  refine ⟨p,h,pm,hm,?_⟩
  intro x y q fx fy hh
  by_contra no
  have ord : ∀ i, p x i = true → p y i = true := by
    intro i hi
    cases e : p y i with
    | true => rfl
    | false => exact False.elim (no ⟨i,hi,e⟩)
  have sign : (!(h x)) = true → (!(h y)) = true := by
    rcases hh with a|b
    · simp [a]
    · simp [b]
  have t := rm (p x) (p y) (!(h x)) (!(h y)) q ord sign ((ev x q).trans fx)
  rw [ev,fy] at t
  contradiction

theorem noPacking {X : Type} {k d : Nat} {rel : X → X → Prop}
    (pos : X → Fin k → Bool)
    (pm : ∀ x y, rel x y → ∀ i, pos x i = true → pos y i = true)
    (left right : Fin d → X)
    (charged : ∀ j, ∃ i, pos (left j) i = true ∧ pos (right j) i = false)
    (cross : ∀ j l, j ≠ l → rel (left j) (right l) ∨ rel (left l) (right j)) :
    d ≤ k := by
  classical
  choose f live dead using charged
  have inject : Function.Injective f := by
    intro a b eq
    by_contra ne
    rcases cross a b ne with ab|ba
    · have t := pm _ _ ab _ (live a)
      rw [eq,dead b] at t
      contradiction
    · have t := pm _ _ ba _ (live b)
      rw [←eq,dead a] at t
      contradiction
  simpa using Fintype.card_le_of_injective f inject

end Shore9750
namespace Shore9750

def readGraph (r : Fin 6) : Nat := ![34,49,24,44,22,11] r
def neigh (x : Finset (Fin 6)) (q : Fin 6) : Bool :=
  decide (∃ r ∈ x, (readGraph r).testBit q.val = true)
def seed (q : Fin 6) : Finset (Fin 6) := {(![1,0,4,5,2,3] q : Fin 6)}
def avoid (q : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun r => (readGraph r).testBit q.val = false)

end Shore9750
namespace Shore9750

def words (i : Fin 23) : Nat :=
  ![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] i
def maskLe (a b : Nat) := a &&& b == a
def maximalRows (i : Fin 23) : Finset (Fin 6) :=
  Finset.univ.filter (fun r => maskLe (readGraph r) (words i))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem profileData :
    (∀ i j, maskLe (words i) (words j) = true ↔ maximalRows i ⊆ maximalRows j) ∧
    (∀ i q, neigh (maximalRows i) q = (words i).testBit q.val) ∧
    (∀ i j, maskLe (words i) (words j) = false →
      ∃ q : Fin 6, (words i).testBit q.val = true ∧ (words j).testBit q.val = false) := by
  decide +kernel

theorem embed {k : Nat}
    (candidate : Panel (Finset (Fin 6)) (Fin 6) (fun x y => x ⊆ y) neigh k) :
    ∃ (b : Fin 23 → Fin k → Bool) (h : Fin 23 → Bool),
      (∀ i j, maskLe (words i) (words j) = true →
        (∀ v, b i v = true → b j v = true) ∧ (h i = true → h j = true)) ∧
      (∀ i j, maskLe (words i) (words j) = false →
        (∃ v, b i v = true ∧ b j v = false) ∨ (h i = false ∧ h j = true)) := by
  obtain ⟨pos,high,pm,hm,sep⟩ := separation candidate
  refine ⟨fun i => pos (maximalRows i),fun i => high (maximalRows i),?_,?_⟩
  · intro i j le
    have s := (profileData.1 i j).1 le
    exact ⟨pm _ _ s,hm _ _ s⟩
  · intro i j no
    obtain ⟨q,one,zero⟩ := profileData.2.2 i j no
    have t := sep _ _ q ((profileData.2.1 i q).trans one) ((profileData.2.1 j q).trans zero)
    by_cases ei : high (maximalRows i) = true
    · exact Or.inl (t (Or.inl ei))
    · by_cases ej : high (maximalRows j) = false
      · exact Or.inl (t (Or.inr ej))
      · have a : high (maximalRows i) = false := by cases e : high (maximalRows i) <;> simp_all
        have b : high (maximalRows j) = true := by cases e : high (maximalRows j) <;> simp_all
        exact Or.inr ⟨a,b⟩

end Shore9750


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
end ShoreTrace9750
namespace ShoreTrace9750
open Shore9750
def chain : Fin 5 → Fin 23 := ![0,7,17,21,22]
theorem chainData : ∀ i j : Fin 5,maskLe (words (chain i)) (words (chain j)) = decide (i ≤ j) := by decide +kernel
theorem fill : ∀ p : Fin 4 → Fin 5,Function.Injective p → ∃ a : Fin 5, ∀ z : Fin 5,z=a ∨ ∃ j : Fin 4,p j=z := by decide +kernel
def pack (b : Fin 5 → Bool) (h : Bool) : Fin 64 :=
  ⟨((if b 0 then 1 else 0)+(if b 1 then 2 else 0)+(if b 2 then 4 else 0)+(if b 3 then 8 else 0)+(if b 4 then 16 else 0)+(if h then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem packData : (∀ (b : Fin 5 → Bool) (h : Bool) (i : Fin 5),(pack b h).val.testBit i.val=b i) ∧
    (∀ (b : Fin 5 → Bool) (h : Bool),(pack b h).val.testBit 5=h) := by decide +kernel
def up (a b : Fin 64) := (∀ i : Fin 5,a.val.testBit i.val=true → b.val.testBit i.val=true) ∧ (a.val.testBit 5=true → b.val.testBit 5=true)
def sep (a b : Fin 64) := (∃ i : Fin 5,a.val.testBit i.val=true ∧ b.val.testBit i.val=false) ∨ (a.val.testBit 5=false ∧ b.val.testBit 5=true)
theorem relationData : ∀ i j : Fin 23,i≠j →
    (relation i.val j.val=0 ∧ maskLe (words i) (words j)=false ∧ maskLe (words j) (words i)=false) ∨
    (relation i.val j.val=1 ∧ maskLe (words i) (words j)=true ∧ maskLe (words j) (words i)=false) ∨
    (relation i.val j.val=2 ∧ maskLe (words i) (words j)=false ∧ maskLe (words j) (words i)=true) := by decide +kernel
instance (a b : Fin 64) : Decidable (up a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Fin 64) : Decidable (sep a b) := inferInstanceAs (Decidable (_ ∨ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem tableData : ∀ a b : Fin 64,
    (sep a b → sep b a → (allowed 0 a.val).testBit b.val=true) ∧
    (up a b → sep b a → (allowed 1 a.val).testBit b.val=true) ∧
    (sep a b → up b a → (allowed 2 a.val).testBit b.val=true) := by decide +kernel
theorem initData : ∀ (i : Fin 23) (v : Fin 64),
    (∀ (t : Fin 5),chain t=i → ∀ j : Fin 4,v.val.testBit j.val=decide (j.val < t.val)) →
    (initial[i.val]?.getD 0).testBit v.val=true := by decide +kernel

theorem canonicalLabel (panel : Panel (Finset (Fin 6)) (Fin 6) (fun x y=>x⊆y) neigh 5) : Sat initial := by
  obtain ⟨b,h,mono,dist⟩ := embed panel
  have along (i j : Fin 5) (le : i≤j) := mono (chain i) (chain j) (by rw [chainData];simp [le])
  have grow (j : Fin 4) : ∃ a,b (chain j.succ) a=true ∧ b (chain j.castSucc) a=false := by
    have lt : j.castSucc < j.succ := Fin.castSucc_lt_succ
    have bad : maskLe (words (chain j.succ)) (words (chain j.castSucc))=false := by rw [chainData];simp [not_le.mpr lt]
    rcases dist _ _ bad with pos|neg
    · exact pos
    · have eq := (along j.castSucc j.succ lt.le).2 neg.2
      rw [neg.1] at eq;contradiction
  choose p one zero using grow
  have steps (i : Fin 5) (j : Fin 4) : b (chain i) (p j)=decide (j.val < i.val) := by
    by_cases test : j.val < i.val
    · simp only [test,decide_true];exact (along j.succ i (show j.val+1 ≤ i.val by omega)).1 _ (one j)
    · simp only [test,decide_false];cases eq : b (chain i) (p j) with
      | false => rfl
      | true => have c := (along i j.castSucc (show i.val ≤ j.val by omega)).1 _ eq;rw [zero j] at c;contradiction
  have inj : Function.Injective p := by
    intro j z eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have a := steps z.castSucc j;rw [eq,zero z] at a;simpa [lt] using a
    · have a := steps j.castSucc z;rw [←eq,zero j] at a;simpa [gt] using a
  obtain ⟨sp,full⟩ := fill p inj
  let perm : Fin 5 → Fin 5 := ![p 0,p 1,p 2,p 3,sp]
  have first (j : Fin 4) : perm j.castSucc=p j := by fin_cases j <;> rfl
  have sur (i : Fin 5) : ∃ j,perm j=i := by
    rcases full i with eq|⟨j,eq⟩
    · exact ⟨4,eq.symm⟩
    · exact ⟨j.castSucc,(first j).trans eq⟩
  let lab (i : Fin 23) := pack (fun j=>b i (perm j)) (h i)
  have pos (i : Fin 23) (j : Fin 5) : (lab i).val.testBit j.val=b i (perm j) := packData.1 _ _ j
  have high (i : Fin 23) : (lab i).val.testBit 5=h i := packData.2 _ _
  have order (i j : Fin 23) (le : maskLe (words i) (words j)=true) : up (lab i) (lab j) := by
    obtain ⟨bp,hp⟩ := mono i j le
    exact ⟨fun z hz => (pos j z).trans (bp _ ((pos i z).symm.trans hz)),fun hz => (high j).trans (hp ((high i).symm.trans hz))⟩
  have separate (i j : Fin 23) (no : maskLe (words i) (words j)=false) : sep (lab i) (lab j) := by
    rcases dist i j no with ⟨z,yes,no⟩|⟨lo,hi⟩
    · obtain ⟨a,rfl⟩ := sur z
      exact Or.inl ⟨a,(pos i a).trans yes,(pos j a).trans no⟩
    · exact Or.inr ⟨(high i).trans lo,(high j).trans hi⟩
  refine ⟨lab,?_,?_⟩
  · intro i j ne
    rcases relationData i j ne with ⟨r,a,c⟩|⟨r,a,c⟩|⟨r,a,c⟩ <;> rw [r]
    · exact (tableData _ _).1 (separate i j a) (separate j i c)
    · exact (tableData _ _).2.1 (order i j a) (separate j i c)
    · exact (tableData _ _).2.2 (separate i j a) (order j i c)
  · intro i
    apply initData
    rintro t rfl j
    exact (pos (chain t) j.castSucc).trans ((congrArg (b (chain t)) (first j)).trans (steps t j))
end ShoreTrace9750
