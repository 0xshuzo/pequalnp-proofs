import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.KW
set_option maxRecDepth 16384
abbrev A := Fin 14
abbrev B := Fin 15
def positives : Array Nat := #[17,33,6,66,12,132,24,264,528,160,288,320,576,640]
def negatives : Array Nat := #[50,69,104,116,139,201,208,276,387,402,523,548,554,771,773]
def costs : Array Int := #[2,18,0,18,5,16,2,2,4,40,0,0,-32,5,16,2,18,2,18,5,16,0,0,0,-32,4,2,40,5,16,18,2,0,18,0,-32,0,2,5,16,5,2,16,4,40,18,2,2,18,4,40,2,0,5,16,5,0,16,0,-32,-9,9,5,32,0,32,-5,0,-13,-19,9,5,18,-2,18,-9,9,-5,32,0,32,5,5,9,18,-13,0,-19,-2,18,9,-9,5,32,9,18,5,0,-2,18,0,-5,32,-13,-19,0,0,0,-32,15,17,0,0,15,17,15,0,17,15,17,9,-9,-5,32,-13,-19,0,5,-2,18,0,5,32,9,18,9,-9,5,32,9,18,5,-5,0,32,-2,0,18,-13,-19,9,-9,0,32,-13,-19,-5,5,0,32,-2,5,18,9,18,-9,9,0,32,-2,18,5,5,9,18,-13,-5,-19,0,32,-9,9,5,32,-2,18,0,-5,-13,-19,9,5,18,0,32,0,0,0,-32,15,17,0,0,15,17,15,0,17,15,17]
def tags : Array Nat := #[0,0,0,0,0,16392,0,0,520,20488,32,4096,552,21032]
def weight (a : A) (b : B) := costs.getD (15*a.val+b.val) 0
def mark (a : A) (b : B) : Int := if (tags.getD a.val 0).testBit b.val then 1 else 0
def prow (i : Fin 10) (a : A) := (positives.getD a.val 0).testBit i.val
def ncol (i : Fin 10) (b : B) := !(negatives.getD b.val 0).testBit i.val
def ps (i : Fin 10) := Finset.univ.filter (fun a : A => prow i a=true)
def ns (i : Fin 10) := Finset.univ.filter (fun b : B => ncol i b=true)
def cell (X : Finset A) (j : B) : Int × Int := (∑ i ∈ X, 2*weight i j, ∑ i ∈ X, mark i j)
def pick (b : Int) (t : Int × Int) := if b%2=0 then t.1 else t.2
def grow (k m : Int) (t : Int × Int) :=
  (max t.1 (k+pick m t),max t.2 (k+pick (1+m) t))
def cap : List (Int × Int) → Int × Int
  | [] => (0,1)
  | h::t => grow h.1 h.2 (cap t)
theorem drop_bound (b k m : Int) (t : Int × Int) : pick b t ≤ pick b (grow k m t) := by
  by_cases h : b%2=0 <;> simp only [pick,h,if_true,if_false,grow] <;> exact le_max_left _ _
theorem take_bound (b k m : Int) (t : Int × Int) :
    k + pick (b+m) t ≤ pick b (grow k m t) := by
  by_cases h : b%2=0
  · have e : (b+m)%2 = m%2 := by omega
    simpa only [pick,h,if_true,grow,e] using (le_max_right t.1 (k+pick m t))
  · have e : (b+m)%2 = (1+m)%2 := by omega
    simpa only [pick,h,if_false,grow,e] using (le_max_right t.2 (k+pick (1+m) t))
theorem selected {J : Type} (f : J → Int × Int) (s : J → Bool) (l : List J) (b : Int) :
    (l.map (fun j => if s j then (f j).1 else 0)).sum +
    (b+(l.map (fun j => if s j then (f j).2 else 0)).sum)%2 ≤ pick b (cap (l.map f)) := by
  induction l generalizing b with
  | nil => simp [cap,pick]; split <;> omega
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,cap]
    cases h : s j
    · simp only [h,Bool.false_eq_true,if_false,zero_add]
      exact (ih b).trans (drop_bound _ _ _ _)
    · simp only [h,if_true]
      have h1 := ih (b+(f j).2)
      have h2 := take_bound b (f j).1 (f j).2 (cap (l.map f))
      rw [←Int.add_assoc b (f j).2]
      omega

def capCell (i : Fin 10) (X : Finset A) (j : B) := if ncol i j then cell X j else (0,0)
def capRow (i : Fin 10) (X : Finset A) := (cap (List.ofFn (capCell i X))).1
def rejected (i : Fin 10) := (ps i).powerset.filter (fun X => 128 < capRow i X)
theorem row0 : (rejected 0).card=0 := by decide +kernel
theorem row1 : (rejected 1).card=0 := by decide +kernel
theorem row2 : (rejected 2).card=0 := by decide +kernel
theorem row3 : (rejected 3).card=0 := by decide +kernel
theorem row4 : (rejected 4).card=0 := by decide +kernel
theorem row5 : (rejected 5).card=0 := by decide +kernel
theorem row6 : (rejected 6).card=0 := by decide +kernel
theorem row7 : (rejected 7).card=0 := by decide +kernel
theorem row8 : (rejected 8).card=0 := by decide +kernel
theorem row9 : (rejected 9).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem allRows (i : Fin 10) : (rejected i).card=0 := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9

theorem rowBudget (i : Fin 10) (X : Finset A) (sub : X ⊆ ps i) : capRow i X ≤ 128 := by
  by_contra! bad
  have hit : X ∈ rejected i := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,bad⟩
  have pos := Finset.card_pos.mpr ⟨X,hit⟩
  rw [allRows] at pos
  omega
def total (v : A → B → Int) (X : Finset A) (Y : Finset B) := ∑ j ∈ Y,∑ i ∈ X,v i j
def score (X : Finset A) (Y : Finset B) := total (fun a b => 2*weight a b) X Y + (total mark X Y)%2
theorem root : score Finset.univ Finset.univ = 2433 := by decide +kernel
theorem leafPrice (i : Fin 10) (X : Finset A) (Y : Finset B) (xp : X ⊆ ps i) (yn : Y ⊆ ns i) :
    score X Y ≤ 128 := by
  have h := selected (capCell i X) (fun j => decide (j ∈ Y)) (List.ofFn (fun j : B => j)) 0
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,zero_add,pick,Int.zero_emod,if_true,decide_eq_true_eq] at h
  have sumCells (f : Int × Int → Int) :
      (∑ j : B, if j ∈ Y then f (capCell i X j) else 0) = ∑ j ∈ Y,f (cell X j) := by
    have same : Finset.univ.filter (fun j : B => j ∈ Y)=Y := by ext; simp
    rw [←Finset.sum_filter,same]
    apply Finset.sum_congr rfl
    intro j hj
    have hit := (Finset.mem_filter.mp (yn hj)).2
    rw [capCell,if_pos hit]
  rw [sumCells Prod.fst,sumCells Prod.snd] at h
  exact h.trans (rowBudget i X xp)

theorem totalX (f : A → B → Int) (X Z : Finset A) (Y : Finset B) (sep : Disjoint X Z) :
    total f (X∪Z) Y = total f X Y + total f Z Y := by
  simp only [total,Finset.sum_union sep,Finset.sum_add_distrib]
theorem totalY (f : A → B → Int) (X : Finset A) (Y Z : Finset B) (sep : Disjoint Y Z) :
    total f X (Y∪Z) = total f X Y + total f X Z := by
  simp only [total,Finset.sum_union sep]
theorem cutX (X Z : Finset A) (Y : Finset B) (h : Disjoint X Z) :
    score (X∪Z) Y ≤ score X Y+score Z Y := by
  simp only [score,totalX _ _ _ _ h]
  omega
theorem cutY (X : Finset A) (Y Z : Finset B) (h : Disjoint Y Z) :
    score X (Y∪Z) ≤ score X Y+score X Z := by
  simp only [score,totalY _ _ _ _ h]
  omega

inductive Form
  | pin : Fin 10 → Form
  | both : Form → Form → Form
  | either : Form → Form → Form
def size : Form → Nat
  | .pin _ => 0
  | .both a b | .either a b => size a+size b+1
def eval : Form → (Fin 10 → Bool) → Bool
  | .pin i, x => x i
  | .both a b,x => eval a x && eval b x
  | .either a b,x => eval a x || eval b x
def px (a : A) (i : Fin 10) := prow i a
def nx (b : B) (i : Fin 10) := (negatives.getD b.val 0).testBit i.val

theorem protocol (t : Form) (X : Finset A) (Y : Finset B)
    (p : ∀ a∈X,eval t (px a)=true) (n : ∀ b∈Y,eval t (nx b)=false) :
    score X Y ≤ 128*((size t : Int)+1) := by
  induction t generalizing X Y with
  | pin i =>
    apply leafPrice i
    · exact fun a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p a h⟩
    · intro b hb
      have r : nx b i=false := n b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change !nx b i = true; simp [r]⟩
  | both l r il ir =>
    let Yl := Y.filter (fun b => eval l (nx b)=false)
    let Yr := Y \ Yl
    have split : Yl∪Yr=Y := by ext b; simp [Yl,Yr] <;> tauto
    have sep : Disjoint Yl Yr := by
      apply Finset.disjoint_left.mpr
      intro b hl hr
      exact (Finset.mem_sdiff.mp hr).2 hl
    have bright (a : A) (ha : a ∈ X) : eval l (px a)=true ∧ eval r (px a)=true := by
      have hh := p a ha
      simpa only [eval,Bool.and_eq_true] using hh
    have left := il X Yl (fun a ha => (bright a ha).1)
      (fun b hb => (Finset.mem_filter.mp hb).2)
    have right := ir X Yr (fun a ha => (bright a ha).2) (by
      intro b hb
      obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hb
      have h : eval l (nx b) ≠ false := fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩)
      have z := n b hy
      cases t : eval l (nx b) <;> simp_all [eval])
    have a := cutY X Yl Yr sep
    rw [split] at a
    simp only [size,Nat.cast_add,Nat.cast_one]
    omega
  | either l r il ir =>
    let Xl := X.filter (fun a => eval l (px a)=true)
    let Xr := X \ Xl
    have split : Xl∪Xr=X := by ext a; simp [Xl,Xr] <;> tauto
    have sep : Disjoint Xl Xr := by
      apply Finset.disjoint_left.mpr
      intro a hl hr
      exact (Finset.mem_sdiff.mp hr).2 hl
    have quiet (b : B) (hb : b∈Y) : eval l (nx b)=false ∧ eval r (nx b)=false := by
      have hh := n b hb
      cases e : eval l (nx b) <;> cases v : eval r (nx b) <;> simp_all [eval]
    have left := il Xl Y (fun a ha => (Finset.mem_filter.mp ha).2) (fun b hb => (quiet b hb).1)
    have right := ir Xr Y (by
      intro a ha
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp ha
      have h : eval l (px a) ≠ true := fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
      have z := p a hx
      cases t : eval l (px a) <;> simp_all [eval]) (fun b hb => (quiet b hb).2)
    have a := cutX Xl Xr Y sep
    rw [split] at a
    simp only [size,Nat.cast_add,Nat.cast_one]
    omega

def target (x : Fin 10 → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
theorem edgePos : ∀ a, target (px a)=true := by decide +kernel
theorem indepNeg : ∀ b, target (nx b)=false := by decide +kernel
theorem nineteen (t : Form) (h : ∀ x : Fin 10 → Bool,eval t x=target x) : 19 ≤ size t := by
  have v := protocol t Finset.univ Finset.univ
    (fun a _ => (h (px a)).trans (edgePos a)) (fun b _ => (h (nx b)).trans (indepNeg b))
  rw [root] at v
  omega

end PEqualNP.Outside.L_meta_9755.KW
