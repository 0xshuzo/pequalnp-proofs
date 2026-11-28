import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.Trigger
set_option maxRecDepth 16384
abbrev A := Fin 16
abbrev B := Fin 17
abbrev V := Fin 11
def positives : Array Nat := #[6,12,17,24,33,66,132,160,264,288,320,528,576,640,648,896]
def negatives : Array Nat := #[50,69,104,116,139,201,208,276,387,402,523,548,554,771,773,131,515]
def costs : Array Int := #[3152,0,0,0,0,-1305,-4457,0,0,1304,0,9456,1304,0,543,1847,1141,-2500,2500,217,5000,0,4402,-653,0,0,-1848,0,652,3586,0,1847,-1848,0,0,3152,0,0,0,1304,9456,0,0,543,0,-4457,-1305,0,1304,1141,1847,2500,-2500,217,5000,0,3586,652,0,0,1847,0,-653,4402,0,-1848,0,-1848,0,3152,0,0,0,1304,-4457,0,0,-1305,0,9456,543,0,1304,1847,1141,3152,0,0,0,0,543,9456,0,0,1304,0,-4457,1304,0,-1305,1141,1847,-1631,1630,-218,4347,0,1304,4945,217,0,1847,0,652,-3587,0,1086,1847,0,1630,-1631,217,4347,0,1847,4945,-218,0,1304,0,652,1086,0,-3587,1847,0,0,0,1304,-5000,0,1847,0,1304,0,1847,0,0,1847,0,1847,1847,1847,2500,-2500,0,5000,0,-1848,-653,217,0,4402,0,652,1847,0,3586,-1848,0,-2500,2500,0,5000,0,1847,652,217,0,3586,0,-653,-1848,0,4402,0,-1848,1630,-1631,-218,4347,0,-3587,652,217,0,1086,0,4945,1304,0,1847,0,1847,-1631,1630,217,4347,0,1086,652,-218,0,-3587,0,4945,1847,0,1304,0,1847,0,0,0,-3696,0,0,3695,0,0,0,0,3695,0,0,0,0,0,0,0,-218,-653,0,3586,-653,217,0,217,0,-653,3586,0,217,0,0,0,0,217,-653,0,217,-653,-218,0,3586,0,-653,217,0,3586,0,0]
def bit (x : Nat) (i : Fin 10) := x.testBit i.val
def expand (x : Fin 10 → Bool) (i : V) : Bool :=
  if h : i.val < 10 then x ⟨i.val,h⟩ else !(x 3 || x 8)
def pval (a : A) := expand (bit (positives.getD a.val 0))
def nval (b : B) := expand (bit (negatives.getD b.val 0))
def weight (a : A) (b : B) := costs.getD (a.val*17+b.val) 0
def ps (i : V) := Finset.univ.filter (fun a : A => pval a i=true)
def ns (i : V) := Finset.univ.filter (fun b : B => nval b i=false)
def col (X : Finset A) (j : B) := ∑ i∈X,weight i j
def score (X : Finset A) (Y : Finset B) := ∑ j∈Y,col X j
def capRow (i : V) (X : Finset A) := ∑ j∈ns i,max (col X j) 0
def bad (i : V) := (ps i).powerset.filter (fun X => 10000 < capRow i X)
set_option maxHeartbeats 2400000 in
theorem row0 : (bad 0).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row1 : (bad 1).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row2 : (bad 2).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row3 : (bad 3).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row4 : (bad 4).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row5 : (bad 5).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row6 : (bad 6).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row7 : (bad 7).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row8 : (bad 8).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row9 : (bad 9).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem row10 : (bad 10).card=0 := by decide +kernel
set_option maxHeartbeats 2400000 in
theorem allRows (i : V) : (bad i).card=0 := by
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
  · exact row10

theorem leafPrice (i : V) (X : Finset A) (Y : Finset B) (xp : X ⊆ ps i) (yn : Y ⊆ ns i) :
    score X Y ≤ 10000 := by
  have h : capRow i X ≤ 10000 := by
    by_contra! excess
    have mem : X ∈ bad i := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr xp,excess⟩
    have p := Finset.card_pos.mpr ⟨X,mem⟩
    rw [allRows] at p
    omega
  calc
    score X Y ≤ ∑ j∈Y,max (col X j) 0 :=
      Finset.sum_le_sum (fun j _ => le_max_left _ _)
    _ ≤ capRow i X := Finset.sum_le_sum_of_subset_of_nonneg yn (fun j _ _ => le_max_right _ _)
    _ ≤ 10000 := h

theorem cutX (X Z : Finset A) (Y : Finset B) (h : Disjoint X Z) :
    score (X∪Z) Y ≤ score X Y+score Z Y := by
  simp only [score,col,Finset.sum_union h,Finset.sum_add_distrib,le_refl]
theorem cutY (X : Finset A) (Y Z : Finset B) (h : Disjoint Y Z) :
    score X (Y∪Z) ≤ score X Y+score X Z := by
  simp only [score,Finset.sum_union h,le_refl]
theorem root : score Finset.univ Finset.univ = 170792 := by decide +kernel
inductive Form
  | pin : V → Form
  | both : Form → Form → Form
  | either : Form → Form → Form
def size : Form → Nat
  | .pin _ => 0
  | .both a b | .either a b => size a+size b+1
def eval : Form → (V → Bool) → Bool
  | .pin i, x => x i
  | .both a b,x => eval a x && eval b x
  | .either a b,x => eval a x || eval b x
def px (a : A) := pval a
def nx (b : B) := nval b

theorem protocol (t : Form) (X : Finset A) (Y : Finset B)
    (p : ∀ a∈X,eval t (px a)=true) (n : ∀ b∈Y,eval t (nx b)=false) :
    score X Y ≤ 10000*((size t : Int)+1) := by
  induction t generalizing X Y with
  | pin i =>
    apply leafPrice i
    · exact fun a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p a h⟩
    · intro b hb
      have r : nx b i=false := n b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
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
theorem edgePos : ∀ a : A, target (bit (positives.getD a.val 0))=true := by decide +kernel
theorem indepNeg : ∀ b : B, target (bit (negatives.getD b.val 0))=false := by decide +kernel
theorem seventeen (t : Form) (h : ∀ x : Fin 10 → Bool,eval t (expand x)=target x) : 17 ≤ size t := by
  have v := protocol t Finset.univ Finset.univ
    (fun a _ => (h (bit (positives.getD a.val 0))).trans (edgePos a))
    (fun b _ => (h (bit (negatives.getD b.val 0))).trans (indepNeg b))
  rw [root] at v
  omega
end PEqualNP.Outside.L_meta_9755.Trigger
