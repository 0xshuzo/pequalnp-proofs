import PEqualNP.Defs

namespace Lines9740
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev P := Fin 20
abbrev Q := Fin 21
abbrev F := Fin 100
abbrev X := Q → Bool
abbrev Signal := X → Bool
def row : F → P := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19]
def col : F → Q := ![1, 2, 5, 15, 17, 2, 3, 6, 16, 18, 3, 4, 7, 17, 19, 4, 5, 8, 18, 20, 0, 5, 6, 9, 19, 1, 6, 7, 10, 20, 0, 2, 7, 8, 11, 1, 3, 8, 9, 12, 2, 4, 9, 10, 13, 3, 5, 10, 11, 14, 4, 6, 11, 12, 15, 5, 7, 12, 13, 16, 6, 8, 13, 14, 17, 7, 9, 14, 15, 18, 8, 10, 15, 16, 19, 9, 11, 16, 17, 20, 0, 10, 12, 17, 18, 1, 11, 13, 18, 19, 2, 12, 14, 19, 20, 0, 3, 13, 15, 20]
def ng : P → Nat := ![163878, 327756, 655512, 1311024, 524897, 1049794, 2437, 4874, 9748, 19496, 38992, 77984, 155968, 311936, 623872, 1247744, 398337, 796674, 1593348, 1089545]

def has (p : P) (q : Q) := (ng p).testBit q.val
def out (p : P) : X := fun j => !(has p j)
def one (q : Q) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X,(∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : Q) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x
theorem flags : ∀ (i j : F),row i=row j → col i=col j → i=j := by decide +kernel
theorem edgeHere : ∀ i : F, has (row i) (col i)=true := by decide +kernel
theorem common : ∀ (p q : P) (a b : Q),has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q := by decide +kernel

theorem forced {v : Signal} (m : mono v) {i : F} (hi : fires v i) {r : P}
    (off : v (out r)=false) : has r (col i)=true := by
  by_contra ne
  have ex : out r (col i)=true := by simpa [out] using ne
  have sub : ∀ q,one (col i) q=true → out r q=true := by
    intro q eq
    have qeq : q=col i := by simpa [one] using eq
    simpa [qeq] using ex
  have yes := m _ _ sub hi.1
  rw [off] at yes
  contradiction

def uniform (c : F → F) (v : Signal) :=
  ∀ i j,row i=row j → fires v i → fires v j → c i=c j

theorem uniqueRow {v : Signal} (m : mono v) {i j a b : F}
    (ij : row i=row j) (ab : row a=row b) (hij : i≠j) (hab : a≠b)
    (fi : fires v i) (fj : fires v j) (fa : fires v a) (fb : fires v b) : row i=row a := by
  have dif : col i ≠ col j := fun e => hij (flags i j ij e)
  exact common _ _ _ _ (edgeHere i) (by simpa only [ij] using edgeHere j)
    (forced m fi fa.2) (forced m fj fa.2) dif

def palette (c : F → F) : Finset F := univ.image c
theorem recolorCost (c : F → F) (a b : F) :
    (palette c).card ≤ (palette (fun i => if c i=b then a else c i)).card+1 := by
  classical
  let newColor := fun i => if c i=b then a else c i
  have sub : (palette c).erase b ⊆ palette newColor := by
    intro w hw
    obtain ⟨ne,wp⟩ := mem_erase.mp hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp wp
    exact mem_image.mpr ⟨i,mem_univ i,by simp [newColor,ne]⟩
  have le := card_le_card sub
  by_cases h : b∈palette c
  · have er := card_erase_add_one h
    change (palette c).card ≤ (palette newColor).card+1
    omega
  · rw [erase_eq_of_notMem h] at le
    exact Nat.le.step le

theorem chooseColors (c : F → F) (u v : Signal) (good : mono (join u v))
    (uu : uniform c u) (vv : uniform c v) :
    ∃ c' : F → F, uniform c' (join u v) ∧
        (∀ a b,c a=c b → c' a=c' b) ∧ (palette c).card≤(palette c').card+1 := by
  classical
  by_cases old : uniform c (join u v)
  · exact ⟨c,old,fun _ _ eq=>eq,Nat.le_succ _⟩
  unfold uniform at old
  push_neg at old
  obtain ⟨i,j,ij,fi,fj,ne⟩ := old
  have split (a : F) (fa : fires (join u v) a) : fires u a ∨ fires v a := by
    rcases fa with ⟨p,n⟩
    have pos : u (one (col a))=true ∨ v (one (col a))=true := by simpa [join] using p
    have neg : u (out (row a))=false ∧ v (out (row a))=false := by simpa [join] using n
    exact pos.elim (fun h => Or.inl ⟨h,neg.1⟩) (fun h => Or.inr ⟨h,neg.2⟩)
  have dich (a : F) (ar : row a=row i) (here : fires (join u v) a) : c a=c i ∨ c a=c j := by
    rcases split i fi with iu|iv <;> rcases split j fj with ju|jv
    · exact False.elim (ne (uu i j ij iu ju))
    · exact (split a here).elim (fun h=>Or.inl (uu a i ar h iu)) (fun h=>Or.inr (vv a j (ar.trans ij) h jv))
    · exact (split a here).elim (fun h=>Or.inr (uu a j (ar.trans ij) h ju)) (fun h=>Or.inl (vv a i ar h iv))
    · exact False.elim (ne (vv i j ij iv jv))
  let k := fun a : F => if c a=c j then c i else c a
  refine ⟨k,?_,?_,recolorCost c (c i) (c j)⟩
  · intro a b ab fa fb
    by_cases eq : a=b
    · rw [eq]
    have ar : row a=row i := (uniqueRow good ij ab (fun e=>ne (congrArg c e)) eq fi fj fa fb).symm
    have collapse (a : F) (z : c a=c i ∨ c a=c j) : k a=c i := by
      rcases z with z|z <;> simp [k,z]
    exact (collapse a (dich a ar fa)).trans (collapse b (dich b (ab.symm.trans ar) fb)).symm
  · intro a b eq
    simp only [k,eq]

inductive Built : List Signal → Nat → Prop
  | start : Built ((fun _ => true) :: List.ofFn raw) 0
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 100≤(palette c).card+n := by
  induction built with
  | start =>
    constructor
    · intro v h
      rcases List.mem_cons.mp h with e|h
      · subst v
        intro _ _ _ _
        rfl
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp h
      intro x y le val
      exact le q val
    · refine ⟨id,?_,by simp [palette]⟩
      intro v hv
      rcases List.mem_cons.mp hv with e|hv
      · subst v
        intro i j _ fi _
        have bad : true = false := fi.2
        exact False.elim ((by decide : true ≠ false) bad)
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hv
      intro i j r fi fj
      have a : q=col i := by simpa [raw,one] using fi.1
      have b : q=col j := by simpa [raw,one] using fj.1
      exact flags i j r (a.symm.trans b)
  | @addAnd bank n prev u v hu hv ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    have mg : mono (meet u v) := by
      intro x y le z
      have p : u x=true ∧ v x=true := by simpa [meet] using z
      simp [meet,mons u hu x y le p.1,mons v hv x y le p.2]
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mg) (mons w),c,?_,num⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|old
    · subst w
      intro i j same fi fj
      have pi : u (one (col i))=true ∧ v (one (col i))=true := by simpa [meet] using fi.1
      have pj : u (one (col j))=true ∧ v (one (col j))=true := by simpa [meet] using fj.1
      have bad : u (out (row i))=false ∨ v (out (row i))=false := by
        cases h : u (out (row i)) with
        | false => exact Or.inl rfl
        | true => exact Or.inr (by simpa [meet,h] using fi.2)
      rcases bad with bad|bad
      · exact valid u hu i j same ⟨pi.1,bad⟩ ⟨pj.1,by simpa only [← same] using bad⟩
      · exact valid v hv i j same ⟨pi.2,bad⟩ ⟨pj.2,by simpa only [← same] using bad⟩
    · exact valid w old
  | @addOr bank n prev u v hu hv ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    have mg : mono (join u v) := by
      intro x y le z
      have p : u x=true ∨ v x=true := by simpa [join] using z
      rcases p with h|h
      · simp [join,mons u hu x y le h]
      · simp [join,mons v hv x y le h]
    obtain ⟨d,fresh,less,count⟩ := chooseColors c u v mg (valid u hu) (valid v hv)
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mg) (mons w),d,?_,by omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|old
    · simpa only [eq] using fresh
    · intro i j r a b
      exact less i j (valid w old i j r a b)


theorem priceWithHoles {bank n} (built : Built bank n) (outputs : P → Signal)
    (avail : ∀ p,outputs p∈bank) (holes : Finset F)
    (correct : ∀ i : F,i∉holes → fires (outputs (row i)) i) : 80 ≤ n + holes.card := by
  classical
  obtain ⟨_,c,uniforms,le⟩ := account built
  let pick : P → F := fun p => if a : ∃ i : F,row i=p ∧ i∉holes then a.choose else 0
  have witness (i : F) (ok : i∉holes) : row (pick (row i))=row i ∧ pick (row i)∉holes := by
    have a : ∃ j : F,row j=row i ∧ j∉holes := ⟨i,rfl,ok⟩
    simp only [pick,dif_pos a]
    exact a.choose_spec
  let representatives := univ.image (fun p : P => c (pick p))
  have sub : palette c ⊆ representatives ∪ holes.image c := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    by_cases bad : i∈holes
    · exact mem_union_right _ (mem_image.mpr ⟨i,bad,rfl⟩)
    apply Finset.mem_union_left
    obtain ⟨same,ok⟩ := witness i bad
    refine mem_image.mpr ⟨row i,mem_univ _,?_⟩
    apply uniforms _ (avail (row i)) (pick (row i)) i same _ (correct i bad)
    simpa only [same] using correct (pick (row i)) ok
  have a := (card_le_card sub).trans (card_union_le ..)
  have b : representatives.card ≤ (univ : Finset P).card := Finset.card_image_le
  have d : (holes.image c).card ≤ holes.card := Finset.card_image_le
  simp only [card_univ,Fintype.card_fin] at b
  omega

theorem addDecoderPrice {n d q : Nat} (hp : 80 ≤ n+q) (hd : 39+q ≤ d) : 119≤ n+d := by omega
end Lines9740

namespace PEqualNP.Outside.Switch9740
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

abbrev I := Fin 5
abbrev Sample := Option I

def rise (v : Sample → Bool) : Finset I :=
  Finset.univ.filter (fun i => v none = false ∧ v (some i) = true)

def gate (op : Bool) (a b : Bool) : Bool := if op then a || b else a && b

theorem link (op : Bool) (a b : Sample → Bool) :
    let O := rise (fun e => gate op (a e) (b e))
    O ⊆ rise a ∨ O ⊆ rise b ∨ op = true ∧ O ⊆ rise a ∪ rise b := by
  dsimp only
  cases op with
  | false =>
    by_cases ha : a none = false
    · left
      intro i hi
      obtain ⟨_,h⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,(show a (some i)=true ∧ b (some i)=true from by simpa [gate] using h).1⟩
    · right; left
      intro i hi
      obtain ⟨z,h⟩ := (Finset.mem_filter.mp hi).2
      have hb : b none=false := by cases e : a none <;> simp_all [gate]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,(show a (some i)=true ∧ b (some i)=true from by simpa [gate] using h).2⟩
  | true =>
    right; right; refine ⟨rfl,?_⟩
    intro i hi
    obtain ⟨z,h⟩ := (Finset.mem_filter.mp hi).2
    have zz : a none=false ∧ b none=false := by simpa [gate] using z
    have hh : a (some i)=true ∨ b (some i)=true := by simpa [gate] using h
    rcases hh with l|r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zz.1,l⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zz.2,r⟩)

structure Tape where
  size : Nat
  left : Nat → Nat
  right : Nat → Nat
  op : Nat → Bool
  output : Nat
  below : ∀ w, 6 ≤ w → w < 6+size → left w < w ∧ right w < w

def paid (C : Tape) (dual : Bool) : Finset Nat :=
  (Finset.Ico 6 (6+C.size)).filter
    (fun w => (C.op w != dual) = true ∧ C.left w ≠ 0 ∧ C.right w ≠ 0)

theorem four (C : Tape) (dual : Bool) (v : Nat → Sample → Bool)
    (small : ∀ w, w<6 ∨ 6+C.size≤w → (rise (v w)).card≤1)
    (ctrl : ∀ e, v 0 e=true)
    (step : ∀ w, 6≤w → w<6+C.size → ∀ e,
      v w e = gate (C.op w != dual) (v (C.left w) e) (v (C.right w) e))
    (hit : rise (v C.output)=Finset.univ) : 4 ≤ (paid C dual).card := by
  have adm : Admission (fun w => rise (v w)) (paid C dual) := by
    intro w
    by_cases h : w<6 ∨ 6+C.size≤w
    · exact Or.inl (small w h)
    have lo : 6≤w := by omega
    have hi : w<6+C.size := by omega
    have back := C.below w lo hi
    have eq : v w = (fun e => gate (C.op w != dual) (v (C.left w) e) (v (C.right w) e)) :=
      funext (step w lo hi)
    have propagation := link (C.op w != dual) (v (C.left w)) (v (C.right w))
    dsimp only at propagation
    rw [← eq] at propagation
    rcases propagation with h|h|⟨hop,h⟩
    · exact Or.inr (Or.inl ⟨_,back.1,h⟩)
    · exact Or.inr (Or.inl ⟨_,back.2,h⟩)
    · by_cases hr : C.left w=0 ∨ C.right w=0
      · left
        have val : v w none=true := by
          rw [step w lo hi none,hop]
          rcases hr with h|h <;> simp [gate,h,ctrl]
        simp [rise,val]
      · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,
            hop,fun h => hr (Or.inl h),fun h => hr (Or.inr h)⟩,_,back.1,_,back.2,h⟩)
  have h := many _ _ adm (0:I) {C.output} (C.output+1) (by simp)
  have bound : 5 ≤ (paid C dual).card+1 := by simpa [hit] using h
  omega

theorem nine (C : Tape) (a : 4 ≤ (paid C false).card) (b : 4 ≤ (paid C true).card)
    (reader : ∃ w ∈ Finset.Ico 6 (6+C.size), C.left w=0 ∨ C.right w=0) : 9 ≤ C.size := by
  classical
  obtain ⟨w,hw,hc⟩ := reader
  have disj : Disjoint (paid C false) (paid C true) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h1 h2
    have p := (Finset.mem_filter.mp h1).2.1
    have q := (Finset.mem_filter.mp h2).2.1
    cases C.op z <;> simp_all
  have no : w ∉ paid C false ∪ paid C true := by
    intro zin
    rcases Finset.mem_union.mp zin with z|z <;>
      have h := (Finset.mem_filter.mp z).2.2 <;> rcases hc with hh|hh <;> simp_all
  have sub : insert w (paid C false ∪ paid C true) ⊆ Finset.Ico 6 (6+C.size) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|u
    · exact hw
    rcases Finset.mem_union.mp u with p|p <;> exact (Finset.mem_filter.mp p).1
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem no, Finset.card_union_of_disjoint disj, Nat.card_Ico] at bound
  omega
end PEqualNP.Outside.Switch9740

namespace PEqualNP.Outside.Switch9740
abbrev Board := Fin 6 → Bool

def probe (dual : Bool) (e : Sample) (w : Fin 6) : Bool :=
  if w.val=0 then !dual else ((e.any (fun i => decide (w.val=i.val+1))) != dual)

def threshold (x : Board) : Bool :=
  (decide (∀ i : I, x i.succ=true)) || (x 0 && (decide (∃ i : I,x i.succ=true)))

theorem probeSensor : ∀ (d : Bool) (w : Fin 6),
    (rise (fun e => probe d e w != d)).card ≤ 1 := by decide +kernel
theorem probeCtrl : ∀ (d : Bool) (e : Sample), (probe d e 0 != d)=true := by decide +kernel
theorem probeGoal : ∀ d : Bool,rise (fun e => threshold (probe d e) != d)=Finset.univ := by decide +kernel
theorem dualGate (op a b d : Bool) :
    (gate op a b != d) = gate (op != d) (a != d) (b != d) := by
  cases op <;> cases a <;> cases b <;> cases d <;> rfl

structure Interprets (C : Tape) (v : Nat → Board → Bool) : Prop where
  raw : ∀ (i : Fin 6) x,v i.val x=x i
  outside : ∀ w x,6+C.size ≤ w → v w x=false
  step : ∀ w x,6≤w → w<6+C.size → v w x = gate (C.op w) (v (C.left w) x) (v (C.right w) x)

theorem cost4 (C : Tape) (v : Nat → Board → Bool) (h : Interprets C v)
    (good : ∀ x,v C.output x=threshold x) (d : Bool) : 4 ≤ (paid C d).card := by
  apply four C d (fun w e => v w (probe d e) != d)
  · intro w how
    rcases how with lo|hi
    · let i : Fin 6 := ⟨w,lo⟩
      have val : ∀ e,v w (probe d e)=probe d e i := fun e=>h.raw i _
      simpa only [val] using probeSensor d i
    · have val : ∀ e,v w (probe d e)=false := fun e=>h.outside w _ hi
      simp only [val]
      cases d <;> simp [rise]
  · intro e
    rw [h.raw (0 : Fin 6)]
    exact probeCtrl d e
  · intro w lo hi e
    rw [h.step w _ lo hi]
    exact dualGate .. 
  · simpa only [good] using probeGoal d

def mixed (p : Bool) (w : Fin 6) : Bool := if w.val=0 then p else decide (w.val=1)

theorem mixedGoal : ∀ p, threshold (mixed p)=p := by decide +kernel

theorem hasReader (C : Tape) (v : Nat → Board → Bool) (h : Interprets C v)
    (good : ∀ x,v C.output x=threshold x) :
    ∃ w ∈ Finset.Ico 6 (6+C.size), C.left w=0 ∨ C.right w=0 := by
  classical
  by_contra no
  have same : ∀ w, w≠0 → v w (mixed false)=v w (mixed true) := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro nz
      by_cases low : w<6
      · let i : Fin 6 := ⟨w,low⟩
        have a := h.raw i (mixed false)
        have b := h.raw i (mixed true)
        change v w _ = _ at a b
        rw [a,b]
        simp only [mixed,show i.val≠0 from nz,if_false]
      by_cases high : 6+C.size≤w
      · rw [h.outside _ _ high,h.outside _ _ high]
      have lo : 6≤w := by omega
      have hi : w<6+C.size := by omega
      have inside := Finset.mem_Ico.mpr ⟨lo,hi⟩
      have l : C.left w≠0 := fun e => no ⟨w,inside,Or.inl e⟩
      have r : C.right w≠0 := fun e => no ⟨w,inside,Or.inr e⟩
      have back := C.below w lo hi
      rw [h.step w _ lo hi,h.step w (mixed true) lo hi,ih _ back.1 l,ih _ back.2 r]
  by_cases z : C.output=0
  · have a := good (probe false none)
    rw [z,h.raw (0 : Fin 6)] at a
    have impossibleValue : probe false none 0 ≠ threshold (probe false none) := by decide +kernel
    exact impossibleValue a
  · have bad := same C.output z
    rw [good,good,mixedGoal,mixedGoal] at bad
    contradiction

theorem switchCost (C : Tape) (v : Nat → Board → Bool) (h : Interprets C v)
    (good : ∀ x,v C.output x=threshold x) : 9 ≤ C.size :=
  nine C (cost4 C v h good false) (cost4 C v h good true) (hasReader C v h good)
end PEqualNP.Outside.Switch9740

namespace PEqualNP.Outside.Switch9740
abbrev Fun6 := Board → Bool
def pOnly (v : Fun6) : Prop := ∀ x, v x=x 0
structure Aliases (v : Nat → Fun6) (g : Finset Nat) where
  op : Nat → Bool
  left : Nat → Nat
  right : Nat → Nat
  shape : ∀ w, (∃ b, ∀ x,v w x=b) ∨ (∃ i : Fin 6, ∀ x,v w x=x i) ∨
    (∃ a<w, v w=v a) ∨
    w∈g ∧ left w<w ∧ right w<w ∧ ∀ x,v w x=gate (op w) (v (left w) x) (v (right w) x)

noncomputable def fee {v g} (A : Aliases v g) (d : Bool) : Finset Nat := by
  classical
  exact g.filter (fun w => (A.op w != d)=true ∧ ¬pOnly (v (A.left w)) ∧ ¬pOnly (v (A.right w)))

theorem fourFee {v g} (A : Aliases v g) (out : Nat) (good : ∀ x,v out x=threshold x)
    (d : Bool) : 4≤(fee A d).card := by
  classical
  let sig := fun w e => v w (probe d e) != d
  let F := fun w => rise (sig w)
  have adm : Admission F (fee A d) := by
    intro w
    rcases A.shape w with ⟨b,h⟩|⟨i,h⟩|⟨a,lt,e⟩|⟨hg,la,lb,h⟩
    · left
      simp only [F,sig,h]
      cases b <;> cases d <;> simp [rise]
    · left
      simpa only [F,sig,h] using probeSensor d i
    · exact Or.inr (Or.inl ⟨a,lt,by dsimp only [F,sig];rw [e]���)
    have eq : sig w=(fun e => gate (A.op w != d) (sig (A.left w) e) (sig (A.right w) e)) := by
      funext e
      dsimp only [sig]
      rw [h]
      exact dualGate ..
    have tri := link (A.op w != d) (sig (A.left w)) (sig (A.right w))
    dsimp only at tri
    rw [←eq] at tri
    rcases tri with t|t|⟨on,t⟩
    · exact Or.inr (Or.inl ⟨_,la,t⟩)
    · exact Or.inr (Or.inl ⟨_,lb,t⟩)
    by_cases used : pOnly (v (A.left w)) ∨ pOnly (v (A.right w))
    · left
      have ctrl (a) (p : pOnly (v a)) : sig a none=true := by
        dsimp only [sig]
        rw [p]
        exact probeCtrl d none
      have yes : sig w none=true := by
        rw [eq,on]
        rcases used with p|p <;> simp [gate,ctrl _ p]
      simp [F,rise,yes]
    · refine Or.inr (Or.inr ⟨?_,_,la,_,lb,t⟩)
      exact Finset.mem_filter.mpr ⟨hg,on,fun u=>used (Or.inl u),fun u=>used (Or.inr u)⟩
  have ch := many _ _ adm (0:I) {out} (out+1) (by simp)
  have hit : F out=Finset.univ := by simpa only [F,sig,good] using probeGoal d
  have bound : 5 ≤ (fee A d).card+1 := by simpa [hit] using ch
  omega

theorem neutral {v g} (A : Aliases v g) (out : Nat) (good : ∀x,v out x=threshold x) :
    ∃ w∈g, pOnly (v (A.left w)) ∨ pOnly (v (A.right w)) := by
  classical
  let diff := fun w => v w (mixed false) ≠ v w (mixed true)
  have find : ∀ w, diff w → ¬pOnly (v w) →
      ∃ j∈g, pOnly (v (A.left j)) ∨ pOnly (v (A.right j)) := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro d np
      rcases A.shape w with ⟨b,h⟩|⟨i,h⟩|⟨a,lt,e⟩|⟨hg,la,lb,h⟩
      · exact (d ((h _).trans (h _).symm)).elim
      · by_cases z : i.val=0
        · have iz : i=0 := Fin.ext z
          exact (np (by intro x;simpa only [iz] using h x)).elim
        · exact (d (by rw [h,h];simp [mixed,z])).elim
      · apply ih a lt
        · simpa only [diff,←e] using d
        · simpa only [←e] using np
      have one : diff (A.left w) ∨ diff (A.right w) := by
        by_contra not_one
        have f : v (A.left w) (mixed false)=v (A.left w) (mixed true) :=
          Classical.not_not.mp (fun q=>not_one (Or.inl q))
        have s : v (A.right w) (mixed false)=v (A.right w) (mixed true) :=
          Classical.not_not.mp (fun q=>not_one (Or.inr q))
        exact d (by rw [h,h (mixed true),f,s])
      by_cases ret : pOnly (v (A.left w)) ∨ pOnly (v (A.right w))
      · exact ⟨w,hg,ret⟩
      rcases one with l|r
      · exact ih _ la l (fun p =>ret (Or.inl p))
      · exact ih _ lb r (fun p =>ret (Or.inr p))
  apply find out
  · dsimp only [diff]
    rw [good,good,mixedGoal,mixedGoal]
    decide
  · intro po
    have e := (po (probe false none)).symm.trans (good (probe false none))
    exact (show probe false none 0 ≠ threshold (probe false none) by decide +kernel) e

theorem nineFee {v g} (A : Aliases v g) (out : Nat) (good : ∀x,v out x=threshold x) :
    9 ≤ g.card := by
  classical
  have a := fourFee A out good false
  have b := fourFee A out good true
  obtain ⟨w,hw,used⟩ := neutral A out good
  have disj : Disjoint (fee A false) (fee A true) := by
    refine Finset.disjoint_left.mpr ?_
    intro z j k
    have first := (Finset.mem_filter.mp j).2.1
    have second := (Finset.mem_filter.mp k).2.1
    cases hop : A.op z <;> simp_all [hop]
  have no : w ∉ fee A false ∪ fee A true := by
    intro zin
    rcases Finset.mem_union.mp zin with h|h <;>
      obtain ⟨_,nl,nr⟩ := (Finset.mem_filter.mp h).2 <;> exact used.elim nl nr
  have sub : insert w (fee A false ∪ fee A true) ⊆ g := by
    intro j mem
    rcases Finset.mem_insert.mp mem with rfl|rest
    · exact hw
    rcases Finset.mem_union.mp rest with h|h <;> exact (Finset.mem_filter.mp h).1
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem no,Finset.card_union_of_disjoint disj] at h
  omega
end PEqualNP.Outside.Switch9740
