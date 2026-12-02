import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev L := Literal V
instance instSetEq : DecidableEq C := inferInstanceAs (DecidableEq (Finset L))
def row (v : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((v,h),true))
def pair (v w : Fin 5) (h : Fin 4) : C := {((v,h),false),((w,h),false)}
def rv (h : Fin 4) : V := (0,h)
def ret (v : V) := v.1=0 ∧ v.2.val < 3
instance (v : V) : Decidable (ret v) := inferInstanceAs (Decidable (v.1=0 ∧ v.2.val < 3))
def join (v : V) (a b : C) := a.erase (v,true) ∪ b.erase (v,false)
def tag (s : Fin 125) (h : Fin 4) := s.val / (5^h.val) % 5
def front (s : Fin 125) : C := Finset.univ.image fun h : Fin 4 =>
  ( (Fin.ofNat 5 (tag s h),h),decide (tag s h=0))
def next (s : Fin 125) (h : Fin 4) (q : Fin 4) := Fin.ofNat 125 (s.val+(q.val+1)*5^h.val)
def count (s : Fin 125) := (Finset.univ.filter (fun h : Fin 4=>tag s h ≠ 0)).card
def incl (s t : Fin 125) := ∀ h,tag s h=0 ∨ tag s h=tag t h
def perm (r : Fin 24) (h : Fin 4) : Fin 5 := ![![1, 2, 3, 4], ![1, 2, 4, 3], ![1, 3, 2, 4], ![1, 3, 4, 2], ![1, 4, 2, 3], ![1, 4, 3, 2], ![2, 1, 3, 4], ![2, 1, 4, 3], ![2, 3, 1, 4], ![2, 3, 4, 1], ![2, 4, 1, 3], ![2, 4, 3, 1], ![3, 1, 2, 4], ![3, 1, 4, 2], ![3, 2, 1, 4], ![3, 2, 4, 1], ![3, 4, 1, 2], ![3, 4, 2, 1], ![4, 1, 2, 3], ![4, 1, 3, 2], ![4, 2, 1, 3], ![4, 2, 3, 1], ![4, 3, 1, 2], ![4, 3, 2, 1]] r h
def full (r : Fin 24) := Fin.ofNat 125 ((perm r 0).val+5*(perm r 1).val+25*(perm r 2).val)
def key (i : Fin 40) : Fin 24 := ![0, 9, 16, 18, 0, 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] i
def level (i : Fin 40) : Nat := if i.val < 4 then 1 else if i.val < 16 then 2 else 3
def hit (s : Fin 125) (i : Fin 40) := count s=level i ∧ incl s (full (key i))
def positive (r : Fin 24) (l : L) : Bool :=
    decide (ret l.1 ∨ (l.2 = decide (l.1.1=perm r l.1.2)))
def Sat (u : L → Bool) (C : C) := ∃ l∈C,u l=true
instance (u : L → Bool) (C : C) : Decidable (Sat u C) := inferInstanceAs (Decidable (∃ l∈C,u l=true))
instance (s t : Fin 125) : Decidable (incl s t) := inferInstanceAs (Decidable (∀ h,tag s h=0 ∨ tag s h=tag t h))
instance (s : Fin 125) (i : Fin 40) : Decidable (hit s i) := inferInstanceAs (Decidable (count s=level i ∧ incl s (full (key i))))


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rawData :
    (row 0=front 0) ∧ (∀ i h,(rv h,true) ∈ row i → i=0) ∧
    (∀ i h,(rv h,false) ∉ row i) ∧
    (∀ a b v h,(rv h,true) ∉ pair a b v) ∧
    (∀ a b v h,a ≠ b → (rv h,false) ∈ pair a b v → ∃ q : Fin 4,pair a b v=pair 0 q.succ h) ∧
    (∀ s i,front s=row i → s=0) ∧
    (∀ s a b v,front s ≠ pair a b v) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem slotData :
    (∀ s h,(rv h,false) ∉ front s) ∧ (∀ s h,(rv h,true) ∈ front s → tag s h=0) ∧
    (∀ (s : Fin 125) (h q : Fin 4),h.val < 3 → tag s h=0 → join (rv h) (front s) (pair 0 q.succ h)=front (next s h q)) ∧
    (∀ (s : Fin 125) (h q : Fin 4),h.val < 3 → tag s h=0 → count (next s h q)=count s+1 ∧ incl s (next s h q)) ∧
    (∀ s t,front s=front t → s=t) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

def hitOwner (s : Fin 125) : Fin 40 := ![0, 0, 1, 2, 3, 3, 0, 7, 10, 13, 0, 4, 0, 11, 14, 1, 5, 8, 0, 15, 2, 6, 9, 12, 0, 2, 0, 8, 12, 14, 0, 0, 0, 0, 0, 14, 0, 0, 30, 36, 8, 0, 24, 0, 38, 12, 0, 26, 32, 0, 3, 6, 0, 10, 15, 10, 0, 0, 28, 34, 0, 0, 0, 0, 0, 15, 18, 0, 0, 39, 6, 20, 0, 33, 0, 0, 4, 9, 0, 13, 13, 0, 22, 0, 35, 4, 16, 0, 0, 37, 0, 0, 0, 0, 0, 9, 21, 27, 0, 0, 1, 5, 7, 11, 0, 7, 0, 23, 29, 0, 11, 17, 0, 31, 0, 5, 19, 25, 0, 0, 0, 0, 0, 0, 0] s
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fullOwners :
    (∀ r i,Sat (positive r) (row i)) ∧ (∀ r a b v,a ≠ b → Sat (positive r) (pair a b v)) ∧
    (∀ r s,¬Sat (positive r) (front s) → s=full r) ∧
    (∀ r,count (full r)=3) ∧ (∀ i,level i ≤ 3) ∧ count 0=0 ∧
    (∀ s i,hit s i → i=hitOwner s) := by decide +kernel

theorem fullData :
    (∀ r i,Sat (positive r) (row i)) ∧ (∀ r a b v,a ≠ b → Sat (positive r) (pair a b v)) ∧
    (∀ r s,¬Sat (positive r) (front s) → s=full r) ∧
    (∀ r,count (full r)=3) ∧ (∀ i,level i ≤ 3) ∧ count 0=0 ∧
    (∀ s i j,hit s i → hit s j → i=j) := by
  obtain ⟨a,b,c,d,e,f,uniq⟩ := fullOwners
  exact ⟨a,b,c,d,e,f,fun s i j x y=>(uniq s i x).trans (uniq s j y).symm⟩

lemma rawSplit {a : C} (ha : a ∈ PHP 5 4) :
    (∃ i,a=row i) ∨ ∃ i j h,i ≠ j ∧ a=pair i j h := by
  rcases ha with ⟨i,e⟩|⟨i,j,h,ne,e⟩
  · exact Or.inl ⟨i,e⟩
  · exact Or.inr ⟨i,j,h,ne,e⟩

end PEqualNP.Outside.L_pcx_165_aux
namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity

inductive DAG (K : V → Prop) (source : C → Prop) : List C → Prop
  | nil : DAG K source []
  | res {t a b v} : DAG K source t → (a∈t ∨ source a) → (b∈t ∨ source b) → K v →
      (v,true)∈a → (v,false)∈b → DAG K source (join v a b::t)

def Anc (s : Fin 125) (t : List C) := ∀ j : ℕ,0 < j → j ≤ count s →
    ∃ z,front z∈t ∧ count z=j ∧ incl z s

lemma depTrans {a b c} (ab : incl a b) (bc : incl b c) : incl a c := by
  intro h
  rcases ab h with z|e
  · exact Or.inl z
  · rcases bc h with z|f
    · exact Or.inl (e.trans z)
    · exact Or.inr (e.trans f)

theorem history {t} (d : DAG ret (fun a=>a∈PHP 5 4) t) :
    ∀ a∈t,∃ s,a=front s ∧ Anc s t := by
  induction d with
  | nil => simp
  | @res t a b v d am bm kv pa nb ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨vv,h⟩ := v
      obtain ⟨e,lt⟩ := kv
      change vv=0 at e
      change h.val < 3 at lt
      subst vv
      have pos : ∃ s,a=front s ∧ Anc s t := by
        rcases am with old|raw
        · exact ih a old
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,_,rfl⟩
          · have eq := rawData.2.1 i h pa
            subst i
            refine ⟨0,rawData.1,?_⟩
            intro j hj le
            have := fullData.2.2.2.2.2.1
            omega
          · exact ((rawData.2.2.2.1 i j z h) pa).elim
      have neg : ∃ q : Fin 4,b=pair 0 q.succ h := by
        rcases bm with old|raw
        · obtain ⟨s,rfl,_⟩ := ih b old
          exact ((slotData.1 s h) nb).elim
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,ne,rfl⟩
          · exact ((rawData.2.2.1 i h) nb).elim
          · exact rawData.2.2.2.2.1 i j z h ne nb
      obtain ⟨s,rfl,anc⟩ := pos
      obtain ⟨q,rfl⟩ := neg
      have free := slotData.2.1 s h pa
      have val := slotData.2.2.1 s h q lt free
      obtain ⟨length,sub⟩ := slotData.2.2.2.1 s h q lt free
      refine ⟨next s h q,val,?_⟩
      intro j pos le
      by_cases last : j=count (next s h q)
      · exact ⟨_,List.mem_cons.mpr (Or.inl val.symm),last.symm,fun _=>Or.inr rfl⟩
      · obtain ⟨z,mem,lev,inc⟩ := anc j pos (by omega)
        exact ⟨z,List.mem_cons_of_mem _ mem,lev,depTrans inc sub⟩
    · obtain ⟨s,eq,anc⟩ := ih c old
      refine ⟨s,eq,?_⟩
      intro j pos le
      obtain ⟨z,mem,hj,inc⟩ := anc j pos le
      exact ⟨z,List.mem_cons_of_mem _ mem,hj,inc⟩

lemma joinSat {v : V} {a b : C} {u : L → Bool} (one : u (v,true)=true → u (v,false)≠true)
    (ha : Sat u a) (hb : Sat u b) : Sat u (join v a b) := by
  obtain ⟨l,la,lv⟩ := ha
  obtain ⟨m,mb,mv⟩ := hb
  by_cases e : l = (v,true)
  · subst l
    have ne : m ≠ (v,false) := fun h=>one lv (h ▸ mv)
    exact ⟨m,Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨ne,mb⟩)),mv⟩
  · exact ⟨l,Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨e,la⟩)),lv⟩

lemma survives {K source t} (d : DAG K source t) (u : L → Bool)
    (consistent : ∀ v,K v → u (v,true)=true → u (v,false)≠true)
    (orig : ∀ a,source a → Sat u a) : ∀ a∈t,Sat u a := by
  induction d with
  | nil => simp
  | @res t a b v d ha hb kv pa nb ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact joinSat (consistent v kv) (ha.elim (ih a) (orig a)) (hb.elim (ih b) (orig b))
    · exact ih c old

theorem forced {t post} (pre : DAG ret (fun a=>a∈PHP 5 4) t)
    (d : DAG (fun v=>¬ret v) (fun a=>a∈t ∨ a∈PHP 5 4) post) (endp : (∅ : C)∈post) (r : Fin 24) :
    front (full r)∈t := by
  classical
  by_contra miss
  have con (v : V) (ne : ¬ret v) : positive r (v,true)=true → positive r (v,false)≠true := by
    simp [positive,ne]
  have orig (a : C) (ha : a∈t ∨ a∈PHP 5 4) : Sat (positive r) a := by
    rcases ha with ol|raw
    · obtain ⟨s,rfl,_⟩ := history pre a ol
      by_contra no
      have e := fullData.2.2.1 r s no
      exact miss (e ▸ ol)
    · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
      · exact fullData.1 r i
      · exact fullData.2.1 r i j h ne
  obtain ⟨l,mem,_⟩ := survives d (positive r) con orig ∅ endp
  simpa using mem

theorem prefixPrice {t post} (pre : DAG ret (fun a=>a∈PHP 5 4) t)
    (d : DAG (fun v=>¬ret v) (fun a=>a∈t ∨ a∈PHP 5 4) post) (endp : (∅ : C)∈post) :
    40 ≤ t.length := by
  classical
  have sites (i : Fin 40) : ∃ s,front s∈t ∧ hit s i := by
    obtain ⟨s,e,anc⟩ := history pre _ (forced pre d endp (key i))
    have same := slotData.2.2.2.2 _ _ e
    subst s
    obtain ⟨z,mem,lev,inc⟩ := anc (level i) (by unfold level;split_ifs <;> omega)
      (by rw [fullData.2.2.2.1];exact fullData.2.2.2.2.1 i)
    exact ⟨z,mem,lev,inc⟩
  choose s mem match_ using sites
  let pick (i : Fin 40) : ↥t.toFinset := ⟨front (s i),List.mem_toFinset.mpr (mem i)⟩
  have inj : Function.Injective pick := by
    intro i j eq
    have e : front (s i)=front (s j) := congrArg Subtype.val eq
    have es := slotData.2.2.2.2 _ _ e
    exact fullData.2.2.2.2.2.2 _ i j (match_ i) (es ▸ match_ j)
  have size : 40 ≤ t.toFinset.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  exact size.trans (List.toFinset_card_le _)

end PEqualNP.Outside.L_pcx_165_aux
namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity
def word56 (i : Fin 56) : Nat := ![541200, 295440, 533520, 272400, 164880, 149520, 540960, 295200, 532800, 270720, 164160, 147840, 529440, 268320, 528960, 266880, 137280, 136320, 99360, 84000, 98880, 82560, 75840, 74880, 541185, 540705, 525345, 33825, 270728, 272408, 295448, 541208, 540946, 541217, 533569, 272513, 529426, 533537, 541249, 295553, 99346, 164897, 295489, 541313, 528706, 533057, 541729, 296993, 98626, 164417, 295969, 542753, 71746, 141377, 280609, 558113] i
def witness (i : Fin 56) (l : L) : Bool := decide (ret l.1 ∨
    l.2=(word56 i).testBit (4*l.1.1.val+l.1.2.val))

def rawROwner (x : Fin 5) : Fin 56 := ![0, 24, 25, 26, 27] x
def rawCOwner (a b : Fin 5) (h : Fin 4) : Fin 56 := ![0, 0, 0, 28, 0, 0, 0, 28, 0, 0, 0, 29, 0, 0, 0, 30, 0, 0, 0, 31, 0, 0, 0, 28, 0, 6, 8, 9, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 0, 0, 0, 29, 32, 33, 34, 35, 6, 0, 2, 3, 44, 45, 46, 47, 48, 49, 50, 51, 0, 0, 0, 30, 36, 37, 38, 39, 44, 45, 46, 47, 12, 2, 0, 1, 52, 53, 54, 55, 0, 0, 0, 31, 40, 41, 42, 43, 48, 49, 50, 51, 52, 53, 54, 55, 18, 4, 1, 0] (Fin.ofNat 100 (a.val*20+b.val*4+h.val))
def sOwner (s : Fin 125) : Fin 56 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 20, 0, 0, 8, 0, 22, 0, 0, 10, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 18, 0, 0, 0, 0, 0, 0, 2, 0, 0, 23, 0, 4, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 19, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 1, 0, 15, 0, 0, 3, 9, 0, 0, 0, 0, 0, 0, 0] s
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem sourceOwners :
    (∀ a : Fin 56,∀ i,¬Sat (witness a) (row i) → a=rawROwner i) ∧
    (∀ a : Fin 56,∀ i j h,i ≠ j → ¬Sat (witness a) (pair i j h) → a=rawCOwner i j h) ∧
    (∀ a : Fin 56,∀ s,¬Sat (witness a) (front s) → a=sOwner s) := by decide +kernel

theorem distinctSources :
    (∀ a b : Fin 56,∀ i,¬Sat (witness a) (row i) → ¬Sat (witness b) (row i) → a=b) ∧
    (∀ a b : Fin 56,∀ i j h,i ≠ j → ¬Sat (witness a) (pair i j h) →
      ¬Sat (witness b) (pair i j h) → a=b) ∧
    (∀ a b : Fin 56,∀ s,¬Sat (witness a) (front s) → ¬Sat (witness b) (front s) → a=b) := by
  obtain ⟨row,pair,slot⟩ := sourceOwners
  exact ⟨fun a b i x y=>(row a i x).trans (row b i y).symm,
    fun a b i j h ne x y=>(pair a i j h ne x).trans (pair b i j h ne y).symm,
    fun a b s x y=>(slot a s x).trans (slot b s y).symm⟩

theorem boundaryLeaves {K src t} (d : DAG K src t) {I : Type*} (u : I → L → Bool)
    (con : ∀ i v,K v → u i (v,true)=true → u i (v,false)≠true) :
    ∀ B : Finset C,(∀ c∈B,c∈t ∨ src c) → (∀ i,∃ c∈B,¬Sat (u i) c) →
     ∃ A : Finset C,(∀ c∈A,src c) ∧ (∀ i,∃ c∈A,¬Sat (u i) c) ∧ A.card ≤ B.card+t.length := by
  classical
  induction d with
  | nil =>
    intro B mem covered
    exact ⟨B,fun c h=>(mem c h).resolve_left (by simp),covered,by simp⟩
  | @res t a b v d sa sb kv ha hb ih =>
    intro B mem covered
    let r := join v a b
    by_cases inR : r∈B
    · let A := insert a (insert b (B.erase r))
      have old (c) (cB : c∈B) (ne : c≠r) : c∈t ∨ src c := by
        rcases mem c cB with pre|source
        · exact Or.inl ((List.mem_cons.mp pre).resolve_left ne)
        · exact Or.inr source
      have m (c) (mc : c∈A) : c∈t ∨ src c := by
        simp only [A,Finset.mem_insert,Finset.mem_erase] at mc
        rcases mc with rfl|rfl|⟨ne,bc⟩
        · exact sa
        · exact sb
        · exact old c bc ne
      have cv (i) : ∃ c∈A,¬Sat (u i) c := by
        obtain ⟨c,bc,nc⟩ := covered i
        by_cases e : c=r
        · subst c
          by_cases fa : Sat (u i) a
          · exact ⟨b,by simp [A],fun fb=>nc (joinSat (con i v kv) fa fb)⟩
          · exact ⟨a,by simp [A],fa⟩
        · exact ⟨c,by simp [A,e,bc],nc⟩
      obtain ⟨Z,mZ,cZ,bZ⟩ := ih A m cv
      have i1 := Finset.card_insert_le a (insert b (B.erase r))
      have i2 := Finset.card_insert_le b (B.erase r)
      have i3 := Finset.card_erase_of_mem inR
      have nz : 0 < B.card := Finset.card_pos.mpr ⟨_,inR⟩
      change Z.card ≤ (insert a (insert b (B.erase r))).card+t.length at bZ
      refine ⟨Z,mZ,cZ,?_⟩
      simp only [List.length_cons];omega
    · have h (c) (bc : c∈B) : c∈t ∨ src c := by
        rcases mem c bc with pre|source
        · rcases List.mem_cons.mp pre with e|tail
          · exact (inR (by change join v a b ∈ B; rw [←e]; exact bc)).elim
          · exact Or.inl tail
        · exact Or.inr source
      obtain ⟨Z,mZ,cZ,bZ⟩ := ih B h covered
      exact ⟨Z,mZ,cZ,by simp only [List.length_cons];omega⟩

theorem suffixPrice {t post} (pre : DAG ret (fun a=>a∈PHP 5 4) t)
    (d : DAG (fun v=>¬ret v) (fun a=>a∈t ∨ a∈PHP 5 4) post) (endp : (∅ : C)∈post) :
    55 ≤ post.length := by
  classical
  have con (i : Fin 56) (v : V) (ne : ¬ret v) : witness i (v,true)=true → witness i (v,false)≠true := by
    simp [witness,ne]
  have reaches (i : Fin 56) : ∃ c∈({∅} : Finset C),¬Sat (witness i) c :=
    ⟨∅,by simp,by simp [Sat]⟩
  have seeds (c : C) (hc : c∈({∅} : Finset C)) : c∈post ∨ c∈t ∨ c∈PHP 5 4 := by
    have e : c=∅ := Finset.mem_singleton.mp hc
    subst c
    exact Or.inl endp
  obtain ⟨A,src,cov,size⟩ := boundaryLeaves d witness con {∅} seeds reaches
  choose c mem bad using cov
  let pick (i : Fin 56) : ↥A := ⟨c i,mem i⟩
  have inj : Function.Injective pick := by
    intro i j e
    have eq : c i=c j := congrArg Subtype.val e
    have bi := bad i
    have bj : ¬Sat (witness j) (c i) := eq ▸ bad j
    rcases src (c i) (mem i) with old|raw
    · obtain ⟨s,he,_⟩ := history pre _ old
      rw [he] at bi bj
      exact distinctSources.2.2 i j s bi bj
    · rcases rawSplit raw with ⟨v,he⟩|⟨v,w,h,ne,he⟩
      · rw [he] at bi bj
        exact distinctSources.1 i j v bi bj
      · rw [he] at bi bj
        exact distinctSources.2.1 i j v w h ne bi bj
  have rate : 56 ≤ A.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  simp at size
  omega

theorem rowTripleFloor {t post} (pre : DAG ret (fun a=>a∈PHP 5 4) t)
    (d : DAG (fun v=>¬ret v) (fun a=>a∈t ∨ a∈PHP 5 4) post) (endp : (∅ : C)∈post) :
    140 ≤ 45+t.length+post.length := by
  have := suffixPrice pre d endp
  have := prefixPrice pre d endp
  omega

end PEqualNP.Outside.L_pcx_165_aux
namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity
def keyClause (i : Fin 45) : C := ![row 0, row 1, row 2, row 3, row 4, pair 0 1 0, pair 0 1 1, pair 0 1 2, pair 0 1 3, pair 0 2 0, pair 0 2 1, pair 0 2 2, pair 0 2 3, pair 0 3 0, pair 0 3 1, pair 0 3 2, pair 0 3 3, pair 0 4 0, pair 0 4 1, pair 0 4 2, pair 0 4 3, pair 1 2 0, pair 1 2 1, pair 1 2 2, pair 1 2 3, pair 1 3 0, pair 1 3 1, pair 1 3 2, pair 1 3 3, pair 1 4 0, pair 1 4 1, pair 1 4 2, pair 1 4 3, pair 2 3 0, pair 2 3 1, pair 2 3 2, pair 2 3 3, pair 2 4 0, pair 2 4 1, pair 2 4 2, pair 2 4 3, pair 3 4 0, pair 3 4 1, pair 3 4 2, pair 3 4 3] i
def rawWord (i : Fin 45) : Nat := ![541200, 541185, 540705, 525345, 33825, 541201, 540962, 532804, 270728, 540961, 541202, 533524, 272408, 529441, 533522, 541204, 295448, 99361, 164882, 295444, 541208, 540946, 541217, 533569, 272513, 529426, 533537, 541249, 295553, 99346, 164897, 295489, 541313, 528706, 533057, 541729, 296993, 98626, 164417, 295969, 542753, 71746, 141377, 280609, 558113] i
def truth (i : Fin 45) (l : L) := decide (l.2=(rawWord i).testBit (4*l.1.1.val+l.1.2.val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem critical :
    (∀ i r,row r ≠ keyClause i → Sat (truth i) (row r)) ∧
    (∀ i a b h,a ≠ b → pair a b h ≠ keyClause i → Sat (truth i) (pair a b h)) ∧
    (∀ i j,keyClause i=keyClause j → i=j) := by decide +kernel

theorem DAG.widen {K src dest t} (d : DAG K src t) (w : ∀ c,src c → dest c) : DAG K dest t := by
  induction d with
  | nil => exact .nil
  | @res t a b v d sa sb kv ha hb ih =>
    exact .res ih (sa.imp_right (w a)) (sb.imp_right (w b)) kv ha hb

theorem physicalRowTripleFloor {axes t post : List C} (raw : ∀ c∈axes,c∈PHP 5 4)
    (pre : DAG ret (fun c=>c∈axes) t)
    (d : DAG (fun v=>¬ret v) (fun c=>c∈t ∨ c∈axes) post)
    (endp : (∅ : C)∈post) : 140 ≤ axes.length+t.length+post.length := by
  classical
  have required (i : Fin 45) : keyClause i∈axes := by
    by_contra miss
    have ne (v : V) : truth i (v,true)=true → truth i (v,false)≠true := by
      simp [truth]
    have ok (c) (mc : c∈axes) : Sat (truth i) c := by
      have neq : c ≠ keyClause i := fun e=>miss (e ▸ mc)
      rcases rawSplit (raw c mc) with ⟨r,rfl⟩|⟨a,b,h,ab,rfl⟩
      · exact critical.1 i r neq
      · exact critical.2.1 i a b h ab neq
    have yes := survives pre (truth i) (fun v _=>ne v) ok
    have no := survives d (truth i) (fun v _=>ne v) (fun c m=>m.elim (yes c) (ok c)) ∅ endp
    simpa [Sat] using no
  let pick (i : Fin 45) : ↥axes.toFinset := ⟨keyClause i,List.mem_toFinset.mpr (required i)⟩
  have inj : Function.Injective pick := fun i j eq=>critical.2.2 i j (congrArg Subtype.val eq)
  have size : 45 ≤ axes.toFinset.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  have la : 45 ≤ axes.length := size.trans (List.toFinset_card_le _)
  have old := rowTripleFloor (pre.widen raw) (d.widen (fun c m=>m.imp_right (raw c))) endp
  omega

theorem DAG.ordinary {K src t} (d : DAG K src t) {seeds : List C}
    (init : IsDerivation (PHP 5 4) seeds) (initial : ∀ c, src c → c∈seeds) :
    IsDerivation (PHP 5 4) (t++seeds) := by
  induction d with
  | nil => exact init
  | @res t a b v d sa sb kv ha hb ih =>
    apply IsDerivation.res ih (List.mem_append.mpr (sa.imp_right (initial a)))
      (List.mem_append.mpr (sb.imp_right (initial b)))
    exact ⟨v,ha,hb,rfl⟩

theorem physicalRefutation {axes t post : List C} (raw : ∀ c∈axes,c∈PHP 5 4)
    (pre : DAG ret (fun c=>c∈axes) t)
    (d : DAG (fun v=>¬ret v) (fun c=>c∈t ∨ c∈axes) post)
    (endp : (∅ : C)∈post) : IsRefutation (PHP 5 4) (post++(t++axes)) ∧
      140 ≤ (post++(t++axes)).length := by
  have raws (l : List C) (h : ∀ c∈l,c∈PHP 5 4) : IsDerivation (PHP 5 4) l := by
    induction l with
    | nil => exact .nil
    | cons c cs ih => exact .ax (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))) (h c (by simp))
  have preDer : IsDerivation (PHP 5 4) (t++axes) := pre.ordinary (raws axes raw) (fun _ m=>m)
  have full := d.ordinary preDer (fun _ m=>List.mem_append.mpr m)
  have lb := physicalRowTripleFloor raw pre d endp
  exact ⟨⟨full,List.mem_append.mpr (Or.inl endp)⟩,by simp only [List.length_append];omega⟩

end PEqualNP.Outside.L_pcx_165_aux
