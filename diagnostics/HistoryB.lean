import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev L := Literal V
local instance instSetEq : DecidableEq C := inferInstanceAs (DecidableEq (Finset L))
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
    (∀ s a b v,front s ≠ pair a b v) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem slotData :
    (∀ s h,(rv h,false) ∉ front s) ∧ (∀ s h,(rv h,true) ∈ front s → tag s h=0) ∧
    (∀ (s : Fin 125) (h q : Fin 4),h.val < 3 → tag s h=0 → join (rv h) (front s) (pair 0 q.succ h)=front (next s h q)) ∧
    (∀ (s : Fin 125) (h q : Fin 4),h.val < 3 → tag s h=0 → count (next s h q)=count s+1 ∧ incl s (next s h q)) ∧
    (∀ s t,front s=front t → s=t) := by decide +kernel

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

inductive Phase (K : V → Prop) (seeds : List C) : List C → Prop
  | nil : Phase K seeds []
  | ax {t a} : Phase K seeds t → a ∈ PHP 5 4 → Phase K seeds (a::t)
  | res {t a b v} : Phase K seeds t → a∈t++seeds → b∈t++seeds → K v →
      (v,true)∈a → (v,false)∈b → Phase K seeds (join v a b::t)

lemma rawSplit {a : C} (ha : a ∈ PHP 5 4) :
    (∃ i,a=row i) ∨ ∃ i j h,i ≠ j ∧ a=pair i j h := by
  rcases ha with ⟨i,e⟩|⟨i,j,h,ne,e⟩
  · exact Or.inl ⟨i,e⟩
  · exact Or.inr ⟨i,j,h,ne,e⟩

lemma phaseNormal {t} (d : Phase ret [] t) :
    ∀ a∈t,a∈PHP 5 4 ∨ ∃ s,a=front s := by
  induction d with
  | nil => simp
  | ax d ha ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact Or.inl ha
    · exact ih _ old
  | @res t a b v d am bm kv pa nb ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨vv,h⟩ := v
      obtain ⟨e,lt⟩ := kv
      change vv=0 at e
      change h.val < 3 at lt
      subst vv
      have pos : ∃ s,a=front s := by
        rcases ih a (by simpa using am) with raw|done
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,_,rfl⟩
          · have eq := rawData.2.1 i h pa
            exact ⟨0,by rw [eq];exact rawData.1⟩
          · exact ((rawData.2.2.2.1 i j z h) pa).elim
        · exact done
      have neg : ∃ q : Fin 4,b=pair 0 q.succ h := by
        rcases ih b (by simpa using bm) with raw|⟨s,rfl⟩
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,ne,rfl⟩
          · exact ((rawData.2.2.1 i h) nb).elim
          · exact rawData.2.2.2.2.1 i j z h ne nb
        · exact ((slotData.1 s h) nb).elim
      obtain ⟨s,rfl⟩ := pos
      obtain ⟨q,rfl⟩ := neg
      exact Or.inr ⟨next s h q,slotData.2.2.1 s h q lt (slotData.2.1 s h pa)⟩
    · exact ih _ old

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
  have size : 40 ≤ t.toFinset.card := by simpa using Fintype.card_le_of_injective pick inj
  exact size.trans List.toFinset_card_le

end PEqualNP.Outside.L_pcx_165_aux
