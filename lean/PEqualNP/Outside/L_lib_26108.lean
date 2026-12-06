import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26108_aux

open Finset

abbrev Clause := List ℕ
abbrev Formula := List Clause
abbrev Word := ℕ → Bool

def negLit (l : ℕ) := 2*(l/2)+(1-l%2)
def spin (same : Bool) (l : ℕ) := if same then negLit l else l
def rename (g : ℕ→ℕ) (l : ℕ) := 2*g (l/2)+l%2
def renF (g : ℕ→ℕ) (F : Formula) : Formula := F.map (List.map (rename g))

theorem rename_var (g : ℕ→ℕ) (l : ℕ) : rename g l/2=g (l/2) := by unfold rename; omega
theorem rename_sign (g : ℕ→ℕ) (l : ℕ) : rename g l%2=l%2 := by unfold rename; omega
theorem spin_var (b : Bool) (l : ℕ) : spin b l/2=l/2 := by cases b <;> simp [spin,negLit] <;> omega
theorem spin_inv (b : Bool) (l : ℕ) : spin b (spin b l)=l := by cases b <;> simp [spin,negLit] <;> omega
theorem spin_ren (b : Bool) (g : ℕ→ℕ) (l : ℕ) : spin b (rename g l)=rename g (spin b l) := by
  cases b
  · rfl
  · change negLit (rename g l)=2*g (spin true l/2)+spin true l%2
    have hb : spin true l%2=1-l%2 := by change negLit l%2=1-l%2; unfold negLit; omega
    rw [spin_var,hb]
    unfold negLit
    rw [rename_var,rename_sign]

def evalLit (A : Word) (l : ℕ) : Bool := A (l/2) != (l%2==1)

theorem eval_rename (A : Word) (g : ℕ→ℕ) (l : ℕ) :
    evalLit A (rename g l)=evalLit (A∘g) l := by simp [evalLit,rename_var,rename_sign]

theorem eval_spin (A : Word) (b : Bool) (l : ℕ) :
    evalLit A (spin b l)=(evalLit A l != b) := by
  cases b
  · simp [spin]
  · unfold evalLit
    rw [spin_var]
    have hr : spin true l%2=1-l%2 := by change negLit l%2=1-l%2; unfold negLit; omega
    rw [hr]
    have h : l%2=0 ∨ l%2=1 := by omega
    rcases h with h|h <;> cases A (l/2) <;> simp [h]

def nae (A : Word) (C : Clause) : Prop :=
  ∃ p∈C,∃ q∈C,evalLit A p≠evalLit A q

def good (A : Word) (F : Formula) : Prop := ∀ C∈F,nae A C
def sat (F : Formula) : Prop := ∃ A : Word,good A F

theorem nae_indices (A : Word) (C : Clause) :
    nae A C ↔ ∃ p<C.length,∃ q<C.length,evalLit A (C.getD p 0)≠evalLit A (C.getD q 0) := by
  simp only [nae,List.exists_mem_iff_getElem]
  constructor <;> rintro ⟨p,hp,q,hq,h⟩ <;> exact ⟨p,hp,q,hq,by
    simpa only [List.getD_eq_getElem _ 0 hp,List.getD_eq_getElem _ 0 hq] using h⟩

theorem good_indices (A : Word) (F : Formula) :
    good A F ↔ ∀ c<F.length, nae A (F.getD c []) := by
  constructor
  · intro h c hc
    exact h _ (by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc)
  · intro h C hC
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hC
    have hh := h i hi
    rwa [List.getD_eq_getElem _ _ hi,he] at hh

theorem nae_ren (A : Word) (g : ℕ→ℕ) (C : Clause) :
    nae A (C.map (rename g)) ↔ nae (A∘g) C := by
  simp only [nae,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,he⟩
    exact ⟨p,hp,q,hq,by simpa only [eval_rename] using he⟩
  · rintro ⟨p,hp,q,hq,he⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,by simpa only [eval_rename] using he⟩

theorem good_ren (A : Word) (g : ℕ→ℕ) (F : Formula) :
    good A (renF g F) ↔ good (A∘g) F := by
  simp only [good,renF]
  constructor
  · intro h C hC
    exact (nae_ren A g C).mp (h _ (List.mem_map_of_mem hC))
  · intro h C hC
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
    exact (nae_ren A g B).mpr (h _ hB)

def used (F : Formula) : Finset ℕ := (F.flatten.map (· / 2)).toFinset
def clean (v : ℕ) (C : Clause) : Prop := ∀ l∈C,l/2≠v
def cleanF (v : ℕ) (F : Formula) : Prop := ∀ C∈F,clean v C

theorem mem_used {F : Formula} {v : ℕ} :
    v∈used F ↔ ∃ C∈F,∃ l∈C,l/2=v := by simp [used,List.mem_flatten]

theorem used_append (F G : Formula) : used (F++G)=used F∪used G := by
  ext v
  simp only [mem_used,mem_union,List.mem_append]
  constructor
  · rintro ⟨C,hC,l,hl,he⟩
    exact hC.elim (fun h => Or.inl ⟨C,h,l,hl,he⟩) (fun h => Or.inr ⟨C,h,l,hl,he⟩)
  · rintro (⟨C,hC,l,hl,he⟩|⟨C,hC,l,hl,he⟩)
    · exact ⟨C,Or.inl hC,l,hl,he⟩
    · exact ⟨C,Or.inr hC,l,hl,he⟩

theorem no_used {F : Formula} {v : ℕ} : cleanF v F ↔ v∉used F := by
  unfold cleanF clean
  rw [mem_used]
  push Not
  rfl

theorem eval_update {A : Word} {v l : ℕ} (b : Bool) (h : l/2≠v) :
    evalLit (Function.update A v b) l=evalLit A l := by
  unfold evalLit
  rw [Function.update_of_ne h]

theorem nae_update {v : ℕ} {C : Clause} {A : Word} (h : clean v C) (b : Bool) :
    nae (Function.update A v b) C ↔ nae A C := by
  constructor <;> rintro ⟨p,hp,q,hq,he⟩ <;> exact ⟨p,hp,q,hq,by
    simpa only [eval_update b (h p hp),eval_update b (h q hq)] using he⟩

theorem good_update {v : ℕ} {F : Formula} {A : Word} (h : cleanF v F) (b : Bool) :
    good (Function.update A v b) F ↔ good A F := by
  constructor <;> intro hh C hC
  · exact (nae_update (h C hC) b).mp (hh C hC)
  · exact (nae_update (h C hC) b).mpr (hh C hC)

theorem nae_insert {A : Word} (B C : Clause) (l : ℕ) :
    nae A (B++l::C) ↔ ∃ p∈B++C,evalLit A p≠evalLit A l := by
  constructor
  · intro h
    by_contra h'
    have he (p : ℕ) (hp : p∈B++l::C) : evalLit A p=evalLit A l := by
      rcases List.mem_append.mp hp with e|e
      · exact not_ne_iff.mp (fun hd => h' ⟨p,List.mem_append.mpr (Or.inl e),hd⟩)
      · rcases List.mem_cons.mp e with rfl|e
        · rfl
        · exact not_ne_iff.mp (fun hd => h' ⟨p,List.mem_append.mpr (Or.inr e),hd⟩)
    obtain ⟨p,hp,q,hq,hn⟩ := h
    exact hn ((he p hp).trans (he q hq).symm)
  · rintro ⟨p,hp,he⟩
    have hp' : p∈B++l::C := by
      rcases List.mem_append.mp hp with e|e
      · exact List.mem_append.mpr (Or.inl e)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem l e))
    exact ⟨p,hp',l,List.mem_append.mpr (Or.inr (by simp)),he⟩

theorem nae_cross {A : Word} {B C : Clause} (hB : B≠[]) (hC : C≠[]) :
    nae A (B++C) ↔ ∃ p∈B,∃ q∈C,evalLit A p≠evalLit A q := by
  constructor
  · intro h
    by_contra hn
    have hc (p : ℕ) (hp : p∈B) (q : ℕ) (hq : q∈C) : evalLit A p=evalLit A q :=
      not_ne_iff.mp (fun hn' => hn ⟨p,hp,q,hq,hn'⟩)
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hB
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hC
    have all (v : ℕ) (hv : v∈B++C) : evalLit A v=evalLit A p := by
      rcases List.mem_append.mp hv with e|e
      · exact (hc v e q hq).trans (hc p hp q hq).symm
      · exact (hc p hp v e).symm
    obtain ⟨u,hu,v,hv,he⟩ := h
    exact he ((all u hu).trans (all v hv).symm)
  · rintro ⟨p,hp,q,hq,he⟩
    exact ⟨p,List.mem_append.mpr (Or.inl hp),q,List.mem_append.mpr (Or.inr hq),he⟩

structure Layout where
  pre : Formula
  between : Formula
  post : Formula
  left0 : Clause
  left1 : Clause
  right0 : Clause
  right1 : Clause

def Layout.context (D : Layout) := D.pre++(D.between++D.post)
def Layout.left (D : Layout) := D.left0++D.left1
def Layout.right (D : Layout) := D.right0++D.right1
def Layout.full (D : Layout) (a b : ℕ) : Formula :=
  D.pre ++ ((D.left0++a::D.left1) :: (D.between ++ ((D.right0++b::D.right1)::D.post)))
def Layout.out (D : Layout) (same : Bool) : Formula :=
  D.pre ++ (D.between ++ (D.post ++ [D.left++D.right.map (spin same)]))
def Layout.clean (D : Layout) (v : ℕ) :=
  cleanF v D.context ∧ PEqualNP.Outside.L_lib_26108_aux.clean v D.left ∧
    PEqualNP.Outside.L_lib_26108_aux.clean v D.right

theorem good_full (D : Layout) (a b : ℕ) (A : Word) :
    good A (D.full a b) ↔ good A D.context ∧ nae A (D.left0++a::D.left1) ∧
      nae A (D.right0++b::D.right1) := by
  have hApp (X Y : Formula) : good A (X++Y) ↔ good A X ∧ good A Y := by
    simp [good,List.mem_append,or_imp,forall_and]
  have hCons (C : Clause) (X : Formula) : good A (C::X) ↔ nae A C ∧ good A X := by
    simp [good,List.mem_cons,or_imp,forall_and]
  simp only [Layout.full,Layout.context,hApp,hCons]
  tauto

theorem good_out (D : Layout) (b : Bool) (A : Word) :
    good A (D.out b) ↔ good A D.context ∧ nae A (D.left++D.right.map (spin b)) := by
  have hApp (X Y : Formula) : good A (X++Y) ↔ good A X ∧ good A Y := by
    simp [good,List.mem_append,or_imp,forall_and]
  have hSing (C : Clause) : good A [C] ↔ nae A C := by simp [good]
  simp only [Layout.out,Layout.context,hApp,hSing]
  tauto

theorem resolved_pair (D : Layout) (A : Word) (a b v : ℕ) (ha : a/2=v) (hb : b/2=v)
    (h : D.clean v) (hl : D.left≠[]) (hr : D.right≠[]) :
    nae A (D.left++D.right.map (spin (a%2==b%2))) ↔ ∃ t : Bool,
      nae (Function.update A v t) (D.left0++a::D.left1) ∧
      nae (Function.update A v t) (D.right0++b::D.right1) := by
  have hs : D.right.map (spin (a%2==b%2))≠[] := by simpa using hr
  rw [nae_cross hl hs]
  have logic (p q : Bool) :
      p≠(q != (a%2==b%2)) ↔ ∃ t : Bool, p≠(t != (a%2==1)) ∧ q≠(t != (b%2==1)) := by
    have aa : a%2=0 ∨ a%2=1 := by omega
    have bb : b%2=0 ∨ b%2=1 := by omega
    rcases aa with aa|aa <;> rcases bb with bb|bb <;> cases p <;> cases q <;> simp [aa,bb] <;> decide
  have ht (t : Bool) : nae (Function.update A v t) (D.left0++a::D.left1) ↔
      ∃ p∈D.left,evalLit A p≠(t != (a%2==1)) := by
    rw [nae_insert]
    suffices e : evalLit (Function.update A v t) a=(t != (a%2==1)) by
      simp only [e]; exact exists_congr (fun p => and_congr_right (fun hp => by
        have hw := eval_update (A:=A) t (h.2.1 p hp)
        rw [hw]))
    unfold evalLit
    rw [ha,Function.update_self]
  have hu (t : Bool) : nae (Function.update A v t) (D.right0++b::D.right1) ↔
      ∃ q∈D.right,evalLit A q≠(t != (b%2==1)) := by
    rw [nae_insert]
    suffices e : evalLit (Function.update A v t) b=(t != (b%2==1)) by
      simp only [e]; exact exists_congr (fun q => and_congr_right (fun hq => by
        have hw := eval_update (A:=A) t (h.2.2 q hq)
        rw [hw]))
    unfold evalLit
    rw [hb,Function.update_self]
  constructor
  · rintro ⟨p,hp,q,hq,he⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rw [eval_spin] at he
    obtain ⟨t,ha,hb⟩ := (logic _ _).mp he
    exact ⟨t,(ht t).mpr ⟨p,hp,ha⟩,(hu t).mpr ⟨r,hr,hb⟩⟩
  · rintro ⟨t,ha,hb⟩
    obtain ⟨p,hp,ha⟩ := (ht t).mp ha
    obtain ⟨q,hq,hb⟩ := (hu t).mp hb
    exact ⟨p,hp,_,List.mem_map_of_mem hq,by rw [eval_spin]; exact (logic _ _).mpr ⟨t,ha,hb⟩⟩

theorem same_sat (D : Layout) (a b v : ℕ) (ha : a/2=v) (hb : b/2=v)
    (h : D.clean v) (hl : D.left≠[]) (hr : D.right≠[]) :
    sat (D.full a b) ↔ sat (D.out (a%2==b%2)) := by
  constructor
  · rintro ⟨A,hA⟩
    have he : Function.update A v (A v)=A := by
      funext w
      by_cases hw : w=v
      · subst w; simp
      · exact Function.update_of_ne hw ..
    obtain ⟨hC,hL,hR⟩ := (good_full D a b A).mp hA
    have hL' := (resolved_pair D A a b v ha hb h hl hr).mpr ⟨A v,by rwa [he],by rwa [he]⟩
    exact ⟨A,(good_out D _ A).mpr ⟨hC,hL'⟩⟩
  · rintro ⟨A,hA⟩
    obtain ⟨hC,hD⟩ := (good_out D _ A).mp hA
    obtain ⟨t,hL,hR⟩ := (resolved_pair D A a b v ha hb h hl hr).mp hD
    exact ⟨_,(good_full D a b _).mpr ⟨(good_update h.1 t).mpr hC,hL,hR⟩⟩

theorem sat_distinct (D : Layout) (a b : ℕ) (hne : a/2≠b/2)
    (ha : D.clean (a/2)) (hb : D.clean (b/2)) (hl : D.left≠[]) (hr : D.right≠[])
    (hs : sat D.context) : sat (D.full a b) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hl
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hr
  let aV := (!(evalLit A p)) != (a%2==1)
  let bV := (!(evalLit A q)) != (b%2==1)
  let B := Function.update (Function.update A (a/2) aV) (b/2) bV
  have differ (x : Bool) : x≠ !x := by cases x <;> decide
  have cancel (x y : Bool) : ((x != y) != y)=x := by cases x <;> cases y <;> decide
  have hP := (eval_update (A:=Function.update A _ aV) bV (hb.2.1 p hp)).trans
    (eval_update (A:=A) aV (ha.2.1 p hp))
  have hQ := (eval_update (A:=Function.update A _ aV) bV (hb.2.2 q hq)).trans
    (eval_update (A:=A) aV (ha.2.2 q hq))
  have hL : evalLit B a= !(evalLit A p) := by
    change evalLit (Function.update (Function.update A (a/2) aV) (b/2) bV) a = _
    rw [eval_update _ hne]
    unfold evalLit at *
    rw [Function.update_self]
    exact cancel _ _
  have hR : evalLit B b= !(evalLit A q) := by
    unfold B evalLit
    rw [Function.update_self]
    exact cancel _ _
  refine ⟨B,(good_full D a b B).mpr ⟨(good_update hb.1 bV).mpr ((good_update ha.1 aV).mpr hA),?_,?_⟩⟩
  · exact (nae_insert ..).mpr ⟨p,hp,by rw [hP,hL]; exact differ _⟩
  · exact (nae_insert ..).mpr ⟨q,hq,by rw [hQ,hR]; exact differ _⟩



theorem split_map {α β : Type} (f : α→β) (L : List α) (A B : List β)
    (h : L.map f=A++B) :
    ∃ P Q, L=P++Q ∧ P.map f=A ∧ Q.map f=B := by
  induction A generalizing L with
  | nil => exact ⟨[],L,rfl,rfl,by simpa using h⟩
  | cons a A ih =>
    cases L with
    | nil => simp at h
    | cons x L =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at h
      obtain ⟨P,Q,he,hP,hQ⟩ := ih L h.2
      exact ⟨x::P,Q,by simp [he],by simp [h.1,hP],hQ⟩

theorem split_map_cons {α β : Type} (f : α→β) (L : List α) (A : β) (B : List β)
    (h : L.map f=A::B) : ∃ a Q,L=a::Q ∧ f a=A ∧ Q.map f=B := by
  cases L with
  | nil => simp at h
  | cons x L =>
    simp only [List.map_cons,List.cons.injEq] at h
    exact ⟨x,L,rfl,h.1,h.2⟩

theorem split_at {α : Type} (L : List α) (d : α) {i : ℕ} (hi : i<L.length) :
    ∃ A B,A.length=i ∧ L=A++L.getD i d::B := by
  refine ⟨L.take i,L.drop (i+1),List.length_take_of_le hi.le,?_⟩
  rw [List.getD_eq_getElem _ _ hi,←List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem erase_pivot {α : Type} (A B : List α) (a : α) :
    (A++a::B).eraseIdx A.length=A++B := by
  rw [List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
  rfl

theorem getD_pivot {α : Type} (A B : List α) (a d : α) :
    (A++a::B).getD A.length d=a := by
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem double_split (Cl : Formula) {i j : ℕ} (hij : i<j) (hj : j<Cl.length) :
    ∃ P Q S : Formula, P.length=i ∧ (P++(Cl.getD i []::Q)).length=j ∧
      Cl=P++(Cl.getD i []::(Q++(Cl.getD j []::S))) ∧
      ((Cl.eraseIdx j).eraseIdx i)=P++(Q++S) := by
  obtain ⟨A,S,hA,hE⟩ := split_at Cl [] hj
  obtain ⟨P,Q,hP,hF⟩ := split_at A [] (show i<A.length by rwa [hA])
  have hI : A.getD i []=Cl.getD i [] := by
    conv_rhs => rw [hE]
    rw [List.getD_append _ _ _ _ (show i<A.length by rwa [hA])]
  rw [hI] at hF
  refine ⟨P,Q,S,hP,by rw [←hF,hA],?_,?_⟩
  · calc
      Cl = A ++ Cl.getD j [] :: S := hE
      _ = _ := by rw [hF,List.append_assoc,List.cons_append]
  · rw [←hP,←hA,hE,erase_pivot,hF,List.append_assoc,List.cons_append,erase_pivot]

theorem split_occ (C : Clause) (x a : ℕ) (ha : a<2)
    (h1 : C.count (2*x+a)=1) (h0 : C.count (2*x+(1-a))=0) :
    ∃ A B : Clause, C=A++(2*x+a)::B ∧ C.filter (fun l => l/2≠x)=A++B ∧ clean x (A++B) := by
  have hM : 2*x+a∈C := List.count_pos_iff.mp (by omega)
  obtain ⟨A,B,hE⟩ := List.append_of_mem hM
  have hClean : clean x (A++B) := by
    intro l hl he
    have hCode : l=2*x+a ∨ l=2*x+(1-a) := by omega
    rcases hCode with rfl|rfl
    · have hP := List.count_pos_iff.mpr hl
      rw [hE] at h1
      simp only [List.count_append,List.count_cons_self] at h1 hP
      omega
    · have hN := List.not_mem_of_count_eq_zero h0
      apply hN
      rw [hE]
      rcases List.mem_append.mp hl with hp|hp
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hp))
  refine ⟨A,B,hE,?_,hClean⟩
  rw [hE,List.filter_append,List.filter_cons]
  have hx : (2*x+a)/2=x := by omega
  simp only [hx,ne_eq,not_true_eq_false,decide_false,ite_false]
  exact congrArg₂ List.append
    (List.filter_eq_self.mpr (fun l hl => by simp [hClean l (List.mem_append.mpr (Or.inl hl))]))
    (List.filter_eq_self.mpr (fun l hl => by simp [hClean l (List.mem_append.mpr (Or.inr hl))]))

theorem split_context_index (P Q S : Formula) (a b : Clause) {C : Clause}
    (h : C∈P++(Q++S)) :
    ∃ c<(P++(a::(Q++(b::S)))).length,
      c≠P.length ∧ c≠(P++a::Q).length ∧ (P++(a::(Q++(b::S)))).getD c []=C := by
  simp only [List.mem_append] at h
  rcases h with h|h|h
  · obtain ⟨c,hc,he⟩ := List.mem_iff_getElem.mp h
    refine ⟨c,by simp; omega,by omega,by simp; omega,?_⟩
    rw [List.getD_append _ _ _ _ hc,List.getD_eq_getElem _ _ hc,he]
  · obtain ⟨c,hc,he⟩ := List.mem_iff_getElem.mp h
    refine ⟨P.length+1+c,by simp; omega,by omega,by simp; omega,?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega),show P.length+1+c-P.length=c+1 by omega]
    change (Q++b::S).getD c []=C
    rw [List.getD_append _ _ _ _ hc,List.getD_eq_getElem _ _ hc,he]
  · obtain ⟨c,hc,he⟩ := List.mem_iff_getElem.mp h
    refine ⟨P.length+1+(Q.length+1+c),by simp; omega,by omega,by simp; omega,?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega),
      show P.length+1+(Q.length+1+c)-P.length=(Q.length+1+c)+1 by omega]
    change (Q++b::S).getD (Q.length+1+c) []=C
    rw [List.getD_append_right _ _ _ _ (by omega),show Q.length+1+c-Q.length=c+1 by omega]
    change S.getD c []=C
    rw [List.getD_eq_getElem _ _ hc,he]

def Layout.mapped (D : Layout) (g : ℕ→ℕ) : Layout :=
  ⟨renF g D.pre,renF g D.between,renF g D.post,D.left0.map (rename g),D.left1.map (rename g),
    D.right0.map (rename g),D.right1.map (rename g)⟩

theorem ren_full (D : Layout) (g : ℕ→ℕ) (a b : ℕ) :
    renF g (D.full a b)=(D.mapped g).full (rename g a) (rename g b) := by
  simp [renF,Layout.full,Layout.mapped]

theorem ren_out (D : Layout) (g : ℕ→ℕ) (b : Bool) :
    renF g (D.out b)=(D.mapped g).out b := by
  simp only [renF,Layout.out,Layout.mapped,List.map_append,List.map_cons,List.map_nil,
    Layout.left,Layout.right,List.map_map]
  have he : rename g ∘ spin b=spin b ∘ rename g := by
    funext l; exact (spin_ren b g l).symm
  rw [he]

theorem lift_full (D : Layout) (g : ℕ→ℕ) (a b : ℕ) (C : Formula)
    (h : renF g C=D.full a b) :
    ∃ E : Layout, ∃ r s : ℕ, C=E.full r s ∧ E.mapped g=D ∧ rename g r=a ∧ rename g s=b := by
  unfold renF Layout.full at h
  obtain ⟨P,C',hC,hP,hC'⟩ := split_map (List.map (rename g)) C _ _ h
  obtain ⟨L,C'',hLC,hL,hC''⟩ := split_map_cons _ C' _ _ hC'
  obtain ⟨Q,C''',hC_2,hQ,hC_3⟩ := split_map _ C'' _ _ hC''
  obtain ⟨R,S,hC_4,hR,hS⟩ := split_map_cons _ C''' _ _ hC_3
  obtain ⟨L0,L1',hLL,hL0,hL1'⟩ := split_map (rename g) L _ _ hL
  obtain ⟨r,L1,hL1R,hr,hL1⟩ := split_map_cons _ L1' _ _ hL1'
  obtain ⟨R0,R1',hRR,hR0,hR1'⟩ := split_map (rename g) R _ _ hR
  obtain ⟨s,R1,hR1R,hs,hR1⟩ := split_map_cons _ R1' _ _ hR1'
  let E : Layout := ⟨P,Q,S,L0,L1,R0,R1⟩
  refine ⟨E,r,s,by simp [E,Layout.full,hC,hLC,hC_2,hC_4,hLL,hL1R,hRR,hR1R],?_,hr,hs⟩
  cases D
  simp_all [E,Layout.mapped,renF]

theorem map_spin_spin (b : Bool) (L : Clause) : (L.map (spin b)).map (spin b)=L := by
  rw [List.map_map]
  have he : spin b ∘ spin b = id := funext (spin_inv b)
  rw [he,List.map_id]

theorem lift_out (D : Layout) (g : ℕ→ℕ) (b : Bool) (C : Formula) (h : renF g C=D.out b) :
    ∃ E : Layout, C=E.out b ∧ E.mapped g=D := by
  unfold renF Layout.out at h
  obtain ⟨P,C',hC,hP,hC'⟩ := split_map (List.map (rename g)) C _ _ h
  obtain ⟨Q,C'',hC_1,hQ,hC_2⟩ := split_map _ C' _ _ hC'
  obtain ⟨S,C''',hC_3,hS,hC_4⟩ := split_map _ C'' _ _ hC_2
  obtain ⟨R,T,hC_5,hR,hT⟩ := split_map_cons _ C''' _ _ hC_4
  have hE : T=[] := List.map_eq_nil_iff.mp hT
  have hR' : R.map (rename g)=(D.left0++D.left1)++(D.right0++D.right1).map (spin b) := hR
  obtain ⟨L,R',hRR,hL,hR'⟩ := split_map (rename g) R _ _ hR'
  obtain ⟨L0,L1,hLL,hL0,hL1⟩ := split_map (rename g) L _ _ hL
  have hRR' : (R'.map (spin b)).map (rename g)=D.right0++D.right1 := by
    have he : rename g ∘ spin b=spin b ∘ rename g := by
      funext l; exact (spin_ren b g l).symm
    rw [List.map_map,he,←List.map_map,hR',map_spin_spin]
  obtain ⟨R0,R1,hR'',hR0,hR1⟩ := split_map (rename g) (R'.map (spin b)) _ _ hRR'
  let E : Layout := ⟨P,Q,S,L0,L1,R0,R1⟩
  refine ⟨E,?_,?_⟩
  · change C=P++(Q++(S++[L0++L1++(R0++R1).map (spin b)]))
    rw [←hR'',map_spin_spin,←hLL,←hRR,hC,hC_1,hC_3,hC_5,hE]
  · cases D
    simp_all [E,Layout.mapped,renF]

theorem clean_preimage (D E : Layout) (g : ℕ→ℕ) {x y : ℕ}
    (h : E.mapped g=D) (he : g y=x) (hc : D.clean x) :
    E.clean y := by
  rw [←h] at hc
  have hh (U : Clause) (hU : clean x (U.map (rename g))) : clean y U := by
    intro l hl hL
    apply hU (rename g l) (List.mem_map_of_mem hl)
    rw [rename_var,hL,he]
  refine ⟨?_,hh _ (by simpa [Layout.mapped,Layout.left] using hc.2.1),
    hh _ (by simpa [Layout.mapped,Layout.right] using hc.2.2)⟩
  intro U hU
  have hEq : (E.mapped g).context=renF g E.context := by simp [Layout.mapped,Layout.context,renF]
  have hMain : cleanF x (E.mapped g).context := hc.1
  rw [hEq] at hMain
  exact hh _ (hMain (U.map (rename g)) (List.mem_map_of_mem hU))

theorem mapped_left (E : Layout) (g : ℕ→ℕ) : (E.mapped g).left=E.left.map (rename g) := by
  simp [Layout.mapped,Layout.left]
theorem mapped_right (E : Layout) (g : ℕ→ℕ) : (E.mapped g).right=E.right.map (rename g) := by
  simp [Layout.mapped,Layout.right]
theorem mapped_context (E : Layout) (g : ℕ→ℕ) : (E.mapped g).context=renF g E.context := by
  simp [Layout.mapped,Layout.context,renF]


def Sq (F : Formula) : Prop :=
  (∀ c<F.length, ∀ p<(F.getD c []).length,(F.getD c []).getD p 0/2<F.length) ∧
  (∀ v<F.length, ∃ c<F.length, ∃ p<(F.getD c []).length,(F.getD c []).getD p 0/2=v)

theorem sq_used (F : Formula) : Sq F ↔ used F=range F.length := by
  have hI (v : ℕ) : v∈used F ↔ ∃ c<F.length,∃ p<(F.getD c []).length,(F.getD c []).getD p 0/2=v := by
    rw [mem_used]
    constructor
    · rintro ⟨C,hC,l,hl,he⟩
      obtain ⟨c,hc,hCe⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨p,hp,hLe⟩ := List.mem_iff_getElem.mp hl
      have heC : F.getD c []=C := by rwa [List.getD_eq_getElem _ _ hc]
      exact ⟨c,hc,p,by rwa [heC],by rw [heC,List.getD_eq_getElem _ _ hp,hLe,he]⟩
    · rintro ⟨c,hc,p,hp,he⟩
      refine ⟨F.getD c [],by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc,
        _,by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp,he⟩
  constructor
  · rintro ⟨hVal,hAll⟩
    ext v
    rw [hI,mem_range]
    exact ⟨fun ⟨c,hc,p,hp,hEq⟩ => hEq ▸ hVal c hc p hp, hAll v⟩
  · intro h
    refine ⟨fun c hc p hp => ?_,fun v hv => (hI v).mp (h.symm ▸ mem_range.mpr hv)⟩
    have hh := (hI _).mpr ⟨c,hc,p,hp,rfl⟩
    rw [h] at hh
    exact mem_range.mp hh

theorem full_support (D : Layout) (a b v : ℕ) (ha : a/2=v) (hb : b/2=v) (same : Bool) :
    used (D.full a b) = insert v (used (D.out same)) := by
  ext w
  have hef : w∈used (D.full a b) ↔ w∈used D.context ∨ w=v ∨
      (∃ l∈D.left,l/2=w) ∨ ∃ l∈D.right,l/2=w := by
    simp only [mem_used,Layout.full,Layout.context,Layout.left,Layout.right,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨C,hC,l,hl,he⟩
      rcases hC with hC|hC
      · exact Or.inl ⟨C,Or.inl hC,l,hl,he⟩
      · rcases hC with rfl|hC
        · rcases List.mem_append.mp hl with hh|hh
          · exact Or.inr (Or.inr (Or.inl ⟨l,Or.inl hh,he⟩))
          · rcases List.mem_cons.mp hh with rfl|hh
            · exact Or.inr (Or.inl (he.symm.trans ha))
            · exact Or.inr (Or.inr (Or.inl ⟨l,Or.inr hh,he⟩))
        · rcases hC with hC|rfl|hC
          · exact Or.inl ⟨C,Or.inr (Or.inl hC),l,hl,he⟩
          · rcases List.mem_append.mp hl with hh|hh
            · exact Or.inr (Or.inr (Or.inr ⟨l,Or.inl hh,he⟩))
            · rcases List.mem_cons.mp hh with rfl|hh
              · exact Or.inr (Or.inl (he.symm.trans hb))
              · exact Or.inr (Or.inr (Or.inr ⟨l,Or.inr hh,he⟩))
          · exact Or.inl ⟨C,Or.inr (Or.inr hC),l,hl,he⟩
    · rintro (⟨C,hC,l,hl,he⟩|rfl|⟨l,hl,he⟩|⟨l,hl,he⟩)
      · exact ⟨C,by rcases hC with hC|hC|hC <;> tauto,l,hl,he⟩
      · exact ⟨_,Or.inr (Or.inl rfl),a,List.mem_append.mpr (Or.inr (by simp)),ha⟩
      · exact ⟨_,Or.inr (Or.inl rfl),l,List.mem_append.mpr (hl.imp_right (List.mem_cons_of_mem _)),he⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),l,
          List.mem_append.mpr (hl.imp_right (List.mem_cons_of_mem _)),he⟩
  have heo : w∈used (D.out same) ↔ w∈used D.context ∨
      (∃ l∈D.left,l/2=w) ∨ ∃ l∈D.right,l/2=w := by
    simp only [mem_used,Layout.out,Layout.context,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨C,hC,l,hl,he⟩
      rcases hC with hC|hC|hC|rfl
      · exact Or.inl ⟨C,Or.inl hC,l,hl,he⟩
      · exact Or.inl ⟨C,Or.inr (Or.inl hC),l,hl,he⟩
      · exact Or.inl ⟨C,Or.inr (Or.inr hC),l,hl,he⟩
      · rcases List.mem_append.mp hl with hh|hh
        · exact Or.inr (Or.inl ⟨l,hh,he⟩)
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
          exact Or.inr (Or.inr ⟨p,hp,by rwa [spin_var] at he⟩)
    · rintro (⟨C,hC,l,hl,he⟩|⟨l,hl,he⟩|⟨l,hl,he⟩)
      · exact ⟨C,hC.imp_right (fun h => h.imp_right Or.inl),l,hl,he⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),l,List.mem_append.mpr (Or.inl hl),he⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),spin same l,
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem hl)),by rwa [spin_var]⟩
  rw [mem_insert,hef,heo]
  exact or_left_comm

theorem out_clean (D : Layout) (b : Bool) (v : ℕ) (h : D.clean v) : v∉used (D.out b) := by
  apply no_used.mp
  intro C hC l hl
  simp only [Layout.out,List.mem_append,List.mem_singleton] at hC
  rcases hC with hC|hC|hC|rfl
  · exact h.1 C (List.mem_append.mpr (Or.inl hC)) l hl
  · exact h.1 C (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hC)))) l hl
  · exact h.1 C (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hC)))) l hl
  · rcases List.mem_append.mp hl with hl|hl
    · exact h.2.1 l hl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      rw [spin_var]
      exact h.2.2 p hp

theorem counts (D : Layout) (a b v : ℕ) (ha : a/2=v) (hb : b/2=v)
    (hc : D.clean v) (p : Bool) :
    (used (D.full a b)).card=(used (D.out p)).card+1 ∧
    (D.full a b).length=(D.out p).length+1 := by
  refine ⟨?_,by simp [Layout.full,Layout.out]; omega⟩
  rw [full_support D a b v ha hb p,card_insert_of_notMem (out_clean D p v hc)]

theorem ren_equiv {F : Formula} (g h : ℕ→ℕ)
    (he : ∀ i∈used F,h (g i)=i) :
    renF h (renF g F)=F := by
  unfold renF
  rw [List.map_map]
  calc
    _ = F.map id := by
      apply List.map_congr_left
      intro C hC
      simp only [Function.comp_apply,List.map_map]
      calc
        _ = C.map id := by
          apply List.map_congr_left
          intro l hl
          have hL := he (l/2) (mem_used.mpr ⟨C,hC,l,hl,rfl⟩)
          change 2*h (rename g l/2)+rename g l%2=l
          rw [rename_var,rename_sign,hL]
          omega
        _ = C := List.map_id C
    _ = _ := List.map_id F

theorem ren_injective_support {F : Formula} {g : ℕ→ℕ} :
    used (renF g F)=(used F).image g := by
  ext v
  rw [mem_used,mem_image]
  constructor
  · rintro ⟨C,hC,l,hl,he⟩
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hC
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact ⟨p/2,mem_used.mpr ⟨R,hR,p,hp,rfl⟩,by rwa [rename_var] at he⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨C,hC,l,hl,he⟩ := mem_used.mp hi
    exact ⟨C.map (rename g),List.mem_map_of_mem hC,rename g l,List.mem_map_of_mem hl,by rw [rename_var,he]⟩

def Cut (C F : Formula) (g : ℕ→ℕ) : Prop :=
  C.length=F.length ∧ ∀ c<C.length,(C.getD c []).map (rename g)=F.getD c []

theorem cut_iff (C F : Formula) (g : ℕ→ℕ) : Cut C F g ↔ renF g C=F := by
  constructor
  · rintro ⟨hL,hI⟩
    apply List.ext_getElem
    · simpa [renF] using hL
    · intro c hc hf
      have he : c<C.length := by simpa [renF] using hc
      have hh := hI c he
      rw [List.getD_eq_getElem _ _ he,List.getD_eq_getElem _ _ hf] at hh
      have hk : c<(C.map (List.map (rename g))).length := by simpa using he
      have hJ := List.getElem_map (List.map (rename g)) (l:=C) (h:=hk)
      exact hJ.trans hh
  · intro hh
    have hL : C.length=F.length := by simpa [renF] using congrArg List.length hh
    refine ⟨hL,fun c hc => ?_⟩
    have hd : c<F.length := hL ▸ hc
    have he : c<(C.map (List.map (rename g))).length := by simpa only [List.length_map] using hc
    have hE := congrArg (fun X : Formula => X.getD c []) hh
    change (C.map (List.map (rename g))).getD c []=F.getD c [] at hE
    rw [List.getD_eq_getElem _ _ he,List.getD_eq_getElem _ _ hd,List.getElem_map,
      ←List.getD_eq_getElem _ _ hc,←List.getD_eq_getElem _ _ hd] at hE
    exact hE

theorem mass_pack (C F : Formula) (g : ℕ→ℕ) (hCard : (used C).card=C.length)
    (hC : ¬sat C) (hF : renF g C=F) :
    ∃ Cp f, Cut Cp F f ∧ Sq Cp ∧ ¬sat Cp := by
  classical
  let V := used C
  let m := C.length
  let e : (↑V : Type) ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using hCard)
  let r (i : ℕ) : ℕ := if h : i∈V then (e ⟨i,h⟩).val else 0
  let s (i : ℕ) : ℕ := if h : i < m then (e.symm ⟨i,h⟩).val else 0
  have rf (i : ℕ) (hi : i∈V) : r i < m := by simp [r,hi]
  have sr (i : ℕ) (hi : i∈V) : s (r i)=i := by
    unfold s r
    rw [dif_pos hi,dif_pos (e ⟨i,hi⟩).isLt]
    simp
  have rs (i : ℕ) (hi : i < m) : s i∈V ∧ r (s i)=i := by
    unfold s r
    rw [dif_pos hi,dif_pos (e.symm ⟨i,hi⟩).property]
    exact ⟨(e.symm ⟨i,hi⟩).property,by simp⟩
  let D := renF r C
  have hD : renF s D=C := ren_equiv r s sr
  refine ⟨D,g∘s,(cut_iff ..).mpr ?_,(sq_used _).mpr ?_,?_⟩
  · have h : renF g (renF s D)=renF (g∘s) D := by
      simp only [renF,List.map_map]
      apply List.map_congr_left
      intro L _
      simp only [Function.comp_apply,List.map_map]
      apply List.map_congr_left
      intro l _
      change rename g (rename s l)=rename (g∘s) l
      have hv := rename_var s l
      have hz := rename_sign s l
      change 2*g (rename s l/2)+rename s l%2=2*g (s (l/2))+l%2
      rw [hv,hz]
    rw [←h,hD,hF]
  · change used (renF r C)=range D.length
    rw [ren_injective_support,show D.length=m by simp [D,renF,m]]
    ext v
    rw [mem_image,mem_range]
    exact ⟨fun ⟨u,hu,he⟩ => he ▸ rf u hu,
      fun hv => ⟨s v,(rs v hv).1,(rs v hv).2⟩⟩
  · rintro ⟨A,hA⟩
    apply hC
    exact ⟨A∘r,(good_ren A r C).mp hA⟩


def CutBad (F : Formula) := ∃ C g,Cut C F g ∧ Sq C ∧ ¬sat C

theorem cut_to_out (D : Layout) (x a b : ℕ) (ha : a<2) (hb : b<2)
    (hC : D.clean x) (hL : D.left≠[]) (hR : D.right≠[]) (hSat : sat D.context)
    (hs : CutBad (D.full (2*x+a) (2*x+b))) : CutBad (D.out (a==b)) := by
  obtain ⟨C,g,hG,hSq,hBad⟩ := hs
  obtain ⟨E,r,s,he,hm,hr,ht⟩ := lift_full D g _ _ C ((cut_iff ..).mp hG)
  have hXr : g (r/2)=x := by
    have h := congrArg (fun l : ℕ => l/2) hr
    rw [rename_var] at h
    omega
  have hXs : g (s/2)=x := by
    have h := congrArg (fun l : ℕ => l/2) ht
    rw [rename_var] at h
    omega
  have hAr : r%2=a := by
    have h := congrArg (fun l : ℕ => l%2) hr
    rw [rename_sign] at h
    omega
  have hBs : s%2=b := by
    have h := congrArg (fun l : ℕ => l%2) ht
    rw [rename_sign] at h
    omega
  have hCleanr := clean_preimage D E g hm hXr hC
  have hCleans := clean_preimage D E g hm hXs hC
  have hLe : E.left≠[] := fun h => hL (by rw [←hm,mapped_left,h]; rfl)
  have hRi : E.right≠[] := fun h => hR (by rw [←hm,mapped_right,h]; rfl)
  have hSatE : sat E.context := by
    obtain ⟨A,hA⟩ := hSat
    rw [←hm,mapped_context] at hA
    exact ⟨A∘g,(good_ren A g E.context).mp hA⟩
  have hEq : r/2=s/2 := by
    by_contra hne
    apply hBad
    rw [he]
    exact sat_distinct E r s hne hCleanr hCleans hLe hRi hSatE
  have hCard := counts E r s (r/2) rfl hEq.symm hCleanr (a==b)
  have hCE := congrArg Finset.card ((sq_used C).mp hSq)
  rw [card_range,he,hCard.1,hCard.2] at hCE
  have hOut : ¬sat (E.out (a==b)) := by
    rw [he] at hBad
    have hh := same_sat E r s (r/2) rfl hEq.symm hCleanr hLe hRi
    rw [hAr,hBs] at hh
    exact fun hh' => hBad (hh.mpr hh')
  refine mass_pack (E.out (a==b)) _ g (by omega) hOut ?_
  rw [ren_out,hm]

theorem cut_from_out (D : Layout) (x a b : ℕ) (ha : a<2) (hb : b<2)
    (hL : D.left≠[]) (hR : D.right≠[]) (hs : CutBad (D.out (a==b))) :
    CutBad (D.full (2*x+a) (2*x+b)) := by
  obtain ⟨C,g,hG,hSq,hBad⟩ := hs
  obtain ⟨E,he,hm⟩ := lift_out D g _ C ((cut_iff ..).mp hG)
  let v := C.length
  let f (u : ℕ) : ℕ := if u=v then x else g u
  let r := 2*v+a
  let s := 2*v+b
  have hVr : r/2=v := by dsimp [r]; omega
  have hVs : s/2=v := by dsimp [s]; omega
  have hAr : r%2=a := by dsimp [r]; omega
  have hBs : s%2=b := by dsimp [s]; omega
  have hVars : used C=range v := (sq_used _).mp hSq
  have noV : v∉used (E.out (a==b)) := by rw [←he,hVars]; simp
  have heC : E.clean v := by
    have hs : cleanF v (E.out (a==b)) := no_used.mpr noV
    refine ⟨?_,?_,?_⟩
    · intro L hM
      apply hs L
      simp only [Layout.out,Layout.context,List.mem_append,List.mem_singleton] at hM ⊢
      tauto
    · intro l hl
      apply hs (E.left++E.right.map (spin (a==b))) (by simp [Layout.out])
      exact List.mem_append.mpr (Or.inl hl)
    · intro l hl
      have hh := hs _ (by simp [Layout.out] :
        E.left++E.right.map (spin (a==b))∈E.out (a==b))
        (spin (a==b) l) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hl)))
      rwa [spin_var] at hh
  have agree (l : ℕ) (h : l/2≠v) : rename f l=rename g l := by simp [rename,f,h]
  have hMap : E.mapped f=D := by
    rw [←hm]
    have hClause (L : Clause) (h : clean v L) : L.map (rename f)=L.map (rename g) :=
      List.map_congr_left (fun l hl => agree l (h l hl))
    have hCtx (F : Formula) (h : cleanF v F) : renF f F=renF g F :=
      List.map_congr_left (fun L hL => hClause L (h L hL))
    have hP := hCtx E.pre (fun L hL => heC.1 L (by simp [Layout.context,hL]))
    have hQ := hCtx E.between (fun L hL => heC.1 L (by simp [Layout.context,hL]))
    have hS := hCtx E.post (fun L hL => heC.1 L (by simp [Layout.context,hL]))
    have hA0 := hClause E.left0 (fun l hl => heC.2.1 l (List.mem_append.mpr (Or.inl hl)))
    have hA1 := hClause E.left1 (fun l hl => heC.2.1 l (List.mem_append.mpr (Or.inr hl)))
    have hB0 := hClause E.right0 (fun l hl => heC.2.2 l (List.mem_append.mpr (Or.inl hl)))
    have hB1 := hClause E.right1 (fun l hl => heC.2.2 l (List.mem_append.mpr (Or.inr hl)))
    simp only [Layout.mapped,hP,hQ,hS,hA0,hA1,hB0,hB1]
  have hLe : E.left≠[] := fun h => hL (by rw [←hm,mapped_left,h]; rfl)
  have hRi : E.right≠[] := fun h => hR (by rw [←hm,mapped_right,h]; rfl)
  have hCard := counts E r s v hVr hVs heC (a==b)
  have hCV := congrArg Finset.card hVars
  rw [card_range,he] at hCV
  have hCV' : v=(E.out (a==b)).length := congrArg List.length he
  refine mass_pack (E.full r s) _ f (by omega) ?_ ?_
  · intro hSat
    apply hBad
    rw [he]
    have hh := (same_sat E r s v hVr hVs heC hLe hRi).mp hSat
    simpa only [hAr,hBs] using hh
  · rw [ren_full,hMap,show rename f r=2*x+a by simp [rename,hVr,hAr,f],
      show rename f s=2*x+b by simp [rename,hVs,hBs,f]]

def Minimal (Cl : Formula) : Prop :=
  ∀ c<Cl.length,∃ A : Word,∀ d<Cl.length,d≠c → nae A (Cl.getD d [])

theorem result (Cl : Formula) (x i j a b : ℕ)
    (hij : i<j) (hj : j<Cl.length) (ha : a<2) (hb : b<2)
    (hiP : (Cl.getD i []).count (2*x+a)=1) (hiN : (Cl.getD i []).count (2*x+(1-a))=0)
    (hjP : (Cl.getD j []).count (2*x+b)=1) (hjN : (Cl.getD j []).count (2*x+(1-b))=0)
    (hL : (Cl.getD i []).filter (fun l => l/2≠x)≠[])
    (hR : (Cl.getD j []).filter (fun l => l/2≠x)≠[])
    (hRest : ∀ c<Cl.length,c≠i → c≠j → ∀ l∈Cl.getD c [], l/2≠x)
    (hMin : Minimal Cl) :
    CutBad Cl ↔ CutBad (((Cl.eraseIdx j).eraseIdx i) ++
      [(Cl.getD i []).filter (fun l => l/2≠x) ++
        ((Cl.getD j []).filter (fun l => l/2≠x)).map (fun l => if a=b then negLit l else l)]) := by
  obtain ⟨P,Q,S,hP,hQ,hPS,hErase⟩ := double_split Cl hij hj
  obtain ⟨A0,A1,hAI,hAL,hCleanA⟩ := split_occ (Cl.getD i []) x a ha hiP hiN
  obtain ⟨B0,B1,hBJ,hBR,hCleanB⟩ := split_occ (Cl.getD j []) x b hb hjP hjN
  let D : Layout := ⟨P,Q,S,A0,A1,B0,B1⟩
  have hF : Cl=D.full (2*x+a) (2*x+b) := by
    unfold Layout.full D
    conv_rhs => rw [←hAI,←hBJ]
    exact hPS
  have hClean : D.clean x := by
    refine ⟨?_,hCleanA,hCleanB⟩
    intro C hC
    obtain ⟨c,hc,hi',hj',he⟩ := split_context_index P Q S (Cl.getD i []) (Cl.getD j []) hC
    rw [hP] at hi'
    rw [hQ] at hj'
    rw [←hPS] at he hc
    exact he ▸ hRest c hc hi' hj'
  have hSat : sat D.context := by
    obtain ⟨A,hA⟩ := hMin i (hij.trans hj)
    refine ⟨A,fun C hC => ?_⟩
    obtain ⟨c,hc,hi',_,he⟩ := split_context_index P Q S (Cl.getD i []) (Cl.getD j []) hC
    rw [hP] at hi'
    rw [←hPS] at hc he
    exact he ▸ hA c hc hi'
  have hL' : D.left≠[] := by change A0++A1≠[]; rwa [←hAL]
  have hR' : D.right≠[] := by change B0++B1≠[]; rwa [←hBR]
  have hRes : ((Cl.eraseIdx j).eraseIdx i) ++
      [(Cl.getD i []).filter (fun l => l/2≠x) ++
        ((Cl.getD j []).filter (fun l => l/2≠x)).map (fun l => if a=b then negLit l else l)]
      = D.out (a==b) := by
    rw [hErase,hAL,hBR]
    have hEq : (fun l => if a=b then negLit l else l)=spin (a==b) := by
      funext l
      by_cases h : a=b
      · have hf : (a==b)=true := beq_iff_eq.mpr h
        rw [hf,if_pos h]
        rfl
      · have hf : (a==b)=false := by simpa using h
        rw [hf,if_neg h]
        rfl
    rw [hEq]
    simp only [D,Layout.out,Layout.left,Layout.right,List.append_assoc]
  rw [hRes,hF]
  exact ⟨cut_to_out D x a b ha hb hClean hL' hR' hSat,
    cut_from_out D x a b ha hb hL' hR'⟩

theorem bad_eq (F : Formula) :
    (¬∃ A : Word,∀ c<F.length,∃ p<(F.getD c []).length,∃ q<(F.getD c []).length,
      evalLit A ((F.getD c []).getD p 0)≠evalLit A ((F.getD c []).getD q 0)) ↔ ¬sat F := by
  simp only [sat,good_indices,nae_indices]

theorem minimum_of_index (Cl : Formula)
    (h : ∀ c<Cl.length,∃ A : Word,∀ d<Cl.length,d≠c →
      ∃ p<(Cl.getD d []).length,∃ q<(Cl.getD d []).length,
        evalLit A ((Cl.getD d []).getD p 0)≠evalLit A ((Cl.getD d []).getD q 0)) :
    Minimal Cl := by simpa only [Minimal,nae_indices] using h


end PEqualNP.Outside.L_lib_26108_aux


theorem PEqualNP.Outside.L_lib_26108 :
    ∀ (Cl : List (List ℕ)) (x i j a b : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  let Ai : List ℕ := (Cl.getD i []).filter (fun l => l / 2 ≠ x)
  let Bj : List ℕ := (Cl.getD j []).filter (fun l => l / 2 ≠ x)
  let R : List (List ℕ) := ((Cl.eraseIdx j).eraseIdx i) ++
    [Ai ++ Bj.map (fun l => if a = b then 2 * (l / 2) + (1 - l % 2) else l)]
  i < j → j < Cl.length → a < 2 → b < 2 →
  (Cl.getD i []).count (2 * x + a) = 1 → (Cl.getD i []).count (2 * x + (1 - a)) = 0 →
  (Cl.getD j []).count (2 * x + b) = 1 → (Cl.getD j []).count (2 * x + (1 - b)) = 0 →
  Ai ≠ [] → Bj ≠ [] →
  (∀ c : ℕ, c < Cl.length → c ≠ i → c ≠ j → ∀ l : ℕ, l ∈ Cl.getD c [] → l / 2 ≠ x) →
  minl Cl →
  ((∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) ↔
   (∃ (Cq : List (List ℕ)) (h : ℕ → ℕ), cutting Cq R h ∧ sq Cq ∧ bad Cq)) := by

  intro Cl x i j a b
  dsimp only
  intro hij hj ha hb hiP hiN hjP hjN hL hR hRest hMin
  have h := PEqualNP.Outside.L_lib_26108_aux.result Cl x i j a b hij hj ha hb hiP hiN
    hjP hjN hL hR hRest (PEqualNP.Outside.L_lib_26108_aux.minimum_of_index Cl hMin)
  simp only [PEqualNP.Outside.L_lib_26108_aux.CutBad,PEqualNP.Outside.L_lib_26108_aux.Cut,
    PEqualNP.Outside.L_lib_26108_aux.Sq,←PEqualNP.Outside.L_lib_26108_aux.bad_eq,
    PEqualNP.Outside.L_lib_26108_aux.rename,PEqualNP.Outside.L_lib_26108_aux.negLit,
    PEqualNP.Outside.L_lib_26108_aux.evalLit] at h
  exact h
