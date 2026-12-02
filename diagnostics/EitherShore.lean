import PEqualNP.Defs
namespace Multi9743
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev P := Fin 21
abbrev F := Fin 104
abbrev X := P → Bool
abbrev Signal := X → Bool
def row : F → P := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20]
def col : F → P := ![5, 7, 17, 20, 0, 1, 6, 8, 18, 1, 2, 7, 9, 19, 2, 3, 8, 10, 20, 0, 3, 4, 9, 11, 1, 4, 5, 10, 12, 2, 5, 6, 11, 13, 3, 6, 7, 12, 14, 4, 7, 8, 13, 15, 5, 8, 9, 14, 16, 6, 9, 10, 15, 17, 7, 10, 11, 16, 18, 8, 11, 12, 17, 19, 9, 12, 13, 18, 20, 0, 10, 13, 14, 19, 1, 11, 14, 15, 20, 0, 2, 12, 15, 16, 1, 3, 13, 16, 17, 2, 4, 14, 17, 18, 3, 5, 15, 18, 19, 4, 6, 16, 19, 20]
def ng : P → Nat := ![1179808, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]

def has (p q : P) := (ng p).testBit q.val
def out (p : P) : X := fun j => !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X,(∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x
theorem flags : ∀ (i j : F),row i=row j → col i=col j → i=j := by decide +kernel
theorem edgeHere : ∀ i : F, has (row i) (col i)=true := by decide +kernel
theorem common : ∀ (p q a b : P),has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q := by decide +kernel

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
  | start : Built (List.ofFn raw) 0
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 104≤(palette c).card+n := by
  induction built with
  | start =>
    constructor
    · intro v h
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp h
      intro x y le val
      exact le q val
    · refine ⟨id,?_,by simp [palette]⟩
      intro v hv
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

theorem atLeast83 {bank n} (built : Built bank n) (outputs : P → Signal)
    (avail : ∀ p,outputs p∈bank)
    (correct : ∀ i : F,fires (outputs (row i)) i) : 83≤n := by
  classical
  obtain ⟨_,c,uniforms,le⟩ := account built
  let pick : P → F := fun p => if a : ∃ i : F,row i=p then Classical.choose a else 0
  have repr (i : F) : row (pick (row i))=row i := by
    have a : ∃ j : F,row j=row i := ⟨i,rfl⟩
    simp only [pick,dif_pos a]
    exact Classical.choose_spec a
  have sub : palette c ⊆ univ.image (fun p => c (pick p)) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    let j := pick (row i)
    have same : row j=row i := repr i
    refine mem_image.mpr ⟨row i,mem_univ _,?_⟩
    exact uniforms _ (avail (row i)) j i same (by simpa only [same] using correct j) (correct i)
  have a := card_le_card sub
  have b : (univ.image (fun p : P=>c (pick p))).card ≤ (univ : Finset P).card := Finset.card_image_le
  simp only [card_univ,Fintype.card_fin] at b
  omega
end Multi9743

namespace PEqualNP.Outside.L_meta_9743.RowSpine

abbrev V := Fin 21
inductive F where
  | row (i : V)
  | col (j : V)
  | node (isAnd : Bool) (x y : F)
deriving DecidableEq

def comb (b : Bool) (p q : Prop) : Prop := if b then p ∧ q else p ∨ q

def ev : F → (V → Prop) → (V → Prop) → Prop
  | .row i, u, _ => u i
  | .col j, _, v => v j
  | .node b x y, u, v => comb b (ev x u v) (ev y u v)

def rows : F → List V
  | .row i => [i]
  | .col _ => []
  | .node _ x y => rows x ++ rows y

def zero : V → Prop := fun _ => False
def allOn : V → Prop := fun _ => True
def atRow (r : V) : V → Prop := fun i => i=r

theorem agree (t : F) (u w v : V → Prop) (h : ∀ i ∈ rows t, u i ↔ w i) :
    ev t u v ↔ ev t w v := by
  induction t with
  | row i => exact h i (by simp [rows])
  | col => rfl
  | node b x y ix iy =>
    change comb b _ _ ↔ comb b _ _
    rw [ix (fun i hi => h i (List.mem_append_left _ hi)),
      iy (fun i hi => h i (List.mem_append_right _ hi))]

theorem off (t : F) (r : V) (v : V → Prop) (notMem : r ∉ rows t) :
    ev t (atRow r) v ↔ ev t zero v := by
  apply agree
  intro i hi
  change i=r ↔ False
  exact iff_false_intro (fun e => notMem (e ▸ hi))

def live (t : F) := ∀ r ∈ rows t, ¬ev t zero allOn ∧ ev t (atRow r) allOn

def clean : F → Prop
  | .node b x y => clean x ∧ clean y ∧ (b=true → rows x=[] ∨ rows y=[])
  | _ => True

private theorem leftLive (b : Bool) {p q z : Prop} (lo : ¬comb b p z)
    (hi : comb b q z) : ¬p ∧ q := by
  cases b <;> simp [comb] at * <;> tauto

private theorem rightLive (b : Bool) {p q z : Prop} (lo : ¬comb b z p)
    (hi : comb b z q) : ¬p ∧ q := by
  cases b <;> simp [comb] at * <;> tauto

theorem spine (t : F) (once : (rows t).Nodup) (hl : live t) : clean t := by
  induction t with
  | row => trivial
  | col => trivial
  | node b x y ix iy =>
    change (rows x ++ rows y).Nodup at once
    obtain ⟨ox,oy,d⟩ := List.nodup_append.mp once
    have dis : ∀ z ∈ rows x, z ∉ rows y := fun z hz hy => d z hz z hy rfl
    have lx : live x := by
      intro r hr
      obtain ⟨lo,hi⟩ := hl r (List.mem_append_left _ hr)
      change ¬comb b _ _ at lo
      change comb b _ _ at hi
      rw [off y r allOn (dis r hr)] at hi
      exact leftLive b lo hi
    have ly : live y := by
      intro r hr
      obtain ⟨lo,hi⟩ := hl r (List.mem_append_right _ hr)
      change ¬comb b _ _ at lo
      change comb b _ _ at hi
      rw [off x r allOn (fun hx => dis r hx hr)] at hi
      exact rightLive b lo hi
    refine ⟨ix ox lx, iy oy ly,?_⟩
    rintro rfl
    by_cases h : rows x = []
    · exact Or.inl h
    · right
      by_contra hy
      obtain ⟨r,rr⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨s,ss⟩ := List.exists_mem_of_ne_nil _ hy
      have on := (hl r (List.mem_append_left _ rr)).2
      change ev x (atRow r) allOn ∧ ev y (atRow r) allOn at on
      exact (ly s ss).1 ((off y r allOn (dis r rr)).mp on.2)

def guards (r : V) : F → List F
  | .node b x y =>
    if r ∈ rows x then (if b then [y] else []) ++ guards r x
    else (if b then [x] else []) ++ guards r y
  | _ => []

theorem coefficient (t : F) (r : V) (v : V → Prop)
    (once : (rows t).Nodup) (mem : r ∈ rows t) :
    ev t (atRow r) v ↔ ev t zero v ∨ ∀ g ∈ guards r t, ev g zero v := by
  induction t with
  | row i =>
    have h : r=i := by simpa [rows] using mem
    subst i
    simp [ev,guards,atRow]
  | col i => simp [rows] at mem
  | node b x y ix iy =>
    change (rows x ++ rows y).Nodup at once
    obtain ⟨ox,oy,d⟩ := List.nodup_append.mp once
    change r ∈ rows x ++ rows y at mem
    by_cases hx : r ∈ rows x
    · have hy : r ∉ rows y := fun h => d r hx r h rfl
      cases b <;> simp [ev,guards,comb,hx,off y r v hy,ix ox hx] <;> tauto
    · have hy := (List.mem_append.mp mem).resolve_left hx
      cases b <;> simp [ev,guards,comb,hx,off x r v hx,iy oy hy] <;> tauto

def cols : F → List V
  | .row _ => []
  | .col j => [j]
  | .node _ x y => cols x ++ cols y

def bank : F → List F
  | .row _ => []
  | .col j => [.col j]
  | .node b x y =>
    if rows x = [] ∧ rows y = [] then [.node b x y] else bank x ++ bank y

theorem pureBank (t : F) (h : rows t = []) : t ∈ bank t := by
  cases t with
  | row => simp [rows] at h
  | col => simp [bank]
  | node b x y =>
    have h' : rows x = [] ∧ rows y = [] := by simpa [rows] using h
    simp [bank,h']

theorem guards_mem (t : F) (r : V) (hr : r ∈ rows t) (h : clean t) :
    ∀ g ∈ guards r t, g ∈ bank t := by
  induction t with
  | row => simp [guards]
  | col => simp [guards]
  | node b x y ix iy =>
    obtain ⟨lx,ly,struct⟩ := h
    have nonempty : ¬(rows x=[] ∧ rows y=[]) := by
      rintro ⟨he,hf⟩
      simp [rows,he,hf] at hr
    simp only [bank,if_neg nonempty]
    by_cases rx : r ∈ rows x
    · simp only [guards,if_pos rx]
      intro g hg
      rcases List.mem_append.mp hg with head|tail
      · cases b with
        | false => simp at head
        | true =>
          have ey : rows y=[] := (struct rfl).resolve_left (fun e => by simp [e] at rx)
          have gy : g=y := by simpa using head
          exact List.mem_append_right _ (gy ▸ pureBank y ey)
      · exact List.mem_append_left _ (ix rx lx g tail)
    · have ry : r ∈ rows y := (List.mem_append.mp hr).resolve_left rx
      simp only [guards,if_neg rx]
      intro g hg
      rcases List.mem_append.mp hg with head|tail
      · cases b with
        | false => simp at head
        | true =>
          have ex : rows x=[] := (struct rfl).resolve_right (fun e => by simp [e] at ry)
          have gx : g=x := by simpa using head
          exact List.mem_append_left _ (gx ▸ pureBank x ex)
      · exact List.mem_append_right _ (iy ry ly g tail)

theorem bankCost (t : F) : ((bank t).map fun g => (cols g).length).sum = (cols t).length := by
  induction t with
  | row => rfl
  | col => rfl
  | node b x y ix iy =>
    rw [bank]
    split_ifs <;> simp [cols, List.map_append, List.sum_append, ix,iy]

theorem colMono (t : F) (a b : V → Prop) (sub : ∀ j, a j → b j) :
    ev t zero a → ev t zero b := by
  induction t with
  | row => exact id
  | col i => exact sub i
  | node flag x y ix iy =>
    cases flag <;> simp [ev,comb] at * <;> tauto

theorem colSupport (t : F) (v w : V → Prop) (eq : ∀ j ∈ cols t, v j ↔ w j) :
    ev t zero v ↔ ev t zero w := by
  induction t with
  | row => rfl
  | col j => exact eq j (by simp [cols])
  | node b x y ix iy =>
    change comb b _ _ ↔ comb b _ _
    rw [ix (fun j hj => eq j (List.mem_append_left _ hj)),
      iy (fun j hj => eq j (List.mem_append_right _ hj))]

def represents (t : F) (N : V → Finset V) := ∀ u v : V → Prop,
  ev t u v ↔ ∃ r, u r ∧ ∃ c ∈ N r, v c

theorem sameGuard (t : F) (N : V → Finset V) (rep : represents t N)
    (once : (rows t).Nodup) (cls : clean t) (r : V) (hr : r ∈ rows t) :
    ∃ g ∈ bank t, (∀ j, ev g zero (atRow j) ↔ j ∈ N r) ∧
      ∀ j ∈ N r, j ∈ cols g := by
  classical
  have neg (k : V → Prop) : ¬ev t zero k := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have coef (v : V → Prop) :
      (∀ g ∈ guards r t, ev g zero v) ↔ ∃ j ∈ N r, v j := by
    have h := rep (atRow r) v
    rw [coefficient t r v once hr,or_iff_right (neg v)] at h
    constructor
    · intro hh
      obtain ⟨i,hi,j,hj,vj⟩ := h.mp hh
      change i=r at hi
      subst i
      exact ⟨j,hj,vj⟩
    · intro hh
      exact h.mpr ⟨r,rfl,hh⟩
  let outside : V → Prop := fun j => j ∉ N r
  have bad : ¬∀ g ∈ guards r t, ev g zero outside := by
    intro hg
    obtain ⟨j,hj,hno⟩ := (coef outside).mp hg
    exact hno hj
  push_neg at bad
  obtain ⟨g,gg,fail⟩ := bad
  have inside (j : V) (hj : j ∈ N r) : ev g zero (atRow j) :=
    (coef (atRow j)).mpr ⟨j,hj,rfl⟩ g gg
  refine ⟨g, guards_mem t r hr cls g gg,?_,?_⟩
  · intro j
    refine ⟨?_,inside j⟩
    intro hj
    by_contra hn
    apply fail
    exact colMono g _ _ (fun k (h : k=j) => h ▸ hn) hj
  · intro j hj
    by_contra miss
    apply fail
    have hz : ev g zero zero := (colSupport g (atRow j) zero (by
      intro c hc
      exact iff_false_intro (fun (e : c=j) => miss (e ▸ hc)))).mp (inside j hj)
    exact colMono g _ _ (fun _ z => z.elim) hz

theorem priceList {α : Type*} [DecidableEq α] (c : α → Nat) (s : List α)
    (A : Finset α) (h : ∀ i ∈ A, i ∈ s) : (∑ i ∈ A, c i) ≤ (s.map c).sum := by
  induction s generalizing A with
  | nil =>
    have e : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => by simpa using h z hz)
    simp [e]
  | cons x s ih =>
    have t : ∀ i ∈ A.erase x, i ∈ s := by
      intro i hi
      have ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      exact (List.mem_cons.mp (h i mem)).resolve_left ne
    have e := ih (A.erase x) t
    by_cases hx : x∈A
    · have eq := Finset.sum_erase_add A c hx
      simp only [List.map_cons,List.sum_cons]
      omega
    · rw [Finset.erase_eq_of_notMem hx] at e
      simp only [List.map_cons,List.sum_cons]
      omega

def internal : F → Nat
  | .row _ | .col _ => 0
  | .node _ x y => internal x + internal y + 1

theorem nodeCount (t : F) : (rows t).length + (cols t).length = internal t+1 := by
  induction t with
  | row => rfl
  | col => rfl
  | node b x y ix iy => simp only [rows,cols,internal,List.length_append]; omega

theorem cardinalBound (t : F) (N : V → Finset V) (inj : Function.Injective N)
    (rep : represents t N) (once : (rows t).Nodup) (nonempty : ∀ r, (N r).Nonempty) :
    21 + (∑ r : V, (N r).card) ≤ internal t+1 := by
  classical
  have neg : ¬ev t zero allOn := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have each (r : V) : ev t (atRow r) allOn := by
    obtain ⟨j,hj⟩ := nonempty r
    exact (rep _ _).mpr ⟨r,rfl,j,hj,True.intro⟩
  have rt (r : V) : r ∈ rows t := by
    by_contra miss
    exact neg ((off t r allOn miss).mp (each r))
  have cv := spine t once (fun r _ => ⟨neg,each r⟩)
  choose g gb sg cg using fun r => sameGuard t N rep once cv r (rt r)
  have gi : Function.Injective g := by
    intro r s e
    apply inj
    ext j
    rw [← sg r j,← sg s j,e]
  let price (z : F) := (cols z).length
  have cost (r : V) : (N r).card ≤ price (g r) :=
    (Finset.card_le_card (show N r ⊆ (cols (g r)).toFinset from
      fun j hj => List.mem_toFinset.mpr (cg r j hj))).trans (List.toFinset_card_le _)
  have colprice : (∑ r : V, (N r).card) ≤ (cols t).length := by
    calc
      _ ≤ ∑ r : V, price (g r) := Finset.sum_le_sum (fun r _ => cost r)
      _ = ∑ z ∈ Finset.univ.image g, price z :=
        (Finset.sum_image (fun _ _ _ _ h => gi h)).symm
      _ ≤ ((bank t).map price).sum := priceList price _ _ (by
        intro z hz
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
        exact gb r)
      _ = _ := bankCost t
  have allsub : Finset.univ ⊆ (rows t).toFinset := fun i _ => List.mem_toFinset.mpr (rt i)
  have rp := (Finset.card_le_card allsub).trans (List.toFinset_card_le _)
  have rows21 : 21 ≤ (rows t).length := by simpa using rp
  have total := nodeCount t
  omega

def neighbors (r : V) : Finset V := Finset.univ.filter fun c =>
  (([1179808, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List Nat).getD r.val 0).testBit c.val

theorem actualInj : Function.Injective neighbors := by
  change ∀ a b : V, neighbors a=neighbors b → a=b
  decide +kernel

theorem actualNonempty : ∀ r, (neighbors r).Nonempty := by decide +kernel

theorem actualSum : (∑ r : V, (neighbors r).card) = 104 := by decide +kernel

theorem actualFormula (t : F) (rep : represents t neighbors)
    (once : (rows t).Nodup) : 124 ≤ internal t := by
  have h := cardinalBound t neighbors actualInj rep once actualNonempty
  rw [actualSum] at h
  omega

theorem sameGuardStrong (t : F) (N : V → Finset V) (rep : represents t N)
    (once : (rows t).Nodup) (cls : clean t) (r : V) (hr : r ∈ rows t) :
    ∃ g ∈ bank t, (∀ j, ev g zero (atRow j) ↔ j ∈ N r) ∧
      ¬ev g zero (fun j => j ∉ N r) := by
  classical
  have neg (k : V → Prop) : ¬ev t zero k := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have coef (v : V → Prop) :
      (∀ g ∈ guards r t, ev g zero v) ↔ ∃ j ∈ N r, v j := by
    have h := rep (atRow r) v
    rw [coefficient t r v once hr,or_iff_right (neg v)] at h
    constructor
    · intro hh
      obtain ⟨i,hi,j,hj,vj⟩ := h.mp hh
      change i=r at hi
      subst i
      exact ⟨j,hj,vj⟩
    · intro hh
      exact h.mpr ⟨r,rfl,hh⟩
  let outside : V → Prop := fun j => j ∉ N r
  have bad : ¬∀ g ∈ guards r t, ev g zero outside := by
    intro hg
    obtain ⟨j,hj,hno⟩ := (coef outside).mp hg
    exact hno hj
  push_neg at bad
  obtain ⟨g,gg,fail⟩ := bad
  have inside (j : V) (hj : j ∈ N r) : ev g zero (atRow j) :=
    (coef (atRow j)).mpr ⟨j,hj,rfl⟩ g gg
  refine ⟨g, guards_mem t r hr cls g gg,?_,?_⟩
  · intro j
    refine ⟨?_,inside j⟩
    intro hj
    by_contra hn
    apply fail
    exact colMono g _ _ (fun k (h : k=j) => h ▸ hn) hj
  · exact fail

def spineNodes : F → Nat
  | .row _ | .col _ => 0
  | .node _ x y => if rows x=[] ∧ rows y=[] then 0 else spineNodes x + spineNodes y + 1

theorem spineSize (t : F) : (rows t).length + (bank t).length = spineNodes t+1 := by
  induction t with
  | row => rfl
  | col => rfl
  | node b x y ix iy =>
    by_cases h : rows x=[] ∧ rows y=[]
    · simp [bank,spineNodes,rows,h.1,h.2]
    · simp only [bank,spineNodes,if_neg h,rows,List.length_append]
      omega

noncomputable def signal (g : F) (x : Multi9743.X) : Bool := by
  classical
  exact decide (ev g zero (fun c => x c=true))

theorem hasNeighbor : ∀ (r c : V), Multi9743.has r c=true ↔ c∈neighbors r := by decide +kernel

/-- All maximal pure-column operand trees can share a single arbitrary column-only DAG.
Only its OR gates plus the physical row-dependent part of the formula are charged. -/
theorem sharedColumns (t : F) (rep : represents t neighbors) (once : (rows t).Nodup)
    {pureBank : List Multi9743.Signal} {ors : ℕ} (built : Multi9743.Built pureBank ors)
    (wired : ∀ g∈bank t, signal g ∈ pureBank) :
    124 ≤ ors + spineNodes t := by
  classical
  have neg : ¬ev t zero allOn := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have each (r : V) : ev t (atRow r) allOn := by
    obtain ⟨j,hj⟩ := actualNonempty r
    exact (rep _ _).mpr ⟨r,rfl,j,hj,True.intro⟩
  have rt (r : V) : r ∈ rows t := by
    by_contra miss
    exact neg ((off t r allOn miss).mp (each r))
  have cv := spine t once (fun r _ => ⟨neg,each r⟩)
  choose g gb sg fout using fun r => sameGuardStrong t neighbors rep once cv r (rt r)
  have gi : Function.Injective g := by
    intro a b eq
    apply actualInj
    ext j
    rw [← sg a j,← sg b j,eq]
  let outputs := fun r => signal (g r)
  have avail (r : V) : outputs r ∈ pureBank := wired _ (gb r)
  have fires (i : Multi9743.F) : Multi9743.fires (outputs (Multi9743.row i)) i := by
    let r := Multi9743.row i
    let j := Multi9743.col i
    have mem : j ∈ neighbors r := (hasNeighbor r j).mp (Multi9743.edgeHere i)
    have h1 : (fun c => Multi9743.one j c=true) = atRow j := by
      funext c
      simp [Multi9743.one,atRow]
    have h2 : (fun c => Multi9743.out r c=true) = (fun c => c∉neighbors r) := by
      funext c
      have hh := hasNeighbor r c
      cases ha : Multi9743.has r c <;> simp_all [Multi9743.out]
    change signal (g r) (Multi9743.one j)=true ∧ signal (g r) (Multi9743.out r)=false
    constructor
    · simp only [signal,decide_eq_true_eq,h1]
      exact (sg r j).mpr mem
    · simp only [signal,decide_eq_false_iff_not,h2]
      exact fout r
  have pure := Multi9743.atLeast83 built outputs avail fires
  have nrows := (Finset.card_le_card (show Finset.univ ⊆ (rows t).toFinset from
    fun i _ => List.mem_toFinset.mpr (rt i))).trans (List.toFinset_card_le _)
  have rowBound : 21 ≤ (rows t).length := by simpa using nrows
  have bsub : Finset.univ.image g ⊆ (bank t).toFinset := by
    intro z hz
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
    exact List.mem_toFinset.mpr (gb r)
  have nb := (Finset.card_le_card bsub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ gi] at nb
  have bankBound : 21 ≤ (bank t).length := by simpa using nb
  have cnt := spineSize t
  omega

def available (a : F) (L : List F) := match a with
  | .row _ | .col _ => True
  | .node _ _ _ => a ∈ L

inductive Tape : List F → Prop
  | nil : Tape []
  | add {L} (old : Tape L) (b : Bool) (x y : F) (hx : available x L) (hy : available y L) :
      Tape (.node b x y :: L)

theorem avail_cons (a z : F) (L : List F) (h : available a L) : available a (z::L) := by
  cases a with
  | row => trivial
  | col => trivial
  | node => exact List.mem_cons_of_mem _ h

theorem children {L : List F} (tape : Tape L) {b : Bool} {x y : F}
    (mem : available (.node b x y) L) : available x L ∧ available y L := by
  induction tape with
  | nil => simp [available] at mem
  | @add L t c l r hl hr ih =>
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      exact ⟨avail_cons _ _ _ hl,avail_cons _ _ _ hr⟩
    · obtain ⟨left,right⟩ := ih old
      exact ⟨avail_cons _ _ _ left,avail_cons _ _ _ right⟩

def rowful (a : F) := !(rows a).isEmpty

def liveNodes : F → List F
  | .row _ | .col _ => []
  | .node b x y => if rows x=[] ∧ rows y=[] then []
    else .node b x y :: (liveNodes x ++ liveNodes y)

theorem liveLength (a : F) : (liveNodes a).length=spineNodes a := by
  induction a with
  | row => rfl
  | col => rfl
  | node b x y ix iy => simp only [liveNodes,spineNodes]; split_ifs <;> simp [ix,iy]

theorem liveBelow (a z : F) (h : z∈liveNodes a) :
    internal z ≤ internal a ∧ rows z ≠ [] ∧ ∀ r∈rows z, r∈rows a := by
  induction a with
  | row => simp [liveNodes] at h
  | col => simp [liveNodes] at h
  | node b x y ix iy =>
    rw [liveNodes] at h
    split_ifs at h with pure
    · simp at h
    · rcases List.mem_cons.mp h with rfl|sub
      · exact ⟨Nat.le_refl _,by simpa [rows] using pure,fun _ k => k⟩
      · rcases List.mem_append.mp sub with hx|hy
        · obtain ⟨le,nonempty,mem⟩ := ix hx
          exact ⟨by simp only [internal]; omega,nonempty,fun r hr => List.mem_append_left _ (mem r hr)⟩
        · obtain ⟨le,nonempty,mem⟩ := iy hy
          exact ⟨by simp only [internal]; omega,nonempty,fun r hr => List.mem_append_right _ (mem r hr)⟩

theorem liveUnique (a : F) (once : (rows a).Nodup) : (liveNodes a).Nodup := by
  induction a with
  | row => simp [liveNodes]
  | col => simp [liveNodes]
  | node b x y ix iy =>
    obtain ⟨ox,oy,d⟩ := List.nodup_append.mp once
    rw [liveNodes]
    split_ifs
    · simp
    · apply List.nodup_cons.mpr
      refine ⟨?_,List.nodup_append.mpr ⟨ix ox,iy oy,?_⟩⟩
      · intro hh
        rcases List.mem_append.mp hh with q|q
        · have e := (liveBelow x _ q).1
          simp only [internal] at e
          omega
        · have e := (liveBelow y _ q).1
          simp only [internal] at e
          omega
      · intro u hu v hv eq
        subst v
        obtain ⟨_,ne,l⟩ := liveBelow x u hu
        obtain ⟨_,_,r⟩ := liveBelow y u hv
        obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ ne
        exact d k (l k hk) k (r k hk) rfl

theorem treeWires {L : List F} (tape : Tape L) (a : F) (ha : available a L) :
    (∀ g∈bank a, available g L ∧ rows g=[]) ∧
    ∀ z∈liveNodes a, z∈L.filter rowful := by
  induction a with
  | row => simp [bank,liveNodes]
  | col c => simp [bank,liveNodes,available,rows]
  | node b x y ix iy =>
    obtain ⟨hx,hy⟩ := children tape ha
    obtain ⟨bx,nx⟩ := ix hx
    obtain ⟨byy,ny⟩ := iy hy
    by_cases h : rows x=[] ∧ rows y=[]
    · simp [bank,liveNodes,h,h.1,h.2,ha,rows]
    · constructor
      · intro g hg
        simp only [bank,if_neg h,List.mem_append] at hg
        exact hg.elim (bx g) (byy g)
      · intro z hz
        simp only [liveNodes,if_neg h,List.mem_cons,List.mem_append] at hz
        rcases hz with rfl|zl|zr
        · exact List.mem_filter.mpr ⟨ha,by simp [rowful,rows]; tauto⟩
        · exact nx z zl
        · exact ny z zr

theorem signalJoin (b : Bool) (x y : F) : signal (.node b x y) =
    (if b then Multi9743.meet (signal x) (signal y) else Multi9743.join (signal x) (signal y)) := by
  classical
  funext k
  cases b <;> apply Bool.eq_iff_iff.mpr <;> simp [signal,ev,comb,Multi9743.meet,Multi9743.join]

theorem extractBank {L : List F} (tape : Tape L) :
    ∃ B ors, Multi9743.Built B ors ∧ ors+(L.filter rowful).length ≤ L.length ∧
      ∀ a, available a L → rows a=[] → signal a∈B := by
  classical
  induction tape with
  | nil =>
    refine ⟨List.ofFn Multi9743.raw,0,Multi9743.Built.start,by simp,?_⟩
    intro a ha empty
    cases a with
    | row => simp [rows] at empty
    | col c =>
      apply List.mem_ofFn.mpr
      refine ⟨c,?_⟩
      funext k
      cases e : k c <;> simp [signal,ev,Multi9743.raw,e]
    | node => simp [available] at ha
  | @add L tape b x y hx hy ih =>
    obtain ⟨B,ors,built,fee,get⟩ := ih
    by_cases empty : rows x=[] ∧ rows y=[]
    · have xp := get x hx empty.1
      have yp := get y hy empty.2
      have fresh : Multi9743.Built (signal (.node b x y)::B) (ors+(if b then 0 else 1)) := by
        cases b
        · simpa [signalJoin] using built.addOr xp yp
        · simpa [signalJoin] using built.addAnd xp yp
      refine ⟨_,_,fresh,?_,?_⟩
      · have off : rowful (.node b x y)=false := by simp [rowful,rows,empty.1,empty.2]
        simp only [List.filter_cons,off,Bool.false_eq_true,ite_false,List.length_cons]
        cases b <;> simp <;> omega
      · intro a ha hp
        cases a with
        | row => simp [rows] at hp
        | col c => exact List.mem_cons_of_mem _ (get _ (by trivial) hp)
        | node c a d =>
          rcases List.mem_cons.mp ha with e|old
          · cases e; simp
          · exact List.mem_cons_of_mem _ (get _ old hp)
    · refine ⟨B,ors,built,?_,?_⟩
      · have on : rowful (.node b x y)=true := by simp [rowful,rows]; tauto
        simp [List.filter_cons,on]
        omega
      · intro a ha hp
        cases a with
        | row => simp [rows] at hp
        | col c => exact get _ (by trivial) hp
        | node c a d =>
          rcases List.mem_cons.mp ha with e|old
          · cases e
            exact (empty (by simpa [rows] using hp)).elim
          · exact get _ old hp

theorem physicalLower {L : List F} (tape : Tape L) (out : F) (existsOut : available out L)
    (rep : represents out neighbors) (once : (rows out).Nodup) : 124 ≤ L.length := by
  classical
  obtain ⟨B,ors,built,fee,get⟩ := extractBank tape
  obtain ⟨pure,mixed⟩ := treeWires tape out existsOut
  have bound := sharedColumns out rep once built (fun g hg => get g (pure g hg).1 (pure g hg).2)
  have incl : (liveNodes out).toFinset ⊆ (L.filter rowful).toFinset := by
    intro z hz
    exact List.mem_toFinset.mpr (mixed z (List.mem_toFinset.mp hz))
  have small := (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (liveUnique out once),liveLength] at small
  omega

open PEqualNP.CircuitLowerBounds

inductive A where
  | lit (v : Bool)
  | tree (f : F)
deriving DecidableEq

def mix (b : Bool) : A → A → A
  | .lit u, a => if b=u then a else .lit u
  | a, .lit u => if b=u then a else .lit u
  | .tree x, .tree y => .tree (.node b x y)

noncomputable def aval (u v : V → Prop) : A → Bool := by
  classical
  exact fun a => match a with
    | .lit b => b
    | .tree t => decide (ev t u v)

theorem mixval (b : Bool) (x y : A) (u v : V → Prop) :
    aval u v (mix b x y) = if b then aval u v x && aval u v y else aval u v x || aval u v y := by
  classical
  cases b <;> cases x with
  | lit a => cases a <;> cases y <;> simp [aval,mix]
  | tree x => cases y with
    | lit a => cases a <;> simp [aval,mix]
    | tree y => apply Bool.eq_iff_iff.mpr <;> simp [aval,mix,ev,comb]

def opBit : GateOp → Bool
  | .and => true
  | _ => false

def make (b : Bool) : List A → A
  | [] => .lit b
  | [x] => x
  | [x,y] => mix b x y
  | _ => .lit false

def symStep (w : List A) (g : Gate) :=
  w ++ [make (opBit g.op) (g.inputs.map fun i => w.getD i (.lit false))]

def rawAtoms : List A := (List.ofFn fun i : V => A.tree (.row i)) ++
  (List.ofFn fun i : V => A.tree (.col i))

def outputAtom (C : Circuit) := (C.gates.foldl symStep rawAtoms).getD C.output (.lit false)

noncomputable def inputBits (u v : V → Prop) := rawAtoms.map (aval u v)

theorem getval (w : List A) (i : Nat) (u v : V → Prop) :
    aval u v (w.getD i (.lit false)) = (w.map (aval u v)).getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : w[i]? <;> rfl

theorem makeval (g : Gate) (good : g.op=.and ∨ g.op=.or) (arity : g.inputs.length≤2)
    (w : List A) (u v : V → Prop) :
    aval u v (make (opBit g.op) (g.inputs.map fun i => w.getD i (.lit false))) =
      g.op.eval (g.inputs.map fun i => (w.map (aval u v)).getD i false) := by
  rcases g with ⟨op,is⟩
  change op=.and ∨ op=.or at good
  change is.length≤2 at arity
  rcases is with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
  · rcases good with rfl|rfl <;> rfl
  · have hh := getval w a u v
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map] at hh
    rcases good with rfl|rfl <;> simp [make,GateOp.eval,opBit,hh]
  · have ha := getval w a u v
    have hb := getval w b u v
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map] at ha hb
    rcases good with rfl|rfl <;> simp [make,GateOp.eval,opBit,mixval,ha,hb]
  · simp at arity

theorem runval (gs : List Gate) (w : List A) (u v : V → Prop)
    (good : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2) :
    (gs.foldl symStep w).map (aval u v) =
      gs.foldl (fun (t : List Bool) g => t ++ [g.op.eval (g.inputs.map fun i => t.getD i false)])
        (w.map (aval u v)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => good x (List.mem_cons_of_mem _ hx))]
    have h := good g (List.mem_cons_self ..)
    simp only [symStep,List.map_append,List.map_cons,List.map_nil,makeval g h.1 h.2]

def aAvail (L : List F) : A → Prop
  | .lit _ => True
  | .tree x => available x L

inductive SingleStep (L : List F) : A → Prop
  | old (a) (h : aAvail L a) : SingleStep L a
  | emit (b x y) (hx : available x L) (hy : available y L) : SingleStep L (.tree (.node b x y))

theorem mixStep (L : List F) (b : Bool) (x y : A) (hx : aAvail L x) (hy : aAvail L y) :
    SingleStep L (mix b x y) := by
  cases x with
  | lit c => simp only [mix]; split_ifs; exacts [SingleStep.old _ hy,SingleStep.old _ True.intro]
  | tree x =>
    cases y with
    | lit c => simp only [mix]; split_ifs; exacts [SingleStep.old _ hx,SingleStep.old _ True.intro]
    | tree y => exact SingleStep.emit b _ _ hx hy

theorem makeStep (L : List F) (b : Bool) (xs : List A) (inc : ∀ a∈xs,aAvail L a) :
    SingleStep L (make b xs) := by
  rcases xs with _|⟨a,_|⟨c,_|⟨e,es⟩⟩⟩
  · exact SingleStep.old _ True.intro
  · exact SingleStep.old _ (inc a (by simp))
  · exact mixStep L b a c (inc a (by simp)) (inc c (by simp))
  · exact SingleStep.old _ True.intro

theorem getAvail (L : List F) (w : List A) (inc : ∀ a∈w,aAvail L a) (i : Nat) :
    aAvail L (w.getD i (.lit false)) := by
  by_cases h : i<w.length
  · rw [List.getD_eq_getElem _ _ h]
    exact inc _ (List.getElem_mem ..)
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

theorem runBuild (gs : List Gate) (w : List A) (L : List F) (prev : Tape L)
    (inc : ∀ a∈w,aAvail L a) :
    ∃ L', Tape L' ∧ L'.length≤L.length+gs.length ∧
      ∀ a∈gs.foldl symStep w, aAvail L' a := by
  induction gs generalizing w L with
  | nil => exact ⟨L,prev,by simp,inc⟩
  | cons g gs ih =>
    let z := make (opBit g.op) (g.inputs.map fun i => w.getD i (.lit false))
    have step : SingleStep L z := makeStep _ _ _ (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact getAvail _ _ inc _)
    have advance (v : A) (hs : SingleStep L v) :
        ∃ K, Tape K ∧ K.length≤L.length+1 ∧ aAvail K v ∧ ∀ a∈w,aAvail K a := by
      cases hs with
      | old a ha => exact ⟨L,prev,by omega,ha,inc⟩
      | emit b x y hx hy =>
        refine ⟨.node b x y::L,Tape.add prev b x y hx hy,by simp,?_,?_⟩
        · exact List.mem_cons_self ..
        · intro a ha
          cases a with
          | lit => trivial
          | tree f => exact avail_cons _ _ _ (inc _ ha)
    obtain ⟨K,tK,lenK,atZ,old⟩ := advance z step
    obtain ⟨L',tL,lenL,final⟩ := ih (symStep w g) K tK (by
      intro a ha
      rcases List.mem_append.mp ha with past|last
      · exact old a past
      · have eq : a=z := by simpa [z] using last
        exact eq ▸ atZ)
    exact ⟨L',tL,by simp only [List.length_cons]; omega,final⟩

def revShore : F → F
  | .row i => .col (-i)
  | .col j => .row (-j)
  | .node b x y => .node b (revShore x) (revShore y)

theorem revBoard : ∀ r c : V, c∈neighbors r ↔ -r∈neighbors (-c) := by decide +kernel

theorem revVal (a : F) (u v : V → Prop) :
    ev (revShore a) u v ↔ ev a (fun i => v (-i)) (fun j => u (-j)) := by
  induction a with
  | row => rfl
  | col => rfl
  | node b x y ix iy => cases b <;> simp [ev,revShore,comb,ix,iy]

theorem revRep (a : F) (rep : represents a neighbors) : represents (revShore a) neighbors := by
  intro u v
  rw [revVal,rep]
  constructor
  · rintro ⟨r,vr,c,edge,uc⟩
    exact ⟨-c,uc,-r,(revBoard r c).mp edge,vr⟩
  · rintro ⟨r,ur,c,edge,vc⟩
    refine ⟨-c,?_, -r,(revBoard r c).mp edge,?_⟩ <;> simpa

theorem revRows (a : F) : rows (revShore a) = (cols a).map Neg.neg := by
  induction a with
  | row => rfl
  | col => rfl
  | node b x y ix iy => simp [revShore,rows,cols,ix,iy]

theorem revAvail (a : F) (L : List F) (ha : available a L) : available (revShore a) (L.map revShore) := by
  cases a with
  | row => trivial
  | col => trivial
  | node => exact List.mem_map_of_mem ha

theorem revTape {L : List F} (t : Tape L) : Tape (L.map revShore) := by
  induction t with
  | nil => exact Tape.nil
  | add old b x y hx hy ih => exact Tape.add ih b _ _ (revAvail x _ hx) (revAvail y _ hy)

theorem physicalEither {L : List F} (t : Tape L) (a : F) (ha : available a L)
    (rep : represents a neighbors) (once : (rows a).Nodup ∨ (cols a).Nodup) : 124≤L.length := by
  rcases once with h|h
  · exact physicalLower t a ha rep h
  · have hd : (rows (revShore a)).Nodup := by
      rw [revRows]
      exact h.map (by intro x y he; simpa using congrArg (fun z : V => -z) he)
    simpa using physicalLower (revTape t) (revShore a) (revAvail a L ha) (revRep a rep) hd

theorem nativeEither (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (correct : ∀ u v : V → Prop, C.eval (inputBits u v)=true ↔
      ∃ r, u r ∧ ∃ c ∈ neighbors r, v c)
    (once : ∀ f, outputAtom C=.tree f → ((rows f).Nodup ∨ (cols f).Nodup)) : 124≤C.size := by
  classical
  have good (g : Gate) (hg : g∈C.gates) := mono g hg
  have sem (u v : V → Prop) : aval u v (outputAtom C) = C.eval (inputBits u v) := by
    rw [outputAtom,getval,runval _ _ _ _ (fun g hg => good g hg)]
    rfl
  obtain ⟨L,tl,len,inc⟩ := runBuild C.gates rawAtoms [] Tape.nil (by
    intro a ha
    rcases List.mem_append.mp ha with hr|hc
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; trivial
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc; trivial)
  cases eq : outputAtom C with
  | lit b =>
    have off := (sem zero allOn).symm
    rw [eq] at off
    have on := (sem allOn allOn).symm
    rw [eq] at on
    obtain ⟨j,hj⟩ := actualNonempty 0
    have hb : b=true := (on.symm.trans ((correct _ _).mpr ⟨0,True.intro,j,hj,True.intro⟩))
    obtain ⟨i,hi,_⟩ := (correct zero allOn).mp (off.trans hb)
    exact hi.elim
  | tree f =>
    have poss := getAvail L _ inc C.output
    change aAvail L (outputAtom C) at poss
    rw [eq] at poss
    have rep : represents f neighbors := by
      intro u v
      have hh := sem u v
      rw [eq] at hh
      simpa only [aval,decide_eq_true_eq,←hh] using correct u v
    have bd  := physicalEither tl f poss rep (once f eq)
    change 124 ≤ C.gates.length
    simpa using bd.trans len

end PEqualNP.Outside.L_meta_9743.RowSpine
namespace PEqualNP.Outside.L_meta_9743.RowSpine
open PEqualNP.CircuitLowerBounds

def officialEdges : List (Nat × Nat) := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
def leftPin (r : V) : Fin 42 := r.castAdd 21
def rightPin (c : V) : Fin 42 := Fin.natAdd 21 c

theorem officialOrder : ∀ a b : Fin 42, (a.val,b.val)∈officialEdges →
    a.val<21 ∧ 21≤b.val := by decide +kernel

theorem officialInc : ∀ r c : V,
    ((leftPin r).val,(rightPin c).val)∈officialEdges ↔ c∈neighbors r := by decide +kernel

noncomputable def splitBits (u v : V → Prop) : Fin 42 → Bool := by
  classical
  exact Fin.addCases (motive := fun _ => Bool) (fun r => decide (u r)) (fun c => decide (v c))

theorem splitList (u v : V → Prop) : List.ofFn (splitBits u v) = inputBits u v := by
  classical
  calc
    _ = (List.ofFn fun r : V => decide (u r)) ++ (List.ofFn fun c : V => decide (v c)) :=
      List.ofFn_fin_append (fun r : V => decide (u r)) (fun c : V => decide (v c))
    _ = _ := by
      simp [inputBits,rawAtoms,aval,ev]
      repeat' apply And.intro
      all_goals
        apply Bool.eq_iff_iff.mpr
        first
        | exact ⟨fun h => decide_eq_true (of_decide_eq_true h), fun h => decide_eq_true (of_decide_eq_true h)⟩
        | exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
        | exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem leftTrue (u v : V → Prop) (r : V) : splitBits u v (leftPin r)=true ↔ u r := by
  classical
  simp [splitBits,leftPin]

theorem rightTrue (u v : V → Prop) (c : V) : splitBits u v (rightPin c)=true ↔ v c := by
  classical
  simp only [splitBits,rightPin,Fin.addCases_right,decide_eq_true_eq]

theorem wholeBoardEither (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (correct : ∀ x : Fin 42 → Bool, C.eval (List.ofFn x)=true ↔
      ∃ a b : Fin 42, (a.val,b.val)∈officialEdges ∧ x a=true ∧ x b=true)
    (once : ∀ f, outputAtom C=.tree f → ((rows f).Nodup ∨ (cols f).Nodup)) : 124≤C.size := by
  apply nativeEither C mono _ once
  intro u v
  rw [←splitList,correct]
  constructor
  · rintro ⟨a,b,he,ha,hb⟩
    obtain ⟨al,br⟩ := officialOrder a b he
    let r : V := ⟨a.val,al⟩
    let c : V := ⟨b.val-21,by have := b.isLt; omega⟩
    have ea : a=leftPin r := Fin.ext rfl
    have eb : b=rightPin c := by
      apply Fin.ext
      change b.val = 21+(b.val-21)
      omega
    rw [ea,eb] at he
    rw [ea] at ha
    rw [eb] at hb
    exact ⟨r,(leftTrue u v r).mp ha,c,(officialInc r c).mp he,(rightTrue u v c).mp hb⟩
  · rintro ⟨r,hr,c,hc,hv⟩
    exact ⟨leftPin r,rightPin c,(officialInc r c).mpr hc,(leftTrue u v r).mpr hr,
      (rightTrue u v c).mpr hv⟩

end PEqualNP.Outside.L_meta_9743.RowSpine
