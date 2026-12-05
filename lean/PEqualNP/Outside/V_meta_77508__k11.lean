import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77508__k11_aux
namespace MonoFront64141

abbrev W := BitVec 25
abbrev Row := Fin 25
abbrev Wire := Row → Bool
def obs (w : W) : Wire := fun r => w.getLsbD r.val
def word (op : Bool) (a b : W) := if op then a ||| b else a &&& b
def meetW (op : Bool) (a b : Wire) : Wire := if op then fun r => a r || b r else fun r => a r && b r
def better (T a z : W) : Bool :=
  ((z &&& ~~~a &&& T) == 0) && ((a &&& ~~~z &&& ~~~T) == 0)
def Toward (T a b : Wire) := ∀ r, a r=T r → b r=T r
theorem toward_refl (T a : Wire) : Toward T a a := fun _ h => h
theorem toward_trans {T a b c} (h : Toward T a b) (g : Toward T b c) : Toward T a c := fun i e => g i (h i e)
theorem toward_comb {T a b c d} (e : Toward T a c) (f : Toward T b d) (o : Bool) :
    Toward T (meetW o a b) (meetW o c d) := by
  intro r hold
  have es:=e r; have fs:=f r
  cases o <;> cases va : a r <;> cases vb : b r <;> cases vc : c r <;> cases vd : d r <;> cases vt : T r <;> simp_all [meetW]
theorem obs_word (o : Bool) (a b : W) : obs (word o a b)=meetW o (obs a) (obs b) := by
  funext r; cases o <;> simp [word,obs,meetW]
theorem better_sound {T a z : W} (h : better T a z=true) : Toward (obs T) (obs z) (obs a) := by
  simp [better] at h
  intro r h0
  have h1 := congrArg (fun v : W => v.getLsbD r.val) h.1
  have h2 := congrArg (fun v : W => v.getLsbD r.val) h.2
  simp [obs,BitVec.getLsbD_not, r.isLt] at h1 h2 h0 ⊢
  cases ha : a[r.val] <;> cases hz : z[r.val] <;> cases ht : T[r.val] <;> simp_all
theorem obs_inj {a b : W} (h : obs a=obs b) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun h ⟨i,hi⟩
theorem better_self (T w : W) : better T w w=true := by simp [better,BitVec.and_assoc,BitVec.and_not_self]

def stock (roots av : Finset W) : Finset W := insert 0 (insert (BitVec.allOnes 25) (roots ∪ av))
def Fresh (T : W) (roots av : Finset W) (z : W) := ∀ x∈stock roots av, better T x z=false
theorem fresh_mono {T roots av bv z} (h : Fresh T roots av z) (sub : bv⊆av) : Fresh T roots bv z := by
  intro x hx
  apply h x
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hx ⊢
  exact hx.imp_right (fun v => v.imp_right (fun w => w.imp_right (fun m => sub m)))

inductive Front (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | start : Front T roots 0 roots
  | add {p av a b o} (prev : Front T roots p av) (ha : a∈av) (hb : b∈av) (ne : a≠b)
      (fresh : Fresh T roots av (word o a b)) : Front T roots (p+1) (insert (word o a b) av)

theorem front_root {T roots p av} (f : Front T roots p av) : roots⊆av := by
  induction f with
  | start => exact fun _ h => h
  | add _ _ _ _ _ ih => exact fun _ h => Finset.mem_insert_of_mem (ih h)

inductive Live (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | done : Live T roots 0 {T}
  | join {s rest a b o} (ne : a≠b) (fresh : Fresh T roots (insert a (insert b rest)) (word o a b))
      (tail : Live T roots s (insert (word o a b) rest)) :
      Live T roots (s+1) (insert a (insert b rest))

theorem front_back {T roots k av} (h : Front T roots k av) {t S}
    (sub : S ⊆ av) (tail : Live T roots t S) :
    ∃ j ≤ k+t, ∃ start ⊆ roots, Live T roots j start := by
  induction h generalizing S t with
  | start => exact ⟨t,by omega,S,sub,tail⟩
  | @add k av a b o prev ha hb ne fresh ih =>
    by_cases z : word o a b ∈ S
    · let R := S.erase (word o a b)
      have inR : R⊆av := by
        intro x hx
        obtain ⟨nz,hs⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub hs)).resolve_left nz
      have inp : insert a (insert b R) ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb inR)
      have prevTail := Live.join ne (fresh_mono fresh inp) (rest:=R) (by simpa [R,z] using tail)
      obtain ⟨j,hj,st,hs,live⟩ := ih inp prevTail
      exact ⟨j,by omega,st,hs,live⟩
    · have sub' : S⊆av := by
        intro x hx
        rcases Finset.mem_insert.mp (sub hx) with rfl|h
        · exact (z hx).elim
        · exact h
      obtain ⟨j,hj,st,hs,live⟩ := ih sub' tail
      exact ⟨j,by omega,st,hs,live⟩

theorem live_width {T roots t S} (l : Live T roots t S) : S.card≤t+1 := by
  induction l with
  | done => simp
  | @join s R a b o ne fresh tail ih =>
    have zz : word o a b ∉ R := by
      intro h
      have bad := fresh (word o a b) (by simp [stock,h])
      simp [better_self] at bad
    rw [Finset.card_insert_of_notMem zz] at ih
    have x:=Finset.card_insert_le a (insert b R)
    have y:=Finset.card_insert_le b R
    omega

theorem live_sep {T roots t S} (l : Live T roots t S) {p n : Row} (hp : obs T p=true) (hn : obs T n=false) :
    ∃ w∈S, obs w p=true ∧ obs w n=false := by
  induction l with
  | done => exact ⟨T,by simp,hp,hn⟩
  | @join s R a b o ne fresh tail ih =>
    obtain ⟨w,hw,h1,h2⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [obs_word] at h1 h2
      by_cases ha : obs a p=true ∧ obs a n=false
      · exact ⟨a,by simp,ha⟩
      · refine ⟨b,by simp,?_⟩
        cases o <;> cases av : obs a p <;> cases an : obs a n <;>
          cases bv : obs b p <;> cases bn : obs b n <;> simp_all [meetW]
    · exact ⟨w,by simp [hw],h1,h2⟩
end MonoFront64141

namespace MonoFront64141
def Covers (T : W) (roots av : Finset W) (f : Wire) :=
  ∃ w∈stock roots av, Toward (obs T) f (obs w)

theorem in_stock {roots av : Finset W} {x} (hx : x∈av) : x∈stock roots av := by simp [stock,hx]
theorem covered_approx {T roots av f} {w} (h : w∈stock roots av) (eq : f=obs w) : Covers T roots av f :=
  ⟨w,h,eq ▸ toward_refl _ _⟩
theorem covers_mono {T roots av bv f} (sub : av⊆bv) (h : Covers T roots av f) : Covers T roots bv f := by
  obtain ⟨w,hw,ok⟩ := h
  refine ⟨w,?_,ok⟩
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hw ⊢
  exact hw.imp_right (fun e => e.imp_right (fun m => m.imp_right (fun z => sub z)))
theorem covers_const (T : W) (roots av : Finset W) (v : Bool) : Covers T roots av (fun _ => v) := by
  cases v
  · apply covered_approx (w:=0) (by simp [stock]); funext r; simp [obs]
  · apply covered_approx (w:=BitVec.allOnes 25) (by simp [stock]); funext r; simp only [obs,BitVec.getLsbD_allOnes,decide_eq_true r.isLt]
theorem word_idem (o : Bool) (a : W) : word o a a = a := by cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem word_const_left (o : Bool) (a b : W) (h : a=0 ∨ a=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem word_const_right (o : Bool) (a b : W) (h : b=0 ∨ b=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem prev_or_const {T roots p av} (front : Front T roots p av) {a} (h : a∈stock roots av) :
    a∈av ∨ (a=0 ∨ a=BitVec.allOnes 25) := by
  simp only [stock,Finset.mem_insert,Finset.mem_union] at h
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (front_root front h)
  · exact Or.inl h

theorem cover_gate {T roots p av a b} (front : Front T roots p av)
    (ca : Covers T roots av a) (cb : Covers T roots av b) (o : Bool) :
    ∃ j ≤ p+1, ∃ next, Front T roots j next ∧ av⊆next ∧ Covers T roots next (meetW o a b) := by
  obtain ⟨x,hx,ex⟩ := ca
  obtain ⟨y,hy,ey⟩ := cb
  have ok : Toward (obs T) (meetW o a b) (obs (word o x y)) := by
    rw [obs_word]; exact toward_comb ex ey o
  by_cases f : Fresh T roots av (word o x y)
  · have old : word o x y ∉ stock roots av := fun h => by simpa [better_self] using f _ h
    have forbid : ¬(word o x y = x ∨ word o x y = y) := fun h => by rcases h with e|e <;> apply old <;> simp_all
    have ax : x∈av := (prev_or_const front hx).resolve_right (fun h => forbid (word_const_left o x y h))
    have ay : y∈av := (prev_or_const front hy).resolve_right (fun h => forbid (word_const_right o x y h))
    have ne : x≠y := by rintro rfl; exact forbid (Or.inl (word_idem o x))
    exact ⟨_,Nat.le_refl _,_,Front.add front ax ay ne f,Finset.subset_insert _ _,
      _,in_stock (Finset.mem_insert_self _ _),ok⟩
  · unfold Fresh at f
    push_neg at f
    obtain ⟨w,hw,hit⟩ := f
    exact ⟨p,by omega,av,front,Finset.Subset.refl _,w,hw,toward_trans ok (better_sound (by cases h : better T w (word o x y) <;> simp_all))⟩

theorem finish_front {T roots p av} (front : Front T roots p av) (last : Covers T roots av (obs T))
    (nz : T≠0) (no : T≠BitVec.allOnes 25) : ∃ j ≤ p, ∃ st⊆roots, Live T roots j st := by
  obtain ⟨w,hw,ok⟩ := last
  have e : w=T := obs_inj (funext fun r => ok r rfl)
  subst w
  have mem := (prev_or_const front hw).resolve_right (fun h => h.elim nz no)
  simpa using front_back front (Finset.singleton_subset_iff.mpr mem) (Live.done (T:=T) (roots:=roots))
end MonoFront64141

namespace MonoContract64141

abbrev Row := Fin 25
abbrev Wire := Row → Bool

def comb (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def wcost (a : Wire) : Nat := by
  classical
  exact if Constant a then 1 else 0

noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum

def Avail (bank : List Wire) (a : Wire) : Prop := a ∈ bank ∨ Constant a

def Supply (bank xs : List Wire) : Prop := ∀ a ∈ xs, Avail bank a

def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, bank => bank = roots
  | p + 1, next => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ next = comb op a b :: bank

def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α :=
  if save then x :: xs else xs

def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op ka kb : Bool) (a b : Wire) (rest : List Wire),
      (a :: b :: rest).Perm zs ∧ Run goal s (comb op a b :: kept ka a (kept kb b rest))

lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) :
    Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id

lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using hb
  · simpa [comb] using hb
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using ha
  · simpa [comb] using ha
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩

lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb op a b) := by
  obtain ⟨v, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  cases op <;> exact ⟨_, rfl⟩

lemma extend_comb (roots : List Wire) {p bank a b} (op : Bool)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb op a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧
      q + wcost a + wcost b ≤ p + 1 + wcost (comb op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_const op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [wcost, ca, cb, both_const op ca cb]
    · simp [wcost, ca, cb]
    · simp [wcost, ca, cb]
    · exact (c.elim ca cb).elim
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, a, b, hp, ha, hb, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, ca, cb]⟩

lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) :
    wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]

theorem contraction {goal : Wire} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List Wire) {p bank}
    (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have he := (h.map wcost).sum_eq
      simpa [wmass] using he.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hp hsa hsb
    have ht : Supply T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc
        apply hs
        apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have he := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using he.symm
    have hcons : wmass (comb op a b :: kept ka a (kept kb b rest)) =
        wcost (comb op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩

def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)

lemma kept_map {α β : Type} (f : α → β) (k : Bool) (x : α) (l : List α) :
    (kept k x l).map f = kept k (f x) (l.map f) := by
  cases k <;> rfl

lemma restrict_comb (f : Row → Row) (op : Bool) (a b : Wire) :
    restrictW f (comb op a b) = comb op (restrictW f a) (restrictW f b) := by
  cases op <;> rfl

theorem restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have ht := ih tail
    simp only [List.map_cons, kept_map, restrict_comb] at ht
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f),
      by simpa using perm.map (restrictW f), ht⟩

def Toward (goal a b : Wire) : Prop := ∀ r, a r = goal r → b r = goal r

lemma toward_comb {goal a b a' b' : Wire} (op : Bool)
    (ha : Toward goal a a') (hb : Toward goal b b') :
    Toward goal (comb op a b) (comb op a' b') := by
  intro r
  have la := ha r
  have lb := hb r
  cases op <;> cases hg : goal r <;> cases h1 : a r <;> cases h2 : b r <;>
    simp_all [comb]

lemma toward_kept {goal a b : Wire} {xs ys : List Wire} (k : Bool)
    (h : Toward goal a b) (tail : List.Forall₂ (Toward goal) xs ys) :
    List.Forall₂ (Toward goal) (kept k a xs) (kept k b ys) := by
  cases k
  · exact tail
  · exact List.Forall₂.cons h tail

theorem run_toward {goal : Wire} {s ws reps} (h : Run goal s ws)
    (rel : List.Forall₂ (Toward goal) ws reps) : Run goal s reps := by
  induction s generalizing ws reps with
  | zero =>
    obtain ⟨aligned, pairs, perm⟩ := List.perm_comp_forall₂ h rel
    obtain ⟨r, rest, hr, hrest, eq⟩ := List.forall₂_cons_left_iff.mp pairs
    have empty := List.forall₂_nil_left_iff.mp hrest
    have same : r = goal := funext fun i => hr i rfl
    simpa [Run, eq, empty, same] using perm
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    obtain ⟨aligned, pairs, hp⟩ := List.perm_comp_forall₂ perm rel
    obtain ⟨a', xs, ha, hx, rfl⟩ := List.forall₂_cons_left_iff.mp pairs
    obtain ⟨b', rest', hb, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    have rel' := List.Forall₂.cons (toward_comb op ha hb)
      (toward_kept ka ha (toward_kept kb hb hrest))
    exact ⟨op, ka, kb, a', b', rest', hp, ih tail rel'⟩

theorem contraction_projected (f : Row → Row) {goal : Wire}
    (nc : ¬Constant (restrictW f goal)) {s ws reps} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank)
    (rel : List.Forall₂ (Toward (restrictW f goal)) (ws.map (restrictW f)) reps)
    (hs : Supply bank reps) :
    ∃ q next, Reach roots q next ∧ Avail next (restrictW f goal) ∧ q + wmass reps ≤ p + s :=
  contraction nc (run_toward (restrict_run f h) rel) roots hp hs

end MonoContract64141

namespace MonoFront64141

theorem reach_front {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank) :
    ∃ q≤p, ∃ av, Front T raw.toFinset q av ∧
      ∀ v, MonoContract64141.Avail bank v → Covers T raw.toFinset av v := by
  induction p generalizing bank with
  | zero =>
    change bank=raw.map obs at hr
    subst bank
    refine ⟨0,by omega,raw.toFinset,Front.start,?_⟩
    intro v own
    rcases own with hv|⟨b,rfl⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact covered_approx (w:=w) (in_stock (by simpa using hw)) rfl
    · exact covers_const _ _ _ _
  | succ p ih =>
    obtain ⟨o,prev,a,b,hr,ha,hb,rfl⟩ := hr
    obtain ⟨q,hq,av,front,covered⟩ := ih hr
    obtain ⟨j,hj,next,nf,sub,cover⟩ := cover_gate front (covered _ ha) (covered _ hb) o
    refine ⟨j,by omega,next,nf,?_⟩
    intro v hv
    rcases hv with hv|hc
    · rcases List.mem_cons.mp hv with rfl|hm
      · exact cover
      · exact covers_mono sub (covered _ (Or.inl hm))
    · exact covers_mono sub (covered _ (Or.inr hc))

theorem reach_live {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank)
    (last : MonoContract64141.Avail bank (obs T)) (nz : T≠0) (no : T≠BitVec.allOnes 25) :
    ∃ j ≤ p, ∃ st⊆raw.toFinset, Live T raw.toFinset j st := by
  obtain ⟨q,hq,av,front,ok⟩ := reach_front (T:=T) hr
  obtain ⟨j,hj,st,hs,l⟩ := finish_front front (ok _ last) nz no
  exact ⟨j,by omega,st,hs,l⟩

open PEqualNP.CircuitLowerBounds
def rd (ws : List Wire) (i : Nat) : Wire := ws.getD i (fun _ => false)
def gateWire (ws : List Wire) (g : Gate) : Wire :=
  fun r => g.op.eval (g.inputs.map fun j => rd ws j r)
def wireStep (ws : List Wire) (g : Gate) := ws ++ [gateWire ws g]
def boolStep (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun j => ws.getD j false)]
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length≤2

theorem rd_available {ws bank : List Wire} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (i : Nat) :
    MonoContract64141.Avail bank (rd ws i) := by
  unfold rd List.getD
  cases h : ws[i]? with
  | none => exact Or.inr ⟨false,rfl⟩
  | some v => exact carry _ (List.mem_of_getElem? h)

theorem input_pair {ws : List Wire} {g : Gate} (leg : legal g) {bank} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) :
    ∃ o a b, MonoContract64141.Avail bank a ∧ MonoContract64141.Avail bank b ∧
      gateWire ws g=MonoContract64141.comb o a b := by
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,sz⟩ := leg
  rcases ops with rfl|rfl
  · cases args with
    | nil => exact ⟨false,fun _ => true,fun _ => true,Or.inr ⟨true,rfl⟩,Or.inr ⟨true,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨false,rd ws i,fun _ => true,rd_available carry _,Or.inr ⟨true,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨false,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩
  · cases args with
    | nil => exact ⟨true,fun _ => false,fun _ => false,Or.inr ⟨false,rfl⟩,Or.inr ⟨false,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨true,rd ws i,fun _ => false,rd_available carry _,Or.inr ⟨false,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨true,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩

theorem circuit_reach_aux {roots p bank ws} (hr : MonoContract64141.Reach roots p bank)
    (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (gs : List Gate) (lg : ∀ g∈gs,legal g) :
    ∃ st, MonoContract64141.Reach roots (p+gs.length) st ∧
      ∀ w∈gs.foldl wireStep ws, MonoContract64141.Avail st w := by
  induction gs generalizing p bank ws with
  | nil => exact ⟨bank,hr,carry⟩
  | cons g gs ih =>
    obtain ⟨o,a,b,ha,hb,eq⟩ := input_pair (lg g (by simp)) carry
    let st := gateWire ws g :: bank
    have ext : MonoContract64141.Reach roots (p+1) st := ⟨o,bank,a,b,hr,ha,hb,by rw [←eq]⟩
    have supplies : ∀ w∈wireStep ws g, MonoContract64141.Avail st w := by
      intro w hw
      rcases List.mem_append.mp hw with m|m
      · exact MonoContract64141.avail_cons _ (carry _ m)
      · obtain rfl := List.mem_singleton.mp m; exact Or.inl List.mem_cons_self
    obtain ⟨s,hs,ho⟩ := ih ext supplies (fun g h => lg g (List.mem_cons_of_mem _ h))
    exact ⟨s,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs,ho⟩

theorem eval_rd (ws : List Wire) (i : Nat) (r : Row) : (ws.map (fun v => v r)).getD i false=rd ws i r := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => cases i with | zero => rfl | succ i => exact ih _
theorem eval_step (ws : List Wire) (g : Gate) (r : Row) :
    (wireStep ws g).map (fun v => v r)=boolStep (ws.map fun v => v r) g := by
  simp only [wireStep,boolStep,gateWire,List.map_append,List.map_cons,List.map_nil,eval_rd]
theorem eval_scan (gs : List Gate) (ws : List Wire) (r : Row) :
    (gs.foldl wireStep ws).map (fun v => v r)=gs.foldl boolStep (ws.map fun v => v r) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons,ih,eval_step]
end MonoFront64141

namespace MonoFront64141

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def Dead (T : W) (raw : List W) (k : Nat) (ws : List W) :=
  ∀ t ≤ k, ¬Live T raw.toFinset t ws.toFinset
def canGate (T : W) (raw ws : List W) (z : W) :=
  !((0 :: BitVec.allOnes 25 :: raw ++ ws).any fun u => better T u z)
theorem gate_enabled {T raw ws z} (hf : Fresh T (List.toFinset raw) (List.toFinset ws) z) :
    canGate T raw ws z=true := by
  simp only [canGate,Bool.not_eq_true',List.any_eq_false]
  intro u hu
  simp [hf u (by simpa [stock] using hu)]

def nextOK (T : W) (raw : List W) (k : Nat) (ws : List W) (check : List W → Bool) :=
  !(ws.contains T) && (pairs ws).all fun (a,b,other) =>
    [false,true].all fun o =>
      let z := word o a b
      !(canGate T raw ws z) ||
        (keepChoices a b other).all fun r => decide (k+1 < r.length+1) || check (z::r)

theorem word_comm (o : Bool) (a b : W) : word o a b=word o b a := by
  cases o <;> simp [word,BitVec.and_comm,BitVec.or_comm]

theorem live_zero_shape {T roots S} (h : Live T roots 0 S) : S={T} := by cases h; rfl
theorem live_succ_shape {T roots S t} (h : Live T roots (t+1) S) :
    ∃ (r : Finset W) (a b : W) (o : Bool), a≠b ∧ Fresh T roots S (word o a b) ∧
      Live T roots t (insert (word o a b) r) ∧ S=insert a (insert b r) := by
  cases h with | join e f c => exact ⟨_,_,_,_,e,f,c,rfl⟩

theorem next_dead {T raw k ws check} (nd : ws.Nodup) (ok : nextOK T raw k ws check=true)
    (sound : ∀ s, s.Nodup → check s=true → Dead T raw k s) : Dead T raw (k+1) ws := by
  intro t ht h
  simp only [nextOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have out : T∉ws := by simpa using ok.1
  cases t with
  | zero =>
    have e : ws.toFinset={T} := live_zero_shape h
    apply out; exact List.mem_toFinset.mp (e ▸ Finset.mem_singleton_self T)
  | succ t =>
    obtain ⟨r,a,b,o,ne,hf,tail,hs⟩ := live_succ_shape h
    have ha : a∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have hb : b∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have act : ∀ (x y : W) (l : List W), (x,y,l)∈pairs ws →
        ws.Perm (x::y::l) → ws.toFinset=insert x (insert y r) →
        word o x y=word o a b → False := by
      intro x y l mem perm eq zw
      obtain ⟨rest,hrest,drest,hr⟩ := recover_kept perm nd eq
      have znot : word o a b∉rest := by
        intro hz
        have hw : word o a b∈ws.toFinset := by rw [eq]; simp [←hr,hz]
        have f := hf (word o a b) (in_stock hw)
        simp [better_self] at f
      have dn : (word o a b::rest).Nodup := List.nodup_cons.mpr ⟨znot,drest⟩
      have tail' : Live T raw.toFinset t (word o a b::rest).toFinset := by simpa [hr] using tail
      have width := live_width tail'
      rw [List.toFinset_card_of_nodup dn] at width
      have lean : ¬ k+1 < rest.length+1 := by simp at width; omega
      have gates := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ mem) o (by cases o <;> simp)
      rw [zw] at gates
      simp only [gate_enabled hf,Bool.not_true,Bool.false_or] at gates
      have hit := List.all_eq_true.mp gates _ hrest
      simp [lean] at hit
      exact sound _ dn hit t (by omega) tail'
    obtain ⟨l,mem,pm⟩ := pick_two ha hb ne
    rcases mem with m|m
    · exact act _ _ _ m pm hs rfl
    · exact act _ _ _ m (pm.trans (List.Perm.swap _ _ _)) (hs.trans (Finset.insert_comm _ _ _)) (word_comm _ _ _)

def counter (T : W) (p n : Row) (ws : List W) :=
  obs T p && !obs T n && !(ws.any fun w => obs w p && !obs w n)
theorem counter_dead {T raw k p n ws} (hit : counter T p n ws=true) : Dead T raw k ws := by
  intro t ht h
  simp only [counter,Bool.and_eq_true,Bool.not_eq_true'] at hit
  obtain ⟨w,hw,ea,eb⟩ := live_sep h hit.1.1 hit.1.2
  have wh := List.any_eq_false.mp hit.2 w (List.mem_toFinset.mp hw)
  simp [ea,eb] at wh

def baseOK (T : W) (ws : List W) := !ws.contains T
theorem base_dead {T raw ws} (ok : baseOK T ws=true) : Dead T raw 0 ws := by
  intro t ht h
  have e : t=0 := by omega
  subst t
  have he : ws.toFinset={T} := live_zero_shape h
  have hm : T∈ws := List.mem_toFinset.mp (he ▸ Finset.mem_singleton_self _)
  simp [baseOK,hm] at ok
end MonoFront64141

namespace MonoSlice64141

open MonoContract64141
open MonoFront64141 (W obs word obs_word Live Fresh stock better better_self better_sound obs_inj)

private lemma live_to_run_aux {T roots t S}
    (live : Live T roots t S) {ws : List W} (nd : ws.Nodup)
    (eqv : ws.toFinset = S) : Run (obs T) t (ws.map obs) := by
  induction live generalizing ws with
  | done =>
    have perm : [T].Perm ws :=
      List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact perm.map _
  | @join s rest a b op ne fresh tail ih =>
    let z := word op a b
    have zFresh : z ∉ insert a (insert b rest) := by
      intro hz
      have hzStock : z ∈ stock roots (insert a (insert b rest)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
      have hf := fresh z hzStock
      rw [better_self] at hf
      contradiction
    let base := ((rest.erase a).erase b).toList
    let ka := decide (a ∈ rest)
    let kb := decide (b ∈ rest)
    let survivors := kept ka a (kept kb b base)
    have hBase : base.toFinset = (rest.erase a).erase b := by simp [base]
    have noA : a ∉ base := by simp [base]
    have noB : b ∉ base := by simp [base]
    have nBase : base.Nodup := Finset.nodup_toList _
    have nSurvivors : survivors.Nodup := by
      cases ha : ka <;> cases hb : kb <;> simp [survivors, kept, ha, hb, nBase, noA, noB, ne]
    have hSurvivors : survivors.toFinset = rest := by
      have keepSet (c : Bool) (x : W) (l : List W) :
          (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b base)).toFinset = rest
      rw [keepSet, keepSet, hBase]
      ext x
      by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
        by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [ka, kb]
    have noZ : z ∉ survivors := by
      intro hz
      have hm : z ∈ rest := hSurvivors ▸ List.mem_toFinset.mpr hz
      exact zFresh (by simp [hm])
    have mapped := ih (ws := z :: survivors)
      (List.nodup_cons.mpr ⟨noZ, nSurvivors⟩) (by simp [z, hSurvivors])
    have perm : (a :: b :: base).Perm ws := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [ne, noA, noB, nBase]) nd
      rw [eqv]
      ext x
      by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all
    change Run (obs T) s ((z :: kept ka a (kept kb b base)).map obs) at mapped
    simp only [List.map_cons, kept_map, z, obs_word] at mapped
    exact ⟨op, ka, kb, obs a, obs b, base.map obs, perm.map _, mapped⟩

theorem live_to_run {T roots t} {ws : List W}
    (live : Live T roots t ws.toFinset) (nd : ws.Nodup) :
    Run (obs T) t (ws.map obs) :=
  live_to_run_aux live nd rfl

def pickRow (rows : List Nat) (i : Row) : Row :=
  ⟨rows.getD i.val 0 % 25, Nat.mod_lt _ (by decide)⟩

def projectWord (rows : List Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Row => obs w (pickRow rows i)))).cast (by simp)

lemma obs_projectWord (rows : List Nat) (w : W) :
    obs (projectWord rows w) = restrictW (pickRow rows) (obs w) := by
  funext r
  change (projectWord rows w).getLsbD r.val = obs w (pickRow rows r)
  unfold projectWord
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]

def ones : W := BitVec.allOnes 25

lemma obs_zero : obs (0 : W) = (fun _ => false) := by
  funext r
  simp [obs]

lemma obs_ones : obs ones = (fun _ => true) := by
  funext r
  simp only [obs, ones, BitVec.getLsbD_allOnes, r.isLt, decide_true]

def constWord (w : W) : Bool := w == 0 || w == ones

lemma constWord_sound {w : W} (h : constWord w = true) : Constant (obs w) := by
  simp only [constWord, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨false, obs_zero⟩
  · exact ⟨true, obs_ones⟩

lemma constWord_complete {w : W} (h : Constant (obs w)) : constWord w = true := by
  obtain ⟨b, hb⟩ := h
  cases b
  · have eq := obs_inj (hb.trans obs_zero.symm)
    simp [constWord, eq]
  · have eq := obs_inj (hb.trans obs_ones.symm)
    simp [constWord, eq]

lemma nonconstant_of_word {w : W} (h : constWord w = false) : ¬Constant (obs w) := by
  intro hc
  rw [constWord_complete hc] at h
  contradiction

def constCount (ws : List W) : Nat := ws.countP constWord

lemma wmass_obs (ws : List W) : wmass (ws.map obs) = constCount ws := by
  classical
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change wcost (obs w) + wmass (ws.map obs) = (w :: ws).countP constWord
    rw [ih, List.countP_cons]
    cases h : constWord w with
    | false => simp [wcost, constCount, nonconstant_of_word h]
    | true => simp [wcost, constCount, constWord_sound h, Nat.add_comm]

def numAvail (bank : List W) (w : W) : Bool := constWord w || bank.contains w

lemma numAvail_sound {bank : List W} {w : W} (h : numAvail bank w = true) :
    Avail (bank.map obs) (obs w) := by
  simp only [numAvail, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hc | hm
  · exact Or.inr (constWord_sound hc)
  · exact Or.inl (List.mem_map_of_mem hm)

abbrev Prefix := List (Bool × Nat × Nat)

def prefixGate (bank : List W) (gate : Bool × Nat × Nat) : W :=
  word gate.1 (bank.getD gate.2.1 0) (bank.getD gate.2.2 0)

def prefixBank (bank : List W) : Prefix → List W
  | [] => bank
  | gate :: gates => prefixBank (prefixGate bank gate :: bank) gates

private lemma prefixGet_avail (bank : List W) (i : Nat) :
    Avail (bank.map obs) (obs (bank.getD i 0)) := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : bank[i]? with
  | none => exact Or.inr ⟨false, obs_zero⟩
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? hi))

lemma prefix_reach_append (program : Prefix) (roots : List Wire) {p : Nat} {bank : List W}
    (reach : Reach roots p (bank.map obs)) :
    Reach roots (p + program.length) ((prefixBank bank program).map obs) := by
  induction program generalizing p bank with
  | nil => simpa [prefixBank] using reach
  | cons gate tail ih =>
    obtain ⟨op, i, j⟩ := gate
    have ext : Reach roots (p + 1) ((prefixGate bank (op,i,j) :: bank).map obs) := by
      refine ⟨op, _, _, _, reach, prefixGet_avail bank i, prefixGet_avail bank j, ?_⟩
      simp only [prefixGate, List.map_cons, obs_word]
      rfl
    simpa [prefixBank, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ext

theorem prefix_reach (roots : List W) (program : Prefix) :
    Reach (roots.map obs) program.length ((prefixBank roots program).map obs) := by
  simpa using prefix_reach_append program (roots.map obs) (p := 0) (bank := roots) rfl

def Lower (roots : List W) (goal : W) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs goal) → L ≤ p

def repsCheck (rows : List Nat) (goal : W) (bank : List W) : List W → List W → Bool
  | [], [] => true
  | w :: ws, r :: reps => better goal r (projectWord rows w) && numAvail bank r &&
      repsCheck rows goal bank ws reps
  | _, _ => false

lemma repsCheck_sound {rows : List Nat} {goal : W} {bank ws reps : List W}
    (check : repsCheck rows goal bank ws reps = true) :
    List.Forall₂ (Toward (obs goal)) ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs)
      ∧ Supply (bank.map obs) (reps.map obs) := by
  induction ws generalizing reps with
  | nil =>
    cases reps with
    | nil => exact ⟨List.Forall₂.nil, by simp [Supply]⟩
    | cons r rs => simp [repsCheck] at check
  | cons w ws ih =>
    cases reps with
    | nil => simp [repsCheck] at check
    | cons r rs =>
      simp only [repsCheck, Bool.and_eq_true] at check
      obtain ⟨⟨hbetter, havail⟩, htail⟩ := check
      obtain ⟨paired, supplied⟩ := ih htail
      have head : Toward (obs goal) (restrictW (pickRow rows) (obs w)) (obs r) := by
        rw [← obs_projectWord]
        exact better_sound hbetter
      refine ⟨List.Forall₂.cons head paired, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact numAvail_sound havail
      · exact supplied w hw

def sliceCheck (rows : List Nat) (parent child : W) (roots : List W)
    (program : Prefix) (ws reps : List W) (c : Nat) : Bool :=
  rows.length == 25 && projectWord rows parent == child && !constWord child &&
    repsCheck rows child (prefixBank roots program) ws reps && decide (c ≤ constCount reps)

theorem slice_bound_of_check {rows : List Nat} {parent child : W} {roots : List W}
    {program : Prefix} {ws reps : List W} {c L : Nat}
    (ok : sliceCheck rows parent child roots program ws reps c = true)
    (lower : Lower roots child L)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup) :
    L + c ≤ t + program.length := by
  simp only [sliceCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, hgoal⟩, hn⟩, hcheck⟩, hmass⟩ := ok
  have nchild : ¬Constant (obs child) := nonconstant_of_word (by simpa using hn)
  have goalEq := (obs_projectWord rows parent).symm.trans (congrArg obs hgoal)
  have nc : ¬Constant (restrictW (pickRow rows) (obs parent)) := by simpa only [goalEq] using nchild
  obtain ⟨paired, supplied⟩ := repsCheck_sound hcheck
  have related :
      List.Forall₂ (Toward (restrictW (pickRow rows) (obs parent)))
        ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs) := by
    simpa only [goalEq] using paired
  obtain ⟨q, next, hreach, havail, hbound⟩ :=
    contraction_projected (pickRow rows) nc (live_to_run live nd) (roots.map obs)
      (prefix_reach roots program) related supplied
  have lb := lower q next hreach (by simpa only [goalEq] using havail)
  rw [wmass_obs] at hbound
  omega

structure BoundPool where
  rows : List Nat
  target : W
  roots : List W
  program : Prefix
  bank : List W
  lower : Nat
  deriving Inhabited

def validPool (parent : W) (pool : BoundPool) : Bool :=
  pool.rows.length == 25 && projectWord pool.rows parent == pool.target &&
    !constWord pool.target && pool.bank == prefixBank pool.roots pool.program

end MonoSlice64141

namespace MonoDirect64141

open MonoContract64141 MonoSlice64141
open MonoFront64141 (W obs word obs_word Live better better_self better_sound obs_inj)

def betterOn (mask goal a z : W) : Bool :=
  better goal (a &&& mask) (z &&& mask)

lemma better_complete {T a z : W} (h : Toward (obs T) (obs z) (obs a)) :
    better T a z = true := by
  simp only [better, Bool.and_eq_true, beq_iff_eq]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have hv := h ⟨i,hi⟩ <;>
    cases ha : a.getLsbD i <;> cases hz : z.getLsbD i <;> cases ht : T.getLsbD i <;>
    simp_all [obs]

lemma rows_in_mask {rows : List Nat} {mask : W}
    (covers : projectWord rows mask = ones) (r : Row) :
    obs mask (pickRow rows r) = true := by
  have eq := congrArg obs covers
  rw [obs_projectWord, obs_ones] at eq
  exact congrFun eq r

lemma obs_mask {w mask : W} {r : Row} (cover : obs mask r = true) :
    obs (w &&& mask) r = obs w r := by
  change obs (word false w mask) r = obs w r
  rw [obs_word]
  simp [MonoFront64141.meetW, cover]

lemma betterOn_project {rows : List Nat} {mask goal child a z : W}
    (cover : projectWord rows mask = ones)
    (target : projectWord rows goal = child)
    (good : betterOn mask goal a z = true) :
    Toward (obs child) (obs (projectWord rows z)) (obs (projectWord rows a)) := by
  rw [obs_projectWord rows z, obs_projectWord rows a, ← target, obs_projectWord rows goal]
  intro r h
  have hMask := rows_in_mask cover r
  have hBetter := better_sound good (pickRow rows r)
  rw [obs_mask hMask, obs_mask hMask] at hBetter
  exact hBetter h

lemma projectWord_zero (rows : List Nat) : projectWord rows (0 : W) = 0 := by
  apply obs_inj
  rw [obs_projectWord, obs_zero]
  rfl

lemma projectWord_ones (rows : List Nat) : projectWord rows ones = ones := by
  apply obs_inj
  rw [obs_projectWord, obs_ones]
  rfl

structure DirectPool where
  data : BoundPool
  parent : W
  mask : W
  lifts : List (W × W)
  deriving Inhabited

def liftCheck (pool : DirectPool) (pair : W × W) : Bool :=
  numAvail pool.data.bank pair.1 &&
    better pool.data.target pair.1 (projectWord pool.data.rows pair.2)

def validDirectPool (parent : W) (pool : DirectPool) : Bool :=
  validPool parent pool.data && pool.parent == parent &&
    projectWord pool.data.rows pool.mask == ones && pool.lifts.all (liftCheck pool)

def chooseDirectRep (pool : DirectPool) (w : W) : Option W :=
  if betterOn pool.mask pool.parent 0 w then some 0
  else if betterOn pool.mask pool.parent ones w then some ones
  else (pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w)).map Prod.fst

private lemma chooseDirectRep_lift {pool : DirectPool} {w r : W}
    (lifted : pool.lifts.all (liftCheck pool) = true)
    (found : chooseDirectRep pool w = some r) :
    ∃ lift : W, betterOn pool.mask pool.parent lift w = true ∧
      numAvail pool.data.bank r = true ∧
      better pool.data.target r (projectWord pool.data.rows lift) = true := by
  by_cases h0 : betterOn pool.mask pool.parent 0 w = true
  · rw [chooseDirectRep, ite_eq_left h0] at found
    have eq := Option.some.inj found
    subst r
    exact ⟨0, h0, by simp [numAvail, constWord], by rw [projectWord_zero, better_self]⟩
  · by_cases h1 : betterOn pool.mask pool.parent ones w = true
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_left h1] at found
      have eq := Option.some.inj found
      subst r
      exact ⟨ones, h1, by simp [numAvail, constWord], by rw [projectWord_ones, better_self]⟩
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_right h1] at found
      cases hp : pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w) with
      | none => simp [hp] at found
      | some pair =>
        rw [hp] at found
        have eq : pair.1 = r := Option.some.inj found
        subst r
        have checked := List.all_eq_true.mp lifted pair (List.mem_of_find?_eq_some hp)
        simp only [liftCheck, Bool.and_eq_true] at checked
        have hit : betterOn pool.mask pool.parent pair.2 w = true :=
          List.find?_some (p := fun a : W × W => betterOn pool.mask pool.parent a.2 w) hp
        exact ⟨pair.2, hit, checked.1, checked.2⟩

lemma chooseDirectRep_sound {parent : W} {pool : DirectPool} {w r : W}
    (valid : validDirectPool parent pool = true) (found : chooseDirectRep pool w = some r) :
    better pool.data.target r (projectWord pool.data.rows w) = true ∧
      numAvail pool.data.bank r = true := by
  simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨poolValid, parentEq⟩, covered⟩, lifted⟩ := valid
  simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
  obtain ⟨⟨⟨_, target⟩, _⟩, _⟩ := poolValid
  obtain ⟨lift, direct, avail, agrees⟩ := chooseDirectRep_lift lifted found
  rw [parentEq] at direct
  have h := betterOn_project covered target direct
  exact ⟨better_complete (fun row hr => better_sound agrees row (h row hr)), avail⟩

def directReps (pool : DirectPool) : List W → Option (List W)
  | [] => some []
  | w :: ws => do
      let r ← chooseDirectRep pool w
      let rs ← directReps pool ws
      pure (r :: rs)

lemma directReps_sound {parent : W} {pool : DirectPool} {ws reps : List W}
    (valid : validDirectPool parent pool = true)
    (found : directReps pool ws = some reps) :
    repsCheck pool.data.rows pool.data.target pool.data.bank ws reps = true := by
  induction ws generalizing reps with
  | nil =>
    simp [directReps] at found
    subst reps
    rfl
  | cons w ws ih =>
    cases h1 : chooseDirectRep pool w with
    | none => simp [directReps, h1] at found
    | some r =>
      cases h2 : directReps pool ws with
      | none => simp [directReps, h1, h2] at found
      | some rs =>
        simp [directReps, h1, h2] at found
        subst reps
        have hr := chooseDirectRep_sound valid h1
        simp [repsCheck, hr.1, hr.2, ih h2]

def directPoolCut (pool : DirectPool) (cap : Nat) (ws : List W) : Bool :=
  match directReps pool ws with
  | none => false
  | some reps => decide (cap + pool.data.program.length < pool.data.lower + constCount reps)

theorem directPoolCut_sound {parent : W} {pool : DirectPool} {cap : Nat} {ws : List W}
    (valid : validDirectPool parent pool = true)
    (lower : Lower pool.data.roots pool.data.target pool.data.lower)
    (cut : directPoolCut pool cap ws = true)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup)
    (fits : t ≤ cap) : False := by
  cases h : directReps pool ws with
  | none => simp [directPoolCut, h] at cut
  | some reps =>
    have hlt : cap + pool.data.program.length < pool.data.lower + constCount reps := by
      simpa [directPoolCut, h] using cut
    have checked := directReps_sound valid h
    simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
    have poolValid := valid.1.1.1
    simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
    obtain ⟨⟨⟨hlen, hgoal⟩, hnon⟩, hbank⟩ := poolValid
    have ok : sliceCheck pool.data.rows parent pool.data.target pool.data.roots
        pool.data.program ws reps (constCount reps) = true := by
      unfold sliceCheck
      rw [← hbank]
      simp [hlen, hgoal, hnon, checked]
    have bound := slice_bound_of_check ok lower live nd
    omega

end MonoDirect64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141
abbrev Judge := List W → Bool
def Valid (T : W) (raw : List W) (k : Nat) (f : Judge) :=
  ∀ ws, ws.Nodup → f ws=true → Dead T raw k ws
def failPair (T : W) (pairs : List (Row × Row)) (ws : List W) :=
  pairs.any fun (a,b) => counter T a b ws
theorem failPair_sound {T raw k ps} : Valid T raw k (failPair T ps) := by
  intro ws nd hit
  obtain ⟨⟨a,b⟩,_,yes⟩ := List.any_eq_true.mp hit
  exact counter_dead yes
def widthTest (k : Nat) (ws : List W) := decide (k+1 < ws.length)
theorem width_valid {T raw k} : Valid T raw k (widthTest k) := by
  intro ws nd yes t ht h
  have w := live_width h
  rw [List.toFinset_card_of_nodup nd] at w
  have too : k+1 < ws.length := of_decide_eq_true yes
  omega
theorem or_valid {T raw k f g} (hf : Valid T raw k f) (hg : Valid T raw k g) :
    Valid T raw k (fun ws => f ws || g ws) := by
  intro ws nd hit
  rcases Bool.or_eq_true_iff.mp hit with h|h
  · exact hf _ nd h
  · exact hg _ nd h

def rootCheck (raw : List W) (test : Judge) := raw.sublists.all test
theorem root_lower {T raw L} (nd : raw.Nodup) (nz : T≠0) (no : T≠BitVec.allOnes 25)
    {test : Judge} (check : rootCheck raw test=true) (good : Valid T raw L test) :
    Lower raw T (L+1) := by
  intro p bank reach last
  by_contra! small
  obtain ⟨j,hj,S,sub,live⟩ := reach_live reach last nz no
  let ws := raw.filter (fun w => decide (w∈S))
  have n : ws.Nodup := nd.filter _
  have m : ws∈raw.sublists := List.mem_sublists.mpr List.filter_sublist
  have eq : ws.toFinset=S := by
    ext x
    constructor
    · intro hx; simpa [ws] using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    · intro hx; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hx),by simp [hx]⟩)
  exact good _ n (List.all_eq_true.mp check _ m) j (by omega) (eq ▸ live)

def brute (T : W) (raw : List W) (ps : List (Row × Row)) : Nat → Judge
  | 0 => baseOK T
  | k+1 => fun ws => widthTest (k+1) ws || failPair T ps ws ||
    nextOK T raw k ws (brute T raw ps k)
theorem brute_valid (T : W) (raw : List W) (ps : List (Row × Row)) (k : Nat) : Valid T raw k (brute T raw ps k) := by
  induction k with
  | zero => exact fun _ _ hit => base_dead hit
  | succ k ih =>
    apply or_valid (or_valid width_valid failPair_sound)
    exact fun _ nd ok => next_dead nd ok ih

def poolValid {T raw k} (p : DirectPool) (h : validDirectPool T p=true)
    (lb : Lower p.data.roots p.data.target p.data.lower) : Valid T raw k (directPoolCut p k) :=
  fun _ nd cut _ le live => directPoolCut_sound h lb cut live nd le
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141
inductive MapTree (α : Type) where
  | nil
  | node (key : Nat) (v : α) (left right : MapTree α)
  deriving Inhabited
def MapTree.find? {α} (k : Nat) : MapTree α → Option α
  | .nil => none
  | .node c x l r => if k=c then some x else if k<c then l.find? k else r.find? k
def MapTree.all {α} (p : α → Bool) : MapTree α → Bool
  | .nil => true
  | .node _ x l r => p x && l.all p && r.all p
def MapTree.Every {α} (p : α → Prop) : MapTree α → Prop
  | .nil => True
  | .node _ x l r => p x ∧ l.Every p ∧ r.Every p
theorem MapTree.map_valid {α} {l : MapTree α} {p : α → Bool} {q : α → Prop}
    (eval : l.all p=true) (act : ∀ x, p x=true → q x) : l.Every q := by
  induction l with
  | nil => trivial
  | node k x a b ha hb =>
    simp only [all,Bool.and_eq_true] at eval
    exact ⟨act _ eval.1.1,ha eval.1.2,hb eval.2⟩
theorem MapTree.member {α p k} {t : MapTree α} {v} (h : t.Every p) (m : t.find? k=some v) : p v := by
  induction t with
  | nil => simp [find?] at m
  | node c z a b ha hb =>
    simp only [find?] at m
    split at m
    · obtain rfl:=Option.some.inj m; exact h.1
    · split at m
      · exact ha h.2.1 m
      · exact hb h.2.2 m

structure PlanNode where
  ws : List W
  pairs : List (Row × Row)
  pools : List Nat
  deriving Inhabited
def stateHash (ws : List W) := ws.foldl (fun h w => h+(w.toNat+71)^3) 0
def memberTest (tab : MapTree PlanNode) (ws : List W) :=
  match tab.find? (stateHash ws) with
  | none => false
  | some n => decide (ws.toFinset=n.ws.toFinset)
def Consistent (T : W) (raw : List W) (k : Nat) (tab : MapTree PlanNode) :=
  tab.Every fun n => Dead T raw k n.ws
theorem table_valid {T raw k tab} (cover : Consistent T raw k tab) : Valid T raw k (memberTest tab) := by
  intro ws nd hit
  unfold memberTest at hit
  split at hit
  · contradiction
  next node e =>
    have same := of_decide_eq_true hit
    intro t le run
    exact MapTree.member cover e t le (same ▸ run)

structure Annotated where
  item : DirectPool
  low : Lower item.data.roots item.data.target item.data.lower

def poolDBValid (T : W) (db : MapTree Annotated) := db.Every fun p => validDirectPool T p.item=true
def usePool (db : MapTree Annotated) (cap : Nat) (id : Nat) (ws : List W) :=
  match db.find? id with | none => false | some p => directPoolCut p.item cap ws
theorem usePool_valid {T raw k db id} (ok : poolDBValid T db) : Valid T raw k (usePool db k id) := by
  intro ws nd hit
  unfold usePool at hit
  split at hit
  · contradiction
  next p e =>
    have v : validDirectPool T p.item=true := MapTree.member (p:=fun q : Annotated => validDirectPool T q.item=true) ok e
    exact poolValid p.item v p.low _ nd hit
def known (db : MapTree Annotated) (T : W) (k : Nat) (next : Judge) (node : PlanNode) (ws : List W) :=
  failPair T node.pairs ws || next ws || node.pools.any (fun i => usePool db k i ws)
theorem known_valid {T raw k next db} (np : Valid T raw k next) (ok : poolDBValid T db) (node) :
    Valid T raw k (known db T k next node) := by
  apply or_valid (or_valid failPair_sound np)
  intro ws nd hit
  obtain ⟨i,_,cut⟩ := List.any_eq_true.mp hit
  exact usePool_valid ok _ nd cut

def stepTest (db : MapTree Annotated) (T : W) (raw : List W) (k : Nat) (next : Judge) (node : PlanNode) :=
  decide node.ws.Nodup && nextOK T raw k node.ws (known db T k next node)
theorem level_sound {T raw k db next tab} (n : Valid T raw k next) (p : poolDBValid T db)
    (h : tab.all (stepTest db T raw k next)=true) : Consistent T raw (k+1) tab := by
  apply MapTree.map_valid h
  intro node yes
  simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact next_dead yes.1 yes.2 (known_valid n p node)
end MonoFront64141

namespace MonoAuto64141

open MonoContract64141 MonoSlice64141 MonoDirect64141
open MonoFront64141 (W obs word obs_word Live Fresh stock better better_sound obs_inj Dead)

def rowPermCheck (rows : List Nat) : Bool :=
  rows.length == 25 && (List.finRange 25).all (fun r => rows.contains r.val)

lemma pickRow_surj {rows : List Nat} (ok : rowPermCheck rows = true) :
    Function.Surjective (pickRow rows) := by
  simp only [rowPermCheck, Bool.and_eq_true, beq_iff_eq] at ok
  intro r
  have hc := List.all_eq_true.mp ok.2 r (by simp)
  have hm : r.val ∈ rows := by simpa using hc
  obtain ⟨i, h, got⟩ := List.mem_iff_getElem.mp hm
  have hi : i < 25 := ok.1 ▸ h
  refine ⟨⟨i,hi⟩, Fin.ext ?_⟩
  change rows.getD i 0 % 25 = r.val
  rw [List.getD_eq_getElem?_getD, getElem?_pos rows i h, Option.getD_some, got,
    Nat.mod_eq_of_lt r.isLt]

lemma projectWord_injective {rows : List Nat} (surj : Function.Surjective (pickRow rows)) :
    Function.Injective (projectWord rows) := by
  intro a b eq
  apply obs_inj
  funext r
  obtain ⟨i, hi⟩ := surj r
  have same := congrArg obs eq
  rw [obs_projectWord, obs_projectWord] at same
  have at_i := congrFun same i
  simpa [restrictW, hi] using at_i

lemma projectWord_comb (rows : List Nat) (op : Bool) (a b : W) :
    projectWord rows (word op a b) = word op (projectWord rows a) (projectWord rows b) := by
  apply obs_inj
  rw [obs_projectWord, obs_word, obs_word, obs_projectWord, obs_projectWord]
  cases op <;> rfl

lemma better_projectWord_iff {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T a z : W} :
    better (projectWord rows T) (projectWord rows a) (projectWord rows z) = true ↔
      better T a z = true := by
  constructor
  · intro good
    apply better_complete
    intro r eq
    obtain ⟨i, hi⟩ := surj r
    have h := better_sound good
    rw [obs_projectWord, obs_projectWord, obs_projectWord] at h
    exact (by simpa [restrictW, hi] using h i (by simpa [restrictW, hi] using eq))
  · intro good
    apply better_complete
    rw [obs_projectWord, obs_projectWord, obs_projectWord]
    intro i eq
    exact better_sound good (pickRow rows i) eq

lemma projectWord_stock (rows : List Nat) (roots av : Finset W) :
    (stock roots av).image (projectWord rows) =
      stock (roots.image (projectWord rows)) (av.image (projectWord rows)) := by
  simp only [stock, Finset.image_insert, Finset.image_union]
  rw [projectWord_zero]
  change insert (0 : W) (insert (projectWord rows ones) _) = insert (0 : W) (insert ones _)
  rw [projectWord_ones]

lemma fresh_projectWord {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T roots av z} (fresh : Fresh T roots av z) :
    Fresh (projectWord rows T) (roots.image (projectWord rows))
      (av.image (projectWord rows)) (projectWord rows z) := by
  intro u hm
  rw [← projectWord_stock] at hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  have bad := fresh x hx
  cases hb : better (projectWord rows T) (projectWord rows x) (projectWord rows z)
  · rfl
  · have ht := (better_projectWord_iff surj).mp hb
    rw [bad] at ht
    contradiction

theorem live_projectWord {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T roots t S} (live : Live T roots t S) :
    Live (projectWord rows T) (roots.image (projectWord rows)) t (S.image (projectWord rows)) := by
  induction live with
  | done => simpa using Live.done (T:=projectWord rows T) (roots:=roots.image (projectWord rows))
  | @join s rest a b op ne fresh tail ih =>
    have separated : projectWord rows a ≠ projectWord rows b :=
      fun e => ne (projectWord_injective surj e)
    have hf := fresh_projectWord surj fresh
    simp only [Finset.image_insert, projectWord_comb] at hf ih ⊢
    exact Live.join separated hf ih

lemma toFinset_map (e : W → W) (ws : List W) :
    (ws.map e).toFinset = ws.toFinset.image e := by
  ext x
  simp [Finset.mem_image, List.mem_map]

def autValid (T : W) (raw : List W) (rows : List Nat) (e : W → W) : Bool :=
  rowPermCheck rows && e T == T && decide ((raw.map e).toFinset = raw.toFinset)

theorem dead_pullback {T : W} {raw : List W} {rows : List Nat} {e : W → W}
    (sem : ∀ w, e w = projectWord rows w)
    (valid : autValid T raw rows e = true) {cap : Nat} {ws : List W}
    (dead : Dead T raw cap (ws.map e)) :
    Dead T raw cap ws := by
  simp only [autValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
  obtain ⟨⟨permutation, tFix⟩, rawFix⟩ := valid
  intro t ht live
  have mapped := live_projectWord (pickRow_surj permutation) live
  have eqFun : e = projectWord rows := funext sem
  rw [← eqFun, tFix, ← toFinset_map, rawFix, ← toFinset_map] at mapped
  exact dead t ht mapped

structure ShiftBlock where
  mask : W
  left : Bool
  amount : Nat

def blockWord (b : ShiftBlock) (w : W) : W :=
  (if b.left then w <<< b.amount else w >>> b.amount) &&& b.mask

def renameBlocks (blocks : List ShiftBlock) (w : W) : W :=
  match blocks with
  | [] => 0
  | b :: bs => blockWord b w ||| renameBlocks bs w

def blockSource (b : ShiftBlock) (i : Nat) : Option Nat :=
  if b.mask.getLsbD i then
    if b.left then
      if b.amount ≤ i then some (i - b.amount) else none
    else some (b.amount + i)
  else none

def blockGoodAt (r src : Nat) (b : ShiftBlock) : Bool :=
  match blockSource b r with
  | none => true
  | some i => i == src

def blockHasAt (r : Nat) (b : ShiftBlock) : Bool := (blockSource b r).isSome

def blocksValid (rows : List Nat) (blocks : List ShiftBlock) : Bool :=
  (List.finRange 25).all (fun r =>
    blocks.any (blockHasAt r.val) && blocks.all (blockGoodAt r.val (pickRow rows r).val))

lemma blockBit (b : ShiftBlock) (w : W) (r : Row) :
    (blockWord b w).getLsbD r.val = ((blockSource b r.val).map w.getLsbD).getD false := by
  cases hm : b.mask.getLsbD r.val
  · simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_false,
      Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none]
  · cases hl : b.left
    · simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
        Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_ushiftRight,
        Option.map_some, Option.getD_some]
    · by_cases h : b.amount ≤ r.val
      · have hn : ¬r.val < b.amount := by omega
        simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
          ite_true, ite_eq_left h, BitVec.getLsbD_shiftLeft, r.isLt, hn, decide_true,
          decide_false, Bool.not_false, Bool.true_and, Option.map_some, Option.getD_some]
      · have hn : r.val < b.amount := by omega
        simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
          ite_true, ite_eq_right h, BitVec.getLsbD_shiftLeft, r.isLt, hn, decide_true,
          Bool.not_true, Bool.true_and, Bool.false_and, Option.map_none, Option.getD_none]

lemma blocksBit (blocks : List ShiftBlock) (w : W) (r : Row) (src : Nat)
    (good : blocks.all (blockGoodAt r.val src) = true) :
    (renameBlocks blocks w).getLsbD r.val =
      (blocks.any (blockHasAt r.val) && w.getLsbD src) := by
  induction blocks with
  | nil => simp [renameBlocks]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    simp only [renameBlocks, BitVec.getLsbD_or, List.any_cons]
    rw [blockBit, ih good.2]
    cases h : blockSource b r.val with
    | none => simp [blockHasAt, h]
    | some i =>
      have eq : i = src := by
        simpa [blockGoodAt, h] using good.1
      subst i
      cases hw : w.getLsbD src <;> simp [blockHasAt, h, hw]

theorem renameBlocks_eq_projectWord {rows : List Nat} {blocks : List ShiftBlock}
    (valid : blocksValid rows blocks = true) (w : W) :
    renameBlocks blocks w = projectWord rows w := by
  apply obs_inj
  funext r
  have h := List.all_eq_true.mp valid r (by simp)
  simp only [Bool.and_eq_true] at h
  have bits := blocksBit blocks w r (pickRow rows r).val h.2
  rw [obs_projectWord]
  change (renameBlocks blocks w).getLsbD r.val = w.getLsbD (pickRow rows r).val
  simpa [h.1] using bits

theorem dead_blocks {T : W} {raw : List W} {rows : List Nat} {blocks : List ShiftBlock}
    (validBlocks : blocksValid rows blocks = true)
    (valid : autValid T raw rows (renameBlocks blocks) = true)
    {cap : Nat} {ws : List W} (dead : Dead T raw cap (ws.map (renameBlocks blocks))) :
    Dead T raw cap ws :=
  dead_pullback (renameBlocks_eq_projectWord validBlocks) valid dead

end MonoAuto64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
structure Anchor where
  rows : List Nat
  mask : W
  child : W
  roots : List W
  lifts : List W
  L : Nat
  low : Lower roots child L

def codes (width : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => (v % 2^width) :: codes width n (v / 2^width)
def decodeProg (n p : Nat) : Prefix :=
  (codes 11 n p).map fun z => (z%2==1,z/2%32,z/64)
def makePool (T : W) (a : Anchor) (n p : Nat) : Annotated :=
  let g := decodeProg n p
  let bank := prefixBank a.roots g
  ⟨⟨⟨a.rows,a.child,a.roots,g,bank,a.L⟩,T,a.mask,bank.zip (prefixBank a.lifts g)⟩,a.low⟩
structure Action (T : W) (raw : List W) where
  rows : List Nat
  blocks : List ShiftBlock
  checked : blocksValid rows blocks=true
  fixes : autValid T raw rows (renameBlocks blocks)=true
def symJudge {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (ws : List W) :=
  memberTest tab ws || acts.any (fun a => memberTest tab (ws.map (renameBlocks a.blocks)))
theorem symValid {T raw k} {acts : List (Action T raw)} {tab} (cons : Consistent T raw k tab) :
    Valid T raw k (symJudge acts tab) := by
  apply or_valid (table_valid cons)
  intro ws nd hit
  obtain ⟨act,_,h⟩ := List.any_eq_true.mp hit
  apply dead_blocks act.checked act.fixes
  unfold memberTest at h
  split at h
  · contradiction
  next node e =>
    have same := of_decide_eq_true h
    intro t le live
    exact MapTree.member (p:=fun n : PlanNode => Dead T raw k n.ws) cons e t le (same ▸ live)
def decodePairs (pairs : List (Row × Row)) (v : Nat) :=
  (pairs.zipIdx.filter (fun p => v.testBit p.2)).map Prod.fst
theorem root_plan {T raw k} {acts : List (Action T raw)} {tab db} (n : Consistent T raw k tab) (p : poolDBValid T db)
    (node : PlanNode) (nd : raw.Nodup) (nz : T≠0) (no : T≠BitVec.allOnes 25)
    (check : rootCheck raw (fun ws => widthTest k ws || known db T k (symJudge acts tab) node ws)=true) :
    Lower raw T (k+1) :=
  root_lower nd nz no check (or_valid width_valid (known_valid (symValid n) p node))
end MonoFront64141

namespace MonoFront64141
open MonoAuto64141 MonoDirect64141 MonoSlice64141
def children (T : W) (raw : List W) (k : Nat) (ws : List W) : List (List W) :=
  (pairs ws).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let w := word op a b
      if canGate T raw ws w then
        ((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (w :: ·)
      else []
theorem next_of_children {T raw k ws f} (notOut : !(ws.contains T)=true)
    (h : (children T raw k ws).all f=true) : nextOK T raw k ws f=true := by
  unfold nextOK
  rw [Bool.and_eq_true]
  refine ⟨notOut,List.all_eq_true.mpr ?_⟩
  rintro ⟨a,b,rest⟩ hp
  apply List.all_eq_true.mpr
  intro op ho
  by_cases ok : canGate T raw ws (word op a b)=true
  · simp only [ok,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro kept hk
    by_cases fits : kept.length ≤ k
    · apply Bool.or_eq_true_iff.mpr; right
      apply List.all_eq_true.mp h
      unfold children
      exact List.mem_flatMap.mpr ⟨_,hp,List.mem_flatMap.mpr ⟨_,ho,by
        simp only [ok,ite_true,List.mem_map,List.mem_filter]
        exact ⟨_,⟨hk,decide_eq_true fits⟩,rfl⟩⟩⟩
    · simp [show k+1 < kept.length+1 by omega]
  · simp [Bool.eq_false_iff.mpr ok]

theorem member_dead {T raw k tab ws} (c : Consistent T raw k tab)
    (hit : memberTest tab ws=true) : Dead T raw k ws := by
  unfold memberTest at hit
  split at hit
  · contradiction
  next n e =>
    have same:=of_decide_eq_true hit
    intro t le live
    exact MapTree.member (p:=fun z : PlanNode => Dead T raw k z.ws) c e t le (same ▸ live)
def oneAct {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (s : Nat) (ws : List W) :=
  match s with
  | 0 => memberTest tab ws
  | i+1 => match acts[i]? with
    | none => false
    | some a => memberTest tab (ws.map (renameBlocks a.blocks))
theorem oneAct_valid {T raw k} {acts : List (Action T raw)} {tab s}
    (c : Consistent T raw k tab) : Valid T raw k (oneAct acts tab s) := by
  intro ws nd hit
  cases s with
  | zero => exact member_dead c hit
  | succ i =>
    simp only [oneAct] at hit
    split at hit
    · contradiction
    next a h => exact dead_blocks a.checked a.fixes (member_dead c hit)
def reason {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k c : Nat) (ws : List W) : Bool :=
  if c < 625 then counter T ⟨c/25%25,Nat.mod_lt _ (by decide)⟩ ⟨c%25,Nat.mod_lt _ (by decide)⟩ ws
  else if c<640 then oneAct acts tab (c-625) ws
  else usePool db k (c-640) ws
theorem reason_valid {T raw k} {acts : List (Action T raw)} {tab db}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db) (c) :
    Valid T raw k (reason acts tab db k c) := by
  unfold reason
  by_cases hc : c < 625
  · simp only [hc,ite_true]
    exact fun _ _ yes => counter_dead yes
  · simp only [hc,ite_false]
    by_cases ha : c < 640
    · simpa only [ha,ite_true] using (oneAct_valid (acts:=acts) (s:=c-625) ct)
    · simpa only [ha,ite_false] using (usePool_valid (raw:=raw) (k:=k) (id:=c-640) pd)

def replay (f : Nat → List W → Bool) (reasons : List Nat) (base : Nat) : List (List W) → Nat → Bool
  | [],_ => true
  | ws :: tail,hints =>
    f (reasons.getD (hints % base) 0) ws && replay f reasons base tail (hints / base)
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141
theorem single_member {α : Type} {ws : List α} {w : α} {r : List α} (h : (w,r)∈singles ws) : w∈ws := by
  induction ws generalizing r with
  | nil => simp [singles] at h
  | cons x xs ih =>
    simp only [singles,List.mem_cons,List.mem_map] at h
    rcases h with eq|⟨⟨b,rs⟩,hm,eq⟩
    · cases eq; simp
    · cases eq; exact List.mem_cons_of_mem _ (ih hm)
theorem pair_members {α : Type} {ws : List α} {a b : α} {r : List α}
    (h : (a,b,r)∈pairs ws) : a∈ws ∧ b∈ws := by
  induction ws generalizing r with
  | nil => simp [pairs] at h
  | cons w ws ih =>
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨y,s⟩,hm,eq⟩|⟨⟨x,y,s⟩,hm,eq⟩
    · cases eq; exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (single_member hm)⟩
    · cases eq; have e:=ih hm; exact ⟨List.mem_cons_of_mem _ e.1,List.mem_cons_of_mem _ e.2⟩
def gateBucket (z : W) := (z.toNat ^^^ (z.toNat >>> 7) ^^^ (z.toNat >>> 16))%64
def quickGate (T : W) (raw ws : List W) (exceptions : Nat) (a b z : W) :=
  !(better T 0 z || better T (BitVec.allOnes 25) z || better T a z || better T b z) &&
    (!exceptions.testBit (gateBucket z) || canGate T raw ws z)
theorem quickGate_yes {T raw ws a b z e} (ha : a∈ws) (hb : b∈ws)
    (ok : canGate T raw ws z=true) : quickGate T raw ws e a b z=true := by
  have seen : ∀ w∈(0::BitVec.allOnes 25::raw++ws), better T w z=false := by
    have off : ((0::BitVec.allOnes 25::raw++ws).any (fun u => better T u z))=false := by
      simpa only [canGate,Bool.not_eq_true'] using ok
    intro w hw
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp off w hw)
  simp only [quickGate,seen _ (List.mem_cons_self),seen _ (List.mem_cons_of_mem _ List.mem_cons_self),
    seen a (by simp [ha]),seen b (by simp [hb]),ok,Bool.or_false,Bool.false_or,Bool.not_false,
    Bool.or_true,Bool.and_self]
def quickChildren (T : W) (raw : List W) (k : Nat) (ws : List W) (exceptions : Nat) : List (List W) :=
  (pairs ws).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let w := word op a b
      if quickGate T raw ws exceptions a b w then
        ((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (w :: ·)
      else []
theorem children_under {T raw k ws e} : ∀ s∈children T raw k ws, s∈quickChildren T raw k ws e := by
  intro s hs
  obtain ⟨⟨a,b,r⟩,hab,sub⟩:=List.mem_flatMap.mp hs
  obtain ⟨op,hop,hit⟩:=List.mem_flatMap.mp sub
  apply List.mem_flatMap.mpr
  refine ⟨(a,b,r),hab,List.mem_flatMap.mpr ⟨op,hop,?_⟩⟩
  by_cases go : canGate T raw ws (word op a b)=true
  · have good:=quickGate_yes (e:=e) (pair_members hab).1 (pair_members hab).2 go
    simpa only [good,ite_true] using (by simpa only [go,ite_true] using hit :
      s∈((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (word op a b :: ·))
  · simp [go] at hit
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141
def fastRoutedTest {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) (exceptions base hints : Nat) :=
  let rest := (quickChildren T raw k node.ws exceptions).filter fun s => !(failPair T node.pairs s)
  decide node.ws.Nodup && !(node.ws.contains T) && replay (reason acts tab db k) node.pools base rest hints

theorem fastRoutedDead {T raw k} {acts : List (Action T raw)} {tab db node e b h}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : fastRoutedTest acts tab db k node e b h=true) : Dead T raw (k+1) node.ws := by
  simp only [fastRoutedTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  let f := reason acts tab db k
  let sub := fun ws => node.pools.any (fun c => f c ws) || f 0 ws
  let check := fun ws => failPair T node.pairs ws || sub ws
  apply next_dead (check:=check) ok.1.1 (next_of_children ok.1.2 ?_)
  · apply or_valid failPair_sound
    intro s nd yes
    rcases Bool.or_eq_true_iff.mp yes with hit|hit
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hit
      exact reason_valid ct pd c _ nd hc
    · exact reason_valid ct pd 0 _ nd hit
  · apply List.all_eq_true.mpr
    intro s hs
    unfold check
    by_cases cut : failPair T node.pairs s=true
    · simp [cut]
    apply Bool.or_eq_true_iff.mpr; right
    have hr : s ∈ (quickChildren T raw k node.ws e).filter (fun w => !(failPair T node.pairs w)) := List.mem_filter.mpr ⟨children_under s hs,by simp [cut]⟩
    have pick {qs : List (List W)} {u} (v : replay f node.pools b qs u=true) :
        ∀ s∈qs, sub s=true := by
      induction qs generalizing u with
      | nil => simp
      | cons w q ih =>
        simp only [replay,Bool.and_eq_true] at v
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · unfold sub
          rw [List.getD_eq_getElem?_getD] at v
          cases he : node.pools[u%b]? with
          | none =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inr v.1)
          | some c =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨c,List.mem_of_getElem? he,v.1⟩))
        · exact ih v.2 _ hm
    exact pick ok.2 _ hr

end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141

def rowBits {α : Type} (rows : List α) (f : α → Bool) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if f r then 1 else 0)) 0
theorem rowBits_at {α : Type} (rs : List α) (f : α → Bool) (i : Nat) :
    (rowBits rs f).testBit i = if h : i < rs.length then f rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [rowBits]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [rowBits,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases f r <;> simp
    | succ i =>
      simp only [rowBits,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h : (if f r = true then 1 else 0).testBit (i+1)=false := by
        cases f r <;> simp [Nat.testBit_succ]
      rw [h,Bool.or_false]; exact ih i
abbrev Marked := W × Nat × Nat
def mark (ps : List (Row × Row)) (w : W) : Marked :=
  (w,rowBits ps (fun a => obs w a.1),rowBits ps (fun a => !obs w a.2))
def markedGate (o : Bool) (a b : Marked) : Marked :=
  (word o a.1 b.1, if o then a.2.1 ||| b.2.1 else a.2.1 &&& b.2.1,
      if o then a.2.2 &&& b.2.2 else a.2.2 ||| b.2.2)
theorem markedGate_eq (ps : List (Row × Row)) (o : Bool) (a b : W) :
    markedGate o (mark ps a) (mark ps b)=mark ps (word o a b) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    cases o <;> by_cases h : i < ps.length <;>
    simp [markedGate,mark,Nat.testBit_and,Nat.testBit_or,rowBits_at,h,obs_word,meetW,Bool.not_and,Bool.not_or]

def hits (a : Marked) : Nat := a.2.1 &&& a.2.2
def hitUnion (ws : List Marked) : Nat := ws.foldr (fun a b => hits a ||| b) 0
theorem hitUnion_at (ps : List (Row × Row)) (ws : List W) (i : Nat) :
    (hitUnion (ws.map (mark ps))).testBit i = if h : i<ps.length then
      ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2) else false := by
  induction ws with
  | nil => simp [hitUnion]
  | cons w ws ih =>
    simp only [List.map_cons,hitUnion,List.foldr_cons,Nat.testBit_or,hits,mark,Nat.testBit_and,rowBits_at,
      List.any_cons]
    change (_ || (hitUnion (ws.map (mark ps))).testBit i)=_
    rw [ih]
    split <;> simp
def essentialPairs (T : W) (ps : List (Row × Row)) :=
  rowBits ps (fun a => obs T a.1 && !obs T a.2)
theorem hitUnion_eq (T : W) (ps : List (Row × Row)) (ws : List W) :
    ((essentialPairs T ps &&& hitUnion (ws.map (mark ps))) == essentialPairs T ps) =
       !(failPair T ps ws) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.not_eq_true',failPair,List.any_eq_false]
  constructor
  · intro eq pair mem
    obtain ⟨i,bound,he⟩ := List.mem_iff_getElem.mp mem
    subst pair
    have bit:=congrArg (fun h : Nat => h.testBit i) eq
    simp only [Nat.testBit_and,essentialPairs,rowBits_at,hitUnion_at,bound,dite_true] at bit
    simp only [counter]
    generalize obs T ps[i].1=x at *
    generalize obs T ps[i].2=y at *
    generalize ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2)=z at *
    cases x <;> cases y <;> cases z <;> simp_all
  · intro all
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,essentialPairs,rowBits_at,hitUnion_at]
    split
    next h =>
      have e:=all ps[i] (List.getElem_mem h)
      simp only [counter] at e
      generalize obs T ps[i].1=x at *
      generalize obs T ps[i].2=y at *
      generalize ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2)=z at *
      cases x <;> cases y <;> cases z <;> simp_all
    · rfl
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141

theorem singles_map_cov {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a,r) => (f a,r.map f)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,singles,ih,List.map_map]
    rfl
theorem pairs_map_cov {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a,b,r) => (f a,f b,r.map f)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,pairs,ih,singles_map_cov,List.map_map,List.map_append]
    rfl
def markedChoices (a b : Marked) (r : List Marked) := [r,a::r,b::r,a::b::r]
theorem markedChoices_eq (ps : List (Row × Row)) (a b : W) (r : List W) :
    markedChoices (mark ps a) (mark ps b) (r.map (mark ps)) =
    (keepChoices a b r).map (List.map (mark ps)) := by rfl
def covChildren (T : W) (raw : List W) (k : Nat) (ws : List W) (ps : List (Row × Row))
    (exceptions : Nat) : List (List W) :=
  let required := essentialPairs T ps
  (pairs (ws.map (mark ps))).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let z := markedGate op a b
      if quickGate T raw ws exceptions a.1 b.1 z.1 then
        ((markedChoices a b r).filter (fun l => decide (l.length ≤ k) &&
          ((required &&& (hits z ||| hitUnion l)) == required))).map
            (fun l => z.1 :: l.map Prod.fst)
      else []
theorem flat_cov_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons]; rw [h w List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
theorem markFirst_cov (ps : List (Row × Row)) (w : W) : (mark ps w).1=w := rfl
theorem covChildren_eq (T raw k ws ps ex) : covChildren T raw k ws ps ex =
    (quickChildren T raw k ws ex).filter (fun s => !(failPair T ps s)) := by
  unfold covChildren quickChildren
  rw [pairs_map_cov]
  simp only [List.flatMap_map,List.filter_flatMap]
  apply flat_cov_congr
  intro ⟨a,b,r⟩ _
  simp only [Function.comp_apply,List.filter_flatMap]
  apply flat_cov_congr
  intro op _
  rw [markedGate_eq]
  simp only [markFirst_cov]
  by_cases good : quickGate T raw ws ex a b (word op a b)=true
  · simp only [good,ite_true]
    change (((markedChoices (mark ps a) (mark ps b) (r.map (mark ps))).filter _).map _)=_
    rw [markedChoices_eq]
    simp only [List.filter_map,List.map_map,List.filter_filter]
    simp only [Function.comp_apply,List.length_map,List.map_map]
    congr 1
    · funext l
      simp [Function.comp_def,List.map_map,mark]
    · congr 1
      funext l
      simp only [Function.comp_apply,List.length_map]
      have eq:=hitUnion_eq T ps (word op a b::l)
      change ((_ &&& (hits (mark ps (word op a b)) ||| hitUnion (l.map (mark ps)))) == _)=_ at eq
      rw [eq,Bool.and_comm]
  · simp [good]
def covRoutedTest {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) (exceptions base hints : Nat) :=
  let rest := covChildren T raw k node.ws node.pairs exceptions
  decide node.ws.Nodup && !(node.ws.contains T) && replay (reason acts tab db k) node.pools base rest hints
theorem covRoutedDead {T raw k} {acts : List (Action T raw)} {tab db node e b h}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : covRoutedTest acts tab db k node e b h=true) : Dead T raw (k+1) node.ws := by
  apply fastRoutedDead ct pd (e:=e) (b:=b) (h:=h)
  simpa only [covRoutedTest,covChildren_eq,fastRoutedTest] using ok
end MonoFront64141

namespace MonoFront64141
open MonoDirect64141

abbrev PairDecoder := Nat → List (Row × Row)

def packTake (width v : Nat) : Nat := v % (2^width)
def packDrop (width v : Nat) : Nat := v / (2^width)

def planRead (words : Array W) (pairs : PairDecoder) (wb pb ib v : Nat) : PlanNode × Nat :=
  let nw := packTake 4 v
  let v := packDrop 4 v
  let ids := codes wb nw v
  let v := packDrop (wb*nw) v
  let hits := pairs (packTake pb v)
  let v := packDrop pb v
  let ni := packTake 5 v
  let v := packDrop 5 v
  let pools := codes ib ni v
  (⟨ids.map (fun i => words[i]?.getD 0),hits,pools⟩, packDrop (ib*ni) v)

def emptyAnchor : Anchor :=
  ⟨[],0,0,[],[],0,fun p _ _ _ => Nat.zero_le p⟩

def poolRead (T : W) (anchors : Array Anchor) (ab v : Nat) : Annotated × Nat :=
  let a := anchors[packTake ab v]?.getD emptyAnchor
  let v := packDrop ab v
  let n := packTake 3 v
  let v := packDrop 3 v
  let p := packTake (11*n) v
  (makePool T a n p,packDrop (11*n) v)

def indexedBalanced {α : Type} (key : Nat → α → Nat) (read : Nat → α) :
    Nat → Nat → Nat → MapTree α
  | 0, _, _ => .nil
  | fuel+1, first, n =>
    if n=0 then .nil else
      let left := n/2
      let mid := first+left
      let x := read mid
      .node (key mid x) x (indexedBalanced key read fuel first left)
        (indexedBalanced key read fuel (mid+1) (n-left-1))

def planChunk (words : Array W) (pairs : PairDecoder) (wb pb ib stride n v : Nat) : MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i => (planRead words pairs wb pb ib (packTake stride (packDrop (stride*i) v))).1) n 0 n

def poolChunk (T : W) (anchors : Array Anchor) (ab first stride n v : Nat) : MapTree Annotated :=
  indexedBalanced (fun i _ => first+i)
    (fun i => (poolRead T anchors ab (packTake stride (packDrop (stride*i) v))).1) n 0 n

def planBranch (v : PlanNode) (l r : MapTree PlanNode) : MapTree PlanNode :=
  .node (stateHash v.ws) v l r

theorem planBranchOk {T raw k db next v l r}
    (n : Valid T raw k next) (p : poolDBValid T db)
    (check : stepTest db T raw k next v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨(level_sound (T:=T) (raw:=raw) (k:=k) (db:=db) (next:=next) (tab:=planBranch v .nil .nil) n p
    (by simpa [planBranch, MapTree.all] using check)).1,lo,hi⟩

end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
theorem balanced_every {α : Type} (key : Nat → α → Nat) (read : Nat → α) (p : α → Prop)
    (ok : ∀ i, p (read i)) (fuel first n : Nat) : (indexedBalanced key read fuel first n).Every p := by
  induction fuel generalizing first n with
  | zero => trivial
  | succ k ih =>
    rw [indexedBalanced]
    split
    · trivial
    · exact ⟨ok _,ih _ _,ih _ _⟩
end MonoFront64141

namespace MonoGurvich64141

open MonoContract64141
open MonoSlice64141 (live_to_run)
open MonoFront64141 (W obs obs_inj Dead)

theorem run_width {g t ws} (h : Run g t ws) : ws.length ≤ t+1 := by
  induction t generalizing ws with
  | zero =>
    simpa using h.length_eq.symm.le
  | succ t ih =>
    obtain ⟨op, ka, kb, a, b, rest, pm, tail⟩ := h
    have ht := ih tail
    have hp := pm.length_eq
    cases ka <;> cases kb <;> simp [kept] at ht hp ⊢ <;> omega

inductive Form where
  | leaf (w : Wire)
  | join (op : Bool) (a b : Form)
def Form.eval : Form → Wire
  | .leaf w => w
  | .join op a b => comb op a.eval b.eval
def Form.leaves : Form → List Wire
  | .leaf w => [w]
  | .join _ a b => a.leaves ++ b.leaves

theorem pull_order {α β : Type} (f : α → β) {orig : List α} {xs : List β}
    (pm : (orig.map f).Perm xs) : ∃ o : List α, o.map f=xs ∧ o.Perm orig := by
  classical
  induction xs generalizing orig with
  | nil =>
    have e : orig=[] := by have h := pm.length_eq; simpa using h
    subst orig; exact ⟨[],rfl,List.Perm.refl _⟩
  | cons x xs ih =>
    have hx := pm.mem_iff.mpr (List.mem_cons_self : x∈x::xs)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have del := List.perm_cons_erase hz
    obtain ⟨o,ho,hp⟩ := ih (List.Perm.cons_inv ((del.map f).symm.trans pm))
    exact ⟨z::o,by simp [ho],(hp.cons _).trans del.symm⟩

theorem forest_form {g t ws} (run : Run g t ws) (tight : t+1=ws.length)
    {bank : List Form} (order : (bank.map Form.eval).Perm ws) :
    ∃ form : Form, form.eval=g ∧ form.leaves.Perm (bank.flatMap Form.leaves) := by
  induction t generalizing ws bank with
  | zero =>
    obtain ⟨bs,he,p⟩ := pull_order _ (order.trans run.symm)
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at he
      obtain ⟨val,rfl⟩ := he
      refine ⟨b,val,?_⟩
      simpa using (p.flatMap (f:=Form.leaves) (g:=Form.leaves) fun _ _ => List.Perm.refl _)
  | succ t ih =>
    obtain ⟨op,ka,kb,a,b,rest,pm,tail⟩ := run
    have hw := run_width tail; have hp := pm.length_eq
    have kat : ka=false := by cases ka <;> cases kb <;> simp_all [kept] <;> omega
    have kbt : kb=false := by cases ka <;> cases kb <;> simp_all [kept] <;> omega
    subst ka; subst kb; simp only [kept,Bool.false_eq_true,ite_false] at tail
    obtain ⟨bs,hbs,hbank⟩ := pull_order Form.eval (order.trans pm.symm)
    cases bs with
    | nil => simp at hbs
    | cons A post =>
      cases post with
      | nil => simp at hbs
      | cons B post =>
        simp only [List.map_cons,List.cons.injEq] at hbs
        obtain ⟨rfl,rfl,rfl⟩ := hbs
        let node := Form.join op A B
        obtain ⟨tree,eg,ep⟩ := ih tail (by simp at hp ⊢; omega)
          (bank:=node::post) (List.Perm.refl _)
        refine ⟨tree,eg,ep.trans ?_⟩
        have h := hbank.flatMap (f:=Form.leaves) (g:=Form.leaves) (fun _ _ => List.Perm.refl _)
        simpa [node,Form.leaves,List.append_assoc] using h

theorem tight_form {g t ws} (run : Run g t ws) (tight : t+1=ws.length) :
    ∃ f : Form, f.eval=g ∧ f.leaves.Perm ws := by
  have h : ((ws.map Form.leaf).map Form.eval).Perm ws := by
    simp [List.map_map,Function.comp_def,Form.eval]
  obtain ⟨f,he,hm⟩ := forest_form run tight h
  exact ⟨f,he,by simpa [List.flatMap_map,Function.comp_def,Form.leaves] using hm⟩

def Form.posCert : Form → Row → List Wire
  | .leaf w, _ => [w]
  | .join false a b, r => a.posCert r ++ b.posCert r
  | .join true a b, r => if a.eval r then a.posCert r else b.posCert r

def Form.negCert : Form → Row → List Wire
  | .leaf w, _ => [w]
  | .join false a b, r => if a.eval r then b.negCert r else a.negCert r
  | .join true a b, r => a.negCert r ++ b.negCert r

lemma posCert_leaves {f : Form} {r : Row} {w : Wire} (mem : w ∈ f.posCert r) :
    w ∈ f.leaves := by
  induction f with
  | leaf v => exact mem
  | join op a b ha hb =>
    rw [Form.leaves, List.mem_append]
    cases op
    · exact (List.mem_append.mp mem).imp ha hb
    · by_cases e : a.eval r = true
      · exact Or.inl (ha (by simpa only [Form.posCert, e, ite_true] using mem))
      · exact Or.inr (hb (by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using mem))

lemma negCert_leaves {f : Form} {r : Row} {w : Wire} (mem : w ∈ f.negCert r) :
    w ∈ f.leaves := by
  induction f with
  | leaf v => exact mem
  | join op a b ha hb =>
    rw [Form.leaves, List.mem_append]
    cases op
    · by_cases e : a.eval r = true
      · exact Or.inr (hb (by simpa only [Form.negCert, e, ite_true] using mem))
      · exact Or.inl (ha (by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using mem))
    · exact (List.mem_append.mp mem).imp ha hb

theorem pos_separator {f : Form} {p n : Row} (hp : f.eval p = true) (hn : f.eval n = false) :
    ∃ w ∈ f.posCert p, w p = true ∧ w n = false := by
  induction f with
  | leaf w => exact ⟨w, by simp [Form.posCert], hp, hn⟩
  | join op a b ha hb =>
    cases op
    · have hpt : a.eval p = true ∧ b.eval p = true := by simpa [Form.eval, comb] using hp
      by_cases e : a.eval n = false
      · obtain ⟨w,m,hp',hn'⟩ := ha hpt.1 e
        exact ⟨w, List.mem_append_left _ m, hp',hn'⟩
      · have ea : a.eval n = true := by cases v : a.eval n <;> simp_all
        have eb : b.eval n = false := by simpa [Form.eval, comb, ea] using hn
        obtain ⟨w,m,hp',hn'⟩ := hb hpt.2 eb
        exact ⟨w, List.mem_append_right _ m, hp', hn'⟩
    · have hnf : a.eval n = false ∧ b.eval n = false := by simpa [Form.eval, comb] using hn
      by_cases e : a.eval p = true
      · simpa only [Form.posCert, e, ite_true] using ha e hnf.1
      · have ea : a.eval p = false := by cases v : a.eval p <;> simp_all
        have eb : b.eval p = true := by simpa [Form.eval, comb, ea] using hp
        simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using hb eb hnf.2

theorem neg_separator {f : Form} {p n : Row} (hp : f.eval p = true) (hn : f.eval n = false) :
    ∃ w ∈ f.negCert n, w p = true ∧ w n = false := by
  induction f with
  | leaf w => exact ⟨w, by simp [Form.negCert], hp, hn⟩
  | join op a b ha hb =>
    cases op
    · have hpt : a.eval p = true ∧ b.eval p = true := by simpa [Form.eval, comb] using hp
      by_cases e : a.eval n = true
      · have eb : b.eval n = false := by simpa [Form.eval, comb, e] using hn
        simpa only [Form.negCert, e, ite_true] using hb hpt.2 eb
      · have ea : a.eval n = false := by cases v : a.eval n <;> simp_all
        simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using ha hpt.1 ea
    · have hnf : a.eval n = false ∧ b.eval n = false := by simpa [Form.eval, comb] using hn
      by_cases e : a.eval p = true
      · obtain ⟨w,m,hp',hn'⟩ := ha e hnf.1
        exact ⟨w, List.mem_append_left _ m, hp', hn'⟩
      · have ea : a.eval p = false := by cases v : a.eval p <;> simp_all
        have eb : b.eval p = true := by simpa [Form.eval, comb, ea] using hp
        obtain ⟨w,m,hp',hn'⟩ := hb eb hnf.2
        exact ⟨w, List.mem_append_right _ m, hp', hn'⟩

theorem certificates_intersect_once {f : Form} {p n : Row} {u v : Wire}
    (nd : f.leaves.Nodup) (up : u ∈ f.posCert p) (un : u ∈ f.negCert n)
    (vp : v ∈ f.posCert p) (vn : v ∈ f.negCert n) : u = v := by
  induction f with
  | leaf w => simp [Form.posCert] at up vp; exact up.trans vp.symm
  | join op a b ha hb =>
    obtain ⟨nda, ndb, sep⟩ := List.nodup_append.mp nd
    cases op
    · have up' : u ∈ a.posCert p ∨ u ∈ b.posCert p := List.mem_append.mp up
      have vp' : v ∈ a.posCert p ∨ v ∈ b.posCert p := List.mem_append.mp vp
      by_cases e : a.eval n = true
      · have un' : u ∈ b.negCert n := by simpa only [Form.negCert, e, ite_true] using un
        have vn' : v ∈ b.negCert n := by simpa only [Form.negCert, e, ite_true] using vn
        exact hb ndb (up'.resolve_left fun h => sep u (posCert_leaves h) u (negCert_leaves un') rfl)
          un' (vp'.resolve_left fun h => sep v (posCert_leaves h) v (negCert_leaves vn') rfl) vn'
      · have un' : u ∈ a.negCert n := by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using un
        have vn' : v ∈ a.negCert n := by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using vn
        exact ha nda (up'.resolve_right fun h => sep u (negCert_leaves un') u (posCert_leaves h) rfl)
          un' (vp'.resolve_right fun h => sep v (negCert_leaves vn') v (posCert_leaves h) rfl) vn'
    · have un' : u ∈ a.negCert n ∨ u ∈ b.negCert n := List.mem_append.mp un
      have vn' : v ∈ a.negCert n ∨ v ∈ b.negCert n := List.mem_append.mp vn
      by_cases e : a.eval p = true
      · have up' : u ∈ a.posCert p := by simpa only [Form.posCert, e, ite_true] using up
        have vp' : v ∈ a.posCert p := by simpa only [Form.posCert, e, ite_true] using vp
        exact ha nda up'
          (un'.resolve_right fun h => sep u (posCert_leaves up') u (negCert_leaves h) rfl)
          vp' (vn'.resolve_right fun h => sep v (posCert_leaves vp') v (negCert_leaves h) rfl)
      · have up' : u ∈ b.posCert p := by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using up
        have vp' : v ∈ b.posCert p := by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using vp
        exact hb ndb up'
          (un'.resolve_left fun h => sep u (negCert_leaves h) u (posCert_leaves up') rfl)
          vp' (vn'.resolve_left fun h => sep v (negCert_leaves h) v (posCert_leaves vp') rfl)

structure Hint where
  i : Nat
  j : Nat
  p : Row
  n : Row
  pi : Row
  pj : Row
  ni : Row
  nj : Row

def uniqueDiff (ws : List W) (a : W) (p n : Row) : Bool :=
  (obs a p && !obs a n) && ws.all (fun w => !(obs w p && !obs w n) || w == a)

lemma uniqueDiff_eq {ws : List W} {a w : W} {p n : Row}
    (ok : uniqueDiff ws a p n = true) (mem : w ∈ ws)
    (hp : obs w p = true) (hn : obs w n = false) : w = a := by
  simp only [uniqueDiff, Bool.and_eq_true] at ok
  have eq := List.all_eq_true.mp ok.2 w mem
  simpa [hp, hn] using eq

lemma forced_pos {f : Form} {p n : Row} {ws : List W} {a : W}
    (leaves : f.leaves.Perm (ws.map obs)) (hp : f.eval p = true) (hn : f.eval n = false)
    (single : uniqueDiff ws a p n = true) : obs a ∈ f.posCert p := by
  obtain ⟨w, cert, wp, wn⟩ := pos_separator hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (leaves.mem_iff.mp (posCert_leaves cert))
  rw [uniqueDiff_eq single hv wp wn] at cert
  exact cert

lemma forced_neg {f : Form} {p n : Row} {ws : List W} {a : W}
    (leaves : f.leaves.Perm (ws.map obs)) (hp : f.eval p = true) (hn : f.eval n = false)
    (single : uniqueDiff ws a p n = true) : obs a ∈ f.negCert n := by
  obtain ⟨w, cert, wp, wn⟩ := neg_separator hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (leaves.mem_iff.mp (negCert_leaves cert))
  rw [uniqueDiff_eq single hv wp wn] at cert
  exact cert

def gurvichRoles (T : W) (h : Hint) : Bool :=
  (obs T h.p && obs T h.pi && obs T h.pj) &&
    (!obs T h.n && !obs T h.ni && !obs T h.nj)

def gurvichTest (T : W) (ws : List W) (h : Hint) : Bool :=
  match ws[h.i]?, ws[h.j]? with
  | some a, some b =>
      (a != b && gurvichRoles T h) &&
        (uniqueDiff ws a h.p h.ni && uniqueDiff ws b h.p h.nj) &&
        (uniqueDiff ws a h.pi h.n && uniqueDiff ws b h.pj h.n)
  | _, _ => false

theorem gurvich_dead {T : W} {raw ws : List W} {cap : Nat} {h : Hint}
    (nd : ws.Nodup) (tightSpace : cap+1 ≤ ws.length)
    (ok : gurvichTest T ws h = true) : Dead T raw cap ws := by
  intro t fits live
  have run := live_to_run live nd
  have width := run_width run
  have tight : t+1 = (ws.map obs).length := by simp at width ⊢; omega
  obtain ⟨f, he, perm⟩ := tight_form run tight
  have leafNodup : f.leaves.Nodup := perm.nodup_iff.mpr (nd.map (fun _ _ eq => obs_inj eq))
  cases hA : ws[h.i]? with
  | none => simp [gurvichTest, hA] at ok
  | some a =>
    cases hB : ws[h.j]? with
    | none => simp [gurvichTest, hA, hB] at ok
    | some b =>
      simp only [gurvichTest, hA, hB, Bool.and_eq_true, bne_iff_ne] at ok
      obtain ⟨⟨⟨ne, roles⟩, d1, d2⟩, d3, d4⟩ := ok
      simp only [gurvichRoles, Bool.and_eq_true, Bool.not_eq_true'] at roles
      obtain ⟨⟨⟨hp, hpi⟩, hpj⟩, ⟨hn, hni⟩, hnj⟩ := roles
      have ap := forced_pos perm (by simpa [he] using hp) (by simpa [he] using hni) d1
      have bp := forced_pos perm (by simpa [he] using hp) (by simpa [he] using hnj) d2
      have an := forced_neg perm (by simpa [he] using hpi) (by simpa [he] using hn) d3
      have bn := forced_neg perm (by simpa [he] using hpj) (by simpa [he] using hn) d4
      exact ne (obs_inj (certificates_intersect_once leafNodup ap an bp bn))

end MonoGurvich64141

namespace MonoFront64141
open MonoAuto64141 MonoGurvich64141
def unpackGHint (v : Nat) : Hint :=
  let slot :=  fun i => (v >>> (5*i)) % 32
  let row := fun i => (⟨slot i % 25,Nat.mod_lt _ (by decide)⟩ : Row)
  ⟨slot 0,slot 1,row 2,row 3,row 4,row 5,row 6,row 7⟩
def hybridNode {T raw} (acts : List (Action T raw)) (prev : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) :=
  match node.pools with
  | [hint] => decide node.ws.Nodup && decide (k+2≤node.ws.length) && gurvichTest T node.ws (unpackGHint hint)
  | e :: b :: h :: reasons => covRoutedTest acts prev db k {node with pools:=reasons} e b h
  | _ => false
theorem hybridNodeDead {T raw k} {acts : List (Action T raw)} {prev db node}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (ok : hybridNode acts prev db k node=true) : Dead T raw (k+1) node.ws := by
  unfold hybridNode at ok
  split at ok
  next hint h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact gurvich_dead ok.1.1 ok.1.2 ok.2
  next e b h rs he => exact covRoutedDead (node:={node with pools:=rs}) ct pd ok
  next => contradiction
theorem hybridLevel {T raw k} {acts : List (Action T raw)} {prev db tab}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (ok : tab.all (hybridNode acts prev db k)=true) : Consistent T raw (k+1) tab :=
  MapTree.map_valid (l:=tab) (p:=hybridNode acts prev db k) (q:=fun n => Dead T raw (k+1) n.ws)
    ok (fun _ h => hybridNodeDead ct pd h)
theorem hybridBranchOk {T : W} {raw : List W} {k : Nat} {acts : List (Action T raw)}
    {prev : MapTree PlanNode} {db : MapTree Annotated} {v : PlanNode} {l r : MapTree PlanNode}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (check : hybridNode acts prev db k v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨hybridNodeDead ct pd check,lo,hi⟩
def structPlanRead (words : Array W) (pairs : PairDecoder) (wb pb ib v : Nat) : PlanNode :=
  let nw := packTake 4 v
  let v := packDrop 4 v
  let ws := (codes wb nw v).map fun i => words[i]?.getD 0
  let v := packDrop (wb*nw) v
  let terminal := v%2
  let v := v/2
  if terminal=1 then ⟨ws,[],[packTake 40 v]⟩ else
  let hits := pairs (packTake pb v)
  let v := packDrop pb v
  let hasEx := v%2
  let v := v/2
  let ex := if hasEx=1 then packTake 64 v else 0
  let v := if hasEx=1 then packDrop 64 v else v
  let width := packTake 4 v
  let v := packDrop 4 v
  let n := packTake 10 v
  let v := packDrop 10 v
  let digits := packTake n v
  let v := packDrop n v
  let nr := packTake 5 v
  ⟨ws,hits,ex :: 2^width :: digits :: codes ib nr (packDrop 5 v)⟩
def structPlanChunk (words : Array W) (pairs : PairDecoder) (wb pb ib ow offsets n v : Nat) :
    MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i => structPlanRead words pairs wb pb ib (packDrop (packTake ow (packDrop (ow*i) offsets)) v)) n 0 n
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
def favorableBank (T : W) (rows : List Nat) : List W → List W → Bool
  | [], [] => true
  | x::xs, y::ys => better T x (projectWord rows y) && favorableBank T rows xs ys
  | _, _ => false
theorem favorableGet {T rows xs ys} (h : favorableBank T rows xs ys=true) (i : Nat) :
    better T (xs.getD i 0) (projectWord rows (ys.getD i 0))=true := by
  induction xs generalizing ys i with
  | nil => cases ys with
    | nil =>
      change better T 0 (projectWord rows 0)=true
      rw [projectWord_zero, better_self]
    | cons y ys => simp [favorableBank] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [favorableBank] at h
    | cons y ys =>
      simp only [favorableBank,Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
theorem favorablePrefix {T rows xs ys} (h : favorableBank T rows xs ys=true) (g : Prefix) :
    favorableBank T rows (prefixBank xs g) (prefixBank ys g)=true := by
  induction g generalizing xs ys with
  | nil => exact h
  | cons gate tail ih =>
    apply ih
    simp only [favorableBank,Bool.and_eq_true]
    refine ⟨?_,h⟩
    unfold prefixGate
    rw [projectWord_comb]
    apply MonoDirect64141.better_complete
    simp only [obs_word]
    exact toward_comb (better_sound (favorableGet h _)) (better_sound (favorableGet h _)) _
theorem favorablePair {T rows xs ys} (h : favorableBank T rows xs ys=true)
    {x : W × W} (mem : x∈xs.zip ys) : x.1∈xs ∧ better T x.1 (projectWord rows x.2)=true := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    cases ys with
    | nil => simp at mem
    | cons b ys =>
      simp only [favorableBank,Bool.and_eq_true] at h
      simp only [List.zip_cons_cons,List.mem_cons] at mem
      rcases mem with rfl|mem
      · exact ⟨by simp,h.1⟩
      · obtain ⟨inside,tow⟩ := ih h.2 mem
        exact ⟨List.mem_cons_of_mem _ inside,tow⟩
def favAnchorTest (T : W) (a : Anchor) :=
  a.rows.length == 25 && projectWord a.rows T == a.child && !constWord a.child &&
  projectWord a.rows a.mask == ones && favorableBank a.child a.rows a.roots a.lifts
theorem fav_zip_lift_pass (T : W) (a : Anchor) (n p : Nat) (ha : favAnchorTest T a=true) :
    validDirectPool T (makePool T a n p).item=true := by
  simp only [favAnchorTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ha
  obtain ⟨⟨⟨⟨hlen,ht⟩,nc⟩,hm⟩,roots⟩ := ha
  let prog := decodeProg n p
  let parentBank := prefixBank a.lifts prog
  let childBank := prefixBank a.roots prog
  simp only [validDirectPool,validPool,makePool,hlen,ht,nc,hm,beq_self_eq_true,Bool.not_false,
    Bool.and_self,Bool.true_and]
  apply List.all_eq_true.mpr
  intro x hx
  change x ∈ childBank.zip parentBank at hx
  obtain ⟨inside,tow⟩ := favorablePair (favorablePrefix roots prog) hx
  change (numAvail childBank x.1 && better a.child x.1 (projectWord a.rows x.2))=true
  change x.1∈childBank at inside
  simp [numAvail,inside,tow]
def favAnchorsPass (T : W) (anchors : Array Anchor) (ab : Nat) :=
  (List.range (2^ab)).all (fun i => favAnchorTest T (anchors[i]?.getD emptyAnchor))
theorem favReadPass {T anchors ab} (h : favAnchorsPass T anchors ab=true) (v) :
    validDirectPool T (poolRead T anchors ab v).1.item=true := by
  apply fav_zip_lift_pass
  apply List.all_eq_true.mp h
  apply List.mem_range.mpr
  exact Nat.mod_lt _ (by positivity)
theorem fav_packed_db_ok {T anchors ab} (h : favAnchorsPass T anchors ab=true) (first stride n v : Nat) :
    poolDBValid T (poolChunk T anchors ab first stride n v) := by
  unfold poolChunk poolDBValid
  apply balanced_every
  intro i
  exact favReadPass h _
end MonoFront64141

namespace t1_8_11
open MonoFront64141 MonoSlice64141
def raw : List W := [33554199, 33554281, 170, 204]
def target : W := 33554191
def probes : List (Row × Row) := [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 6 :=
  root_lower (L:=5) (test:=brute target raw probes 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t1_8_11

namespace t1_9_12
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33553959,33554137,346,412,488]
def target : W := 33553935
def a0 : Anchor := ⟨[0,1,2,3,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554415,t1_8_11.target,t1_8_11.raw,[33553959,33554121,330,396],6,t1_8_11.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,4),(0,5),(1,5),(2,5),(3,4)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
theorem br5 {v l r} (h : stepTest db0 target raw 4 j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db0) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h hl hr
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
theorem br6 {v l r} (h : stepTest db0 target raw 5 j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db0) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h hl hr
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6) (acts:=acts) v6Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_9_12

namespace t1_9_14
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33554369,33553967,210,340,408]
def target : W := 33553951
def a0 : Anchor := ⟨[1,2,3,4,5,6,7,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],510,t1_8_11.target,t1_8_11.raw,[46,210,340,408],6,t1_8_11.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(1,5),(2,5),(3,5)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
theorem br5 {v l r} (h : stepTest db0 target raw 4 j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db0) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h hl hr
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
theorem br6 {v l r} (h : stepTest db0 target raw 5 j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db0) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h hl hr
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6) (acts:=acts) v6Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_9_14

namespace t1_12_13
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550759,33551961,2650,3164,3752,3888]
def target : W := 33550399
def a0 : Anchor := ⟨[0,1,2,3,6,7,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554127,t1_9_12.target,t1_9_12.raw,[33550471,33551945,2634,3148,3720],7,t1_9_12.lower⟩
def a1 : Anchor := ⟨[5,0,1,2,4,8,9,10,11,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],33554231,t1_9_14.target,t1_9_14.raw,[3616,33550631,33551889,2578,3092],7,t1_9_14.lower⟩
def a2 : Anchor := ⟨[5,0,1,2,3,7,9,10,11,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],33554095,t1_9_14.target,t1_9_14.raw,[3616,33550503,33551881,2570,3084],7,t1_9_14.lower⟩
def a3 : Anchor := ⟨[0,1,2,4,6,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554263,t1_9_12.target,t1_9_12.raw,[33550599,33551953,2642,3156,3856],7,t1_9_12.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def db0 := pd 0 27 66 0x107294920c920e31100008314001052947208920a30900008214000c52800202420e31123144120000c428000805000304e00081940010228002046000404a0004110000813900102b28030d240040a0000c328001845000308c0006094a08c251411849202201000061100004138002044000000600060108004159401069200105000062900008020c0082b20020d230020a00008328000824000100800041140000008001046000204a0000008000c3200020c400030485044128a08824901080800020c800000000010420001884000204840441288088248c10808
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 27 66 _
def pairsData : List (Row × Row) := [(0,6),(0,7),(0,8),(0,9),(0,10),(1,6),(1,7),(1,8),(1,9),(1,11),(2,6),(2,7),(2,8),(2,10),(3,6),(3,9),(3,10),(3,11),(4,6),(4,9),(4,10),(4,11),(5,7),(5,8),(5,9)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[2,4,6,88,90,92,160,288,520,528,600,602,680,816,1032,1040,1112,1116,1192,1328,1544,1552,1704,1840,2056,2064,2136,2138,2140,2142,2216,2352,2568,2576,2650,2654,2728,2864,3080,3088,3164,3166,3240,3376,3616,3678,3752,3754,3756,3758,3834,3836,3838,3888,3890,3892,3894,3962,3964,3966,4024,33550337,33550339,33550341,33550343,33550425,33550759,33550847,33550937,33550939,33551359,33551449,33551453,33551871,33551961,33551963,33551965,33551967,33552383,33552895,33552987,33552991,33553407,33553501,33553503,33553919,33554011,33554013,33554015,33554089,33554091,33554093,33554169,33554171,33554173,33554225,33554227,33554229,33554297,33554299,33554301,33554351,33554359]
def nd := structPlanChunk words ps 7 25 10
def ne := structPlanRead words ps 7 25 10
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := hybridNode acts v3 db0 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db0) (acts:=acts) (prev:=v3) (tab:=tab) v3Ok db0Ok h
def v4b0 := nd 11 0x2083c06e0c8168280460780c81401e028028000 14 0x31ca440c62b55d621c254188548040b55d5234254188550040b55d464c254188558020b55d3e6c2542c6231461b55d62141542c6231461b55d62105542c6231461b55d62104542c6231461b55d52103542c6231461b55d46103542c6231461b55d361035320a448041b55d0a082532ca440c61b55d081c05320a448441b55d0823f5320a448841b55d082be5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db0Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) v4b0Ok db0Ok h hl hr
def v5b0 := nd 12 0xfa6f4fef8ea1e4cdf5d9ed47cf0c99c42bebb94b3fae8a91a3a9e398c9358de8878287d177a7236cc67561e5c75705194c246b4143bd36630f2b826120a1b315c1050ae057000 47 0x850c2900835cad147840590b21522182d57288a2e1321642a44305aae511454264248550041b55ca22c200c00000c5dc0f355ca22c254248550020b55cb544484c8490aa00416ab94a8890990b188c5206d572d89081b21241280105aad509224264246250020ae5aa12c484c8490aa00836cb9444840190921540106d57a889080321242a8020daae531210060000062e0779aae531212a1242a8020daae511210264248550041b55ca224200c8490ab00416ab919c890990921560106d571c8908032124128020daa8491210064246250041ae509624200c64148a00416ab96a885058c829120082d572d450a0b4e210000c4c1e7355cb61415320a450041b55ca214100c64148900836ab914282058e820cc5292d5728150a031d04198a525aae444214064248550441b55ca05c27ec8590aa08c36ab911184fd90b21541186d57222109fb2163098a415aae45081bf642c8548861b55ca05c27cc8590a910c36ab940a84f990b188c520ad5728840df321442a4420daae444613e642c6231482b55cb61037ac8590a908c36ab948a84f590921541106d57281709eb1905228220daae510823d642c8550461b55c8c8427ac8590aa08c36ab911184f58c829122106d57228415eb21242a8220daae222e13d64248550441b550585c27ac8490aa08835ca0b8b84f590b21541206d51162309eb21642a8240d7222e4613d6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 12 0xf9cf45eeee97e40de9d92d3bce4c8dc36bdfb88b31adaa85a2e9d79809298d287b8247cd77671f6c867161a5c356c5154be4694123bb36430d2b625f2081b115a1050ae057000 47 0x21642a82305aae472884264288558020b55c74e4a84c8510ab00416ab8e9b950990a21560082d571d352a132163118a40daae472a105642c6231481b55c8e54206c8510ab008370b8d4a840990a21560106d589a95081321442ac020dbae372a10164288558041b5606e54202c8510ab00836cb8e4a840190a21560106d579c95080321442ac020daae3b2a10264288558041b55c7654202c8510ab00836ab8eca84018000018d81de6ab8eca84a8510ab00836ab8e4a840990a21560106d571c95080321442ac020daae372a10264288558041b55c6e54202c8510ab00836ab8d4a84098c829122106d574a8414031905224220daae9508201642c6031482b55d2a10304c8510ab00416a9119c950990a21560082b92a3392a1321442ac020daaa372a10164288558041ae566e54202c8510ab00836a90e4a840190a21560106b929c95080321642a82305aae45208c2642c8550460b55c8a41084c8510a900836ab914884058000018b81ee6ab914884a8510a900416ab96a28f0990a20920082d56aa451e132163118a40daae5b1e10364286248020ae5aad14784c8510ab00416ab949b8f0990a21520082d5723451e1321442a4020dbae451e10164288548041b5608a3c202c8510a900836ab91c784058000018b81ee6ab91c784a8510a900836ab9147840990a21520106d57228f080b21442ac020daae371e1016
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0x21440a4020daaa451e1016
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def v5b3 := nd 12 0xf9ef47ef0e99e42debd94d3fce8c91c3abe3b8cb35adea87a309d998292b8d487d8267cf77a7236cc67561e5c75705194c246b4143bd36630f2b826120a1b315c1050ae057000 47 0x8590aa08c16eb914c230990b21541182d582298461321642a82305aae47308c2642c8550460b55c8a61184c858c4629036ab914c841590b188c5206d572299081b21442ac020daae37321016000006360779aae373212a1442ac020daae353210064248550420b55d3088b84c8590aa09016a88b4c230990b21541202b911798461321442ac0105b2e506a5c264288558020b55ca4dcb84c8510ab00416abd41a970990a21560082d5728392e1321442ac0105aae506a5c2642c8548860b65ca258b84c8590a910c16abd44b170990b21522182d5729962e1321642a44305aae512c5c2642c6231481b55ca25c208c858c4629036ab944b840d90a21560106d571c9708030000031b703cd571c970950a21560106d571a97080b21442a44205aae96445c2642c8548880b5505a58b84c8590a911015ca0bcb170990a21560082d572d3b2a132163118a40daae5b2a10364288558020b65ca4dca84c8510ab00416abd49b950990a21560082d57293b2a1321442ac0105aae526e542642c8548460b65ca650a84c7590a908c16abd4ca150990b21521182d5729942a132163118a40daae532a104642c6231481b55ca654206c8510ab00416eb919c950990a21560082d5823392a1321442ac0105aae467654264288558020b55c8ce4a84c8510ab00416aa949b950990a21560082b95a9372a1321642a82305bae47288426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b3Ok : Consistent target raw 5 v5b3 := chk5 (tab:=v5b3) (by decide +kernel)
def v5b4 := nd 12 0xfc6f6ff18ec1e6ae13db4d5dd06cafc58c01baab53afcaa5a469ef9989418ea88b8347dd78672f6da68362c5d557651f4c847141a3c536e3172c02692121bb15c1050ae057000 47 0x64148a08416ababa8841190b188c5206d57574508232163118a40daaeae8a103642c6231481b55d5cdc206c858c4629036abab8b840d90b188c520ad5757840c034e210000c4c0ef355d5e10454248550420b5aea0b0b84c8490aa08415d5d417170990b188c5206d575651082b2163118a40daaeaca210364288548820b55d5911184c64148910416abab22841590b188c5206d575639081b2163118a40daaeac46103642c6131482b55d5a10302d3884000313703cd5756841550a21522082d6b222c461321442a44105756445c8c2642c6231480b55d5140a84c8590a900c16abaa221509a7108000eae00b9aaea82a12a1242a82105aaea6a05c2642c8548060b55d4d10b84c8590a900c16aba9a2150990b188c5206d575345081b0000031703dcd5753170950b21520186d575315080321642a80205aae5144842642c6231480b55d4511084d3884000737003cd5751210950b21540102d5728a0461321642a80205aae5140842642c6231481b55ca284206c8510a910416aba82223098000018bb81e6aba81184a8590aa00c36aba810840590a21560082d57283536132163118a405aae51345c264288558020b55c88d4d84c858c4629016ab914d230990a21560106d571a9b08134e210001cec00f355c6a6c254288558020b75c88d4c84c8510ab00416ac111a990990a21560082d572339321321442ac0105aae446e6426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b4Ok : Consistent target raw 5 v5b4 := chk5 (tab:=v5b4) (by decide +kernel)
def v5b5d := ne 0x21442ac0105aae446a6426
def v5b5 := planBranch v5b5d v5b3 v5b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b5Ok : Consistent target raw 5 v5b5 := br5 (v:=v5b5d) (by decide +kernel) v5b3Ok v5b4Ok
def v5b6d := ne 0x21642a82305ab047288426
def v5b6 := planBranch v5b6d v5b2 v5b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b6Ok : Consistent target raw 5 v5b6 := br5 (v:=v5b6d) (by decide +kernel) v5b2Ok v5b5Ok
def v5b7 := nd 12 0xfaaf53efcea5e4edf7da0d49cf2c9bc44bedb96b3fae8a91a3a9e398c9358de8878307d978272b6d467d6265cf5785214ca47341c3c536e3172c02692121bb16410d0b605f000 47 0x8590a910c16ab8e4b950990b21522186d57541509f321242a8220daaea62e13d64288548020b55c8a74884c8310aa08c16ab914c930990621541182d572395261321642a82305aae4532442642c6231481b55ca284282c8590aa08c16ab91ca8f0990b21541186d57512109fb21642a8230daaea04613d64188550460b55c8a4c884c8490aa00416ab944e8b0990621522182d5728971a13190522c0105aae5b3e14164188548460b55ca654684c8590a910c16ab944b8b0990b21541182d5722911e1321642a42305aae532a24263a083314a4b55cb654384c858c4629036ab96ca85058e820cc5292d571a950a0321642a4230daae372a13f642c8548861b55c725427cc8310a910c16ab94468b0990621541186d57229309fb21642a44305aae5116242642c8550461b55c8a4427ec8590aa08c36ab914884f590b21541186d57228f09fb20c42a4430daae511a13e642c8548861b55ca22c27cc8490aa08836ab944584f590b21522186d57288909f32163118a40daaeb0b6103642c6231480b55d6148a84c858c4629016abac28170990b188c5202d5758502a132163118a40daaeb0a2103642c6231480b55d6119084c858c4629016abac22230990b188c5202d57584442132163118a40daaeb08a103642c6231481b55d60d4206c858c4629036abac10840d90b188c5206d575815081b4e210001ccc00f355d621035
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b7Ok : Consistent target raw 5 v5b7 := chk5 (tab:=v5b7) (by decide +kernel)
def v5b8 := nd 12 0xfa2f4bef4e9de46defd98d41ceac93c3cbe5b8eb37ae0a89a329db98492d8d687f8287d177a7236cc67561e5c75705194c246b4143bd36630f2b826120a1b315c1050ae057000 47 0x8490ab00416aba91d950990921560082d54d2492a1321242ac0105729a496542642c8550440b55d4d14884c858c4629016abac28890990b188c5202d5754451e132163118a405aaea272542642c8550460b55d4651084c8590a910816abab288b0990b21541102d5753451e1321642a82205aaea66e3c2642c8550440b5554d14784c8590aa08815cae9a28f098e820cc5292d5757450e1320c42a40305aaea68a34264188558020b55c8a7cc84c74106629496abab28870990621540102d5728a1261320c42ac0105aae513e5c264188550020b55cb6ac484c8310a900416ab96d28f0990621560082d572d9f2a1320c42ac0105aae533e54264188558020b55c8e7ca84c8310ab00416aba79d950990621560082d56cf3d2a1320c42ac010572d9e7e54264188558041b55d3e54204c8590aa08c3c2b911084fd90b21522187817281509f321242a8220efae502e13d642c8550461df5c888c27ac8590aa08c36b6d11084fd90b21522186d6d281509f321242a8220dad9502e13d642c8550461b5b2888c27ac8490ab00416ab94528b0990621522182d5728a11a1321242ac0105aae534a242642c6231480b55ca28c484c858c4629016ab8d4d950990b188c5206d5753450a0b21642a44305aae51422c2642c8548460b55c6e64a84c8590a910c16ab9450890990b21522102d575039121321642a44405aa849422426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b8Ok : Consistent target raw 5 v5b8 := chk5 (tab:=v5b8) (by decide +kernel)
def v5b9d := ne 0x21642a444057284b422426
def v5b9 := planBranch v5b9d v5b7 v5b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b9Ok : Consistent target raw 5 v5b9 := br5 (v:=v5b9d) (by decide +kernel) v5b7Ok v5b8Ok
def v5b10 := nd 12 0xfa2f4bef4e9de46defd98d41ceac93c3cbe5b8eb37ae0a89a329db98492d8d687f8287d177a7236cc67561e5c75705194c246b4143bd36630f2b826120a1b315c1050ae057000 47 0x64148a08416ababc9841190621541182d6ba2924a1320c42a8230575745249c264288558020b75d5514c84c8510ab00416ac2aa2990990a21560082d575547321321442ac0105aaeaa8a64264288558020b55d54dcc84c8510ab00416b55522990990a21560082baaab45321321442a40305aaea68a74264288548060b55d4e70b84c8510a901016b4d14e2d0990a21520202ba9a29c5e1321442ac0105baeaa8e54264288558020b561551ca84c8510ab00416abaaa3950990a21560082d57553b2a1321442ac0105ad5548e54264288558020aeaaad1ca84c8590aa08816ababa2910990b188c5202d5758451e132163118a405aaea86e542642c8548460b55d5250a84c848c4629016abac288d0990921560082d5728a5361321242a80205aae514674264288558020b55d5514884c8310aa08816aba9a2930990621522102d5756511a1319052244105aaead1a10564188548860b5aca230c84c8310a910c15d594461b0990921560082d9728a52e1321242ac0105aaf514a5c264248558020b55ca694b84c8490ab00416ab9452970990921560082d5752392e1321242ac0105aa8a4925c264248558020ae51492cb84c8490aa00816ab94509d0990921540182d57509c461321242a80305aa8a138b4264248550060ae514271784c8510ab00416abaaa38f0990921560082d9729a52a1321242ac0105aaf534a5426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b10Ok : Consistent target raw 5 v5b10 := chk5 (tab:=v5b10) (by decide +kernel)
def v5b11 := nd 12 0xf4bef4e9de46defd98d41ceac93c3cbe5b8eb37ae0a89a329db98492d8d687f8287d177a7236cc67561e5c75705194c246b4143bd36630f2b826120a1b315c1050ae057000 46 0x10a215201837d753453a131d442a40305ad9a68a74264248550040df5ca284e84c7490aa00816b654509d0990b215411037d753451e1321642a82205ad9a68a3c2642c6231480b55d627ca84c8590aa08816abaad1950990b21521182d5754a52a1321242a82205aaea742742642c8548860df5ca284484c8590a910c16b65450890990b21541102d5753a11e1321642a44305aaea742242642c6231481b55d62bc206c858c4629036abac56840d90b188c5202d5758aa2a1320c42a82105aaeaf545c2642c8548060df5d4d10a84c7590a900c16b669a2150990b188c5202d5758a62a132163118a405aaeb14884264188548820b55d5a91184c8590aa0081beb945021098eb21540102d6ca8a042132163118a405aaeb14084264286231480b55d60d4e84c8310a908816abab9b9d0990621522102d5756393a132163118a405aaeb06a642642c6231480b55d60d4b84c858c4629016abac1c950990b188c5202d5758372a132163118a405aaeb06a542642c6231481b55d6254206c8590a908816abab9b95098c829121082d575795082321641242205ad7546e542642c6248440aeaeacdca84c8590a910816abab1c95098c829122082d575695082b21642a44205ad64872542642c8548840aeac94e4a84c850c4629016abac22930990a21560082d575545361321442a40305aaea88a7426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b11Ok : Consistent target raw 5 v5b11 := chk5 (tab:=v5b11) (by decide +kernel)
def v5b12d := ne 0x20c42a82205aaeae8a4c26
def v5b12 := planBranch v5b12d v5b10 v5b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b12Ok : Consistent target raw 5 v5b12 := br5 (v:=v5b12d) (by decide +kernel) v5b10Ok v5b11Ok
def v5b13d := ne 0x21242ac0105aae534a5426
def v5b13 := planBranch v5b13d v5b9 v5b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b13Ok : Consistent target raw 5 v5b13 := br5 (v:=v5b13d) (by decide +kernel) v5b9Ok v5b12Ok
def v5b14d := ne 0x21242a82105aaeaea05c26
def v5b14 := planBranch v5b14d v5b6 v5b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b14Ok : Consistent target raw 5 v5b14 := br5 (v:=v5b14d) (by decide +kernel) v5b6Ok v5b13Ok
def j6 := hybridNode acts v5b14 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b14) (tab:=tab) v5b14Ok db0Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b14) v5b14Ok db0Ok h hl hr
def v6b0 := nd 12 0x9028a48467e077a7146ae6485a25444e64804223c435e3002a22441e61881220c405e000 24 0x42c62314a1b55ca1144840dd0921560106d5728451210174248558041b55ca11448401e7108000636c779aae508a24269c4200018bb99e6ab94448401a7108000636c779aae447224269c4200018db1de6aa12228909a7108000636c7797284a8a24269c42000000000000000008058cb3ce6ab9422850590b21541186d5728444213f742c61314a1b55ca110a84fde7108000e6e0f31aae444213f642c62314a1b55ca111084f9d0b21522206d5728442a13e79c420003abf80c6ab940a84f990b188c5286d572d502a13d742c62314a1b55cb511084f5d0b21541186d5728444613d742c8548881b55ca110b84f5d0b188c528ad572845081bd79c4200018bbbcc6ab940b84f590b2152220ad5728150803d79c4200018bbbcc6ab911184f590b2154120ad572221080bd7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 12 0x87a81c7be7607026a46465e85825244c646840a3ac34e2f02922341d617811a0bc05e000 24 0x9c4200018bb1ee6ab9147840590921560082f1aae508a24274248558020ba6ab94228909d0921560082e5aae508a24274248558020b566b94228909d0921560082d592e508a24274248558020b55cb54228909d0921560082d572c508a24279c4200019b81de6ab96a8890990921560082d57284e8a24274248558020b55ca13228909d0921560082d57284a8a24274248558020b55ca12228909d0921560082d5728448624274248558020b55ca11208909d0921560082d5728447224274248558020b55ca111a8909d0919560082d5728445624274248558020b55ca11148909d0b188c5282d57284442242742c8548880b55ca11441509d0919560102d572845104c274248558040b55ca11441109d0920960106d572845121077
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0x10920960106d572845121067
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 13 0x8fd46721ed0908153f31eccf087553911bccd8869132f18acbf05c52c9158ca6850526b129c8f044920d0fac77838d1ad0cac5f82cd14f09bc4802110f106cc30815509303dc19009903300cc000 48 0x42c60314a1b55c8a5108409d0b184c528ad5722950818179c420000000000008000000589b1de6ab914a8415a7108000636e679aae392a10069c4200018db1de6ab8dca840590a2156018ad571a950808079c4200039d819e6ab8d4a840990b21541202d54222d288c2742c85488a0b55088b4a1709e710800062ec779aae94445c2642c8550480ae5088bca2309d0b21522282b94222f285c279c4200018db1de6a9111c9509a7108000636c779725447254269c4200018bb1de6aa0b4a1709a710800062ec7797282f285c269c4200018bb1de6a88b4a2309a710800062ec7797222f288c264288558020bc6ab94228f09d0a21560082e9aae508a3c274288558020b96ab94228f09d0a21560082d59ae508a3c274288558020b564b94228f09d0a21560082d572d508a3c274288558020b55cb14228f09d0a21560082d572b508a3c274288558020b55ca94228f09d0a21560082d57284e8a3c274288558020b55ca13228f09e71080006aec1b9aae5a8a3c264288558020b55ca11218f09d0a21560082d572844823c274288558020b55ca111b8f09d0a21560082d5728446a3c274286558020b55ca11158f09d0a21560082d572844523c2742c8550460b55ca11472109d0a19560102d5728451c7c274288558040b55ca11471d09d0b188c5282d5728451c54274288258041b55ca1147841dd0a20960106d5728451e106742c62314a1b55ca1147840dd0a21560106d5728451e10174288558041b55ca11478401e710800063ac7b9aae508a3c269c4200018eb1ee6ab941b8f09a710800063ac7b9aaa508a3c26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4d := ne 0x2710800063ac7b972b508a3c26
def v6b4 := planBranch v6b4d v6b2 v6b3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := br6 (v:=v6b4d) (by decide +kernel) v6b2Ok v6b3Ok
def v6b5 := nd 13 0x8e545b221d0b08293fd1f2cf3876d39f1c3cdb86ad33f193cc385ed2df15aca7850d26f12bc90045120f0fbc77838d1af0cbc5f82cd14f09bc48020d0ed06ac2f814d08f03bc18008d02f00bc000 48 0x9c4200018eb1de6ab941b950990a21560106d5728352a10274288558020ae56a111b9509d0b188c5282d5723452884274288558020b55c88e1a9509d0921541082d572894445c274248550420b55ca25101709d0b21522202d5728942c542742c8548881b65ca250a8401d0b21522206d57a8942a100742c8548881b55ca650a8401e71080006ae0779aae5328542642c62314a1b55ca250b840dd0921541106d5728942e101742c8548881b55ca250b8401e710800062ec779aae51285c2642c60314a1b55ca250a8409d0b188c528ad5728950818079c42000000000000000800058ab1de6ab944a841190b188c5282d57223928842742c62314a0b55c88d4a2309d0b21522182d5722392854274288558041b75c88d4a8405d0a21560106d5822352a10174288558041b55c8ce4a8405e71080006760779aae467254264288558041b55c8cd4a8405e71080006760779aae466a542642c62314a1b55c88e4a840dd0a21560106d5722392a10174288558041b55c88e4a8401e7108000636c779aae447254264288558041b55c88dca8405d0a21560106d5722352a10274288558020b5509111c9509d0a21560082b9425447254279c4200018eb1fe6aa941b9509a710800063ac7f972b506e542642c8550480b55c8a5112109d0a21522102d572294445c274288548840b55c8a5111509d0b21541206dd7229442101742c8550481b5608a5108405d0b21541206d5723944210179c4200019b81de6ab91ca210990b188c5286d57229446103742c8550481b55c8a5118405d0a21522106d572294461007
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := chk6 (tab:=v6b5) (by decide +kernel)
def v6b6 := nd 13 0x8c544b219d0688053e91e8cee874538b1b8cd68681329188cbe85c52cb158ca6850526b128c8e844520b0f9c7703851ab0c9c5f02c914d09ac47820d0ef06bc2f814d08f03bc17808d02f00bc000 48 0x42c8548880b55ca114a1709d0a21560106e1728452a10274288558041b75ca11ca8405e710800067e0779bae508e54264288558041b560a11ca8405e710800067e0779ab0508e54264288558041b562a114a8409d0a21560082d5728366254274288558041b65ea114a8401d0a21560106d9729452a10079c420001afb41e6cb94a2950990a21560106d57a9452a10079c420001afb41e6abd4a2950990a20960106d5728472a10774288258041b55ca11ca8419d0a21560106d5728472a10274288558041b55ca11ca8405d0a21560106d5728472a10079c4200019f81de6ab9423950990a21560106d5729452a10274288558041b55ca514a8405d0a21560106d5729452a10079c420001afb05e6ab94a2950990b188c5286d5728452a105742c62314a1b55ca114a8411d0b188c5286d5728452a10374288558041b55ca114a8409d0b188c5286d572d942a10379c4200019981de6ab96ca840d90a21560082d5723447254274288558020b55c8d11a9509d0a19560102d57283728ac274288558040b55ca0dca2909d0b21541182d5728372884274288558020b554a111b9509d0b188c5282d57283728542742c62314a0b55ca0d4a1709d0a21560106d9728352a10074288558041b55ca4dca8401e71080006bac179aae526e54264288558041b55ea0d4a8401d0a20960106d5728372a10774288558041b55ca4d4a8401e71080006ba0779aae526a54264288558041b55ca0e4a8401d0a20960106d5728372a106742c62314a1b55ca0dca840dd0a21560106d5728372a1017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := chk6 (tab:=v6b6) (by decide +kernel)
def v6b7d := ne 0x10a21560106d5728372a1007
def v6b7 := planBranch v6b7d v6b5 v6b6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b7Ok : Consistent target raw 6 v6b7 := br6 (v:=v6b7d) (by decide +kernel) v6b5Ok v6b6Ok
def v6b8d := ne 0x2710800062ec779aae45288c26
def v6b8 := planBranch v6b8d v6b4 v6b7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b8Ok : Consistent target raw 6 v6b8 := br6 (v:=v6b8d) (by decide +kernel) v6b4Ok v6b7Ok
def v6b9 := nd 13 0x8a943d212d0387ed3df1e3cec07313811b4cd48675323185cbd05b92c5156ca584fd267127c8e04412090f8c7683851a90c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x4288558020b55ca54229509d0b188c5282d572d51285c2742c62314a1b55cb544a840dd0a21560082d57284e8e54274288558020b55cad41b9509d0a21560082d57284c8e54274288558020b55cb511c9509d0a21560082d572d446e54274288558020b55ca941b9509d0a21560082d5729506e54274288558020b55ca541a9509d0a21560082d57284e6e54274288558020b55ca131b9509d0b188c5282d572d45288c274288558020b75ca11a29509d0a21560082d5828468a54274288558020b55ca11a29509d0b188c5286d572d452a10374288558020b55ca11a19509d0a21560082d57284682542742c62314a0b55ca544a1509d0b188c5282d572d352884274288558020b55ca119c9509d0a21560082d5729446e54274288558020b55ca119a9509d0a21560082d5729446a54274288558020b55ca111c9509d0a21560082d5728446e542742c62314a0b55cb4d4a1509e71080006760779aae5a7254269c4200019db05e6ab969b950990b188c5286d572d352a10374288558041b55cb4d4a8409d0a21560106d572d352a10174288558041b55cb4d4a8401d0a21560082d5728426e54274288558020b55ca101b9509d0a19560102d57284728ac274288558040b55ca11ca2909d0b21541182d57284728842742c62314a0b55ca514a2109d0b21541182d572845288c274288558020b55ca0d9a9509d0b188c5282d572d9440542742c62314a0b55ca11ca1509d0a21560082d57283666542742c8548880b55ca514a1509d0a21560106dd828452a1017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b9Ok : Consistent target raw 6 v6b9 := chk6 (tab:=v6b9) (by decide +kernel)
def v6b10 := nd 13 0x8bd447217d0608013e91e8cee874538b1b9cd68685329188cbe05c12c9158ca68501269127c8e043d2070f6c75837d1a70c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x4288558020b55ca13a29709d0a21560082d57284c8a5c274288558020b55ca11219709d0a21560082d572844825c274288558020b55ca111a9709d0a19560102d5728452cac274288558040b55ca114b2909d0b188c5282d5728452c842742c8548880b55ca114b1709d0b21522202d5728452c54274288558041b65ca114b8401e71080006bee079b2e508a5c264288558041b55ea114b8401e71080006bee079aaf508a5c264288558041b55ca514b8401e71080006bee079aae528a5c264288258041b55ca114b841dd0a20960106d5728452e10674288558041b55ca114b8405d0a21560106d5728452e10079c420001afb81e6ab9422970990a21560106d5728352e10079c420001aeb81e6ab941a970990b21522206d5728962e10079c420001abb81e6ab944b170990b21522206d5728962a10079c420001abb81e6ab944b150990a21560082f1aae508e54274288558020bb6ab94239509d0a21560082e9aae508e54274288558020b96ab94239509d0a21560082ddaae508e54274288558020b568b94239509d0a21560082d59ae508e54274288558020b564b94239509d0a21560082f1aae506e54274288558020ba6ab941b9509d0a21560082e5aae506e54274288558020b560b94239509d0a21560082d572d508e54274288558020b55cb54a29509d0a21560082d59ae506e54274288558020b55cb14239509d0a21560082d592e506e54274288558020b55cb541c9509d0a21560082d572d506e54274288558020b55cb141b9509d0a21560082d9729508a5427
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b10Ok : Consistent target raw 6 v6b10 := chk6 (tab:=v6b10) (by decide +kernel)
def v6b11d := ne 0x10a21560082d57a9508a5427
def v6b11 := planBranch v6b11d v6b9 v6b10
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b11Ok : Consistent target raw 6 v6b11 := br6 (v:=v6b11d) (by decide +kernel) v6b9Ok v6b10Ok
def v6b12 := nd 13 0x8e1447217d0608013e91e8cee874538b1b9cd7068932d18acbf85cd2cf15bca8051127112cc90045120f0fbc77838d1af0cbc6002cd14f09ac4782090ed069c2f014908d03ac17808d02f00bc000 48 0x4288558041b55ca114d8409e71080000000000000000009efe0079aae508a6c264288558020bc6ab94229909d0a21560082e9aae508a64274288558020b96ab94229909d0a21560082ddaae508a64274288558020b566b94229909d0a21560082d592e508a64274288558020b560b94229909d0a21560082d572d508a64274288558020b55cb14229909d0a21560082d57284e8a64274288558020b55ca13229909d0a21560082d5728468a64274288558020b55ca11219909d0a21560082d5728448264274288558020b55ca111a9909d0a19560102d57284530ac274288558040b55ca114c2909d0b21541182d572845308c2742c8550460b55ca114c2109d0b188c5282d5728453054274288558041b75ca114c8405e710800067e0779bae508a64264288558041b560a114c8405e710800067e0779ab0508a64264288558041b55ca11cc8405e710800067e0779aae508e64264288158041b55ca114c841dd0a20560106d5728453210674288558041b55ca114c8405d0a21560106d5728453210079c4200019f81de6ab9422990990a21560106d5722353210179c4200019d81de6ab911a990990b21541206d5722984610179c4200019b81de6ab914c230990b21541206d5722984210179c4200019b81de6ab914c210990a21560082f1aae508a5c274288558020ba6ab94229709d0a21560082e5aae508a5c274288558020b66ab94229709d0a21560082d59ae508a5c274288558020b564b94229709d0a21560082d57ae508a5c274288558020b55cb54229709d0a21560082d572c508a5c27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b12Ok : Consistent target raw 6 v6b12 := chk6 (tab:=v6b12) (by decide +kernel)
def v6b13 := nd 13 0x8cd44f21bd0808113ef1eacef874d38f1bbcd8068d32f18bcc005d12d115bca8051127112cc9004512110fcc7883951b30cdc6102d915509ec4902190f506dc30815509303dc18809103100cc000 48 0x42c8548881b55ca114484f5d0b188c5282d57585aa0542742c62314a0b55d616a22109d0b188c5282d57585088842742c62314a0b55d614221509e7108000eee0079aaeb0a054269c420003bb801e6abac22210990b188c5282d572daea0542742c62314a0b55cb6ba22109d0b21541102d575750888c2742c62314a0b55d5d4221709d0b188c5286d5757508a10379c4200019b81de6ababa8170990b188c5286d5757502a100742c62314a0b55d5d11a2109d0b188c5282d57574468542742c62314a1b55d5d11a840dd0b188c5282d5757444054279c4200019b81de6ababa2230990b188c5286d57574442103742c8550461b55d5d1108405d0b188c5286d57574442100742c62314a1b55d5d10a840de71080006660779aaeae8a103642c62314a0b55cb6b281509d0b188c5282d572dac88842742c62314a0b55d594222309d0b21522182d575650885c2742c62314a1b55d59422840dd0b188c5282d57565068842742c62314a0b55d5941a1509d0b188c5286d5756506a103742c62314a0b55d594101509d0b188c5286d57565042103742c62314a1b55d5940a840de71080006aee079aaeaca05c2642c61314a1b55d5940a8405d0b21522186d5756502a10079c420001aab81e6abab28840da71080006aee079aaeac888c2642c61314a1b55d591108405d0b21541102d57535088842742c62314a0b55d4d4221509e710800073a07b9aaea68884269c420001cd81ee6aba9a2150990b188c5282d5728a088842742c8548880b55ca28221509e710800073ae079aae51408426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b13Ok : Consistent target raw 6 v6b13 := chk6 (tab:=v6b13) (by decide +kernel)
def v6b14d := ne 0x27108000736e079aae51405426
def v6b14 := planBranch v6b14d v6b12 v6b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b14Ok : Consistent target raw 6 v6b14 := br6 (v:=v6b14d) (by decide +kernel) v6b12Ok v6b13Ok
def v6b15d := ne 0x10a21560082d5729508a5c27
def v6b15 := planBranch v6b15d v6b11 v6b14
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b15Ok : Consistent target raw 6 v6b15 := br6 (v:=v6b15d) (by decide +kernel) v6b11Ok v6b14Ok
def v6b16d := ne 0x10b188c5286d572d94421037
def v6b16 := planBranch v6b16d v6b8 v6b15
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b16Ok : Consistent target raw 6 v6b16 := br6 (v:=v6b16d) (by decide +kernel) v6b8Ok v6b15Ok
def v6b17 := nd 13 0x8a1439210d0287e53db1e1ceb072937d1b2cd3866d31f183cbc05b12c1154ca484f5263125c8d04392050f6c75837d1a70c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x42c8550481b55c8a5478405d0b21541186d5728a04213d742c8548881b55ca280a84f5cc829160082d5728453e14174288548880b55ca114e8909d09188c5282d572d512a34274188548880b55ca114a8d09d0621522202d572895185c274188548881b55ca25468401cc829122082d5722951a105741885488a0b5508a5461909d0621522282b942295186c274188550460b55ca11498f09d0b188c5282d572d512a242742c8548880b55ca114a8909d0b21522206d57289512100742c8548860b55c88e4a8909d0b21522282d5424452a242742c85488a0ae509514a8909ce820cc5316d5728452a1c274248550461b55ca114e84fdd0a21522206d5728453a13e74248550441b55ca270b84f5d0921541206d57229c4613d74248550481b5508a71684f5d0921541206b94229c5e13d742c62314a1b55ca114a8505d0b21541186d5728453213f73a083314c5b55ca114a8501d0b21541186d5728453213d742c8548881b55ca114b84f9d0b21541186d5728452a13f742c61314a1b55c88d4a84fdd0b21541206d5722944213f742c8548881b55ca114b84f5d0b21522206d5728452a13e742c62314a1b55ca0d4a84f9d0b21522206d5728942a13e742c62314a1b55cb4d4a84f5d0b21541186d5728472a13d742c8548881b55ca514a84f5d0b21541186d5728372a13d74248550441b55ca250b84f5d0b21522186d5722392a13d742c8550481b55c8a51184f5d0621522202d5728451a24274188550461b55ca114984f5d0b21541186d5728451e13d7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b17Ok : Consistent target raw 6 v6b17 := chk6 (tab:=v6b17) (by decide +kernel)
def v6b18 := nd 13 0x8a543b211d0307e93dd1e2ceb872d37f1b3cd40671321184cbc85b52c3155ca504f9265126c8d843d2070f6c75837d1a70c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x4248558041b55ca29448401d0921560082d5752447224274248558020b551492228909d0921560082b94524a8a242742862314a0b55cb4d4e9509d0921541182d5728473a54274288548880b55ca514e9509d0621541182d5728373a54274248550420b55ca274a1709d0621522182d5722393a54274248550480b55c8a74a2309d0921541082d574e94445c274248550420b55138b4a1709d0921541082b944e2f285c2742485504a0b54538b4a2309d0921541282b914e2f288c2742485504a0a84538b969509d0b188c5282d57284536542742c8550460b75ca114c9509d0b21541182d58284532542742c8550460b55ca11cc9509d0b21541182d57284532542742c62314a0b55c88d4c9509d0b21541202d572299288c2742c8550480b55c8a64a2109d0b21522202d5728a08a24279c420001cdb9d26ab9450890990b21522202d9728452e542742c8548880b55ea114b9509d0b21522202d5729452e542742c8548880b55ca114b9509d0b188c5282d5728352e542742c8548880b55ca25ca1709d0b21522202d57289728542742c8550461b55d4d11084f5d0b21522206d5753442a13d74248550460b55ca114e8f09d0a188c5282d572d452a4c274188550460b55ca114a9309cc829141082d5728952610474188550480b55c8a5492309d0621541206d5722952610174188550480b5508a5492509d0621541202b942295249c2742c62314a0b55cb514a8f09d0b21541182d5728452a3c2742c8550460b55ca0dca8f09d0b21541182d5528452a3c27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b18Ok : Consistent target raw 6 v6b18 := chk6 (tab:=v6b18) (by decide +kernel)
def v6b19d := ne 0x10b21541182b95a8452a3c27
def v6b19 := planBranch v6b19d v6b17 v6b18
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b19Ok : Consistent target raw 6 v6b19 := br6 (v:=v6b19d) (by decide +kernel) v6b17Ok v6b18Ok
def v6b20 := nd 13 0x8d545321dd0908193f51eecf187393851b6cd50679323185cbd05b92c5156ca584fd265126c8d843d2070f7c76037d1a70c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x4248558020b5a49111c9509d0921560082ba925447254274248558020a8a4952229509d092156008399aae508a24274248558020e56ab94228909d092156008389aae508a24273a48558020b5b8b94228909d0b188c5282d5728a28a54279c4200000000000200000007df81d26ab9451950990b188c5282d5757508a242742c8550440b55d4d4228f09e710800073ac789aaea68a3c2642c8548860b55d594228909e71080006aee749aaeaca2242642c62314a0b55cb54509509d0b21522202d5728a08a542742c62314a0b55ca281a9509d0b21541182d5728a128842742c8548880b55ca284a1509d0b21541186d5728a12a101742c8548881b55ca284a8401e710800073ee749aae514254264188558020b55d554228909d0621560082d5728a48a3c274188558020b55cb544f9509d0621560082d572d453e54274188558020b55cb679a9509d0621560082d5728453e54279c4200019d85ce6ab96cf950990621560082d57289e6e54274188558041b55ca27ca8401d0621560082d57229e7254274188558041b55c8a7ca8405d0621560082d54229e7a54274188558020ae508a79f9509d0b215411877d728444213d742c8548881df5ca110a84f5d0b21541186d6ca8444213d742c8548881b5b2a110a84f5d0b21541186d5757444213f742c8550461b55d5d11084f5d0b21522186d5756502a13e742c8548861b55d5940a84f5d0921541182d5728453a64274248550480b55c8a74c2309d0a21522202d5728453a5c274288548880b55ca274b1709d0921560082d572d514a2427
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b20Ok : Consistent target raw 6 v6b20 := chk6 (tab:=v6b20) (by decide +kernel)
def v6b21 := nd 13 0x8b9445215d0507f93e51e6ced873d3871b6cd5867d327187cbe05bd2c7157ca584fd265126c8d843d2070f7c7603811a90c8c5e82c514b099c4702090ed06ac2f814d08d03ac17808d02f00bc000 48 0x9c4200000000000008000007efb0626abaa22950990b21541102d5757508a3c279c4200019bb1e26ababa28f0990b188c5282d572da68a542742c8550440b55d4d4229509d0b188c5282d5753446a542742c8550460b55d4d14a2109d0b21522202d57534528542742c8550461b55d4d14a8405d0b21522206d5753452a10079c420001cfb1e26aba9a2950990b188c5282d5756508a3c2742462314a0b55d5d4228d09d0921560082d5728a48a64274188548860b55d594228d09d0621522182d5756511854279c420001abb81e6abab288d0990921560082d5728a48a5c274248558041b55ca294b8401e71080006bee079aae514a5c264288548880b55ca28229d09e710800073ee079aae514274264288558020b55cb6aa28f09d0a21560082d5755508a3c274288558020b55d5541b8f09d0a21560082d6aaa508a3c274288558020aeaaad4228f09d0a21560106d5755451e10174248558020b55ca54529509d0921560082d572da47254274248558020b55cb691a9509d0b188c5282d572da52884274248558020b55ca29239509d0921560082d5729a48a54274248558020b55aa29249509d0921560082b96a8a49654274248558020b55ca291b9509d0b21522202d5728a5285c274248558041b65ca294a8401d0921560106d57a8a52a10074248558041b55ca694a8401e71080006be0779aae534a54264248558041b55ca294a8409d0921560082d5752467254274248558020b55d4911c9509d0621522082d575245288c274248558041b55d48e4a8401d0921560106d5452492a1007
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b21Ok : Consistent target raw 6 v6b21 := chk6 (tab:=v6b21) (by decide +kernel)
def v6b22d := ne 0x10921560106b94524b2a1007
def v6b22 := planBranch v6b22d v6b20 v6b21
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b22Ok : Consistent target raw 6 v6b22 := br6 (v:=v6b22d) (by decide +kernel) v6b20Ok v6b21Ok
def v6b23d := ne 0x10921560082d5728a48a2427
def v6b23 := planBranch v6b23d v6b19 v6b22
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b23Ok : Consistent target raw 6 v6b23 := br6 (v:=v6b23d) (by decide +kernel) v6b19Ok v6b22Ok
def v6b24 := nd 13 0x8b5443215d0507f93e51e6ced87393851b6cd58679325186cbd05b92c3155ca504f9265126c8d843d2070f7c7603811a90c8c5e82c514b099c4702090ed069c2f014908d03ac17808d02f00bc000 48 0x42c62314a0b55d594239509d0b21522182d5756528a542742c62314a0b55d5941c9509d0b188c5282d5756506e542742c8548860b55d5944a1709d0b188c5286d5756512a103742c8548840b55d5911c9509d0a21522082d575645288c279c420001cdb9d26abab1c950990b184c5286d5756352a10174188550440b55d5d4229309d0621541182d5757452484279c4200019b81ee6ababa2930990a21560082d5755508a64274288558041b55d5514c8405e710800067e07b9aaeaa8a64264248550440b55d4d4229d09e710800073e07b9aaea68a742642862314a0b55d594229309d0a21560082d5755508a5c274288558020b55cb6a9b9509d0a21560082d572daa6a54274288558020b55d554239509d0a21560082d5755528a54274288558020b55b555229509d0b188c5282d572dab2854274288558020ae5b555a29509d0a21560082d5755526e54274288558020b55d5541b9509d0a21560082d5755468a54274188550420b55d5544a1709d0a21560082d5755447254274288558020b5aaa941b9509d0a21560082baaab506e542742c8550460b55d5514a2309d0a21560106dd755452a10174288558041b5615514a8405d0a21560106d5755472a10179c4200019f81ee6abaaa3950990a21560106d5755452a10274288558020d556a94229509d0a21560106d5755372a10174288558041b5aaa914a8405d0a21560106baaab452a10174288558020e66ab94228f09d0a2156008395aae508a3c274288558020e26ab94228f09cea21560082d6e2e508a3c27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b24Ok : Consistent target raw 6 v6b24 := chk6 (tab:=v6b24) (by decide +kernel)
def v6b25 := nd 13 0x8a943d212d0387ed3df1e3cec07313811b4cd48675323185cbd05b92c5156ca584fd267127c8e04412090f8c7683851ab0c9c5f02c914b099c4702090ed06ac2f814d08f03bc18009102f00bc000 48 0x4288548880b5aca114e2d09d0a21522202bab284538bc274288558020e66ab94229909d0a2156008399aae508a5c274288558020e66ab94239509d0a2156008399aae506e54274288558020e56ab94229909d0a2156008395aae508a5c274288558020e56ab94239509d0a2156008395aae506e54274288558020e46ab94229909d0a215600838daae508a5c274288558020e26ab94229909d0a2156008389aae508a5c274288558020e26ab94239509d0a2156008389aae506e54273a88558020b5bcb94229909cea21560082d6eae508a5c273a88558020b5b8b94229909cea21560082d6e2e508a5c273a88558020b5b8b94239509cea21560082d6e2e506e542742c62314a0b55d614229909d0b188c5282d5758508a5c2742c8550440b55d5d4229909d0b188c5282d57585a6a542742c62314a0b55d614239509d0b188c5282d5758528a542742c62314a0b55d614229509d0b188c5282d5758506a542742c62314a0b55d6144a1509d0b188c5282d5758446a542742c62314a0b55d6114a2109e7108000f760749aaeb06a542642c62314a0b55d5d4229709d0b188c5282d5756508a642742c62314a0b55cb6b9a9509d0b21541102d5757508e542742c62314a0b55d5d4a29509d0b21541102d5757506e54274248550420b55d5d44a1709d0b188c5282d57574472542742c62314a0b55d5d11b9509d0b21541182d575745288c2742c62314a1b55d5d14a840de7108000736c749aaeae6e542642c62314a1b55d5cd4a8401d0b21522182d5756508a5c27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b25Ok : Consistent target raw 6 v6b25 := chk6 (tab:=v6b25) (by decide +kernel)
def v6b26d := ne 0x10b188c5282d572dac6a5427
def v6b26 := planBranch v6b26d v6b24 v6b25
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b26Ok : Consistent target raw 6 v6b26 := br6 (v:=v6b26d) (by decide +kernel) v6b24Ok v6b25Ok
def v6b27 := nd 13 0x8a1439210d0287e53db1e1ceb072937d1b2cd3866d31f183cbc05b12c1154ca484f5263125c8d04392050f6c75837d1a70c7c5e02c1149098c4682050eb069c2f014908d03ac17808d02f00bc000 48 0x42c8550460b55d5d14a8f09d0621522182d5756512a342742c8548880b55ca29508909d0b21522202d5728a52e54274248550460b55ca284e9509d09215411877d728453a13d742c8550460b55d4d14a8f09d0b21522182d5756512a24274248550461b5b2a114e84f5d0b2154118785728452a13f742c8548881e05ca114a84f9d0b21541186d6da8452a13f742c8548881b5b4a114a84f9d0b21541186d5755452a13f74248550461b55d4d14e84f5d0b21522202d5728a12a242742c8548881b55d5114a84f9d0b21541186d5753452a13f742c8550461b55d4d14a84f5d0b21522206d5728a52a13e74248550461b55ca284e84f5d0b21541186d5728a32a13f742c8550461b55d4d14784f5d0b21522206d5728a12a13e742c8550461b55ca284a84f5d0b21522206d5728a11213d742c62314a0b55d62ba81509d0b188c5282d5758ae88842742c62314a0b55d62b281509d0b188c5282d5758ac88842742c62314a0b55d5eb281509d0b188c5282d5757ac88842742c8550440b55d5eaa22109d0b188c5282d5757aa88542742c62314a0b55d5aaa81509d0b188c5282d5757a488842742c62314a0b55d594522109d0b21522182d57565148542742862314a0b55d614229d09d0921541082d575751385c2742862314a0b55d5d11a9d09d0921541182d575745388c274248550460b55d5d14e2109d0921541182d6ba84538b4274248550460aeaea114e2f09d0a188c5282d5756506a74274288548860b55d5944e1709d0a21522182d575651385427
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b27Ok : Consistent target raw 6 v6b27 := chk6 (tab:=v6b27) (by decide +kernel)
def v6b28 := nd 13 0x8b5443215d0507f93e51e6ced873d3871b7cd60681329188cbe85c12c9157ca60501269128c8e844520b0f9c7703891ad0c9c5f02c514b099c4702090ed06ac2f814d08f03bc17808d02f00bc000 48 0x42c8550461dfb2a114a84f5d0b215411877d753452a13d742c8550461b5b34d14a84f5d0b215411877d728a12a13d742c8550461b5b2a284a84f5d0b21541186d5753a12a13d74188550440b55d5eaa29d09d0b188c5282d5758ae6a542742c62314a0b55d62b1a9509d0b188c5282d5757ac6a542742c62314a0b55d62aa29509d0b21541102d5757aa6e542742c8550440b5af555229509d0b21541102babd5568a54274188548860b55d594529d09d0b215411037d753508a54279c420001cfb1e0beba9a2950990b21541102d6cd3508a54279c420001cfb1e06b669a2950990b188c5282d5758a68a542742c8550440b55d5e9a29509d0b21522182d5756a68a542742c62314a0b55d614529509d0b21541102d5757aa8a3c2742c8550440b55d569a29509d0b21522102d5756a472542742c8548880b5aca29249509d0b21522202bab28a49654274188558020b55cb6ad29509d0b215222037d728a08a54279c420001cfb9d0beb9450950990b21522202d6ca8a08a54279c420001cfb9d06b65450950990b188c5282d57585142542742c8550440b55d5d4509509d0b21522182d57565142542742c8550440b55d569a28f09d0b188c5282d5757453e542742c8548880b55d4e9229509d0b188c5282d5756513e542742c8550440b55d554509509d0b21541102d57535142542742c8548880b55d4e8229509e710800073eef09aaea742542642c8548860b55d594528909d0b21522202d5728a54254274188550460b55d5d14a9309d0b21541182d575545325427
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b28Ok : Consistent target raw 6 v6b28 := chk6 (tab:=v6b28) (by decide +kernel)
def v6b29d := ne 0x10921541182d5753453a5427
def v6b29 := planBranch v6b29d v6b27 v6b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b29Ok : Consistent target raw 6 v6b29 := br6 (v:=v6b29d) (by decide +kernel) v6b27Ok v6b28Ok
def v6b30d := ne 0x10a21522082d575645388c27
def v6b30 := planBranch v6b30d v6b26 v6b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b30Ok : Consistent target raw 6 v6b30 := br6 (v:=v6b30d) (by decide +kernel) v6b26Ok v6b29Ok
def v6b31d := ne 0x10b188c5282d5754508a5427
def v6b31 := planBranch v6b31d v6b23 v6b30
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b31Ok : Consistent target raw 6 v6b31 := br6 (v:=v6b31d) (by decide +kernel) v6b23Ok v6b30Ok
def v6b32d := ne 0x10621522206d5728451a13d7
def v6b32 := planBranch v6b32d v6b16 v6b31
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b32Ok : Consistent target raw 6 v6b32 := br6 (v:=v6b32d) (by decide +kernel) v6b16Ok v6b31Ok
def j7 := hybridNode acts v6b32 db0 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db0) (acts:=acts) (prev:=v6b32) (tab:=tab) v6b32Ok db0Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (acts:=acts) (prev:=v6b32) v6b32Ok db0Ok h hl hr
def v7b0 := nd 13 0xca4636f0ed759b7a5a3eae7479a0a4ebe695298919c45e16504d7f43e0dccee026ceb37583ab5d55829293148b73fe9cc8d9a5ee2c4146c8c23f419d0b344261a60a003680da000 44 0xafec09c47a4000017233b60bcd572d446a54279c420001bbb05e6ab96a2944213a1442ac020daae508d14a840629aa16aea0e712c25800000000200100090600000000000000096760179aae508d14a84e858c4629816ab94223528842842c62314c0b55ca111a942a1455555d1b38d3c5e46490032492512490239800000000000008058c81de6ab9422392a13d2343ce34c92aaa06aab2aa05e40000000000000201632c179aae5088dca84e858c4629836ab9422352a10384288558041b55ca111a95080c21442ac020daae5088d4a84022c0afe711ccb4b4b004c80007046760779aae5a6a542642c62314c0b55ca114a202a145374e53538d3c5e464924801a2492490239800000000000800058a81de6ab9422944613a163118a60daae508a510840e10b21541206d57284528842030858c4629836ab94229442100842c62314c1b55ca114a15081c52d4bd3538d325e464924801a24924902398000000008000000589b05e6ab9422942e13a163098a60daae508a50a840610b21522286d5728452854201157ce22a00122000000000000002167e0779bae508a54202f57ce22a00122000000000000002167e0779ab0508a54202f534e22a0012200000000000000096bee079b2e508a54200f38840000000000000000010b3f03bcd5728472a10179c4200019f81de6ab94239509aa69c454002440000000000000012d7dc0f355ea114a8401ea4a96711c080009100000000000000025afb81e6ab94a2950803d4951ce2399696096002640001008d7d82f355ca514a84d43523388ea402880000000040040402c458ef355ca114a840dd0a2156018ad5728452a10101148d71388e244000007880000000000000053dfc00f355ca114a8409e710800063ac779aae506e54269c420001aeb99e6ab941a950803d2f4b4e2399696025802640001008c5d8ef355ca250b84d3884000357733cd5728942a1007aaeaa9c4732d2c12c004c800020118db1de6ab911c9509a7108000676c779aae446a54202f4e537388e65a580960099000040231763bcd57229446134e210000cdd8ef355c8a5108405e710800063ac7b9aae508a3c269c4200018db1de6ab94228909a710800073aef31aae50888427af388400039b7798d5728442a13d7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 13 0x65330e779ab6bd852b5f495a184c5a5631ce86a41bdf18e92712b5198cec025ceace15a6a6e504a5c52088523f29d3cd3a5f02c513748ee4121d68d205c627e10c8604238000 43 0x8510a911436ab94229d2a1008a5a989c470200000c1000040000000000058bb1de6ab944e942e13d374ece2381000006080002000000000002c5d8ef355c8a74a2309ea09c45400060800040000000000058bb1de6aa114e2d2a13d41388a8000c10000800000000000b1763bcb94229c5e542742c8550481b55ca114c95080c51b5055d4a4e2584b0004000000010008a6000000008000000166e0749aae508a64a84e8590a911436ab9422972a1008a1ea0a8a949c4b09610000000000200114c0000000004000002d5dc29355ca114b9509d0621541202d5728452a49085143569388e2440000008882002000000000002c558f7355ca114a9309e91a1e71a4c9555540d595502f20000000000010000b1563c4d5728452a3c2741885488a0b55ca114a8c2a1450d5a4e238910000002220080800000000000b1363bcd5728452a3427a468d9c69325555503955540bc80000000040000002c4d8e9355ca114a8909e710800073eef31aae508a7427af48d71388e244000007880000000100000043efc1e0355ca114a84fde91ae2711c48800000f100000000200000027eff8006ab94229509f3a163118a60daae5aa114a84f610b188c5306d5728446a5427b08590aa09036ab9422944213d842c85488a1b55ca114a1509ec21642a82415aae508a54202f610b2152228ad5728452a1007b15dd79388f4800002e473a0779aaeaea111084f38840003bb03bcd575750885427af2bb9c4732d2c12c1320001c119b81de6ababa22109a71080007bae079aaeaca111084f5b56f388f480000a91cdb81e6abab28442a13d6f5b4e23996960960990000e08d5dc0f355d5940a84d38840000000000000000010b3f03bcd5728453210179c4200019f81de6ab94229909a710800000000000000000096bee079aae508a5c200f388400035f703cd5728452e1321442ac0105aae5aa111a950a10b188c5302d572d508a510850858c4629816ab96a8452854284288558041b55cb542295081421442ac020daae5aa114a840610a21560106d572d508a5420115fd81388f4800002e46ba0779aae5aa0d4a84e8510ab00836ab94a8452a1008a8ea4a8a8b9c4bc8dc8c0000080040004730000000000000004b5d00bcd5729508a5427
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0x1388400037703bcd572d51285427
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def v7b3 := nd 13 0x5926bc957fa8951f282f3aa9a2cb824f72168d8c53213efdc78cbab1b20cd6614af116aeaf2546a8a138695e47ca230f666f031694448ae3f218589783f219409783280ca000 43 0x10b21522202d5756508a50a850858c2629836abab28452a101842c8548881b55d594229508044e210000f75ce9355d5941a9509eb6ade711e9000015235773a4d5756512854274288558020b55cb6aa8452a144e210000dfd837355cb6aa29509d0a21560082d57555088dca8508510ab00416abaaa8446a542842c8550460b55d554229442142163118a605aaeaaa114a150a10a21560106d5755508a5420308510ab00836abaaa8452a10089c42000040000000000000058eb1ee6abaaa8372a13d19388a8000c10800000000000000b1d63dcd6aaa508a5427a327115000182100000000000000163ac7b975556a114a84f388400033f63dcd5755452a1017a2289a128b9c4bc8dc8c2000000040004730000000040000000b9d03c4d5753508a5427a26889c4732d2c12c004c80002011cfb1e26aba9a29509a7108000100000000000000163ac7b9aaeaaa114784e8490ab00416ab96a8a48a54289c420001bf81de6ab96a8a52a13a1242ac0105aae514911c950a10921560082d5728a488d4a850858c4629816ab94524528842842c85488a0b55ca2922942a1421242ac020daae514914a840610921560106d5728a48a542011388400035f733cd5728a52a1007aaaac9c470200000c1004000000000000058db1de6aba922392a13d0b388a8000c10080000000000000b1b63bcd5452488a5427a1671150001820100000000000001636c779728a49514a84f4250140d0738966d089b4000000080008e60000000002000001736e149aae514114a84f40d01388e65a582580099000040239f73a4d5728a12a1320c42ac0105aae508a79a950a286ad2711c488000000131044000000000000058cb5ce6ab94229f2a13ce2100000200000000000002c6d8ef355ca29228909d0a188c5302d572d508a74a850850c4629816ab9422353a54284248550480b55ca114e94461421242a82405aae508a74a210a10a21522282d5728453a50b8508510a911416ab94229d285428
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b3Ok : Consistent target raw 7 v7b3 := chk7 (tab:=v7b3) (by decide +kernel)
def v7b4 := nd 13 0x4bea52b2308e5c57a1f3094817bf09ebaef8749b8b9b92d646522f916feb1a55aa9413d6986490a138fd27843589930bbe57228690ac78c36117e0a5c4641cd0b003280ca000 43 0x2163118a605aaeb15d422950a10b188c5302d5758aca114a850858c4629816ababd6508a542842c8550440b55d5eaa8452a144e210000efd8f1355d5eaa29509d0b188c5302d5756aaa114a850858c4629816ababa8a48a542842c8548880b55d59452452a144e210000f7dce9355d594529509d0621560082d5755514914a8508490aa08c16ababa8453a54284288548880b55d594229d2a1420c42a82305aaeaaa114e950a10621522282d5728a48a74a8508590aa08c16abaaa8452a3c28a3e7115000910000000040000000b9f77817d728452a13d7a3e7115000910000000040000000b9f7780d6ca8452a13d742c8550461b55d5d4229509fc21642a8230daaeaea114a84f610b21522206d5756508a5427d08590a911036abab28452a13d842c85488a0b55ca292295121421642a8230daaeaaa114a84f610b21541186d5753508a5427b144d15388e040004880000000100000002e7dde0355d4d14a84f5d0b21522286d5728a48a5427b08590a911436ab9450452a13d8a06829c4702000244000000008000000173eef01aae51425427ae8490aa09036ab94229d2a13d89c420001df81de6ababa8453a13ce210000f7dc0f355d594229d09d0b188c5302d57585aa114a85143523388ec800000010900000000208000027ff80526abac28452a13a163118a605aae5b5d422950a10b188c5302d57575088d4a8508590aa08c16ababa84528842842c62314c0b55d5d422942a1421642a8230daaeaea114a840610b188c5306d5757508a54201138840003bb63a4d5757446a5427aeebc9c47a40000548cdd8e9355d5d14a2109d0b188c5302d572daca114a850858c4629816abab28446a5428
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b4Ok : Consistent target raw 7 v7b4 := chk7 (tab:=v7b4) (by decide +kernel)
def v7b5d := ne 0x858c4629816abab2845288428
def v7b5 := planBranch v7b5d v7b3 v7b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b5Ok : Consistent target raw 7 v7b5 := br7 (v:=v7b5d) (by decide +kernel) v7b3Ok v7b4Ok
def v7b6d := ne 0x8490aa09036ab94229d2a1018
def v7b6 := planBranch v7b6d v7b2 v7b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b6Ok : Consistent target raw 7 v7b6 := br7 (v:=v7b6d) (by decide +kernel) v7b2Ok v7b5Ok
def j8 := hybridNode acts v7b6 db0 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db0) (acts:=acts) (prev:=v7b6) (tab:=tab) v7b6Ok db0Ok h
def v8b0 := nd 12 0xe39d18baaa3c8ce76063f51e3fd2dc16e000 12 0x2bda36711cd2ad4b4b0012c0004c800000c04000000008000000177e0749aaeaea114a84f5cd0f388e6956a58258096000264000006020000000001000000bdf70a4d5756508a5427a1ab3a7eb2a2e7134491630d129128000008940000001144000023cc2000000000000002c758f7355d554229509e86ab69faa6839c4d144a2458c300044a002250000000451000008f30080000000000000b1b63bcd5728a48a5427a1aa1a7e95a527134512912802458c300000044a00001144000023cc0002000000000002c5d8ef355ca114e9509e93a4a91a428e9c4d58948940225000005550000240d2040000008f30000000040000000b9f7780d5728452a13d7b069a9c4734ab52d2c012c0001320000030100000000000000025bf805e6ab96a8452a13d7d424e239969600a55a960000990000018080000000000000402c658ef355ca111a9509ebaa8a711ccb4b012c00052ad04c800000c04000000000002000162ac779aae508a51084f5ad5d388e65a5809600029568264000006020000000010000000b1363bcd572845285427a7ab1a46b0a3a71356252250011280001554000090348100000023cc0000000000000042cfc0ef355ca114a8405e99aa291a9e8e9c4d58948940044a00005550000240d2040000008f30000000000000004b5f703cd5728452a1007
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def j9 := hybridNode acts v8b0 db0 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db0) (acts:=acts) (prev:=v8b0) (tab:=tab) v8b0Ok db0Ok h
def v9b0 := nd 1 0x0 1 0x291a1a711ccb4b04b004c800078463ec779aae508a5426
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x44843,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 10 := root_plan (T:=target) (raw:=raw) (k:=9) (db:=db0) (tab:=v9b0) (acts:=acts) v9b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_12_13

namespace MixedCase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open MonoFront64141 MonoSlice64141
def fn (x : Fin 6 → Bool) := (30601641983 : Nat).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [6,4]⟩, ⟨.or, [7,3]⟩, ⟨.and, [5,8]⟩, ⟨.or, [1,0]⟩, ⟨.and, [4,10]⟩, ⟨.and, [3,11]⟩, ⟨.or, [12,5]⟩, ⟨.and, [2,13]⟩, ⟨.or, [9,14]⟩, ⟨.not, [15]⟩],16⟩
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩
def mRows : List Nat := [36, 40, 48, 29, 30, 35, 28, 33, 34, 15, 23, 27, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]
def mSample (r : Row) (i : Fin 6) := (mRows.getD r.val 0).testBit i.val
def mInput : List W := [3752, 3888, 33551961, 2650, 3164, 33550759]
theorem evInput : ∀ r : Row, mInput.map (fun w => obs w r)=List.ofFn (mSample r) := by decide +kernel
theorem evOutput : ∀ r : Row, obs t1_12_13.target r= !(fn (mSample r)) := by decide +kernel
theorem supplies : mInput.all (numAvail t1_12_13.raw)=true := by decide +kernel
theorem monoLower (C : Circuit) (mono : Monotone2 C) (ev : ∀ x, C.eval (List.ofFn x)= !(fn x)) : 10 ≤ C.size := by
  let roots := t1_12_13.raw.map obs
  have carry : ∀ w ∈ mInput.map obs, MonoContract64141.Avail roots w := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact numAvail_sound (List.all_eq_true.mp supplies _ hv)
  have lg : ∀ g∈C.gates,legal g := by intro g hg;simpa [legal] using mono g hg
  obtain ⟨st,hs,ho⟩ := circuit_reach_aux (p:=0) (roots:=roots) rfl carry C.gates lg
  have last := rd_available ho C.output
  have eq : rd (C.gates.foldl wireStep (mInput.map obs)) C.output=obs t1_12_13.target := by
    funext r
    rw [←eval_rd,eval_scan,List.map_map]
    change C.eval (mInput.map (fun w => obs w r))=_
    rw [evInput,evOutput]
    exact ev _
  exact t1_12_13.lower _ st (by simpa [roots,PEqualNP.CircuitLowerBounds.Circuit.size] using hs) (eq ▸ last)
end MixedCase

namespace OneInvert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def AO (g : Gate) := g.op = .and ∨ g.op = .or

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Below (w z : List Bool) := ∀ i, w.getD i false = true → z.getD i false = true

lemma append_below {w z : List Bool} {x y : Bool} (len : w.length = z.length)
    (ord : Below w z) (xy : x = true → y = true) : Below (w ++ [x]) (z ++ [y]) := by
  intro i yes
  by_cases small : i < w.length
  · rw [List.getD_append _ _ _ _ small] at yes
    rw [List.getD_append _ _ _ _ (len ▸ small)]
    exact ord _ yes
  · rw [List.getD_append_right _ _ _ _ (by omega)] at yes ⊢
    rw [← len]
    by_cases e : i = w.length
    · simpa [e] using xy (by simpa [e] using yes)
    · have h : 1 ≤ i-w.length := by omega
      rw [List.getD_eq_default _ _ (by simpa using h)] at yes
      contradiction

lemma scan_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma scan_below (gs : List Gate) (ao : ∀ g ∈ gs, AO g) {w z : List Bool}
    (len : w.length = z.length) (ord : Below w z) : Below (gs.foldl step w) (gs.foldl step z) := by
  induction gs generalizing w z with
  | nil => exact ord
  | cons g tail ih =>
    apply ih (fun h hh => ao h (List.mem_cons_of_mem g hh))
    · simp [step,len]
    apply append_below len ord
    rcases ao g List.mem_cons_self with op|op
    · simp only [op,GateOp.eval,List.all_eq_true,List.mem_map]
      intro h _ ⟨i,hi,ei⟩
      exact ei ▸ ord i (h _ ⟨i,hi,rfl⟩)
    · simp only [op,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨_,⟨i,hi,rfl⟩,h⟩
      exact ⟨_,⟨i,hi,rfl⟩,ord i h⟩

lemma ofFn_below {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i = true → y i = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hn : i<n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using
      h ⟨i,hn⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hn] using hi)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hn)] at hi
    contradiction

theorem reversed_prefix {n : ℕ} (pre post : List Gate) (g : Gate) (out : ℕ)
    (op : g.op = .not) (pAO : ∀ h ∈ pre, AO h) (sAO : ∀ h ∈ post, AO h)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true)
    (high : f (fun _ => true) = false)
    (eval : ∀ x, (Circuit.mk (pre ++ g :: post) out).eval (List.ofFn x) = f x) :
    ∃ i : ℕ, ∀ x, (Circuit.mk pre i).eval (List.ofFn x) = !(f x) := by
  let W (x : Fin n → Bool) := pre.foldl step (List.ofFn x)
  let Z (x : Fin n → Bool) := !((g.inputs.map fun j => (W x).getD j false).headD false)
  let F (x : Fin n → Bool) (z : Bool) := (post.foldl step (W x ++ [z])).getD out false
  have orig (x) : F x (Z x) = f x := by
    have e := eval x
    change ((pre ++ g :: post).foldl step (List.ofFn x)).getD out false = f x at e
    simpa only [F,Z,W,List.foldl_append,List.foldl_cons,step,op,GateOp.eval] using e
  have comp {x y : Fin n → Bool} {u v : Bool} (xy : ∀ j, x j = true → y j = true)
      (uv : u=true → v=true) : F x u = true → F y v = true := by
    have len : (W x).length = (W y).length := by simp [W,scan_len]
    apply scan_below post sAO (by simp [len]) (append_below len
      (scan_below pre pAO (by simp) (ofFn_below xy)) uv) out
  have atLo : F (fun _ => false) true = true := comp (fun _ h => h) (fun _ => rfl) ((orig _).trans low)
  have atHi : F (fun _ => true) false = false := by
    cases hh : F (fun _ => true) false
    · rfl
    · have bad := comp (x:=fun _ => true) (y:=fun _ => true) (u:=false) (v:=Z (fun _ => true))
          (fun _ h => h) (fun h => Bool.noConfusion h) hh
      rw [orig,high] at bad
      contradiction
  have same (x : Fin n → Bool) (z : Bool) : F x z = z := by
    cases z with
    | true => exact comp (fun _ h => Bool.noConfusion h) (fun h => h) atLo
    | false =>
      cases he : F x false
      · rfl
      · have bad := comp (y:=fun _ => true) (v:=false) (fun _ _ => rfl) (fun h => h) he
        rw [atHi] at bad
        contradiction
  have eq (x) : Z x = f x := (same x _).symm.trans (orig x)
  cases gi : g.inputs with
  | nil =>
    have bad := eq (fun _ => true)
    simp [Z,gi,high] at bad
  | cons i rest =>
    refine ⟨i,fun x => ?_⟩
    have h := congrArg Bool.not (eq x)
    change (W x).getD i false = !(f x)
    simpa [Z,gi] using h
def isNeg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
lemma isNeg_iff (g : Gate) : isNeg g = true ↔ g.op = .not := by
  cases g with | mk op ins => cases op <;> simp [isNeg]
lemma split_one (gs : List Gate) (cnt : gs.countP isNeg = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ g.op = .not ∧
      (∀ h ∈ pre, h.op ≠ .not) ∧ ∀ h ∈ post, h.op ≠ .not := by
  induction gs with
  | nil => simp at cnt
  | cons h tail ih =>
    have hh := cnt
    rw [List.countP_cons] at hh
    by_cases hn : h.op = .not
    · have z : tail.countP isNeg = 0 := by simpa [isNeg_iff,hn] using hh
      refine ⟨[],h,tail,rfl,hn,by simp,?_⟩
      intro x hx hxop
      have lt : 0 < tail.countP isNeg := List.countP_pos_iff.mpr ⟨x,hx,(isNeg_iff x).mpr hxop⟩
      omega
    · obtain ⟨pre,g,post,rfl,op,before,after⟩ := ih (by simpa [isNeg_iff,hn] using hh)
      exact ⟨h::pre,g,post,rfl,op,List.forall_mem_cons.mpr ⟨hn,before⟩,after⟩

theorem one_not_reduce {n : ℕ} (D : Circuit) (fan : FanInTwo D) (cnt : D.gates.countP isNeg = 1)
    (f : (Fin n → Bool) → Bool) (low : f (fun _ => false) = true) (high : f (fun _ => true) = false)
    (ev : ∀ x, D.eval (List.ofFn x) = f x) :
    ∃ Q : Circuit, Q.size + 1 ≤ D.size ∧ (∀ g ∈ Q.gates, AO g ∧ g.inputs.length ≤ 2) ∧
      ∀ x, Q.eval (List.ofFn x) = !(f x) := by
  obtain ⟨gs,out⟩ := D
  obtain ⟨pre,g,post,rfl,op,before,after⟩ := split_one gs cnt
  have legal (h : Gate) (hm : h ∈ pre ++ g :: post) (hn : h.op ≠ .not) : AO h ∧ h.inputs.length ≤ 2 := by
    obtain ⟨ops,arity⟩ := fan h hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
    exact ⟨ops.elim Or.inl (fun hh => hh.elim Or.inr (fun e => (hn e).elim)),arity⟩
  have lp (h : Gate) (m : h ∈ pre) := legal h (List.mem_append_left _ m) (before _ m)
  have lr (h : Gate) (m : h ∈ post) := legal h (List.mem_append_right _ (List.mem_cons_of_mem g m)) (after _ m)
  obtain ⟨i,hi⟩ := reversed_prefix pre post g out op (fun h m => (lp h m).1)
    (fun h m => (lr h m).1) f low high ev
  refine ⟨⟨pre,i⟩,?_,lp,hi⟩
  simp [Circuit.size]
end OneInvert

namespace GraphWideHeader

open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 256
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_lt (d a b : Nat) (ha : a < 2^256) (hb : b < 2^256) : bin d a b < 2^256 := by
  have h1 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x &&& y) < 2^256 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ||| y) < 2^256 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ^^^ y) < 2^256 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^256 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^256 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^256 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 256 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 256 <;> simp [h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^256) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256 <;> simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (255 ^^^ z)) ||| o) % 256, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^256 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 256
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ r)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^256) (hb : b < 2^256) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 256 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^256) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^256 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^256 := hS a (by simp)
    have hblt : b < 2^256 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^256 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^256 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^256 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^256) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | _ => 0
def ALL256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 256, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL256 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapRow_invol (i j : Nat) (hi : i < 8) (hj : j < 8) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 8 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL256 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) : swapWord i j w < 2^256 := by
  have hi : i < 8 := by omega
  have h1 : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^256 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^256 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^256) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^256 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^256) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^256) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^256 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^256 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 8).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    let fr := ((r &&& (255 ^^^ z)) ||| o) % 256
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 256
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 256 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (255 ^^^ z)) ||| o) < 256 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (255 ^^^ z)) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 8) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (255 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 8
    · have h7 : (255 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 256) && decide (s < 256) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL256 || other.contains w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL256]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 256 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^256) && !w.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^256 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^256) && !a.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^256 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL256))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL256]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 256 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma var_testBit (i : Fin 8) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 256) && decide (o < 256) && ((z &&& o) == 0) &&
    decide (zDead < 256) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 256) (hd : zDead < 256) (ho : o < 256)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 8) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL256 ^^^ VAR i else if o.testBit i then VAR i else ALL256
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6 &&& fastBitMask z o 7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 8) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL256.testBit r.val = true := by
    simp only [ALL256]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 256 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 7 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 8) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 8, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 8
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 8
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩,
        (hbit 7 (by decide)).mp (h 7 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 256 ≤ r := by omega
      have ha : ALL256 < 2^256 := by decide
      have hv : VAR i < 2^256 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^256; decide
      have hlt_m : fastBitMask z o i < 2^256 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^256)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^256)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^256 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 256
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^256 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^256) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^256)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^256 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^256) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^256 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma sw_extract_samples {n : ℕ} (roots : List Nat) (T : Nat) (sign : Bool)
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (samples r)) = (sign != T.testBit r.val)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ roots := by
  let seeds : List SWire := (roots).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have h1 := List.all_eq_true.mp hr v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^256 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (samples r) := by
    simpa [seeds, List.map_map, Function.comp_def, swRead] using inputs r
  have hev (r : Row) : swRead r.val out = (sign != T.testBit r.val) := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = sign := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · have h := hev ⟨r, hr⟩
      cases hs : sign <;> simpa [swRead, hout0, hs] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub

theorem circuit_lower_on_samples {n : Nat} {f : (Fin n → Bool) → Bool} (roots : List Nat)
    (T : Nat) (sign : Bool) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (wanted : ∀ r : Row, f (samples r) = (sign != T.testBit r.val))
    {L : Nat} (lb : Lower roots T L)
    {C : Circuit} (fan : FanInTwo C) (ev : ∀ a, C.eval (List.ofFn a) = f a) :
    L ≤ C.gates.countP isBin := by
  obtain ⟨k, S, hk, live, sub⟩ := sw_extract_samples roots T sign hT0 hTlt hTb0 hr samples inputs
    C.gates C.output (by
      intro g hg
      obtain ⟨ops,len⟩ := fan g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops,len⟩)
    (fun r => (ev (samples r)).trans (wanted r))
  have run := live_to_run live S.toList (Finset.nodup_toList _) (by simp)
  have sup : Supply (roots.map obs) (S.toList.map obs) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, w, reach, av, bound⟩ :=
    contraction (obs_not_const hT0 hTlt hTb0) run (roots.map obs)
      (show Reach (roots.map obs) 0 (roots.map obs) from rfl) sup
  have lo := lb q w reach av
  omega

def fields6 (v w n : Nat) := (List.range n).map fun j => (v >>> (w*j)) % (2^w)
def unpack6node (r a b c : Nat) (v : Nat) : NodeSpec :=
  let raw := (List.range r).filter (v.testBit ·)
  let w := v >>> r
  let nw := w % 16
  let np := (w >>> 4) % 256
  let na := (w >>> 12) % 32
  let vals := w >>> 17
  (raw ++ fields6 vals a nw, fields6 (vals >>> (nw*a)) b np, 0 :: fields6 (vals >>> (nw*a+np*b)) c na)
def unpack6gate (w v : Nat) : Nat × Nat × Nat := (v%4,(v >>> 2) % (2^w),v >>> (2+w))
def unpack6pool (s w v : Nat) : PoolSpec :=
  let sel := v%(2^s)
  let rest := v >>> s
  (sel, (fields6 (rest >>> 6) (2+2*w) (rest % 64)).map (unpack6gate w))
def v1R : List Nat := varsOf 60
def v1G : Nat := 0xfffffff0f0000000fffffff0f0000000fffffff0f0000000fffffff0f0000000
def v1Pos : List Nat := [36,40,28,48,36,48,44,28,28,28,40,36]
def v1Neg : List Nat := [32,32,12,16,4,32,12,16,24,20,12,0]
def v1Mask : Nat := fullMask 12
def v1Base : List Decor := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3029,1620),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,1990,1348),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,940,904),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,3195,35)]
def v1Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(0,0,3),(1,0,3),(2,0,3),(3,0,3),(1,2,6),(2,2,6),(1,1,7),(2,1,7),(0,1,8),(3,1,8)]
def v1W : BT Decor := buildWiresBT 5 v1Base v1Steps
def v1AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(3,4),(2,3)],[(3,4),(2,4)]]
def v1Autos : BT (List (Nat × Nat)) := btOfList 3 v1AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Pairs : goodPairs v1G v1Pos v1Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1BaseOk : ∀ x ∈ v1Base, faithful v1Pos v1Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
lemma v1WOk : btAll (fun x => faithful v1Pos v1Neg x ∧ x.1 < 2^256) v1W := buildWiresBT_faithful v1BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v1G = v1G) v1Autos := btAll_ofList (autos_of (by decide +kernel))
def v1SliceList : List (Option (Nat × Nat)) := []
def v1Slices : BT (Option (Nat × Nat)) := btOfList 1 v1SliceList
def v1Specs : List PoolSpec := []
def v1Pools : BT (Option BoundPool) := buildPoolsBT 1 v1W v1R v1Slices v1Specs
lemma v1SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v1R v1G p.1 p.2) v1Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v1R v1G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
lemma v1PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v1R v1G c) v1Pools := buildPoolsBT_sound v1SlicesOk
def v1Empty : BT (List (List Nat)) := BT.empty
lemma v1EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G (3 - 1) xs.toFinset) v1Empty := trivial
def v1Block3_0 : List NodeSpec := [0x1480002c,0x160001b,0x180001b,0x1a0001d,0x1c0001d,0x1e0001d,0x200001d].map (unpack6node 4 5 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test3_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Block3_0 = true := by decide +kernel
def v1Nodes3 : List NodeSpec := v1Block3_0
lemma v1Check3 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Empty 3 v1Nodes3 = true := v1Test3_0
def v1Bucket3 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 3 xs.toFinset) v1Bucket3 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1EmptyOk v1Check3
def v1Block4_0 : List NodeSpec := [0x80001f,0xa0001f,0xc0001f,0x2e1001f,0x301001f,0x120001f,0x140001f].map (unpack6node 4 4 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test4_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Block4_0 = true := by decide +kernel
def v1Nodes4 : List NodeSpec := v1Block4_0
lemma v1Check4 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket3 4 v1Nodes4 = true := v1Test4_0
def v1Bucket4 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 4 xs.toFinset) v1Bucket4 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket3Ok v1Check4
def v1Block5_0 : List NodeSpec := [([0,1,2,3],[],[0,1,2,3,4,5])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Test5_0 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Block5_0 = true := by decide +kernel
def v1Nodes5 : List NodeSpec := v1Block5_0
lemma v1Check5 : checkNodesBT v1W v1G v1Mask v1Pools v1Autos v1Bucket4 5 v1Nodes5 = true := v1Test5_0
def v1Bucket5 : BT (List (List Nat)) := buildBucketsBT v1W v1Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v1G 5 xs.toFinset) v1Bucket5 := buildBucketsBT_sound (by decide) v1Pairs v1WOk v1PoolsOk v1AutosOk v1Bucket4Ok v1Check5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 6 := lower_of_forestBT (essPairs := [(VAR 2,24,28),(VAR 3,20,28),(VAR 4,12,28),(VAR 5,4,36)]) (by decide +kernel) v1Bucket5Ok (by decide +kernel)
def v2R : List Nat := varsOf 61
def v2G : Nat := 0xfffffff0a0000000fffffff0a0000000fffffff0a0000000fffffff0a0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 7 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,28,29)]) (by decide +kernel) v1Bound
def v3R : List Nat := varsOf 62
def v3G : Nat := 0xfffffff0c0000000fffffff0c0000000fffffff0c0000000fffffff0c0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 7 := lift_of (z := 0) (o := 2) (essPairs := [(VAR 1,28,30)]) (by decide +kernel) v1Bound
def v4R : List Nat := varsOf 61
def v4G : Nat := 0xfffffffaf0000000fffffffaf0000000fffffffaf0000000fffffffaf0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 7 := lift_of (z := 1) (o := 0) (essPairs := [(VAR 0,32,33)]) (by decide +kernel) v1Bound
def v5R : List Nat := varsOf 62
def v5G : Nat := 0xfffffffcf0000000fffffffcf0000000fffffffcf0000000fffffffcf0000000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 7 := lift_of (z := 2) (o := 0) (essPairs := [(VAR 1,32,34)]) (by decide +kernel) v1Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xfffffff8e0000000fffffff8e0000000fffffff8e0000000fffffff8e0000000
def v0Pos : List Nat := [29,30,35,35,30,29,30,29,30,29,36,35,36,40,37,41,38,42,48,48,60,29,29,44,35,29,40,40,29,44,36,52,35,56,35,36,44,37,38]
def v0Neg : List Nat := [28,28,33,34,26,25,22,21,14,13,4,3,32,32,33,33,34,34,16,32,28,1,17,32,15,9,8,12,5,12,12,32,7,32,11,0,4,5,6]
def v0Mask : Nat := fullMask 39
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x251360caad,0x251360caa4),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x450103095e,0x4501030958),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x78f2f157f3,0x71791007c3),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x123ef2a3f3,0x46f100333),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x2927c03f3,0x5400f3),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x7fed9ffc0c,0x2808bf00c)]
def v0Steps : List (Nat × Nat × Nat) := [0x608,0x609,0xc10,0xe10,0xe11,0xe12,0xe13,0x1012,0xe14,0xe15,0xe16,0xe17,0xc11,0x1a1e,0xc13,0xc14,0xc15,0xc16,0xc17,0x2c10,0x2c13,0x2c1c,0x1c11,0x1c12,0xe1b,0x3c11,0x3c12,0x809,0x80a,0x80b,0xa08,0xa09,0xa0a,0xa0b,0xc0a,0xe0b,0x5001,0x5002,0x5005,0x5006,0x80e,0xa0c,0xa0f,0x5011,0x621b,0x5012,0x5014,0x5015,0x5016,0x5017,0x5c19,0x440d,0x4419,0x480d,0x480e,0x4811,0x4812,0x4819,0x4e0d,0x4e0e,0x4e19,0x840c,0x6208,0x2a0a,0x8a0e,0x2a11,0x2a12,0x4a00,0x4a03,0x4a0f,0x4a10,0x4a13,0x4a1c,0x4c0d,0x4c1e,0x1e0b,0x1e10,0x1e13,0x5211,0x98a1,0x5e11,0x6811,0x6812,0x6e11,0x6e12,0x4a93,0x8c11,0x8c12,0x8010,0x8013].map (unpack6gate 7)
def v0W : BT Decor := buildWiresBT 7 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(0,1)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(0,1)],[(2,3),(0,1)],[(2,4),(0,1)],[(3,4),(2,3),(0,1)],[(3,4),(2,4),(0,1)]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 4 v0AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Pairs : goodPairs v0G v0Pos v0Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0BaseOk : ∀ x ∈ v0Base, faithful v0Pos v0Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
lemma v0WOk : btAll (fun x => faithful v0Pos v0Neg x ∧ x.1 < 2^256) v0W := buildWiresBT_faithful v0BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v0G = v0G) v0Autos := btAll_ofList (autos_of (by decide +kernel))
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,7),some (subcubeFast 0 2,7),some (subcubeFast 1 0,7),some (subcubeFast 1 2,6),some (subcubeFast 2 0,7),some (subcubeFast 2 1,6)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 3 v0SliceList
def v0Specs : List PoolSpec := [0x0,0x1,0x2,0x4,0x5,0x3,0x61008,0x61208,0xa1008,0xa100a,0xa1009,0xa100c,0x12068a1010,0x12068a1012,0x12068a1011,0x12068a1014,0x12070a1010,0x12070a1012,0x12070a1011,0x12070a1014,0xa120a,0xa1208,0xa120c,0xa1209,0x12878a1212,0x12878a1210,0x12878a1214,0x12878a1211].map (unpack6pool 3 6)
def v0Pools : BT (Option BoundPool) := buildPoolsBT 5 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 2 1) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 2 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v2R) (qGoal := v2G) (by decide +kernel) v2Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 1 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 1 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 7 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 7 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (fun _ h => (List.not_mem_nil h).elim)))))))
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (4 - 1) xs.toFinset) v0Empty := trivial
def v0Block4_0 : List NodeSpec := [0x1440000a3,0x9800073,0x3238000a3,0xd800073,0x3830000a3,0x3e30000a3,0x4038000a3,0x7188000a3].map (unpack6node 6 6 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_0 = true := by decide +kernel
def v0Block4_1 : List NodeSpec := [([0,1,5,49,67],[],[0]),([0,1,3,5,85],[],[0]),([0,1,5,51,78],[],[0]),([0,1,5,59,76],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test4_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Block4_1 = true := by decide +kernel
def v0Nodes4 : List NodeSpec := v0Block4_0 ++ v0Block4_1
lemma v0Check4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 4 v0Nodes4 = true := by
  unfold v0Nodes4 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨v0Test4_0,v0Test4_1⟩
def v0Bucket4 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 4 xs.toFinset) v0Bucket4 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check4
def v0Block5_0 : List NodeSpec := [0x838000b3,0xd38000b3,0xa30000b3,0xc30000b3,0x1638000b3,0x1838000b3,0xe30000b3,0x1030000b3].map (unpack6node 6 5 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_0 = true := by decide +kernel
def v0Block5_1 : List NodeSpec := [0x3c30000b3,0x3c38000b3,0xf000077,0xe30000b3,0x6230000ab,0x174230000e3,0x1900007b,0x7230000b3].map (unpack6node 6 6 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_1 = true := by decide +kernel
def v0Block5_2 : List NodeSpec := [0x1d00007b,0xec30000b3,0xf430000ab,0x1f80007b,0x2100007b,0x1880006f,0x2280007b,0x2380006f].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_2 = true := by decide +kernel
def v0Block5_3 : List NodeSpec := [0x2400006f,0xc80006f,0xd00006f,0xcc38000a7,0xe038000b3,0x10c38000b3,0x13038000ab,0x2700007b].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_3 = true := by decide +kernel
def v0Block5_4 : List NodeSpec := [0x2800007b,0xe00006f,0xe80006f,0x2880007b,0x2900006f,0x2980006f,0xb150000bc,0xc550000ae].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_4 = true := by decide +kernel
def v0Block5_5 : List NodeSpec := [0xcd50000ae,0xb558000bc,0xc558000ae,0xcd58000ae,0x6cd48400a7,0x75140400a7,0xe140000b3,0xc518000ab].map (unpack6node 6 7 1 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_5 = true := by decide +kernel
def v0Block5_6 : List NodeSpec := [0x10d40000b3,0x13140000ab,0xc528000ab,0xc530000ab,0x13940000b3,0xccd78400a7,0xd5940400a7,0xcd80000a7].map (unpack6node 6 7 1 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_6 = true := by decide +kernel
def v0Block5_7 : List NodeSpec := [0x11188000ab,0x2b80006f,0x2c00006f,0x2c80006f,0x2d00006f,0x2d80005f,0xed28000b3,0x30d20400b3].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_7 = true := by decide +kernel
def v0Block5_8 : List NodeSpec := [0x2d80007b,0xed30000b3,0xfdd8000b3,0xf5d8000a7,0xf9d8000a7,0xf9e0000a7,0x10d38000b3,0x12618000b6].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_8 = true := by decide +kernel
def v0Block5_9 : List NodeSpec := [0x12a18000b6,0x13218000a7,0x13618000a7,0x13658000a7,0x2e00006f,0x2e80006f,0x2f00006f,0x2f80006f].map (unpack6node 6 7 1 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test5_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Block5_9 = true := by decide +kernel
def v0Nodes5 : List NodeSpec := v0Block5_0 ++ v0Block5_1 ++ v0Block5_2 ++ v0Block5_3 ++ v0Block5_4 ++ v0Block5_5 ++ v0Block5_6 ++ v0Block5_7 ++ v0Block5_8 ++ v0Block5_9
lemma v0Check5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket4 5 v0Nodes5 = true := by
  unfold v0Nodes5 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test5_0,v0Test5_1⟩,v0Test5_2⟩,v0Test5_3⟩,v0Test5_4⟩,v0Test5_5⟩,v0Test5_6⟩,v0Test5_7⟩,v0Test5_8⟩,v0Test5_9⟩
def v0Bucket5 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 5 xs.toFinset) v0Bucket5 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket4Ok v0Check5
def v0Block6_0 : List NodeSpec := [0xe30000b3,0xe30000b7,0x5030004bb,0xc230400bb,0x14430400bb,0x4830000bb,0x4e30000bb,0x7c9404107f].map (unpack6node 6 6 2 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_0 = true := by decide +kernel
def v0Block6_1 : List NodeSpec := [0x19408007f,0x900007f,0x2e4684107f,0x29e4a08107f,0x2e4a84107f,0x2e4b04107f,0xb80007f,0xc00007f].map (unpack6node 6 5 2 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_1 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_1 = true := by decide +kernel
def v0Block6_2 : List NodeSpec := [0x5038004b7,0x2c638400bb,0x4a38000bb,0x4c38000bb,0x480007f,0x32508007f,0x67c8588107f,0x53c8608107f].map (unpack6node 6 6 2 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_2 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_2 = true := by decide +kernel
def v0Block6_3 : List NodeSpec := [0x4d10704107f,0x4d10784107f,0x800007f,0x880007f,0x115540008be,0x145740008be,0x5340000b7,0x5118000bb].map (unpack6node 6 6 3 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_3 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_3 = true := by decide +kernel
def v0Block6_4 : List NodeSpec := [0x5128000bb,0x5130000bb,0xc300047f,0x15f40400b7,0x16140400b7,0xe380047f,0x5884006f,0x3884007f].map (unpack6node 6 6 3 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_4 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_4 = true := by decide +kernel
def v0Block6_5 : List NodeSpec := [0x11e340800af,0x6b988006f,0x6b988007f,0x26740400af,0x5c9a04107f,0x5a84007f,0x1b00007f,0x1c9b80107f].map (unpack6node 6 6 2 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_5 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_5 = true := by decide +kernel
def v0Block6_6 : List NodeSpec := [0x4b200009f,0xcb20400bb,0x84d20404bb,0x4f200049f,0x1300007f,0x323d8c0077,0x5d84007f,0x17f6e7720410b7].map (unpack6node 6 6 4 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_6 = true := by decide +kernel
def v0Block6_7 : List NodeSpec := [0x1e000077,0x1e00007f,0x1339460f120810b7,0x1380007f,0x99280049f,0x409d28404bb,0x261880077,0x2180007f].map (unpack6node 6 7 5 2)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_7 = true := by decide +kernel
def v0Block6_8 : List NodeSpec := [0x450d28800b7,0x25800077,0x2580007f,0x23bd6712d28810b7,0x9d300009f,0x9d30000bb,0xc862081208107f,0x2780007f].map (unpack6node 6 7 5 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_8 = true := by decide +kernel
def v0Block6_9 : List NodeSpec := [0x392300107f,0xcb91288107f,0x392000107f,0x2080007f].map (unpack6node 6 7 2 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test6_9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Block6_9 = true := by decide +kernel
def v0Nodes6 : List NodeSpec := v0Block6_0 ++ v0Block6_1 ++ v0Block6_2 ++ v0Block6_3 ++ v0Block6_4 ++ v0Block6_5 ++ v0Block6_6 ++ v0Block6_7 ++ v0Block6_8 ++ v0Block6_9
lemma v0Check6 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket5 6 v0Nodes6 = true := by
  unfold v0Nodes6 checkNodesBT
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨v0Test6_0,v0Test6_1⟩,v0Test6_2⟩,v0Test6_3⟩,v0Test6_4⟩,v0Test6_5⟩,v0Test6_6⟩,v0Test6_7⟩,v0Test6_8⟩,v0Test6_9⟩
def v0Bucket6 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 6 xs.toFinset) v0Bucket6 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket5Ok v0Check6
def v0Block7_0 : List NodeSpec := [0x431040304107f,0x2a23104038c107f,0xb1a231041414107f,0x322b52503104120c207f,0x3237b5683104128c207f,0x231041304107f,0x3223104138c107f].map (unpack6node 6 6 5 3)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Block7_0 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket6 7 v0Nodes7 = true := v0Test7_0
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket6Ok v0Check7
def v0Block8_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1],[0,1,2,3,5,6])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := v0Test8_0
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 9 := lower_of_forestBT (essPairs := [(VAR 0,28,29),(VAR 1,28,30),(VAR 2,25,29),(VAR 3,21,29),(VAR 4,13,29),(VAR 5,3,35)]) (by decide +kernel) v0Bucket8Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
lemma length_sum (gs : List Gate) : gs.countP OneInvert.isNeg + gs.countP isBin = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : OneInvert.isNeg g = !isBin g := by cases g with | mk op ins => cases op <;> rfl
    cases hg : isBin g <;> simp [List.countP_cons,h,hg] <;> omega
theorem lower (s : Nat) (has : HasCircuitSize 6 MixedCase.fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  have nnpos : 0 < C.gates.countP OneInvert.isNeg := by
    by_contra! no
    have none := List.countP_eq_zero.mp (show C.gates.countP OneInvert.isNeg = 0 by omega)
    have ao (g : Gate) (hg : g ∈ C.gates) : OneInvert.AO g := by
      obtain ⟨ops,_⟩ := fan g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
      rcases ops with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (none g hg ((OneInvert.isNeg_iff g).mpr e)).elim
    have comp := OneInvert.scan_below C.gates ao (by simp)
      (OneInvert.ofFn_below (x:=fun _ : Fin 6 => false) (y:=fun _ => true) (fun _ _ => rfl)) C.output
    change C.eval (List.ofFn (fun _ : Fin 6 => false)) = true → C.eval (List.ofFn (fun _ : Fin 6 => true)) = true at comp
    have bad := comp ((ev _).trans (by decide : MixedCase.fn (fun _ => false) = true))
    rw [ev, (by decide : MixedCase.fn (fun _ => true) = false)] at bad
    contradiction
  by_cases one : C.gates.countP OneInvert.isNeg = 1
  · obtain ⟨Q,cost,ao,eval⟩ := OneInvert.one_not_reduce C fan one MixedCase.fn (by decide) (by decide) ev
    have mono : Monotone2 Q := by
      intro gate hg
      obtain ⟨ops,len⟩ := ao gate hg
      exact ⟨by rcases ops with e|e <;> simp [e],len⟩
    have h := MixedCase.monoLower Q mono eval
    omega
  · have cnt := circuit_lower_on_samples (f:=MixedCase.fn) v0R v0G true (by decide) (by decide)
      (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
    change 9 ≤ C.gates.countP isBin at cnt
    have total := length_sum C.gates
    change C.gates.length ≤ s at sz
    omega

end GraphWideHeader
end PEqualNP.Outside.V_meta_77508__k11_aux

theorem PEqualNP.Outside.V_meta_77508__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30601641983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30601641983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_77508__k11_aux.MixedCase.upper, PEqualNP.Outside.V_meta_77508__k11_aux.GraphWideHeader.lower⟩
