import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1688_aux

private noncomputable def stat {A : Type} [Fintype A] (p : A → Prop) :=
  @Finset.filter _ p (fun _ => Classical.propDecidable _) Finset.univ

private theorem mem_stat {A : Type} [Fintype A] {p : A → Prop} {a : A} : a ∈ stat p ↔ p a := by
  simp only [stat,Finset.mem_filter,Finset.mem_univ,true_and]

private abbrev Digit := ZMod 3
private abbrev Point (d : Nat) := Fin d → Digit

private theorem cycle_digit : ∀ a b : Digit, a ≠ b → b = a+1 ∨ a = b+1 := by decide

private theorem line_diff :
    ∀ f : Digit → Digit, (∀ a, f a ≠ f (a+1)) →
      ∀ a b, f (a+1) - f a = f (b+1) - f b := by decide +kernel

set_option maxRecDepth 4000 in
private theorem parallel_diff :
    ∀ f g : Digit → Digit, (∀ a, f a ≠ f (a+1)) → (∀ a, g a ≠ g (a+1)) →
      (∀ a, f a ≠ g a) → ∀ a, f (a+1)-f a = g (a+1)-g a := by decide +kernel

private def cube_proper {d : Nat} (c : Point d → Digit) :=
  ∀ x j, c x ≠ c (Function.update x j (x j+1))

private theorem any_step {d : Nat} {c : Point d → Digit} (hc : cube_proper c)
    (x : Point d) (j : Fin d) (n : Digit) (hn : n ≠ x j) :
    c x ≠ c (Function.update x j n) := by
  rcases cycle_digit (x j) n hn.symm with hn' | hn'
  · rw [hn']
    exact hc x j
  · have he := hc (Function.update x j n) j
    have hy : Function.update (Function.update x j n) j ((Function.update x j n) j+1) = x := by
      rw [Function.update_self,Function.update_idem,← hn',Function.update_eq_self]
    rw [hy] at he
    exact he.symm

private def deriv {d : Nat} (c : Point d → Digit) (x : Point d) (j : Fin d) :=
  c (Function.update x j (x j+1)) - c x

private theorem deriv_update {d : Nat} {c : Point d → Digit} (hc : cube_proper c)
    (x : Point d) (j k : Fin d) (t : Digit) :
    deriv c (Function.update x k t) j = deriv c x j := by
  let f (a : Digit) := c (Function.update x j a)
  have hf (a : Digit) : f a ≠ f (a+1) := by
    have he := hc (Function.update x j a) j
    simpa only [Function.update_self,Function.update_idem] using he
  have at_x : deriv c x j = f (x j+1) - f (x j) := by simp [deriv,f,Function.update_eq_self]
  by_cases hk : k = j
  · subst k
    rw [at_x]
    have he : deriv c (Function.update x j t) j = f (t+1)-f t := by
      simp [deriv,f,Function.update_idem]
    rw [he]
    exact line_diff f hf t (x j)
  · let y := Function.update x k t
    let g (a : Digit) := c (Function.update y j a)
    have hg (a : Digit) : g a ≠ g (a+1) := by
      have he := hc (Function.update y j a) j
      simpa only [Function.update_self,Function.update_idem] using he
    by_cases ht : t = x k
    · simp [ht,Function.update_eq_self]
    · have he (a : Digit) : f a ≠ g a := by
        have hj : (Function.update x j a) k = x k := Function.update_of_ne hk _ _
        have he := any_step hc (Function.update x j a) k t (hj.symm ▸ ht)
        simpa only [f,g,y,Function.update_comm hk t a x] using he
      have hy : y j = x j := Function.update_of_ne (Ne.symm hk) _ _
      have hh : deriv c y j = g (x j+1) - g (x j) := by
        unfold deriv
        rw [← show g (y j) = c y by simp [g,Function.update_eq_self],hy]
      rw [show Function.update x k t = y from rfl,hh,at_x]
      exact (parallel_diff f g hf hg he (x j)).symm

private theorem constant_updates {A B C : Type} [Fintype A] [DecidableEq A]
    (f : (A → B) → C) (h : ∀ x j v, f (Function.update x j v) = f x) (x y : A → B) :
    f y = f x := by
  let g (S : Finset A) (a : A) := if a ∈ S then y a else x a
  have ho (S : Finset A) : f (g S) = f x := by
    refine Finset.induction_on S ?_ ?_
    · have he : g ∅ = x := by funext a; simp [g]
      rw [he]
    · intro a S ha ih
      have he : g (insert a S) = Function.update (g S) a (y a) := by
        funext b
        by_cases hb : b = a
        · subst b
          simp [g]
        · rw [Function.update_of_ne hb]
          simp [g,hb]
      rw [he,h,ih]
  have he : g Finset.univ = y := by funext a; simp [g]
  rw [← he]
  exact ho _

private noncomputable def affine {d : Nat} (s : Fin d → Digit) (x : Point d) :=
  ∑ j : Fin d, s j * x j

private theorem affine_deriv {d : Nat} (s : Fin d → Digit) (x : Point d) (j : Fin d) :
    deriv (affine s) x j = s j := by
  unfold deriv affine
  let S := (Finset.univ : Finset (Fin d)).erase j
  have h1 := Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => s k * Function.update x j (x j+1) k) (Finset.mem_univ j)
  have h2 := Finset.sum_erase_add (s := Finset.univ) (f := fun k => s k * x k) (Finset.mem_univ j)
  have he : (∑ k ∈ S, s k * Function.update x j (x j+1) k) = ∑ k ∈ S, s k * x k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← h1,← h2]
  change (∑ k ∈ S, _) + s j * Function.update x j (x j+1) j - _ = _
  rw [he,Function.update_self]
  ring

private def sign (b : Bool) : Digit := if b then 2 else 1

private theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide

private theorem repr_digit : ∀ a : Digit, a ≠ 0 → ∃ b, sign b = a := by decide +kernel

private theorem affine_cube {d : Nat} (c : Point d → Digit) (hc : cube_proper c)
    (h0 : c (fun _ => 0) = 0) : ∃ s : Fin d → Bool, c = affine (fun j => sign (s j)) := by
  classical
  let o : Point d := fun _ => 0
  let v (j : Fin d) := deriv c o j
  have hv (j : Fin d) : v j ≠ 0 := sub_ne_zero.mpr (hc o j).symm
  choose s hs using (fun j => repr_digit (v j) (hv j))
  let f := affine (fun j => sign (s j))
  have he (x : Point d) (j : Fin d) : deriv c x j = deriv f x j := by
    have h := constant_updates (fun x : Point d => deriv c x j)
      (fun u k z => deriv_update hc u j k z) o x
    have hf : deriv f x j = sign (s j) := affine_deriv (fun j => sign (s j)) x j
    exact h.trans ((hs j).symm.trans hf.symm)
  let diff (x : Point d) := c x - f x
  have hnext (x : Point d) (j : Fin d) :
      diff (Function.update x j (x j+1)) = diff x := by
    have h := he x j
    dsimp only [deriv] at h
    unfold diff
    linear_combination h
  have hUpdate (x : Point d) (j : Fin d) (t : Digit) : diff (Function.update x j t) = diff x := by
    by_cases ht : t = x j
    · rw [ht,Function.update_eq_self]
    · rcases cycle_digit (x j) t (Ne.symm ht) with h | h
      · exact h ▸ hnext x j
      · have hh := hnext (Function.update x j t) j
        rw [Function.update_self,Function.update_idem,← h,Function.update_eq_self] at hh
        exact hh.symm
  have hz : diff o = 0 := by simp [diff,f,affine,o,h0]
  refine ⟨s,funext fun x => ?_⟩
  have h := (constant_updates diff hUpdate o x).trans hz
  exact sub_eq_zero.mp h

private theorem affine_proper {d : Nat} (s : Fin d → Bool) :
    cube_proper (affine (fun j => sign (s j))) ∧
      affine (fun j => sign (s j)) (fun _ => 0) = 0 := by
  constructor
  · intro x j h
    have hD := affine_deriv (fun j => sign (s j)) x j
    unfold deriv at hD
    rw [← h,sub_self] at hD
    exact sign_ne _ hD.symm
  · simp [affine]

private abbrev Lit (A : Type) := A × Bool
private def opp {A : Type} (x : Lit A) : Lit A := (x.1,!x.2)
private def holds {A : Type} (s : A → Bool) (x : Lit A) := s x.1 = x.2
private abbrev Reach {A : Type} (r : A → A → Prop) := Relation.ReflTransGen r

private theorem opp_twice {A : Type} (x : Lit A) : opp (opp x) = x := by cases x; simp [opp]

private theorem hold_opp {A : Type} (s : A → Bool) (x : Lit A) :
    holds s (opp x) ↔ ¬ holds s x := by
  rcases x with ⟨i,b⟩
  cases b <;> cases h : s i <;> simp [holds,opp,h]

private theorem reach_contra {A : Type} {r : Lit A → Lit A → Prop}
    (hr : ∀ x y, r x y → r (opp y) (opp x)) {x y : Lit A} (h : Reach r x y) :
    Reach r (opp y) (opp x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h he ih => exact (Relation.ReflTransGen.single (hr _ _ he)).trans ih

private theorem reach_holds {A : Type} {r : Lit A → Lit A → Prop} {s : A → Bool}
    (hs : ∀ x y, r x y → holds s x → holds s y) {x y : Lit A} (h : Reach r x y)
    (hx : holds s x) : holds s y := by
  induction h with
  | refl => exact hx
  | tail h he ih => exact hs _ _ he ih

private def closed {A : Type} (r : Lit A → Lit A → Prop) (S : Finset (Lit A)) :=
  ∀ x ∈ S, ∀ y, Reach r x y → y ∈ S

private def consistent {A : Type} (S : Finset (Lit A)) := ∀ x ∈ S, opp x ∉ S

private theorem extend_sat {A : Type} [Fintype A] [DecidableEq A]
    (r : Lit A → Lit A → Prop) (hr : ∀ x y, r x y → r (opp y) (opp x)) (P : List (Lit A)) :
    (∃ s : A → Bool, (∀ x y, r x y → holds s x → holds s y) ∧ ∀ x ∈ P, holds s x) ↔
      (∀ x, ¬ (Reach r x (opp x) ∧ Reach r (opp x) x)) ∧
        ∀ x ∈ P, ∀ y ∈ P, ¬ Reach r x (opp y) := by
  classical
  constructor
  · rintro ⟨s,hS,hP⟩
    constructor
    · intro x h
      by_cases he : holds s x
      · exact (hold_opp s x).mp (reach_holds hS h.1 he) he
      · exact he (reach_holds hS h.2 ((hold_opp s x).mpr he))
    · intro x hx y hy h
      exact (hold_opp s y).mp (reach_holds hS h (hP x hx)) (hP y hy)
  · rintro ⟨hBad,hPins⟩
    let C := stat (fun y : Lit A => ∃ x ∈ P, Reach r x y)
    have hc : closed r C := by
      intro x hx y hy
      obtain ⟨u,hu,hux⟩ := mem_stat.mp hx
      exact mem_stat.mpr ⟨u,hu,hux.trans hy⟩
    have hCon : consistent C := by
      intro x hx hx'
      obtain ⟨u,hu,hux⟩ := mem_stat.mp hx
      obtain ⟨v,hv,hvx⟩ := mem_stat.mp hx'
      have he := reach_contra hr hvx
      rw [opp_twice] at he
      exact hPins u hu v hv (hux.trans he)
    let S := stat (fun M : Finset (Lit A) => C ⊆ M ∧ closed r M ∧ consistent M)
    have memS (M : Finset (Lit A)) : M ∈ S ↔ C ⊆ M ∧ closed r M ∧ consistent M := mem_stat
    obtain ⟨M,hM,hMax⟩ := Finset.exists_max_image S Finset.card
      ⟨C,(memS _).mpr ⟨Finset.Subset.refl _,hc,hCon⟩⟩
    obtain ⟨hCM,hcM,hCoM⟩ := (memS M).mp hM
    have all (x : Lit A) : x ∈ M ∨ opp x ∈ M := by
      by_contra! hnone
      have hq : ∃ q : Lit A, q ∉ M ∧ opp q ∉ M ∧ ¬ Reach r q (opp q) := by
        by_cases h : Reach r x (opp x)
        · exact ⟨opp x,hnone.2,by rw [opp_twice]; exact hnone.1,
            by rw [opp_twice]; exact fun h' => hBad x ⟨h,h'⟩⟩
        · exact ⟨x,hnone.1,hnone.2,h⟩
      obtain ⟨q,hq,hq',hnq⟩ := hq
      let Q := stat (Reach r q)
      have hQ : closed r Q := fun u hu v huv => mem_stat.mpr ((mem_stat.mp hu).trans huv)
      have hGood : consistent (M ∪ Q) := by
        intro y hy hy'
        rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_union.mp hy' with hy' | hy'
        · exact hCoM y hy hy'
        · have he := reach_contra hr (mem_stat.mp hy' : Reach r q (opp y))
          rw [opp_twice] at he
          exact hq' (hcM y hy _ he)
        · have he := reach_contra hr (mem_stat.mp hy : Reach r q y)
          exact hq' (hcM (opp y) hy' _ he)
        · have he := reach_contra hr (mem_stat.mp hy' : Reach r q (opp y))
          rw [opp_twice] at he
          exact hnq ((mem_stat.mp hy : Reach r q y).trans he)
      have hh : M ∪ Q ∈ S := (memS _).mpr ⟨hCM.trans Finset.subset_union_left,
        fun u hu v hv => (Finset.mem_union.mp hu).elim
          (fun h => Finset.mem_union_left _ (hcM u h v hv))
          (fun h => Finset.mem_union_right _ (hQ u h v hv)),hGood⟩
      have hlt : M ⊂ M ∪ Q := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,fun he =>
        hq (he.symm ▸ Finset.mem_union_right M (mem_stat.mpr Relation.ReflTransGen.refl))⟩
      exact (Nat.not_lt_of_ge (hMax _ hh)) (Finset.card_lt_card hlt)
    let s (a : A) := decide ((a,true) ∈ M)
    have state (x : Lit A) : holds s x ↔ x ∈ M := by
      rcases x with ⟨a,b⟩
      cases b
      · have h : (a,false) ∈ M ↔ (a,true) ∉ M := by
          constructor
          · exact hCoM (a,false)
          · exact (all (a,false)).resolve_right
        simp [holds,s,h]
      · simp [holds,s]
    exact ⟨s,fun x y h hx => (state y).mpr (hcM x ((state x).mp hx) y
      (Relation.ReflTransGen.single h)),fun x hx => (state x).mpr (hCM
        (mem_stat.mpr ⟨x,hx,Relation.ReflTransGen.refl⟩))⟩

private inductive Path {A : Type} (r : A → A → Prop) : A → List A → A → Prop
  | nil (x : A) : Path r x [] x
  | next {x y z : A} {t : List A} : r x y → Path r y t z → Path r x (y::t) z

private theorem path_append {A : Type} {r : A → A → Prop} {x y z : A} {l u : List A}
    (p : Path r x l y) (q : Path r y u z) : Path r x (l++u) z := by
  induction p with
  | nil => exact q
  | next h p ih => exact Path.next h (ih q)

private theorem path_reach {A : Type} {r : A → A → Prop} {x y : A} {l : List A}
    (p : Path r x l y) : Reach r x y := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | next h p ih => exact (Relation.ReflTransGen.single h).trans ih

private theorem reach_path {A : Type} {r : A → A → Prop} {x y : A}
    (p : Reach r x y) : ∃ l, Path r x l y := by
  induction p with
  | refl => exact ⟨[],Path.nil _⟩
  | tail h he ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l++[_],path_append hl (Path.next he (Path.nil _))⟩

private theorem path_suffix {A : Type} {r : A → A → Prop} {x y u : A} {l : List A}
    (p : Path r x l y) (h : u ∈ l) : ∃ q, Path r u q y ∧ q.length < l.length := by
  induction p with
  | nil => simp at h
  | @next a b c t he p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨t,p,by simp⟩
    · obtain ⟨q,hq,hql⟩ := ih h
      exact ⟨q,hq,by simp; omega⟩

private theorem prune {A : Type} {r : A → A → Prop} (n : Nat) :
    ∀ (x y : A) (l : List A), l.length = n → Path r x l y →
      ∃ q, Path r x q y ∧ (x::q).Nodup ∧ q.length ≤ n := by
  classical
  refine Nat.strong_induction_on n ?_
  intro n ih x y l hL p
  cases p with
  | nil => exact ⟨[],Path.nil _,by simp,by simp⟩
  | @next a b c t he p =>
    have ht : t.length < n := by simp at hL; omega
    obtain ⟨l',hp,hn,hl⟩ := ih _ ht _ _ _ rfl p
    by_cases hM : x ∈ b::l'
    · obtain ⟨q,hq,hqb⟩ := path_suffix (Path.next he hp) hM
      have hqn : q.length < n := by simp at hqb hL; omega
      obtain ⟨q',heq,hN,hLt⟩ := ih _ hqn _ _ _ rfl hq
      exact ⟨q',heq,hN,hLt.trans (Nat.le_of_lt hqn)⟩
    · exact ⟨b::l',Path.next he hp,List.nodup_cons.mpr ⟨hM,hn⟩,by simp at hL ⊢; omega⟩

private theorem reach_short {A : Type} [Fintype A] [DecidableEq A] {r : A → A → Prop}
    {x y : A} (h : Reach r x y) : ∃ l, Path r x l y ∧ l.length ≤ Fintype.card A := by
  obtain ⟨l,hl⟩ := reach_path h
  obtain ⟨q,hq,hn,_⟩ := prune _ _ _ _ rfl hl
  have he := Finset.card_le_card (Finset.subset_univ (x::q).toFinset)
  rw [List.toFinset_card_of_nodup hn,Finset.card_univ] at he
  exact ⟨q,hq,by simp at he; omega⟩

private theorem path_split {A : Type} {r : A → A → Prop} (k : Nat) {x y : A} {l : List A}
    (h : Path r x l y) :
    ∃ u v z, Path r x u z ∧ Path r z v y ∧
      u.length = min k l.length ∧ u.length+v.length = l.length := by
  induction k generalizing x y l with
  | zero => exact ⟨[],l,x,Path.nil _,h,by simp,by simp⟩
  | succ k ih =>
    cases h with
    | nil => exact ⟨[],[],_,Path.nil _,Path.nil _,by simp,by simp⟩
    | @next x v y l hEdge htail =>
      obtain ⟨a,b,z,ha,hb,he,he'⟩ := ih htail
      refine ⟨v::a,b,z,Path.next hEdge ha,hb,?_,?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]; omega

private def power_path {A : Type} (r : A → A → Prop) : Nat → A → A → Prop
  | 0 => fun x y => x = y ∨ r x y
  | k+1 => fun x y => ∃ z, power_path r k x z ∧ power_path r k z y

private theorem power_path_iff {A : Type} (r : A → A → Prop) (k : Nat) (x y : A) :
    power_path r k x y ↔ ∃ l, Path r x l y ∧ l.length ≤ 2^k := by
  induction k generalizing x y with
  | zero =>
    constructor
    · rintro (rfl | h)
      · exact ⟨[],Path.nil _,by simp⟩
      · exact ⟨[y],Path.next h (Path.nil _),by simp⟩
    · rintro ⟨l,p,hLen⟩
      cases p with
      | nil => exact Or.inl rfl
      | next h p =>
        cases p with
        | nil => exact Or.inr h
        | next h' p' => simp at hLen
  | succ k ih =>
    constructor
    · rintro ⟨z,ha,hb⟩
      obtain ⟨a,ha,hl⟩ := (ih _ _).mp ha
      obtain ⟨b,hb,hr⟩ := (ih _ _).mp hb
      refine ⟨a++b,path_append ha hb,?_⟩
      rw [List.length_append,pow_succ]
      omega
    · rintro ⟨l,hp,hl⟩
      obtain ⟨a,b,z,ha,hb,he,he'⟩ := path_split (2^k) hp
      refine ⟨z,(ih _ _).mpr ⟨a,ha,?_⟩,(ih _ _).mpr ⟨b,hb,?_⟩⟩
      · rw [he]
        exact min_le_left _ _
      · rw [pow_succ] at hl
        omega

private theorem power_reach {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) (k : Nat)
    (h : Fintype.card A ≤ 2^k) (x y : A) : power_path r k x y ↔ Reach r x y := by
  rw [power_path_iff]
  exact ⟨fun ⟨l,p,_⟩ => path_reach p,fun q => by
    obtain ⟨l,p,hl⟩ := reach_short q
    exact ⟨l,p,hl.trans h⟩⟩

open PEqualNP.CircuitLowerBounds

private def fold_out {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :=
  gs.foldl (fun L g => L ++ [f L g]) s

private theorem fold_length {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :
    (fold_out f gs s).length = s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp [fold_out]
  | cons g gs ih =>
    change (fold_out f gs (s++[f s g])).length = _
    rw [ih]
    simp
    omega

private theorem fold_prefix {A : Type} (f : List A → Gate → A) (gs : List Gate) (s : List A) :
    ∃ l, fold_out f gs s = s++l := by
  induction gs generalizing s with
  | nil => exact ⟨[],by simp [fold_out]⟩
  | cons g gs ih =>
    obtain ⟨l,hl⟩ := ih (s++[f s g])
    change ∃ l, fold_out f gs (s++[f s g]) = _
    exact ⟨_,by simpa [List.append_assoc] using hl⟩

private theorem fold_app {A : Type} (f : List A → Gate → A) (gs hs : List Gate) (s : List A) :
    fold_out f (gs++hs) s = fold_out f hs (fold_out f gs s) := List.foldl_append

private theorem fold_old {A : Type} (f : List A → Gate → A) (gs hs : List Gate) (s : List A) (d : A)
    (i : Nat) (hi : i < s.length+gs.length) :
    (fold_out f (gs++hs) s).getD i d = (fold_out f gs s).getD i d := by
  rw [fold_app]
  obtain ⟨l,hl⟩ := fold_prefix f hs (fold_out f gs s)
  rw [hl]
  exact List.getD_append _ _ _ _ (by simpa only [fold_length] using hi)

private def value (x : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun j => x.getD j false)
private def latency (x : List Nat) (g : Gate) := (g.inputs.map fun j => x.getD j 0).foldr max 0 + 1
private def vals (gs : List Gate) (x : List Bool) := fold_out value gs x
private def deps (w : Nat) (gs : List Gate) := fold_out latency gs (List.replicate w 0)
private def get (gs : List Gate) (x : List Bool) (i : Nat) := (vals gs x).getD i false
private def dep (w : Nat) (gs : List Gate) (i : Nat) := (deps w gs).getD i 0

private structure Program (w : Nat) (gs : List Gate) (D : Nat) : Prop where
  mono : PEqualNP.MetaComplexity.Monotone2 ⟨gs,0⟩
  back : PEqualNP.MetaComplexity.NestedCover.ReadsBack w ⟨gs,0⟩
  depth : ∀ v ∈ deps w gs, v ≤ D

private theorem prog_empty (w : Nat) : Program w [] 0 := by
  refine ⟨by simp [PEqualNP.MetaComplexity.Monotone2],?_,?_⟩
  · simp [PEqualNP.MetaComplexity.NestedCover.ReadsBack]
  · simp [deps,fold_out]

private theorem prog_mono {w D E : Nat} {gs : List Gate} (h : Program w gs D) (he : D ≤ E) :
    Program w gs E := ⟨h.mono,h.back,fun v hv => (h.depth v hv).trans he⟩

private theorem depth_le {w D i : Nat} {gs : List Gate} (h : Program w gs D)
    (hi : i < w+gs.length) : dep w gs i ≤ D := by
  have he : i < (deps w gs).length := by simpa [deps,fold_length] using hi
  unfold dep
  rw [List.getD_eq_getElem _ _ he]
  exact h.depth _ (List.getElem_mem he)

private def ext (gs hs : List Gate) := ∃ t, hs = gs++t

private theorem ext_refl (gs : List Gate) : ext gs gs := ⟨[],by simp⟩

private theorem ext_trans {gs hs is : List Gate} (h₁ : ext gs hs) (h₂ : ext hs is) : ext gs is := by
  obtain ⟨s,rfl⟩ := h₁
  obtain ⟨t,rfl⟩ := h₂
  exact ⟨s++t,List.append_assoc _ _ _⟩

private theorem ext_bound {gs hs : List Gate} (he : ext gs hs) {w a : Nat}
    (ha : a < w+gs.length) : a < w+hs.length := by
  obtain ⟨t,rfl⟩ := he
  simp only [List.length_append]
  omega

private theorem ext_val {gs hs : List Gate} (he : ext gs hs) {w i : Nat} (x : List Bool)
    (hx : x.length = w) (hi : i < w+gs.length) : get hs x i = get gs x i := by
  obtain ⟨s,rfl⟩ := he
  exact fold_old value gs s x false i (hx.symm ▸ hi)

private theorem ext_depth {gs hs : List Gate} (he : ext gs hs) {w i : Nat}
    (hi : i < w+gs.length) : dep w hs i = dep w gs i := by
  obtain ⟨s,rfl⟩ := he
  exact fold_old latency gs s _ 0 i (by simpa using hi)

private def op (b i j : Bool) := if b then i && j else i || j

private def gate (b : Bool) (i j : Nat) : Gate := ⟨if b then GateOp.and else GateOp.or,[i,j]⟩

private theorem push_gate {w D i j : Nat} {gs : List Gate} (h : Program w gs D) (b : Bool)
    (hi : i < w+gs.length) (hj : j < w+gs.length) :
    let gs' := gs ++ [gate b i j]
    let z := w+gs.length
    let v := max (dep w gs i) (dep w gs j)+1
    Program w gs' (max D v) ∧ dep w gs' z = v ∧
      ∀ xs : List Bool, xs.length = w → get gs' xs z = op b (get gs xs i) (get gs xs j) := by
  intro gs' z v
  have depEq : deps w gs' = deps w gs ++ [v] := by
    unfold deps
    rw [show gs' = gs ++ [gate b i j] from rfl,fold_app]
    change _ ++ [_] = _
    simp [latency,gate,v,dep,deps]
  have depLen : (deps w gs).length = z := by simp [deps,fold_length,z]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hl | hr
    · exact h.mono g hl
    · have he := List.mem_singleton.mp hr
      subst g
      cases b <;> simp [gate]
  · intro a ha t ht
    change a < gs'.length at ha
    change t ∈ (gs'.getD a ⟨GateOp.or,[]⟩).inputs at ht
    have hlen : gs'.length = gs.length+1 := by simp [gs']
    by_cases hL : a < gs.length
    · have he : gs'.getD a ⟨GateOp.or,[]⟩ = gs.getD a ⟨GateOp.or,[]⟩ :=
        List.getD_append _ _ _ _ hL
      rw [he] at ht
      exact h.back a hL t ht
    · have he : a = gs.length := by omega
      subst a
      have hh : gs'.getD gs.length ⟨GateOp.or,[]⟩ = gate b i j := by
        simp [gs',List.getD_append_right]
      rw [hh] at ht
      simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact hi
      · exact hj
  · intro t ht
    rw [depEq] at ht
    rcases List.mem_append.mp ht with hl | hr
    · exact (h.depth t hl).trans (le_max_left _ _)
    · exact (List.mem_singleton.mp hr).le.trans (le_max_right _ _)
  · unfold dep
    rw [depEq,List.getD_append_right _ _ _ _ (by rw [depLen]),depLen,Nat.sub_self]
    rfl
  · intro xs hx
    have hL : (vals gs xs).length = z := by simp [vals,fold_length,z,hx]
    have he : vals gs' xs = vals gs xs ++ [op b (get gs xs i) (get gs xs j)] := by
      unfold vals
      rw [show gs' = gs++[gate b i j] from rfl,fold_app]
      change _ ++ [_] = _
      cases b <;> simp [gate,value,GateOp.eval,get,op,vals]
    unfold get
    rw [he,List.getD_append_right _ _ _ _ (by rw [hL]),hL,Nat.sub_self]
    rfl

private inductive Expr where
  | wire (i : Nat)
  | bin (b : Bool) (l r : Expr)

private def leaves : Expr → List Nat
  | .wire i => [i]
  | .bin _ a b => leaves a ++ leaves b

private def height : Expr → Nat
  | .wire _ => 0
  | .bin _ a b => max (height a) (height b)+1

private def nodes : Expr → Nat
  | .wire _ => 0
  | .bin _ a b => nodes a+nodes b+1

private def ev (s : Nat → Bool) : Expr → Bool
  | .wire i => s i
  | .bin o a b => op o (ev s a) (ev s b)

private theorem ev_eq (f : Expr) (s t : Nat → Bool) (he : ∀ i ∈ leaves f, s i = t i) :
    ev s f = ev t f := by
  induction f with
  | wire i => exact he i (by simp [leaves])
  | bin o a b ih₁ ih₂ =>
    simp only [ev]
    rw [ih₁ (fun i hi => he i (List.mem_append_left _ hi)),
      ih₂ (fun i hi => he i (List.mem_append_right _ hi))]

private def live (w : Nat) (gs : List Gate) (D : Nat) (f : Expr) :=
  ∀ i ∈ leaves f, i < w+gs.length ∧ dep w gs i ≤ D

private theorem live_ext {w D : Nat} {gs hs : List Gate} (he : ext gs hs) {f : Expr}
    (hf : live w gs D f) : live w hs D f := fun i hi =>
  ⟨ext_bound he (hf i hi).1,(ext_depth he (hf i hi).1).le.trans (hf i hi).2⟩

private theorem compile_expr (w D : Nat) (f : Expr) :
    ∀ (gs : List Gate) (B : Nat), Program w gs B → live w gs D f →
      ∃ hs tap, ext gs hs ∧ hs.length ≤ gs.length+nodes f ∧
        Program w hs (max B (D+height f)) ∧
        tap < w+hs.length ∧ dep w hs tap ≤ D+height f ∧
        ∀ x : List Bool, x.length = w → get hs x tap = ev (get gs x) f := by
  induction f with
  | wire i =>
    intro gs B hB hF
    have hh := hF i (by simp [leaves])
    exact ⟨gs,i,ext_refl _,by simp [nodes],prog_mono hB (le_max_left _ _),
      hh.1,by simpa [height] using hh.2,fun _ _ => rfl⟩
  | bin o a b iha ihb =>
    intro gs B hB hF
    have ha : live w gs D a := fun j hj => hF j (List.mem_append_left _ hj)
    have hb : live w gs D b := fun j hj => hF j (List.mem_append_right _ hj)
    obtain ⟨g,i,eg,ng,pg,bi,di,vi⟩ := iha gs B hB ha
    obtain ⟨h,j,eh,nh,ph,bj,dj,vj⟩ := ihb g _ pg (live_ext eg hb)
    let endg := h++[gate o i j]
    let z := w+h.length
    have ei : i < w+h.length := ext_bound eh bi
    have de := ext_depth eh bi
    obtain ⟨pp,dp,vp⟩ := push_gate ph o ei bj
    have eend : ext h endg := ⟨_,rfl⟩
    have dd : dep w h i ≤ D+height a := de.le.trans di
    have hd : max (dep w h i) (dep w h j)+1 ≤ D+height (.bin o a b) := by
      simp only [height]
      omega
    refine ⟨endg,z,ext_trans (ext_trans eg eh) eend,?_,?_,?_,dp.le.trans hd,?_⟩
    · simp only [endg,List.length_append,List.length_singleton,nodes]
      omega
    · apply prog_mono pp
      simp only [height]
      omega
    · simp [endg,z]
    · intro x hx
      have he : ev (get g x) b = ev (get gs x) b :=
        ev_eq b _ _ (fun k hk => ext_val eg x hx (hb k hk).1)
      rw [vp x hx,ext_val eh x hx bi,vi x hx,vj x hx,he]
      rfl

private theorem batch_expr {A : Type} [DecidableEq A] (w D H : Nat) (gs : List Gate)
    (hP : Program w gs D) (fs : A → Expr) (S : Finset A) :
    (∀ a ∈ S, live w gs D (fs a) ∧ height (fs a) ≤ H) →
    ∃ (hs : List Gate) (t : A → Nat), ext gs hs ∧ hs.length ≤ gs.length+(∑ a ∈ S, nodes (fs a)) ∧
      Program w hs (D+H) ∧ ∀ a ∈ S, t a < w+hs.length ∧
        ∀ xs : List Bool, xs.length = w → get hs xs (t a) = ev (get gs xs) (fs a) := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨gs,fun _ => 0,ext_refl _,by simp,prog_mono hP (by omega),by simp⟩
  · intro a S ha ih h
    obtain ⟨g,t,eg,lg,pg,hE⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨hla,hha⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨p,j,ep,lp,hp,bj,_,vj⟩ := compile_expr w D (fs a) g (D+H) pg (live_ext eg hla)
    let z := Function.update t a j
    refine ⟨p,z,ext_trans eg ep,?_,prog_mono hp (by omega),?_⟩
    · rw [Finset.sum_insert ha]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with hh | hh
      · subst i
        change Function.update t a j a < _ ∧ _
        simp only [z,Function.update_self]
        refine ⟨bj,fun xs hx => (vj xs hx).trans ?_⟩
        exact ev_eq _ _ _ (fun i hi => ext_val eg xs hx (hla i hi).1)
      · have hia : i ≠ a := fun h => ha (h ▸ hh)
        have he : z i = t i := Function.update_of_ne hia _ _
        rw [he]
        exact ⟨ext_bound ep (hE i hh).1,fun xs hx =>
          (ext_val ep xs hx (hE i hh).1).trans ((hE i hh).2 xs hx)⟩

private def reduce (b : Bool) (u : Nat) : Nat → List Expr → Expr
  | 0, l => l.headD (.wire u)
  | h+1, l =>
    if l.length ≤ 2^h then reduce b u h l
    else .bin b (reduce b u h (l.take (2^h))) (reduce b u h (l.drop (2^h)))

private theorem take_mem {A : Type} {x : A} {l : List A} {n : Nat} (h : x ∈ l.take n) : x ∈ l := by
  rw [← List.take_append_drop n l]
  exact List.mem_append_left _ h

private theorem drop_mem {A : Type} {x : A} {l : List A} {n : Nat} (h : x ∈ l.drop n) : x ∈ l := by
  rw [← List.take_append_drop n l]
  exact List.mem_append_right _ h

private theorem reduce_live (b : Bool) (u j w D : Nat) (gs : List Gate) (l : List Expr)
    (hu : u < w+gs.length) (huD : dep w gs u ≤ D)
    (h : ∀ f ∈ l, live w gs D f) : live w gs D (reduce b u j l) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil =>
      intro i hi
      have he : i = u := by simpa [reduce,leaves] using hi
      subst i
      exact ⟨hu,huD⟩
    | cons f l => exact h f (by simp)
  | succ j ih =>
    rw [reduce]
    split
    · exact ih _ h
    · intro a ha
      rcases List.mem_append.mp ha with hl | hr
      · exact ih _ (fun f hf => h f (take_mem hf)) a hl
      · exact ih _ (fun f hf => h f (drop_mem hf)) a hr

private theorem reduce_height (b : Bool) (u j D : Nat) (l : List Expr)
    (h : ∀ f ∈ l, height f ≤ D) : height (reduce b u j l) ≤ D+j := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp [reduce,height]
    | cons f l => exact h f (by simp)
  | succ j ih =>
    rw [reduce]
    split
    · exact (ih _ h).trans (by omega)
    · have hl := ih (l.take (2^j)) (fun f hf => h f (take_mem hf))
      have hr := ih (l.drop (2^j)) (fun f hf => h f (drop_mem hf))
      simp only [height]
      omega

private theorem reduce_nodes (b : Bool) (u j : Nat) (l : List Expr) :
    nodes (reduce b u j l) ≤ (l.map nodes).sum+(l.length-1) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp [reduce,nodes]
    | cons f l => simp [reduce]; omega
  | succ j ih =>
    rw [reduce]
    split
    · exact ih _
    · rename_i hn
      let a := l.take (2^j)
      let v := l.drop (2^j)
      have hl := ih a
      have hr := ih v
      have h1 : a.length = 2^j := by simp [a,Nat.min_eq_left (by omega : 2^j ≤ l.length)]
      have h2 : v.length = l.length-2^j := by simp [v]
      have hp : 0 < 2^j := pow_pos (by decide) _
      have hs : (a.map nodes).sum+(v.map nodes).sum = (l.map nodes).sum := by
        rw [← List.sum_append,← List.map_append]
        rw [show a++v = l from List.take_append_drop _ _]
      change nodes (reduce b u j a)+nodes (reduce b u j v)+1 ≤ _
      omega

private theorem reduce_val (b : Bool) (u j : Nat) (l : List Expr) (s : Nat → Bool)
    (hu : s u = b) (hL : l.length ≤ 2^j) :
    ev s (reduce b u j l) = if b then l.all (ev s) else l.any (ev s) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => cases b <;> simp [reduce,ev,hu]
    | cons f l =>
      have hn : l.length+1 ≤ 1 := by simpa only [List.length_cons,pow_zero] using hL
      have he : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      cases b <;> simp [reduce]
  | succ j ih =>
    rw [reduce]
    split
    · exact ih _ (by assumption)
    · rename_i hn
      let a := l.take (2^j)
      let v := l.drop (2^j)
      have h1 : a.length ≤ 2^j := by simp [a]
      have h2 : v.length ≤ 2^j := by
        rw [pow_succ] at hL
        simp [v]
        omega
      change op b (ev s (reduce b u j a)) (ev s (reduce b u j v)) = _
      rw [ih _ h1,ih _ h2]
      have he : a++v = l := List.take_append_drop _ _
      cases b
      · simp [op]
        rw [← List.any_append,he]
      · simp [op]
        rw [← List.all_append,he]

private theorem sum_nodes_bound (l : List Expr) (k : Nat) (hn : ∀ f ∈ l, nodes f ≤ k) :
    (l.map nodes).sum ≤ k*l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx := hn x (by simp)
    have ht := ih (fun y hy => hn y (by simp [hy]))
    simp [Nat.mul_add]
    omega

private inductive Shape (A : Type) where
  | zero
  | one (x : A) (v : Digit)
  | two (x y : A) (v w : Digit)

private def color {A : Type} (s : A → Bool) : Shape A → Digit
  | .zero => 0
  | .one x v => sign (s x)*v
  | .two x y v w => sign (s x)*v + sign (s y)*w

private abbrev Key := Bool × Bool
private abbrev Trial (k : Nat) := Fin k × Key

private def config {A : Type} (b : Key) : Shape A → Option (Lit A × Lit A)
  | .zero => none
  | .one x _ => some ((x,b.1),(x,b.1))
  | .two x y _ _ => some ((x,b.1),(y,b.2))

private def shade {A : Type} (b : Key) : Shape A → Digit
  | .zero => 0
  | .one _ v => sign b.1*v
  | .two _ _ v w => sign b.1*v + sign b.2*w

private def pins {A : Type} : Option (Lit A × Lit A) → List (Lit A)
  | none => []
  | some (x,y) => [x,y]

private theorem pins_length {A : Type} (x : Option (Lit A × Lit A)) : (pins x).length ≤ 2 := by
  rcases x with _ | ⟨_,_⟩ <;> simp [pins]

private theorem shade_of_holds {A : Type} (s : A → Bool) (m : Shape A) (b : Key)
    (h : ∀ x ∈ pins (config b m), holds s x) : shade b m = color s m := by
  cases m with
  | zero => rfl
  | one x v =>
    have hx : s x = b.1 := h (x,b.1) (by simp [pins,config])
    simp [shade,color,hx]
  | two x y v w =>
    have hx : s x = b.1 := h (x,b.1) (by simp [pins,config])
    have hy : s y = b.2 := h (y,b.2) (by simp [pins,config])
    simp [shade,color,hx,hy]

private theorem select_key {A : Type} (s : A → Bool) (m : Shape A) :
    ∃ b, (∀ x ∈ pins (config b m), holds s x) ∧ shade b m = color s m := by
  have E : ∃ b, ∀ x ∈ pins (config b m), holds s x := by
    cases m with
    | zero => exact ⟨(false,false),by simp [pins,config]⟩
    | one x v => exact ⟨(s x,false),by simp [pins,config,holds]⟩
    | two x y v w => exact ⟨(s x,s y),by simp [pins,config,holds]⟩
  obtain ⟨b,hb⟩ := E
  exact ⟨b,hb,shade_of_holds s m b hb⟩

private abbrev Allowed (k : Nat) := Fin k → Digit → Bool

private def data_val {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (t : Trial k) :=
  L t.1 (shade t.2 (ms t.1))

private def address {A : Type} {k : Nat} (ms : Fin k → Shape A) (t : Trial k × Bool) :
    Option (Lit A × Lit A) :=
  (config t.1.2 (ms t.1.1)).map fun (u,v) => if t.2 then (v,opp u) else (u,opp v)

private def implication {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (x y : Lit A) :=
  ∃ t : Trial k × Bool, address ms t = some (x,y) ∧ data_val ms L t.1 = false

private def zero_ok {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) :=
  ∀ t : Trial k, config t.2 (ms t.1) = none → data_val ms L t = true

private theorem implication_symm {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) :
    ∀ x y, implication ms L x y → implication ms L (opp y) (opp x) := by
  rintro x y ⟨⟨t,b⟩,he,hv⟩
  refine ⟨(t,!b),?_,hv⟩
  rcases hq : config t.2 (ms t.1) with _ | ⟨u,v⟩
  · simp [address,hq] at he
  · cases b
    · have hh : u = x ∧ opp v = y := by simpa [address,hq] using he
      rw [← hh.1,← hh.2]
      simp [address,hq,opp_twice]
    · have hh : v = x ∧ opp u = y := by simpa [address,hq] using he
      rw [← hh.1,← hh.2]
      simp [address,hq,opp_twice]

private def fits_shape {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (s : A → Bool) :=
  ∀ i, L i (color s (ms i)) = true

private theorem fits_edges {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (s : A → Bool) :
    fits_shape ms L s ↔ zero_ok ms L ∧ ∀ x y, implication ms L x y → holds s x → holds s y := by
  classical
  constructor
  · intro hf
    constructor
    · intro t h
      have he := shade_of_holds s (ms t.1) t.2 (by simp [h,pins])
      simpa [data_val,he] using hf t.1
    · rintro x y ⟨⟨t,b⟩,he,hv⟩ hx
      by_contra hny
      have hy := (hold_opp s y).mpr hny
      rcases hq : config t.2 (ms t.1) with _ | ⟨u,v⟩
      · simp [address,hq] at he
      · have hA : holds s u ∧ holds s v := by
          cases b
          · have hh : u = x ∧ opp v = y := by simpa [address,hq] using he
            exact ⟨hh.1.symm ▸ hx,by rw [← hh.2,opp_twice] at hy; exact hy⟩
          · have hh : v = x ∧ opp u = y := by simpa [address,hq] using he
            exact ⟨by rw [← hh.2,opp_twice] at hy; exact hy,hh.1.symm ▸ hx⟩
        have hv' := shade_of_holds s (ms t.1) t.2 (by
          intro z hz
          simp only [hq,pins,List.mem_cons,List.not_mem_nil,or_false] at hz
          exact hz.elim (fun h => h.symm ▸ hA.1) (fun h => h.symm ▸ hA.2))
        simp [data_val,hv',hf t.1] at hv
  · rintro ⟨hz,hr⟩ i
    obtain ⟨b,hb,hcol⟩ := select_key s (ms i)
    let t : Trial k := (i,b)
    by_cases h : data_val ms L t = true
    · simpa [data_val,t,hcol] using h
    · have hv := Bool.eq_false_of_not_eq_true h
      rcases he : config b (ms i) with _ | ⟨u,v⟩
      · exact (h (hz t he)).elim
      · have hu : holds s u := hb u (by simp [he,pins])
        have hv' : holds s v := hb v (by simp [he,pins])
        have hEdge : implication ms L u (opp v) := ⟨(t,false),by simp [t,address,he],hv⟩
        exact False.elim ((hold_opp s v).mp (hr u _ hEdge hu) hv')

private def no_bad {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) :=
  ∀ x : Lit A, ¬ (Reach (implication ms L) x (opp x) ∧ Reach (implication ms L) (opp x) x)

private def pin_safe {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (l : List (Lit A)) :=
  ∀ x ∈ l, ∀ y ∈ l, ¬ Reach (implication ms L) x (opp y)

private theorem fits_pins {A : Type} [Fintype A] [DecidableEq A] {k : Nat}
    (ms : Fin k → Shape A) (L : Allowed k) (l : List (Lit A)) :
    (∃ s, fits_shape ms L s ∧ ∀ x ∈ l, holds s x) ↔ zero_ok ms L ∧ no_bad ms L ∧ pin_safe ms L l := by
  constructor
  · rintro ⟨s,hs,hp⟩
    obtain ⟨hl,hr⟩ := (fits_edges ms L s).mp hs
    exact ⟨hl,(extend_sat _ (implication_symm ms L) l).mp ⟨s,hr,hp⟩⟩
  · rintro ⟨hz,hw,hs⟩
    obtain ⟨s,hr,hp⟩ := (extend_sat _ (implication_symm ms L) l).mpr ⟨hw,hs⟩
    exact ⟨s,(fits_edges ms L s).mpr ⟨hz,hr⟩,hp⟩

private def width (k : Nat) := 3*k+2
private def true_wire (k : Nat) := 3*k+1
private def false_wire (k : Nat) := 3*k
private def digit_index (a : Digit) := Fin.val (n := 3) a
private def in_wire {k : Nat} (i : Fin k) (a : Digit) := 3*i.val+digit_index a
private def chunk (L : Digit → Bool) : List Bool := List.ofFn (fun a : Fin 3 => L a)

private theorem chunk_len (L : Digit → Bool) : (chunk L).length = 3 := by simp [chunk]

private theorem digit_index_lt (a : Digit) : digit_index a < 3 := Fin.isLt (n := 3) a

private theorem chunk_at (L : Digit → Bool) (a : Digit) : (chunk L).getD (digit_index a) false = L a := by
  have he : digit_index a < (chunk L).length := (chunk_len L).symm ▸ digit_index_lt a
  rw [List.getD_eq_getElem _ _ he]
  simp only [chunk,List.getElem_ofFn]
  rfl

private def input {k : Nat} (L : Allowed k) :=
  (List.finRange k).flatMap (fun i => chunk (L i)) ++ [false,true]

private theorem chunk_length {A : Type} (l : List A) (L : A → Digit → Bool) :
    (l.flatMap (fun i => chunk (L i))).length = 3*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,chunk_len,ih,List.length_cons]
    omega

private theorem chunk_read {A : Type} (l : List A) (L : A → Digit → Bool)
    (j : Nat) (hj : j < l.length) (a : Digit) :
    (l.flatMap (fun i => chunk (L i))).getD (3*j+digit_index a) false = L l[j] a := by
  have hA := digit_index_lt a
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    cases j with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,zero_add,List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ ((chunk_len (L x)).symm ▸ hA)]
      exact chunk_at _ _
    | succ j =>
      change (chunk (L x) ++ l.flatMap (fun i => chunk (L i))).getD
        (3*(j+1)+digit_index a) false = _
      rw [List.getD_append_right _ _ _ _ (by rw [chunk_len]; omega),chunk_len]
      rw [show 3*(j+1)+digit_index a-3 = 3*j+digit_index a by omega]
      exact ih j (by simp only [List.length_cons] at hj; omega)

private theorem input_length {k : Nat} (L : Allowed k) : (input L).length = width k := by
  simp only [input,width,List.length_append,chunk_length,List.length_finRange]
  rfl

private theorem in_bound {k : Nat} (i : Fin k) (a : Digit) : in_wire i a < 3*k := by
  unfold in_wire
  have := i.isLt
  have := digit_index_lt a
  omega

private theorem input_read {k : Nat} (L : Allowed k) (i : Fin k) (a : Digit) :
    get [] (input L) (in_wire i a) = L i a := by
  change (input L).getD (in_wire i a) false = _
  unfold input
  rw [List.getD_append _ _ _ _ (by rw [chunk_length,List.length_finRange]; exact in_bound i a)]
  simpa [in_wire] using chunk_read (List.finRange k) L i.val (by simpa using i.isLt) a

private theorem input_true_empty {k : Nat} (L : Allowed k) :
    get [] (input L) (true_wire k) = true := by
  change (input L).getD (true_wire k) false = _
  unfold input
  rw [List.getD_append_right _ _ _ _ (by rw [chunk_length,List.length_finRange]; simp [true_wire]),
    chunk_length,List.length_finRange]
  rw [show true_wire k-3*k = 1 by unfold true_wire; omega]
  rfl

private theorem input_false_empty {k : Nat} (L : Allowed k) :
    get [] (input L) (false_wire k) = false := by
  change (input L).getD (false_wire k) false = _
  unfold input
  rw [List.getD_append_right _ _ _ _ (by rw [chunk_length,List.length_finRange]; simp [false_wire]),
    chunk_length,List.length_finRange]
  rw [show false_wire k-3*k = 0 by simp [false_wire]]
  rfl

private theorem input_true {k : Nat} (L : Allowed k) (gs : List Gate) :
    get gs (input L) (true_wire k) = true := by
  have he : ext [] gs := ⟨gs,rfl⟩
  rw [ext_val he _ (input_length L) (by simp [true_wire,width]),input_true_empty]

private theorem input_old {k i : Nat} (L : Allowed k) (gs : List Gate) (hi : i < width k) :
    get gs (input L) i = get [] (input L) i :=
  ext_val (show ext [] gs from ⟨gs,rfl⟩) _ (input_length L) (by simpa using hi)

private noncomputable def listing {A : Type} (S : Finset A) (f : A → Expr) := S.toList.map f

private theorem listing_len {A : Type} (S : Finset A) (f : A → Expr) :
    (listing S f).length = S.card := by simp [listing]

private theorem mem_listing {A : Type} {S : Finset A} {f : A → Expr} {e : Expr} :
    e ∈ listing S f ↔ ∃ i ∈ S, f i = e := by simp [listing]

private theorem and_list {A : Type} (S : Finset A) (f : A → Expr) (u j : Nat) (s : Nat → Bool)
    (hu : s u = true) (hS : S.card ≤ 2^j) :
    ev s (reduce true u j (listing S f)) = true ↔ ∀ i ∈ S, ev s (f i) = true := by
  rw [reduce_val _ _ _ _ _ hu (by rwa [listing_len])]
  simp [listing,List.all_eq_true]

private theorem or_list {A : Type} (S : Finset A) (f : A → Expr) (u j : Nat) (s : Nat → Bool)
    (hu : s u = false) (hS : S.card ≤ 2^j) :
    ev s (reduce false u j (listing S f)) = true ↔ ∃ i ∈ S, ev s (f i) = true := by
  rw [reduce_val _ _ _ _ _ hu (by rwa [listing_len])]
  simp [listing,List.any_eq_true]

private theorem reduce_listing_nodes {A : Type} (S : Finset A) (f : A → Expr) (b : Bool) (u j C : Nat)
    (hC : ∀ a ∈ S, nodes (f a) ≤ C) :
    nodes (reduce b u j (listing S f)) ≤ (C+1)*S.card := by
  have h1 := reduce_nodes b u j (listing S f)
  have h2 := sum_nodes_bound (listing S f) C (fun a ha => by
    obtain ⟨i,hi,rfl⟩ := mem_listing.mp ha
    exact hC i hi)
  rw [listing_len] at h1 h2
  rw [Nat.add_mul,one_mul]
  omega

private theorem live_wire {w D : Nat} {gs : List Gate} (h : Program w gs D) {i : Nat}
    (hi : i < w+gs.length) : live w gs D (.wire i) := by
  intro j hj
  have hj' : j = i := by simpa [leaves] using hj
  subst j
  exact ⟨hi,depth_le h hi⟩

private def init_depth (k : Nat) := Nat.log2 (k+2)+4

private theorem below_log_pow (n : Nat) (hn : 0 < n) : n < 2^(n.log2+1) := by
  by_contra h
  have hh : n.log2+1 ≤ n.log2 := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr (Nat.le_of_not_gt h)
  omega

private theorem init_pow (k : Nat) : 8*k ≤ 2^(init_depth k) := by
  have h := below_log_pow (k+2) (by omega)
  unfold init_depth
  rw [show Nat.log2 (k+2)+4 = Nat.log2 (k+2)+1+3 by omega,pow_add]
  omega

private def matrix {A : Type} {k : Nat} (ms : Fin k → Shape A) (gs : List Gate)
    (t : Lit A × Lit A → Nat) (j : Nat) :=
  (∀ v, t v < width k+gs.length) ∧
  ∀ (L : Allowed k) (v : Lit A × Lit A),
    get gs (input L) (t v) = true ↔ ¬ power_path (implication ms L) j v.1 v.2

private theorem init_matrix {A : Type} [Fintype A] [DecidableEq A] {k : Nat} (ms : Fin k → Shape A) :
    ∃ gs t, ext [] gs ∧ gs.length ≤ 8*k ∧ Program (width k) gs (init_depth k) ∧ matrix ms gs t 0 := by
  classical
  let U : Finset (Lit A × Lit A) := Finset.univ
  let group (v : Lit A × Lit A) := stat (fun t : Trial k × Bool => address ms t = some v)
  have group_mem {v : Lit A × Lit A} {t : Trial k × Bool} : t ∈ group v ↔ address ms t = some v := mem_stat
  let f (t : Trial k × Bool) := Expr.wire (in_wire t.1.1 (shade t.1.2 (ms t.1.1)))
  let F (v : Lit A × Lit A) := if v.1 = v.2 then Expr.wire (false_wire k)
    else reduce true (true_wire k) (init_depth k) (listing (group v) f)
  have hdis : (↑U : Set (Lit A × Lit A)).PairwiseDisjoint group := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro e hx hy
    exact hxy (Option.some.inj ((group_mem.mp hx).symm.trans (group_mem.mp hy)))
  have huCard : Fintype.card (Trial k × Bool) = 8*k := by
    simp [Trial,Key,Fintype.card_prod]; omega
  have hsum : (∑ v ∈ U, (group v).card) ≤ 8*k := by
    rw [← Finset.card_biUnion hdis,← huCard,← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hN (v : Lit A × Lit A) : nodes (F v) ≤ (group v).card := by
    unfold F
    by_cases h : v.1 = v.2
    · simp [h,nodes]
    · rw [ite_eq_right h]
      simpa using reduce_listing_nodes (group v) f true (true_wire k) (init_depth k) 0
        (by intro t ht; rfl)
  have hg (v : Lit A × Lit A) : (group v).card ≤ 2^(init_depth k) := by
    have hC := Finset.card_le_card (Finset.subset_univ (group v))
    rw [Finset.card_univ,huCard] at hC
    exact hC.trans (init_pow k)
  obtain ⟨p,t,ep,lp,hp,hF⟩ := batch_expr (width k) 0 (init_depth k) [] (prog_empty _) F U (by
    intro v hv
    unfold F
    by_cases h : v.1 = v.2
    · rw [ite_eq_left h]
      exact ⟨live_wire (prog_empty _) (by simp [false_wire,width]),by simp [height]⟩
    · rw [ite_eq_right h]
      constructor
      · have ht : true_wire k < width k+([ ] : List Gate).length := by simp [true_wire,width]
        refine reduce_live true _ _ _ _ _ _ ht (depth_le (prog_empty _) ht) (fun a ha => ?_)
        obtain ⟨τ,_,rfl⟩ := mem_listing.mp ha
        exact live_wire (prog_empty _) (by simp only [List.length_nil,add_zero,width]; have := in_bound τ.1.1 (shade τ.1.2 (ms τ.1.1)); omega)
      · simpa only [zero_add] using reduce_height true (true_wire k) (init_depth k) 0 (listing (group v) f) (by
          intro a ha
          obtain ⟨τ,_,rfl⟩ := mem_listing.mp ha
          simp [f,height]))
  have hc : p.length ≤ 8*k := by
    refine lp.trans ?_
    simp only [List.length_nil,zero_add]
    exact (Finset.sum_le_sum fun v _ => hN v).trans hsum
  refine ⟨p,t,ep,hc,(by simpa only [zero_add] using hp),fun v => (hF v (Finset.mem_univ _)).1,?_⟩
  intro L v
  rw [(hF v (Finset.mem_univ _)).2 _ (input_length L)]
  change ev (get [] (input L)) (F v) = true ↔ ¬ (v.1 = v.2 ∨ implication ms L v.1 v.2)
  by_cases he : v.1 = v.2
  · simp [F,he,ev,input_false_empty]
  · rw [show F v = reduce true (true_wire k) (init_depth k) (listing (group v) f) by simp [F,he],
      and_list _ _ _ _ _ (input_true_empty L) (hg v)]
    have hf (τ : Trial k × Bool) : ev (get [] (input L)) (f τ) = data_val ms L τ.1 :=
      input_read _ _ _
    simp only [hf,group,mem_stat,he,false_or,implication]
    constructor
    · intro h he
      obtain ⟨τ,ha,hv⟩ := he
      rw [h τ ha] at hv
      cases hv
    · intro h τ hτ
      by_contra hf
      exact h ⟨τ,hτ,Bool.eq_false_of_not_eq_true hf⟩

private theorem matrix_step {A : Type} [Fintype A] [DecidableEq A] {k j D H : Nat}
    {ms : Fin k → Shape A} {gs : List Gate} {t : Lit A × Lit A → Nat}
    (hp : Program (width k) gs D) (ht : matrix ms gs t j)
    (hH : Fintype.card (Lit A) ≤ 2^H) :
    ∃ hs u, ext gs hs ∧ hs.length ≤ gs.length + 2*(Fintype.card (Lit A))^3 ∧
      Program (width k) hs (D+(H+1)) ∧ matrix ms hs u (j+1) := by
  let U : Finset (Lit A × Lit A) := Finset.univ
  let R : Finset (Lit A) := Finset.univ
  let f (v : Lit A × Lit A) (z : Lit A) :=
    Expr.bin false (.wire (t (v.1,z))) (.wire (t (z,v.2)))
  let F (v : Lit A × Lit A) := reduce true (true_wire k) H (listing R (f v))
  have htB : true_wire k < width k+gs.length := by unfold true_wire width; omega
  have hv (v : Lit A × Lit A) (z : Lit A) : live (width k) gs D (f v z) := by
    intro i hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · have he : i = t (v.1,z) := List.mem_singleton.mp h₁
      exact he.symm ▸ ⟨ht.1 _,depth_le hp (ht.1 _)⟩
    · have he : i = t (z,v.2) := List.mem_singleton.mp h₂
      exact he.symm ▸ ⟨ht.1 _,depth_le hp (ht.1 _)⟩
  obtain ⟨hs,u,he,hl,hD,hF⟩ := batch_expr (width k) D (H+1) gs hp F U (by
    intro v _
    have hHeight : height (F v) ≤ 1+H := by
      apply reduce_height
      intro e h
      obtain ⟨z,_,rfl⟩ := mem_listing.mp h
      simp [f,height]
    refine ⟨reduce_live true _ _ _ _ _ _ htB (depth_le hp htB) (fun e h => ?_),
      by omega⟩
    obtain ⟨z,_,rfl⟩ := mem_listing.mp h
    exact hv v z)
  have hN (v : Lit A × Lit A) : nodes (F v) ≤ 2*Fintype.card (Lit A) := by
    simpa [F,R] using reduce_listing_nodes R (f v) true (true_wire k) H 1
      (by intro z hz; simp [f,nodes])
  have hC : (∑ v ∈ U, nodes (F v)) ≤ 2*(Fintype.card (Lit A))^3 := by
    refine (Finset.sum_le_sum (fun v _ => hN v)).trans_eq ?_
    simp [U,Fintype.card_prod]
    ring
  refine ⟨hs,u,he,hl.trans (Nat.add_le_add_left hC _),hD,fun v => (hF v (Finset.mem_univ _)).1,?_⟩
  intro L v
  rw [(hF v (Finset.mem_univ _)).2 _ (input_length L)]
  change ev _ (reduce true (true_wire k) H (listing R (f v))) = true ↔ _
  rw [and_list _ _ _ _ _ (input_true L gs) (by simpa [R] using hH)]
  have h (z : Lit A) : ev (get gs (input L)) (f v z) = true ↔
      (¬ power_path (implication ms L) j v.1 z) ∨ (¬ power_path (implication ms L) j z v.2) := by
    simpa only [f,ev,op,Bool.false_eq_true,ite_false,Bool.or_eq_true,ht.2 L]
  simp only [R,Finset.mem_univ,true_implies,h,power_path]
  constructor
  · rintro h ⟨z,ha,hb⟩
    exact (h z).elim (fun e => e ha) (fun e => e hb)
  · intro h z
    by_cases ha : power_path (implication ms L) j v.1 z
    · exact Or.inr (fun hb => h ⟨z,ha,hb⟩)
    · exact Or.inl ha

private theorem matrix_iter {A : Type} [Fintype A] [DecidableEq A] {k : Nat}
    (ms : Fin k → Shape A) (H : Nat) (hH : Fintype.card (Lit A) ≤ 2^H) (j : Nat) :
    ∃ gs t, ext [] gs ∧ gs.length ≤ 8*k+j*(2*(Fintype.card (Lit A))^3) ∧
      Program (width k) gs (init_depth k+j*(H+1)) ∧ matrix ms gs t j := by
  induction j with
  | zero => simpa using init_matrix ms
  | succ j ih =>
    obtain ⟨g,t,eg,hg,pg,ht⟩ := ih
    obtain ⟨h,t,eh,lh,ph,hT⟩ := matrix_step pg ht hH
    refine ⟨h,t,ext_trans eg eh,?_,?_,hT⟩
    · exact lh.trans ((Nat.add_le_add_right hg _).trans_eq (by rw [Nat.succ_mul]; ring))
    · simpa only [Nat.succ_mul,Nat.add_assoc] using ph

private def reach_table {A : Type} {k : Nat} (ms : Fin k → Shape A) (gs : List Gate)
    (t : Lit A × Lit A → Nat) :=
  (∀ v, t v < width k+gs.length) ∧
  ∀ (L : Allowed k) (v : Lit A × Lit A),
    get gs (input L) (t v) = true ↔ ¬ Reach (implication ms L) v.1 v.2

private theorem table_ext {A : Type} {k : Nat} {ms : Fin k → Shape A}
    {gs hs : List Gate} {t : Lit A × Lit A → Nat} (he : ext gs hs) (ht : reach_table ms gs t) :
    reach_table ms hs t :=
  ⟨fun v => ext_bound he (ht.1 v),fun L v => by rw [ext_val he _ (input_length L) (ht.1 v),ht.2]⟩

private theorem build_feas {A : Type} [Fintype A] [DecidableEq A] {k D H : Nat}
    {ms : Fin k → Shape A} {gs : List Gate} {t : Lit A × Lit A → Nat}
    (hp : Program (width k) gs D) (ht : reach_table ms gs t) (hH : Fintype.card (Lit A) ≤ 2^H) :
    ∃ hs out, ext gs hs ∧ hs.length ≤ gs.length+(4*k+2*Fintype.card (Lit A)+1) ∧
      Program (width k) hs (D+(init_depth k+H+2)) ∧ out < width k+hs.length ∧
      ∀ L : Allowed k, get hs (input L) out = true ↔ ∃ s, fits_shape ms L s := by
  let Z := stat (fun τ : Trial k => config τ.2 (ms τ.1) = none)
  let U : Finset (Lit A) := Finset.univ
  let f (τ : Trial k) := Expr.wire (in_wire τ.1 (shade τ.2 (ms τ.1)))
  let g (x : Lit A) := Expr.bin false (.wire (t (x,opp x))) (.wire (t (opp x,x)))
  let F := reduce true (true_wire k) (init_depth k) (listing Z f)
  let G := reduce true (true_wire k) H (listing U g)
  let out := Expr.bin true F G
  have hB : true_wire k < width k+gs.length := by unfold true_wire width; omega
  have fg (τ : Trial k) : live (width k) gs D (f τ) := live_wire hp
    (by have := in_bound τ.1 (shade τ.2 (ms τ.1)); unfold width; omega)
  have gg (x : Lit A) : live (width k) gs D (g x) := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · have h' : j = t (x,opp x) := List.mem_singleton.mp h
      subst j
      exact ⟨ht.1 _,depth_le hp (ht.1 _)⟩
    · have h' : j = t (opp x,x) := List.mem_singleton.mp h
      subst j
      exact ⟨ht.1 _,depth_le hp (ht.1 _)⟩
  have hF : live (width k) gs D F := reduce_live true _ _ _ _ _ _ hB (depth_le hp hB) (fun a ha => by
    obtain ⟨τ,_,rfl⟩ := mem_listing.mp ha
    exact fg τ)
  have hG : live (width k) gs D G := reduce_live true _ _ _ _ _ _ hB (depth_le hp hB) (fun a ha => by
    obtain ⟨x,_,rfl⟩ := mem_listing.mp ha
    exact gg x)
  have hOut : live (width k) gs D out := by
    intro j hj
    exact (List.mem_append.mp hj).elim (hF j) (hG j)
  have hZ : Z.card ≤ 4*k := by
    have hh := Finset.card_le_card (Finset.subset_univ Z)
    simpa [Trial,Key,Fintype.card_prod,Nat.mul_comm,Nat.mul_assoc] using hh
  have hFc : nodes F ≤ Z.card := by
    simpa using reduce_listing_nodes Z f true (true_wire k) (init_depth k) 0 (fun _ _ => le_rfl)
  have hGc : nodes G ≤ 2*Fintype.card (Lit A) := by
    simpa [U] using reduce_listing_nodes U g true (true_wire k) H 1 (fun _ _ => le_rfl)
  have hFh : height F ≤ init_depth k := by
    simpa using reduce_height true (true_wire k) (init_depth k) 0 (listing Z f) (by
      intro a ha; obtain ⟨τ,_,rfl⟩ := mem_listing.mp ha; exact le_rfl)
  have hGh : height G ≤ 1+H := reduce_height true (true_wire k) H 1 (listing U g) (by
    intro a ha; obtain ⟨x,_,rfl⟩ := mem_listing.mp ha; exact le_rfl)
  have houtN : nodes out ≤ 4*k+2*Fintype.card (Lit A)+1 := by dsimp [out,nodes]; omega
  have houtH : height out ≤ init_depth k+H+2 := by simp only [out,height]; omega
  obtain ⟨hs,w,he,hn,hp',hw,_,hd⟩ := compile_expr _ D out gs D hp hOut
  refine ⟨hs,w,he,hn.trans (Nat.add_le_add_left houtN _),prog_mono hp' (by omega),hw,?_⟩
  intro L
  rw [hd _ (input_length L)]
  have hf' : ev (get gs (input L)) F = true ↔ zero_ok ms L := by
    change ev _ (reduce true (true_wire k) (init_depth k) (listing Z f)) = true ↔ _
    rw [and_list _ _ _ _ _ (input_true L gs) (hZ.trans
      ((show 4*k ≤ 8*k by omega).trans (init_pow k)))]
    have hq (τ : Trial k) : ev (get gs (input L)) (f τ) = data_val ms L τ := by
      change get gs (input L) (in_wire τ.1 (shade τ.2 (ms τ.1))) = _
      rw [input_old L gs (by have := in_bound τ.1 (shade τ.2 (ms τ.1)); unfold width; omega)]
      exact input_read _ _ _
    simp only [hq,Z,mem_stat,zero_ok]
  have hg' : ev (get gs (input L)) G = true ↔ no_bad ms L := by
    change ev _ (reduce true (true_wire k) H (listing U g)) = true ↔ _
    rw [and_list _ _ _ _ _ (input_true L gs) (by simpa [U] using hH)]
    simp only [U,Finset.mem_univ,true_implies,g,ev,op,Bool.false_eq_true,ite_false,
      Bool.or_eq_true,ht.2 L,no_bad]
    constructor
    · intro h x hx
      exact (h x).elim (fun e => e hx.1) (fun e => e hx.2)
    · intro h x
      by_cases he : Reach (implication ms L) x (opp x)
      · exact Or.inr (fun h' => h x ⟨he,h'⟩)
      · exact Or.inl he
  simp only [out,ev,op,ite_true,Bool.and_eq_true,hf',hg']
  simpa [pin_safe] using (fits_pins ms L []).symm

private abbrev Query (k : Nat) := Fin k × Digit × Fin k × Digit

private def query_pins {A : Type} {k : Nat} (ms : Fin k → Shape A) (q : Query k) (b : Key × Key) :=
  pins (config b.1 (ms q.1)) ++ pins (config b.2 (ms q.2.2.1))

private def selected_keys {A : Type} {k : Nat} (ms : Fin k → Shape A) (q : Query k)
    (b : Key × Key) :=
  shade b.1 (ms q.1) = q.2.1 ∧ shade b.2 (ms q.2.2.1) = q.2.2.2

private def query_result {A : Type} {k : Nat} (ms : Fin k → Shape A) (L : Allowed k) (q : Query k) :=
  ∃ s, fits_shape ms L s ∧ color s (ms q.1) = q.2.1 ∧ color s (ms q.2.2.1) = q.2.2.2

private theorem query_iff {A : Type} [Fintype A] [DecidableEq A] {k : Nat}
    (ms : Fin k → Shape A) (L : Allowed k) (q : Query k) :
    query_result ms L q ↔ (∃ s, fits_shape ms L s) ∧
      ∃ b, selected_keys ms q b ∧ pin_safe ms L (query_pins ms q b) := by
  constructor
  · rintro ⟨s,hs,hA,hB⟩
    obtain ⟨u,hu,cu⟩ := select_key s (ms q.1)
    obtain ⟨v,hv,cv⟩ := select_key s (ms q.2.2.1)
    have he : ∀ x ∈ query_pins ms q (u,v), holds s x :=
      fun x hx => (List.mem_append.mp hx).elim (hu x) (hv x)
    exact ⟨⟨s,hs⟩,(u,v),⟨cu.trans hA,cv.trans hB⟩,((fits_pins ms L _).mp ⟨s,hs,he⟩).2.2⟩
  · rintro ⟨⟨s,hs⟩,b,⟨ha,hb⟩,hc⟩
    obtain ⟨h0,h1,_⟩ := (fits_pins ms L []).mp ⟨s,hs,by simp⟩
    obtain ⟨u,hu,he⟩ := (fits_pins ms L _).mpr ⟨h0,h1,hc⟩
    exact ⟨u,hu,(shade_of_holds u (ms q.1) b.1
      (fun x hx => he x (List.mem_append_left _ hx))).symm.trans ha,
      (shade_of_holds u (ms q.2.2.1) b.2 (fun x hx => he x (List.mem_append_right _ hx))).symm.trans hb⟩

private theorem pair_terms_len {A B : Type} (l r : List A) (f : A → A → B) :
    (l.flatMap (fun a => r.map (f a))).length = l.length*r.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]

private theorem query_build {A : Type} [Fintype A] [DecidableEq A] {k D : Nat}
    {ms : Fin k → Shape A} {gs : List Gate} {t : Lit A × Lit A → Nat} {main : Nat}
    (hp : Program (width k) gs D) (ht : reach_table ms gs t) (hm : main < width k+gs.length)
    (hMain : ∀ L : Allowed k, get gs (input L) main = true ↔ ∃ s, fits_shape ms L s) :
    ∃ (hs : List Gate) (tap : Query k → Nat), ext gs hs ∧ hs.length ≤ gs.length+2457*k^2 ∧
      Program (width k) hs (D+9) ∧ main < width k+hs.length ∧ (∀ q, tap q < width k+hs.length) ∧
      (∀ L : Allowed k, get hs (input L) main = true ↔ ∃ s, fits_shape ms L s) ∧
      ∀ (L : Allowed k) (q : Query k), get hs (input L) (tap q) = true ↔ query_result ms L q := by
  let h (x y : Lit A) := Expr.wire (t (x,opp y))
  let terms (q : Query k) (b : Key × Key) :=
    (query_pins ms q b).flatMap (fun x => (query_pins ms q b).map (h x))
  let checks (q : Query k) (b : Key × Key) :=
    reduce true (true_wire k) 4 (terms q b)
  let good (q : Query k) := stat (selected_keys ms q)
  let choice (q : Query k) := reduce false (false_wire k) 4 (listing (good q) (checks q))
  let F (q : Query k) := Expr.bin true (.wire main) (choice q)
  have et (q : Query k) (b : Key × Key) : (terms q b).length ≤ 16 := by
    have hp : (query_pins ms q b).length ≤ 4 := by
      have h1 := pins_length (config b.1 (ms q.1))
      have h2 := pins_length (config b.2 (ms q.2.2.1))
      rw [query_pins,List.length_append]
      omega
    unfold terms
    rw [pair_terms_len]
    exact (Nat.mul_le_mul hp hp)
  have em (q : Query k) (b : Key × Key) (a : Expr) (ha : a ∈ terms q b) :
      ∃ x ∈ query_pins ms q b, ∃ y ∈ query_pins ms q b, h x y = a := by
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,hy,he'⟩ := List.mem_map.mp he
    exact ⟨x,hx,y,hy,he'⟩
  have cn (q : Query k) (b : Key × Key) : nodes (checks q b) ≤ 16 := by
    have hn := reduce_nodes true (true_wire k) 4 (terms q b)
    have hs := sum_nodes_bound (terms q b) 0 (by
      intro a ha; obtain ⟨x,_,y,_,rfl⟩ := em q b a ha; exact le_rfl)
    simp only [zero_mul] at hs
    have ht := et q b
    change nodes (checks q b) ≤ _
    change nodes (checks q b) ≤ _ at hn
    omega
  have ch (q : Query k) (b : Key × Key) : height (checks q b) ≤ 4 := by
    simpa using reduce_height true (true_wire k) 4 0 (terms q b) (by
      intro a ha; obtain ⟨x,_,y,_,rfl⟩ := em q b a ha; exact le_rfl)
  have gc (q : Query k) : (good q).card ≤ 16 := by
    have he := Finset.card_le_card (Finset.subset_univ (good q))
    simpa [Key,Fintype.card_prod] using he
  have hSize (q : Query k) : nodes (F q) ≤ 273 := by
    have hN := reduce_listing_nodes (good q) (checks q) false (false_wire k) 4 16
      (fun b _ => cn q b)
    have hh := (Nat.mul_le_mul_left 17 (gc q))
    change nodes (choice q) ≤ 17*(good q).card at hN
    simp only [F,nodes]
    omega
  have in0 : false_wire k < width k+gs.length := by unfold false_wire width; omega
  have in1 : true_wire k < width k+gs.length := by unfold true_wire width; omega
  have hF (q : Query k) : live (width k) gs D (F q) ∧ height (F q) ≤ 9 := by
    have hM : live (width k) gs D (.wire main) := live_wire hp hm
    have hC (b : Key × Key) : live (width k) gs D (checks q b) :=
      reduce_live true _ _ _ _ _ _ in1 (depth_le hp in1) (fun a ha => by
        obtain ⟨x,_,y,_,rfl⟩ := em q b a ha
        exact live_wire hp (ht.1 (x,opp y)))
    have hO : live (width k) gs D (choice q) :=
      reduce_live false _ _ _ _ _ _ in0 (depth_le hp in0) (fun a ha => by
        obtain ⟨b,_,rfl⟩ := mem_listing.mp ha
        exact hC b)
    have hH : height (choice q) ≤ 4+4 := reduce_height false _ _ 4 _ (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_listing.mp ha
      exact ch q b)
    exact ⟨fun a ha => (List.mem_append.mp ha).elim (hM a) (hO a),by simp only [F,height]; omega⟩
  obtain ⟨hs,tap,he,hl,hD,hOut⟩ := batch_expr (width k) D 9 gs hp F
    (Finset.univ : Finset (Query k)) (fun q _ => hF q)
  have hC : (∑ q : Query k, nodes (F q)) ≤ 2457*k^2 := by
    refine (Finset.sum_le_sum (g := fun _ => 273) (fun q _ => hSize q)).trans_eq ?_
    simp [Query,Fintype.card_prod]
    ring
  refine ⟨hs,tap,he,hl.trans (Nat.add_le_add_left hC _),hD,ext_bound he hm,
    fun q => (hOut q (Finset.mem_univ _)).1,fun L => by rw [ext_val he _ (input_length L) hm,hMain L],?_⟩
  intro L q
  rw [(hOut q (Finset.mem_univ _)).2 _ (input_length L)]
  have htrue := input_true L gs
  have hfalse : get gs (input L) (false_wire k) = false := by
    rw [input_old L gs (by unfold false_wire width; omega),input_false_empty]
  have check (b : Key × Key) :
      ev (get gs (input L)) (checks q b) = true ↔ pin_safe ms L (query_pins ms q b) := by
    change ev _ (reduce true (true_wire k) 4 (terms q b)) = true ↔ _
    rw [reduce_val _ _ _ _ _ htrue (et q b)]
    simp only [ite_true,List.all_eq_true,pin_safe]
    constructor
    · intro hs x hx y hy
      have he : h x y ∈ terms q b :=
        List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
      exact (ht.2 L (x,opp y)).mp (hs _ he)
    · intro hs a ha
      obtain ⟨x,hx,y,hy,rfl⟩ := em q b a ha
      exact (ht.2 L (x,opp y)).mpr (hs x hx y hy)
  have hO : ev (get gs (input L)) (choice q) = true ↔
      ∃ b, selected_keys ms q b ∧ pin_safe ms L (query_pins ms q b) := by
    change ev _ (reduce false (false_wire k) 4 (listing (good q) (checks q))) = true ↔ _
    rw [or_list _ _ _ _ _ hfalse (gc q)]
    simp only [good,mem_stat,check]
  simp only [F,ev,op,ite_true,Bool.and_eq_true,hMain L,hO]
  exact (query_iff ms L q).symm

private def logR (r : Nat) := Nat.log2 (r+2)+1

private theorem shapes_circuit {A : Type} [Fintype A] [DecidableEq A] {k : Nat} (ms : Fin k → Shape A) :
    let r := Fintype.card A
    ∃ (C : Circuit) (u : Query k → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (width k) C ∧
      C.output < width k+C.size ∧ (∀ q, u q < width k+C.size) ∧
      C.size ≤ 4096*((k+1)^2+(r+1)^3*logR r) ∧
      (∀ a ∈ C.depths (width k), a ≤ 4096*(Nat.log2 (k+2)+1+(logR r)^2)) ∧
      ∀ L : Allowed k,
        ((C.wires (input L)).getD C.output false = true ↔ ∃ s, fits_shape ms L s) ∧
        ∀ q, (C.wires (input L)).getD (u q) false = true ↔ query_result ms L q := by
  intro r
  let L := logR r
  let H := L+1
  let D := init_depth k+H*(H+1)
  have hL : 1 ≤ L := by dsimp [L,logR]; omega
  have hLC : Fintype.card (Lit A) = r*2 := by simp [Lit,r,Fintype.card_prod]
  have hH : Fintype.card (Lit A) ≤ 2^H := by
    have hh : r+2 < 2^L := below_log_pow (r+2) (by omega)
    rw [hLC,show H = L+1 from rfl,pow_succ]
    omega
  obtain ⟨g,mat,eg,ng,pg,hg⟩ := matrix_iter ms H hH H
  have hTable : reach_table ms g mat := ⟨hg.1,fun L v =>
    (hg.2 L v).trans (not_congr (power_reach _ _ hH v.1 v.2))⟩
  obtain ⟨f,out,ef,nf,pf,hout,hF⟩ := build_feas pg hTable hH
  obtain ⟨g',tap,_,ng',pg',hb,ht,hval,hq⟩ := query_build pf (table_ext ef hTable) hout hF
  let V := (r+1)^3*L
  have hH' : H ≤ 2*L := by dsimp [H]; omega
  have hr' : r^3 ≤ (r+1)^3 := Nat.pow_le_pow_left (by omega) _
  have hMat : 16*H*r^3 ≤ 32*V := by
    calc
      _ ≤ (16*(2*L))*((r+1)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hH') hr'
      _ = _ := by dsimp [V]; ring
  have hrV : r ≤ V := by
    have hp : 1 ≤ (r+1)^2 := Nat.pow_pos (by omega : 0 < r+1)
    calc
      r ≤ (r+1)*1 := by omega
      _ ≤ (r+1)*(r+1)^2 := Nat.mul_le_mul_left _ hp
      _ = (r+1)^3*1 := by ring
      _ ≤ V := Nat.mul_le_mul_left _ hL
  have hSum : g'.length ≤ 12*k+1+2457*k^2+4*r+16*H*r^3 := by
    rw [hLC] at ng nf
    nlinarith
  have hPoly : 12*k+1+2457*k^2 ≤ 4096*(k+1)^2 := by nlinarith
  have hSize : g'.length ≤ 4096*((k+1)^2+(r+1)^3*L) := by
    change g'.length ≤ 4096*((k+1)^2+V)
    rw [Nat.mul_add]
    omega
  have hL2 : L ≤ L^2 := by simpa only [pow_two,mul_one] using Nat.mul_le_mul_left L hL
  have hDepth : D+(init_depth k+H+2)+9 ≤ 4096*(Nat.log2 (k+2)+1+L^2) := by
    change (Nat.log2 (k+2)+4+(L+1)*(L+1+1))+(Nat.log2 (k+2)+4+(L+1)+2)+9 ≤ _
    nlinarith
  refine ⟨⟨g',out⟩,tap,pg'.mono,pg'.back,hb,ht,hSize,?_,fun L => ⟨hval L,hq L⟩⟩
  exact fun a ha => (pg'.depth a ha).trans hDepth

private noncomputable def used {d k : Nat} (p : Fin k → Point d) :=
  stat (fun j : Fin d => ∃ i, p i j ≠ 0)

private theorem shape_sites {d k : Nat} (p : Fin k → Point d)
    (hp : ∀ i, (stat (fun j : Fin d => p i j ≠ 0)).card ≤ 2) :
    ∃ (ms : Fin k → Shape (↥(used p))), ∀ (s : Fin d → Bool) (i : Fin k),
      color (s ∘ Subtype.val) (ms i) = affine (fun j => sign (s j)) (p i) := by
  classical
  have hex (i : Fin k) : ∃ m : Shape (↥(used p)), ∀ s : Fin d → Bool,
      color (s ∘ Subtype.val) m = affine (fun j => sign (s j)) (p i) := by
    let S := stat (fun j : Fin d => p i j ≠ 0)
    have hS : S.card ≤ 2 := hp i
    have hmem (j : Fin d) : j ∈ S ↔ p i j ≠ 0 := mem_stat
    have hU (j : Fin d) (hj : j ∈ S) : j ∈ used p := mem_stat.mpr ⟨i,(hmem j).mp hj⟩
    have hs (s : Fin d → Bool) : affine (fun j => sign (s j)) (p i) =
        ∑ j ∈ S, sign (s j)*p i j := by
      symm
      unfold affine
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have h0 : p i j = 0 := by by_contra hn; exact hj ((hmem j).mpr hn)
      rw [h0,mul_zero]
    by_cases h0 : S.card = 0
    · refine ⟨Shape.zero,fun s => ?_⟩
      rw [hs,Finset.card_eq_zero.mp h0]
      rfl
    by_cases h1 : S.card = 1
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
      have hJ : j ∈ S := by rw [hj]; simp
      refine ⟨Shape.one ⟨j,hU j hJ⟩ (p i j),fun s => ?_⟩
      rw [hs,hj,Finset.sum_singleton]
      rfl
    · obtain ⟨j,l,hjl,he⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
      have hj : j ∈ S := by rw [he]; simp
      have hl : l ∈ S := by rw [he]; simp
      refine ⟨Shape.two ⟨j,hU j hj⟩ ⟨l,hU l hl⟩ (p i j) (p i l),fun s => ?_⟩
      rw [hs,he,Finset.sum_pair hjl]
      rfl
  choose ms hm using hex
  exact ⟨ms,fun s i => hm i s⟩

private def fits_cube {d k : Nat} (p : Fin k → Point d) (L : Allowed k) (c : Point d → Digit) :=
  c (fun _ => 0) = 0 ∧ cube_proper c ∧ ∀ i, L i (c (p i)) = true

private theorem transfer {d k : Nat} (p : Fin k → Point d) (ms : Fin k → Shape (↥(used p)))
    (hm : ∀ (s : Fin d → Bool) (i : Fin k),
      color (s ∘ Subtype.val) (ms i) = affine (fun j => sign (s j)) (p i))
    (L : Allowed k) (Q : (Fin k → Digit) → Prop) :
    (∃ c, fits_cube p L c ∧ Q (fun i => c (p i))) ↔
      ∃ s, fits_shape ms L s ∧ Q (fun i => color s (ms i)) := by
  constructor
  · rintro ⟨c,⟨h0,hc,hl⟩,hq⟩
    obtain ⟨s,rfl⟩ := affine_cube _ hc h0
    have he : (fun i => color (s ∘ Subtype.val) (ms i)) =
        (fun i => affine (fun j => sign (s j)) (p i)) := funext (hm s)
    refine ⟨s ∘ Subtype.val,(fun i => ?_),he.symm ▸ hq⟩
    rw [hm s i]
    exact hl i
  · rintro ⟨s,hs,hq⟩
    let t : Fin d → Bool := Function.extend Subtype.val s (fun _ => false)
    have ht : (t ∘ Subtype.val) = s := by
      funext a
      change t a.val = s a
      exact Subtype.val_injective.extend_apply s (fun _ => false) a
    let c := affine (fun j => sign (t j))
    have he : (fun i => c (p i)) = (fun i => color s (ms i)) := by
      funext i
      rw [← ht,hm t i]
    obtain ⟨hP,h0⟩ := affine_proper t
    refine ⟨c,⟨h0,hP,fun i => ?_⟩,he.symm ▸ hq⟩
    have hi := congrFun he i
    rw [hi]
    exact hs i

private theorem digit_next : ∀ x : Fin 3,
    @HAdd.hAdd Digit Digit Digit inferInstance x (1 : Digit) =
      @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) inferInstance x (1 : Fin 3) := by
  intro x
  fin_cases x <;> rfl

private theorem fits_bridge {d k : Nat} (p : Fin k → Fin d → Fin 3) (L : Fin k → Fin 3 → Bool)
    (c : (Fin d → Fin 3) → Fin 3) (de : DecidableEq (Fin d)) :
    fits_cube p L c ↔ c (fun _ => (0 : Fin 3)) = (0 : Fin 3) ∧
      (∀ x j, c x ≠ c (@Function.update (Fin d) (fun _ => Fin 3) de x j (x j+1))) ∧
      ∀ i, L i (c (p i)) = true := by
  have he : de = instDecidableEqFin d := Subsingleton.elim _ _
  subst de
  have step_eq (x : Fin d → Fin 3) (j : Fin d) :
      @Function.update (Fin d) (fun _ => Digit) (instDecidableEqFin d) x j
        (@HAdd.hAdd Digit Digit Digit inferInstance (x j) (1 : Digit)) =
      @Function.update (Fin d) (fun _ => Fin 3) (instDecidableEqFin d) x j (x j+1) :=
    congrArg (fun a : Digit => @Function.update (Fin d) (fun _ => Digit) (instDecidableEqFin d) x j a)
      (digit_next (x j))
  constructor
  · rintro ⟨h0,hc,hL⟩
    exact ⟨h0,fun x j h => hc x j (h.trans (congrArg c (step_eq x j).symm)),hL⟩
  · rintro ⟨h0,hc,hL⟩
    exact ⟨h0,fun x j h => hc x j (h.trans (congrArg c (step_eq x j))),hL⟩

end PEqualNP.Outside.L_lib_1688_aux

theorem PEqualNP.Outside.L_lib_1688 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (d k : Nat) (p : Fin k → Fin d → Fin 3),
  (∀ i, (Finset.univ.filter (fun j => p i j ≠ 0)).card ≤ 2) →
  let r := (Finset.univ.filter (fun j => ∃ i, p i j ≠ 0)).card
  let logR := Nat.log2 (r+2) + 1
  let width := 3*k+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Fin 3 → Fin k → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack width C ∧
    C.output < width+C.size ∧ (∀ i a j b, tap i a j b < width+C.size) ∧
    C.size ≤ K*((k+1)^2+(r+1)^3*logR) ∧
    (∀ h ∈ C.depths width, h ≤ K*(Nat.log2 (k+2)+1+logR^2)) ∧
    ∀ L : Fin k → Fin 3 → Bool,
      let ws := C.wires ((List.finRange k).flatMap (fun i => List.ofFn (L i)) ++ [false,true])
      let fits := fun (c : (Fin d → Fin 3) → Fin 3) =>
        c (fun _ => 0) = 0 ∧ (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
          ∀ i, L i (c (p i)) = true
      (ws.getD C.output false = true ↔ ∃ c, fits c) ∧
      ∀ i a j b, ws.getD (tap i a j b) false = true ↔
        ∃ c, fits c ∧ c (p i) = a ∧ c (p j) = b := by
  refine ⟨4096,?_⟩
  intro d k p hp r logR width
  obtain ⟨ms,hm⟩ := L_lib_1688_aux.shape_sites p hp
  obtain ⟨C,u,hP,hB,hOutput,hTap,hSize,hD,hC⟩ := L_lib_1688_aux.shapes_circuit ms
  have hr : Fintype.card (↥(L_lib_1688_aux.used p)) = r := Fintype.card_coe _
  rw [hr] at hSize hD
  refine ⟨C,fun i a j b => u (i,a,j,b),hP,hB,hOutput,fun i a j b => hTap (i,a,j,b),hSize,hD,?_⟩
  intro L ws fits
  obtain ⟨main,each⟩ := hC L
  have hc (c : (Fin d → Fin 3) → Fin 3) : L_lib_1688_aux.fits_cube p L c ↔ fits c := by
    exact L_lib_1688_aux.fits_bridge p L c (fun _ _ => Classical.propDecidable _)
  constructor
  · refine main.trans ?_
    have he := (L_lib_1688_aux.transfer p ms hm L (fun _ => True)).symm
    simp only [and_true] at he
    exact he.trans (exists_congr hc)
  · intro i a j b
    change ((C.wires (L_lib_1688_aux.input L)).getD (u (i,a,j,b)) false = true) ↔ _
    have hq := (L_lib_1688_aux.transfer p ms hm L (fun f => f i = a ∧ f j = b)).symm
    exact (each (i,a,j,b)).trans (hq.trans (exists_congr fun c => and_congr (hc c) Iff.rfl))
