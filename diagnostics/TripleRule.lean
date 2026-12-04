import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_181.BinaryCover
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Assignment (V : Type) := V → Bool
def mix (a b c : Assignment V) : Assignment V := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment V) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment V) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment V) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment V) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (V)) (a b c : Assignment V)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all


theorem closed (C : LinClause V) (x y z : Assignment V)
    (hx : ¬LinClauseSat x C) (hy : ¬LinClauseSat y C) (hz : ¬LinClauseSat z C) :
    ¬LinClauseSat (mix x y z) C := by
  simp only [LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q x y z (hx q hq) (hy q hq) (hz q hq)

theorem cancelMix (x y z : Assignment V) : mix x y (mix x y z) = z := by
  funext i
  simp only [mix]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem flip (a : Assignment V) (f : Finset V) (b : Bool) :
    LinEqSat a (f,!b) ↔ ¬LinEqSat a (f,b) := by
  simp only [eqsat_iff]
  generalize parity f a = p
  cases b <;> cases p <;> decide

theorem oneTrue (f : Finset V) (b : Bool) (x v u : Assignment V)
    (hx : ¬LinEqSat x (f,b)) (hv : LinEqSat v (f,b)) (hu : ¬ LinEqSat u (f,b)) :
    LinEqSat (mix x v u) (f,b) := by
  simp only [eqsat_iff] at *
  change parity f (mix x v u) = b
  rw [mix_parity]
  change parity f x ≠ b at hx
  change parity f v = b at hv
  change parity f u ≠ b at hu
  have law (s t u b : Bool) : s ≠ b → t = b → u ≠ b → ((s ^^ t) ^^ u) = b := by
    cases s <;> cases t <;> cases u <;> cases b <;> decide
  exact law _ _ _ _ hx hv hu

def Implies (A R : LinClause V) := ∀ x : Assignment V, LinClauseSat x A → LinClauseSat x R

theorem split {A B R : LinClause V}
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R)
    (na : ¬ Implies A R) (nb : ¬ Implies B R) :
    ∃ (f : Finset V) (b : Bool), (f,b) ∈ A ∧ (f,b) ∉ R ∧ (f,!b) ∉ R ∧
      Implies A (insert (f,b) R) ∧ Implies B (insert (f,!b) R) := by
  classical
  unfold Implies at na nb
  push Not at na nb
  obtain ⟨v,av,rv⟩ := na
  obtain ⟨u,bu,ru⟩ := nb
  obtain ⟨⟨f,b⟩,mem,hit⟩ := av
  have cold : ¬ LinEqSat u (f,b) := fun hu => ru (ent u ⟨_,mem,hu⟩ bu)
  have cut : ∀ x : Assignment V, ¬LinClauseSat x R →
      LinClauseSat x A → LinEqSat x (f,b) := by
    intro x rx ax
    by_contra miss
    let z := mix x v u
    have rz : ¬LinClauseSat z R := closed R x v u rx rv ru
    have bz : ¬LinClauseSat z B := fun bz => rz (ent z ⟨_,mem,oneTrue _ _ x v u miss hit cold⟩ bz)
    have bx : ¬LinClauseSat x B := fun bx => rx (ent x ax bx)
    have bv : ¬LinClauseSat v B := fun bv => rv (ent v ⟨_,mem,hit⟩ bv)
    have bu' := closed B x v z bx bv bz
    exact bu' (by simpa [z,cancelMix] using bu)
  refine ⟨f,b,mem,fun m => rv ⟨_,m,hit⟩,fun m => ru ⟨_,m,(flip _ _ _).2 cold⟩,?_,?_⟩
  · intro x ax
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,cut x rx ax⟩
  · intro x bx
    by_cases rx : LinClauseSat x R
    · obtain ⟨l,ml,h⟩ := rx
      exact ⟨l,Finset.mem_insert_of_mem ml,h⟩
    · exact ⟨_,Finset.mem_insert_self _ _,(flip _ _ _).2 (fun h => rx (ent x ⟨_,mem,h⟩ bx))⟩

theorem three_lines {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B R : LinClause V} (base : IsLinDerivation F xs) (ha : A∈xs) (hb : B∈xs)
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R) :
    ∃ added : List (LinClause V), added.length ≤ 3 ∧ R ∈ added ∧ IsLinDerivation F (added ++ xs) := by
  classical
  by_cases a : Implies A R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base ha a⟩
  by_cases b : Implies B R
  · exact ⟨[R],by change 1 ≤ 3; decide,by simp,.weak base hb b⟩
  obtain ⟨f,p,mem,rp,rn,aw,bw⟩ := split ent a b
  let L := insert (f,p) R
  let H := insert (f,!p) R
  have d1 : IsLinDerivation F (L::xs) := .weak base ha aw
  have d2 : IsLinDerivation F (H::L::xs) := .weak d1 (List.mem_cons_of_mem _ hb) bw
  refine ⟨[R,H,L],by change 3 ≤ 3; decide,by simp,?_⟩
  cases p with
  | false =>
    apply IsLinDerivation.res d2 (C:=L) (D:=H) (by simp) (by simp)
    have hn : (f,true) ∉ R := rn
    exact ⟨f,by simp [L],by simp [H],by simp [L,H,rp,hn]⟩
  | true =>
    apply IsLinDerivation.res d2 (C:=H) (D:=L) (by simp) (by simp)
    have hn : (f,false) ∉ R := rn
    exact ⟨f,by simp [H],by simp [L],by simp [L,H,rp,hn]⟩

/-- An affine cut that separates one premise from a two-premise branch costs
    at most five new physical lines, including both cuts and all weakenings. -/
theorem five_lines {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B C R : LinClause V} (base : IsLinDerivation F xs)
    (ha : A ∈ xs) (hb : B ∈ xs) (hc : C ∈ xs)
    (f : Finset V) (p : Bool) (rp : (f,p) ∉ R) (rn : (f,!p) ∉ R)
    (one : Implies A (insert (f,p) R))
    (two : ∀ x, LinClauseSat x B → LinClauseSat x C → LinClauseSat x (insert (f,!p) R)) :
    ∃ added : List (LinClause V), added.length ≤ 5 ∧ R ∈ added ∧ IsLinDerivation F (added ++ xs) := by
  classical
  let L := insert (f,p) R
  let H := insert (f,!p) R
  obtain ⟨mid,lim,hm,dm⟩ := three_lines base hb hc two
  have am : A ∈ mid ++ xs := List.mem_append_right _ ha
  have dm' : IsLinDerivation F (L :: (mid ++ xs)) := .weak dm am one
  have hn : H ∈ L :: (mid ++ xs) := List.mem_cons_of_mem _ (List.mem_append_left _ hm)
  refine ⟨R :: L :: mid,?_,by simp,?_⟩
  · simp only [List.length_cons]
    omega
  · change IsLinDerivation F (R :: L :: (mid ++ xs))
    cases p with
    | false =>
      apply IsLinDerivation.res dm' (C:=L) (D:=H) (by simp) hn
      have nr : (f,true) ∉ R := rn
      exact ⟨f,by simp [L],by simp [H],by simp [L,H,rp,nr]⟩
    | true =>
      apply IsLinDerivation.res dm' (C:=H) (D:=L) hn (by simp)
      have nr : (f,false) ∉ R := rn
      exact ⟨f,by simp [H],by simp [L],by simp [L,H,rp,nr]⟩


abbrev I := Fin 8
private def tri (i j k : I) : I :=
  ⟨((i.val ^^^ j.val) ^^^ k.val) % 8, Nat.mod_lt _ (by decide)⟩

private def val8 (a b c d : Bool) : I → Bool :=
  ![a,b,c,(a ^^ b) ^^ c,d,(a ^^ b) ^^ d,(a ^^ c) ^^ d,(b ^^ c) ^^ d]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem val8_three : ∀ (a b c d : Bool) (i j k : I),
    ((val8 a b c d i ^^ val8 a b c d j) ^^ val8 a b c d k) =
    val8 a b c d (tri i j k) := by decide

private def tab (x y z u : Assignment V) (i : I) : Assignment V :=
  fun v => val8 (x v) (y v) (z v) (u v) i

private theorem tabmix (x y z u : Assignment V) (i j k : I) :
    mix (tab x y z u i) (tab x y z u j) (tab x y z u k) = tab x y z u (tri i j k) := by
  funext v
  exact val8_three _ _ _ _ i j k

private def boxClosed (P : I → Prop) : Prop :=
  ∀ i j k, P i → P j → P k → P (tri i j k)

private theorem box_false (x y z u : Assignment V) (A : LinClause V) :
    boxClosed (fun i => ¬LinClauseSat (tab x y z u i) A) := by
  intro i j k a b c
  rw [← tabmix]
  exact closed A _ _ _ a b c

private theorem colors {A B C : I → Prop} (ca : boxClosed A) (cb : boxClosed B)
    (cc : boxClosed C) (cov : ∀ i, A i ∨ B i ∨ C i)
    (a0 : A 0) (b1 : B 1) (c2 : C 2) (b0 : ¬B 0) (b2 : ¬B 2)
    (c0 : ¬C 0) (c1 : ¬C 1) (a3 : A 3) (a4 : ¬ A 4) : A 5 := by
  by_contra a5
  have a6 : ¬ A 6 := fun v => a5 (ca 0 3 6 a0 a3 v)
  have a7 : ¬ A 7 := fun v => a4 (ca 0 3 7 a0 a3 v)
  have b45 : B 4 → B 5 → False := fun s t => b0 (cb 1 4 5 b1 s t)
  have b47 : B 4 → B 7 → False := fun s t => b2 (cb 1 4 7 b1 s t)
  have b56 : B 5 → B 6 → False := fun s t => b2 (cb 1 5 6 b1 s t)
  have b67 : B 6 → B 7 → False := fun s t => b0 (cb 1 6 7 b1 s t)
  have c46 : C 4 → C 6 → False := fun s t => c0 (cc 2 4 6 c2 s t)
  have c47 : C 4 → C 7 → False := fun s t => c1 (cc 2 4 7 c2 s t)
  have c56 : C 5 → C 6 → False := fun s t => c1 (cc 2 5 6 c2 s t)
  have c57 : C 5 → C 7 → False := fun s t => c0 (cc 2 5 7 c2 s t)
  have h4 := (cov 4).resolve_left a4
  have h5 := (cov 5).resolve_left a5
  have h6 := (cov 6).resolve_left a6
  have h7 := (cov 7).resolve_left a7
  rcases h4 with s4|s4 <;> rcases h5 with s5|s5 <;>
    rcases h6 with s6|s6 <;> rcases h7 with s7|s7 <;> first | contradiction | solve_by_elim

private def joint (A B C R : LinClause V) : Prop :=
  ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x C → LinClauseSat x R

private def privatePt (A B C R : LinClause V) (x : Assignment V) : Prop :=
  ¬LinClauseSat x R ∧ ¬LinClauseSat x A ∧ LinClauseSat x B ∧ LinClauseSat x C

private theorem split3 {A B C R : LinClause V} (ent : joint A B C R)
    {x y z : Assignment V} (hx : privatePt A B C R x)
    (hy : privatePt B A C R y) (hz : privatePt C A B R z)
    (hs : ¬LinClauseSat (mix x y z) A) :
    ∃ (f : Finset V) (p : Bool), (f,p) ∉ R ∧ (f,!p) ∉ R ∧
      Implies A (insert (f,p) R) ∧
      (∀ w, LinClauseSat w B → LinClauseSat w C → LinClauseSat w (insert (f,!p) R)) := by
  classical
  obtain ⟨⟨f,p⟩,mem,saty⟩ := hy.2.2.1
  have coldx : ¬ LinEqSat x (f,p) := fun e => hx.2.1 ⟨_,mem,e⟩
  refine ⟨f,p,fun m => hy.1 ⟨_,m,saty⟩,
    fun m => hx.1 ⟨_,m,(flip _ _ _).2 coldx⟩,?_,?_⟩
  · intro u au
    by_cases ru : LinClauseSat u R
    · obtain ⟨l,m,s⟩ := ru
      exact ⟨l,Finset.mem_insert_of_mem m,s⟩
    · have nr : ∀ i, ¬LinClauseSat (tab x y z u i) R := by
        intro i
        fin_cases i
        · exact hx.1
        · exact hy.1
        · exact hz.1
        · exact closed R _ _ _ hx.1 hy.1 hz.1
        · exact ru
        · exact closed R _ _ _ hx.1 hy.1 ru
        · exact closed R _ _ _ hx.1 hz.1 ru
        · exact closed R _ _ _ hy.1 hz.1 ru
      have cov : ∀ i, (¬LinClauseSat (tab x y z u i) A) ∨
          (¬LinClauseSat (tab x y z u i) B) ∨ (¬LinClauseSat (tab x y z u i) C) := by
        intro i
        by_contra! s
        exact nr i (ent _ s.1 s.2.1 s.2.2)
      have a5 := colors (box_false x y z u A) (box_false x y z u B) (box_false x y z u C)
        cov hx.2.1 hy.2.1 hz.2.1 (fun h => h hx.2.2.1) (fun h => h hz.2.2.2)
        (fun h => h hx.2.2.2) (fun h => h hy.2.2.2) hs (fun h => h au)
      refine ⟨_,Finset.mem_insert_self _ _,?_⟩
      by_contra miss
      exact a5 ⟨_,mem,oneTrue f p x y u coldx saty miss⟩
  · intro w bw cw
    by_cases rw' : LinClauseSat w R
    · obtain ⟨l,m,s⟩ := rw'
      exact ⟨l,Finset.mem_insert_of_mem m,s⟩
    · exact ⟨_,Finset.mem_insert_self _ _,(flip _ _ _).2 (fun h => rw' (ent w ⟨_,mem,h⟩ bw cw))⟩

private theorem mix_swap (x y z : Assignment V) : mix x y z = mix y x z := by
  funext v
  simp only [mix]
  cases x v <;> cases y v <;> rfl
private theorem mix_rot (x y z : Assignment V) : mix x y z = mix z x y := by
  funext v
  simp only [mix]
  cases x v <;> cases y v <;> cases z v <;> rfl

theorem three_premise {F : Set (LinClause V)} {xs : List (LinClause V)}
    {A B C R : LinClause V} (base : IsLinDerivation F xs)
    (ha : A ∈ xs) (hb : B ∈ xs) (hc : C ∈ xs)
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x C → LinClauseSat x R) :
    ∃ add : List (LinClause V), add.length ≤ 5 ∧ R ∈ add ∧ IsLinDerivation F (add ++ xs) := by
  classical
  by_cases bc : ∀ x, LinClauseSat x B → LinClauseSat x C → LinClauseSat x R
  · obtain ⟨l,k,h,d⟩ := three_lines base hb hc bc
    exact ⟨l,by omega,h,d⟩
  by_cases ac : ∀ x, LinClauseSat x A → LinClauseSat x C → LinClauseSat x R
  · obtain ⟨l,k,h,d⟩ := three_lines base ha hc ac
    exact ⟨l,by omega,h,d⟩
  by_cases ab : ∀ x, LinClauseSat x A → LinClauseSat x B → LinClauseSat x R
  · obtain ⟨l,k,h,d⟩ := three_lines base ha hb ab
    exact ⟨l,by omega,h,d⟩
  push Not at bc ac ab
  obtain ⟨x,bx,cx,rx⟩ := bc
  obtain ⟨y,ay,cy,ry⟩ := ac
  obtain ⟨z,az,bz,rz⟩ := ab
  have ax : ¬LinClauseSat x A := fun t => rx (ent x t bx cx)
  have by' : ¬LinClauseSat y B := fun t => ry (ent y ay t cy)
  have cz : ¬LinClauseSat z C := fun t => rz (ent z az bz t)
  have rs := closed R x y z rx ry rz
  by_cases aa : LinClauseSat (mix x y z) A
  · by_cases bb : LinClauseSat (mix x y z) B
    · have zz : ¬LinClauseSat (mix z x y) C := by
        rw [← mix_rot x y z]
        exact fun h => rs (ent _ aa bb h)
      obtain ⟨f,p,m,n,one,two⟩ := split3 (A:=C) (B:=A) (C:=B) (R:=R)
        (fun w c a b => ent w a b c) (x:=z) (y:=x) (z:=y)
        ⟨rz,cz,az,bz⟩ ⟨rx,ax,cx,bx⟩ ⟨ry,by',cy,ay⟩ zz
      exact five_lines base hc ha hb f p m n one two
    · rw [mix_swap x y z] at bb
      obtain ⟨f,p,m,n,one,two⟩ := split3 (A:=B) (B:=A) (C:=C) (R:=R)
        (fun w b a c => ent w a b c) (x:=y) (y:=x) (z:=z)
        ⟨ry,by',ay,cy⟩ ⟨rx,ax,bx,cx⟩ ⟨rz,cz,bz,az⟩ bb
      exact five_lines base hb ha hc f p m n one two
  · obtain ⟨f,p,m,n,one,two⟩ := split3 (A:=A) (B:=B) (C:=C) (R:=R) ent
      (x:=x) (y:=y) (z:=z) ⟨rx,ax,bx,cx⟩ ⟨ry,by',ay,cy⟩ ⟨rz,cz,az,bz⟩ aa
    exact five_lines base ha hb hc f p m n one two

end PEqualNP.Outside.L_pcx_181.BinaryCover
