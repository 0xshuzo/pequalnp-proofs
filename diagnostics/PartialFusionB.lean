import PEqualNP.MetaComplexity.Helpers.ReadersExport


namespace BypassPeel
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Readers
abbrev Cube (n : Nat) := Fin n → Bool
def extend {n : Nat} (x : Cube n) (b : Nat → Bool) : (t : Nat) → Cube (n+t)
  | 0 => x
  | t+1 => Fin.snoc (extend x b t) (b t)

theorem extEq {n : Nat} (x : Cube n) (b c : Nat → Bool) (t : Nat)
    (h : ∀ j, j < t → b j = c j) : extend x b t = extend x c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [extend,ih (fun j hj => h j (by omega)),h t (by omega)]

def off (_ : Nat) := false
def on (j k : Nat) := decide (k=j)

theorem snocUpdate {n : Nat} (x : Cube n) (a b : Bool) :
    Function.update (Fin.snoc x a : Cube (n+1)) (Fin.last n) b = (Fin.snoc x b : Cube (n+1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Function.update_of_ne,Fin.castSucc_ne_last]

theorem lastPay {n : Nat} (f : Cube (n+1) → Bool) (s : Nat)
    (edge : ∃ x, f (Fin.snoc x true) ≠ f (Fin.snoc x false))
    (both : ∀ b : Bool, ∃ x y, f (Fin.snoc x b) ≠ f (Fin.snoc y b))
    (hs : HasCircuitSize (n+1) f s) :
    ∃ j, j+1 ≤ s ∧ HasCircuitSize n (fun x => f (Fin.snoc x false)) j := by
  obtain ⟨x,hx⟩ := edge
  have hd : Dep f (Fin.last n) := by
    refine ⟨Fin.snoc x false,?_⟩
    simpa only [Fin.snoc_last,Bool.not_false,snocUpdate] using hx
  have nc (b : Bool) : ∃ x y : Cube (n+1),
      f (Function.update x (Fin.last n) b) ≠ f (Function.update y (Fin.last n) b) := by
    obtain ⟨v,w,h⟩ := both b
    refine ⟨Fin.snoc v b,Fin.snoc w b,?_⟩
    simpa only [snocUpdate] using h
  obtain ⟨gs,o,L,hsize⟩ := exists_least _ f s (dep_nc hd) hs
  obtain ⟨q,hq⟩ := L.dep_read _ hd nc
  have pos := reads_len hq
  cases s with
  | zero => omega
  | succ j => exact ⟨j,by omega,gate_elim n f false j hd (both false) hs⟩

theorem peel {n : Nat} (t : Nat) (f : Cube (n+t) → Bool) (s : Nat)
    (hs : HasCircuitSize (n+t) f s)
    (base : ∃ x y, f (extend x off t) ≠ f (extend y off t))
    (w : ∀ i, i < t → (∃ x, f (extend x (on i) t) ≠ f (extend x off t)) ∧
      (∃ x y, f (extend x (on i) t) ≠ f (extend y (on i) t))) :
    ∃ j, j+t ≤ s ∧ HasCircuitSize n (fun x => f (extend x off t)) j := by
  induction t generalizing s with
  | zero => exact ⟨s,by omega,hs⟩
  | succ t ih =>
    have top (x : Cube n) : extend x (on t) (t+1) = Fin.snoc (extend x off t) true := by
      have hh : extend x (on t) t = extend x off t := extEq _ _ _ _ (by
        intro k hk; simp [on,off,show k ≠ t by omega])
      simp [extend,hh,on]
    have lower (x : Cube n) (i : Nat) (hi : i < t) :
        extend x (on i) (t+1) = Fin.snoc (extend x (on i) t) false := by
      simp [extend,on,show t ≠ i by omega]
    obtain ⟨⟨x,edge⟩,⟨y,z,diff⟩⟩ := w t (by omega)
    rw [top] at edge
    rw [top,top] at diff
    obtain ⟨a,b,hb⟩ := base
    obtain ⟨s',hs',hc⟩ := lastPay f s ⟨extend x off t,edge⟩ (by
      intro v; cases v with
      | false => exact ⟨extend a off t,extend b off t,hb⟩
      | true => exact ⟨extend y off t,extend z off t,diff⟩) hs
    obtain ⟨j,hj,hc'⟩ := ih (fun x => f (Fin.snoc x false)) s' hc ⟨a,b,hb⟩ (by
      intro i hi
      obtain ⟨⟨u,hu⟩,⟨v,v',hv⟩⟩ := w i (by omega)
      rw [lower u i hi] at hu
      rw [lower v i hi,lower v' i hi] at hv
      exact ⟨⟨u,hu⟩,⟨v,v',hv⟩⟩)
    exact ⟨j,by omega,hc'⟩
end BypassPeel

namespace DecoderPeel
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Readers
abbrev V := Fin 63
abbrev F := (V → Bool) → Bool
def single (r : V) (i : V) : Bool := decide (i = r)
def dyad (p r : V) (i : V) : Bool := decide (i = p ∨ i = r)
theorem samples (p q r : V) (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) :
    set2 (single r) p false q false = single r ∧
    set2 (single r) p true q false = dyad p r ∧
    set2 (single r) p false q true = dyad q r := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> by_cases hp : i = p
  all_goals first
    | subst i; simp [set2,single,dyad,pq,pq.symm,rp.symm,rq.symm,Function.update_of_ne]
    | by_cases hq : i=q
      · subst i; simp [set2,single,dyad,pq,pq.symm,rp.symm,rq.symm,Function.update_of_ne]
      · simp [set2,single,dyad,hp,hq,Function.update_of_ne]
def Rich (B : V → V → Bool) := ∀ (T : Finset V) (p q : V), 34 ≤ T.card →
    (∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r = true) ∧
    (p ≠ q → ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r ≠ B q r)
structure Matches (B : V → V → Bool) (T : Finset V) (f : F) : Prop where
  active : ∀ p, Dep f p → p ∈ T
  one : ∀ p ∈ T, f (single p) = false
  two : ∀ p ∈ T, ∀ r ∈ T, p ≠ r → f (dyad p r) = B p r
theorem fixSingle (p r : V) (hp : r ≠ p) : Function.update (single r) p false = single r ∧
    Function.update (single r) p true = dyad p r := by
  constructor <;> funext i <;> by_cases hi : i = p <;>
    simp [hi,single,dyad,hp.symm,Function.update_of_ne]
theorem dropDyad (p r q : V) (ha : r ≠ p) (hb : q ≠ p) :
    Function.update (dyad r q) p false = dyad r q := by
  funext i; by_cases h : i = p <;> simp [h,dyad,ha.symm,hb.symm,Function.update_of_ne]
theorem depends {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card)
    (p : V) (hp : p ∈ T) : Dep f p := by
  obtain ⟨r,hr,rp,_,hb⟩ := (rich T p p ht).1
  refine ⟨single r,?_⟩
  have e : Bool.not (single r p) = true := by simp [single,rp.symm]
  rw [e,(fixSingle p r rp).2,m.two p hp r hr rp.symm,hb,m.one r hr]
  decide
theorem nonconstant {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card) :
    RestrNC f := by
  intro p dep b
  have hp := m.active p dep
  obtain ⟨q,hq,qp,_,hb⟩ := (rich T p p ht).1
  cases b with
  | false =>
    obtain ⟨r,hr,rq,rp,hbr⟩ := (rich T q p ht).1
    refine ⟨single q,dyad q r,?_⟩
    rw [(fixSingle p q qp).1,dropDyad p q r qp rp,m.one q hq,m.two q hq r hr rq.symm,hbr]
    decide
  | true =>
    have e : Function.update (single p) p true = single p := by
      funext i; by_cases hi : i = p <;> simp_all [single,Function.update_of_ne]
    refine ⟨single p,single q,?_⟩
    rw [e,(fixSingle p q qp).2,m.one p hp,m.two p hp q hq qp.symm,hb]
    decide
theorem nofunnel {B T f} (m : Matches B T f) (rich : Rich B) (ht : 34 ≤ T.card) :
    NoFunnel f := by
  apply noFunnel_of_sep
  intro p q pq dp dq
  have hp := m.active p dp
  have hq := m.active q dq
  obtain ⟨a,ha,ap,aq,hit⟩ := (rich T p q ht).1
  obtain ⟨b,hb,bq,bp,hit2⟩ := (rich T q p ht).1
  obtain ⟨c,hc,cp,cq,ne⟩ := (rich T p q ht).2 pq
  obtain ⟨a0,a1,_⟩ := samples p q a pq ap aq
  obtain ⟨b0,_,b1⟩ := samples p q b pq bp bq
  obtain ⟨_,c1,c2⟩ := samples p q c pq cp cq
  refine ⟨⟨single a,?_⟩,⟨single b,?_⟩,⟨single c,?_⟩⟩
  · rw [a1,a0,m.one a ha,m.two p hp a ha ap.symm,hit]; decide
  · rw [b1,b0,m.one b hb,m.two q hq b hb bq.symm,hit2]; decide
  · rw [c1,c2,m.two p hp c hc cp.symm,m.two q hq c hc cq.symm]; exact ne
theorem shrinks {B T f} (m : Matches B T f) (p : V) :
    Matches B (T.erase p) (fun x => f (Function.update x p false)) := by
  constructor
  · intro i hi
    obtain ⟨x,h⟩ := hi
    change f (Function.update (Function.update x i (!x i)) p false) ≠ f (Function.update x p false) at h
    by_cases e : i = p
    · subst i; simp at h
    · apply Finset.mem_erase.mpr
      refine ⟨e,m.active i ⟨Function.update x p false,?_⟩⟩
      have eq : Function.update (Function.update x p false) i (!(Function.update x p false i)) =
          Function.update (Function.update x i (!x i)) p false := by
        funext u
        by_cases hu : u=i
        · subst u; simp [e,Function.update_of_ne]
        · by_cases hv : u=p
          · subst u; simp [hu,Function.update_of_ne]
          · simp [hu,hv,e,Function.update_of_ne]
      rw [eq]; exact h
  · intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    simpa only [(fixSingle p i ne).1] using m.one i mem
  · intro i hi j hj ne
    obtain ⟨ip,im⟩ := Finset.mem_erase.mp hi
    obtain ⟨jp,jm⟩ := Finset.mem_erase.mp hj
    simpa only [dropDyad p i j ip jp] using m.two i im j jm ne
theorem floor (B : V → V → Bool) (rich : Rich B) (d : Nat) (T : Finset V) (f : F)
    (s : Nat) (ht : T.card = 34 + d) (m : Matches B T f) (hs : HasCircuitSize 63 f s) :
    33 + 2*d ≤ s := by
  induction d generalizing T f s with
  | zero =>
    have h := PermInputs.dep_lower_set 63 f T (depends m rich (by omega)) s hs
    omega
  | succ d ih =>
    have ht' : 34 ≤ T.card := by omega
    obtain ⟨p,hp,_,_,_⟩ := (rich T 0 0 ht').1
    obtain ⟨q,hq,pay⟩ := fanout_step 62 f s ⟨p,depends m rich ht' p hp⟩
      (nonconstant m rich ht') (nofunnel m rich ht') hs
    have step : Drop f q false 2 s := by
      rcases pay with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · obtain ⟨j,hj,hc⟩ := h; exact ⟨j,by omega,hc⟩
      · obtain ⟨j,hj,hc⟩ := h; exact ⟨j,by omega,hc⟩
      · exact h
    obtain ⟨j,js,hj⟩ := step
    have card : (T.erase q).card = 34+d := by rw [Finset.card_erase_of_mem (m.active q hq)]; omega
    have := ih _ _ _ card (shrinks m q) hj
    omega
theorem crossedDecoder (B : V → V → Bool) (rich : Rich B) (f : F) (s : Nat)
    (m : Matches B Finset.univ f) (hs : HasCircuitSize 63 f s) : 91 ≤ s :=
  floor B rich 29 _ _ _ (by decide) m hs
end DecoderPeel


namespace Crossed6
abbrev V := Fin 63
def words : List Nat := [7378697629483820646, 6148914691236517205, 3689348814741910323, 9187483429707480960, 1866207571659332070, 3086420214667356885, 5526845500683406515, 8680820740569200760, 2170205185142300190, 3255307777713450285, 5425512962855750475, 574217714356717560, 7034167000869790110, 5957508786450944685, 3804192357613253835, 9223372034707292160, 1844674408659445350, 3074457346334086485, 5534023221683368755, 35888609278066560, 7357164463916980710, 6136951821477161685, 3696526536597523635, 542551298180413560, 7053166850575572510, 5968064258509712685, 3797859074377993035, 8649154320617965560, 2189205037113041310, 3265863251030528685, 5419179678865503435, 9223231301513871360, 1844758848575497830, 3074504257398560085, 5533995075044684595, 36028247271538560, 7357080681120897510, 6136905275479337685, 3696554464196218035, 542675474527549560, 7053092344767290910, 5968022866394000685, 3797883909647420235, 8649031110623725560, 2189278963109585310, 3265904321028608685, 5419155036866655435, 140737488322560, 7378613186990827110, 6148867778740409685, 3689376962239574835, 9187343787452530560, 1866291357012302310, 3086466762085673685, 5526817572232416435, 8680696560432445560, 2170279693224353310, 3255349171092368685, 5425488126828399435, 574340928111085560, 7034093072617169310, 5957467715199488685, 3804217000364127435]
def word (p : V) : Nat := words.getD p.val 0
def B (p q : V) := (word p).testBit q.val
def support (w : Nat) : Finset V := Finset.univ.filter (fun i => w.testBit i.val)
def combine (p q : V) : V := ⟨min 62 (((p.val+1) ^^^ (q.val+1))-1), by omega⟩
def swap (q : Nat) := (q &&& 21)*2 + (q &&& 42)/2
def bits (q : Nat) := (Finset.univ : Finset (Fin 6)).filter (fun i => q.testBit i.val)
def correct (p : V) : Prop := ∀ q : V, B p q =
  (((bits (p.val+1) ∩ bits (swap (q.val+1))).card % 2) == 1)
def linear (p : V) : Prop := ∀ q : V, p ≠ q → word p ^^^ word q = word (combine p q)
instance (p : V) : Decidable (correct p) := by unfold correct; infer_instance
instance (p : V) : Decidable (linear p) := by unfold linear; infer_instance
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem row0 : correct 0 ∧ linear 0 ∧ (support (word 0)).card = 32 := by decide +kernel
theorem row1 : correct 1 ∧ linear 1 ∧ (support (word 1)).card = 32 := by decide +kernel
theorem row2 : correct 2 ∧ linear 2 ∧ (support (word 2)).card = 32 := by decide +kernel
theorem row3 : correct 3 ∧ linear 3 ∧ (support (word 3)).card = 32 := by decide +kernel
theorem row4 : correct 4 ∧ linear 4 ∧ (support (word 4)).card = 32 := by decide +kernel
theorem row5 : correct 5 ∧ linear 5 ∧ (support (word 5)).card = 32 := by decide +kernel
theorem row6 : correct 6 ∧ linear 6 ∧ (support (word 6)).card = 32 := by decide +kernel
theorem row7 : correct 7 ∧ linear 7 ∧ (support (word 7)).card = 32 := by decide +kernel
theorem row8 : correct 8 ∧ linear 8 ∧ (support (word 8)).card = 32 := by decide +kernel
theorem row9 : correct 9 ∧ linear 9 ∧ (support (word 9)).card = 32 := by decide +kernel
theorem row10 : correct 10 ∧ linear 10 ∧ (support (word 10)).card = 32 := by decide +kernel
theorem row11 : correct 11 ∧ linear 11 ∧ (support (word 11)).card = 32 := by decide +kernel
theorem row12 : correct 12 ∧ linear 12 ∧ (support (word 12)).card = 32 := by decide +kernel
theorem row13 : correct 13 ∧ linear 13 ∧ (support (word 13)).card = 32 := by decide +kernel
theorem row14 : correct 14 ∧ linear 14 ∧ (support (word 14)).card = 32 := by decide +kernel
theorem row15 : correct 15 ∧ linear 15 ∧ (support (word 15)).card = 32 := by decide +kernel
theorem row16 : correct 16 ∧ linear 16 ∧ (support (word 16)).card = 32 := by decide +kernel
theorem row17 : correct 17 ∧ linear 17 ∧ (support (word 17)).card = 32 := by decide +kernel
theorem row18 : correct 18 ∧ linear 18 ∧ (support (word 18)).card = 32 := by decide +kernel
theorem row19 : correct 19 ∧ linear 19 ∧ (support (word 19)).card = 32 := by decide +kernel
theorem row20 : correct 20 ∧ linear 20 ∧ (support (word 20)).card = 32 := by decide +kernel
theorem row21 : correct 21 ∧ linear 21 ∧ (support (word 21)).card = 32 := by decide +kernel
theorem row22 : correct 22 ∧ linear 22 ∧ (support (word 22)).card = 32 := by decide +kernel
theorem row23 : correct 23 ∧ linear 23 ∧ (support (word 23)).card = 32 := by decide +kernel
theorem row24 : correct 24 ∧ linear 24 ∧ (support (word 24)).card = 32 := by decide +kernel
theorem row25 : correct 25 ∧ linear 25 ∧ (support (word 25)).card = 32 := by decide +kernel
theorem row26 : correct 26 ∧ linear 26 ∧ (support (word 26)).card = 32 := by decide +kernel
theorem row27 : correct 27 ∧ linear 27 ∧ (support (word 27)).card = 32 := by decide +kernel
theorem row28 : correct 28 ∧ linear 28 ∧ (support (word 28)).card = 32 := by decide +kernel
theorem row29 : correct 29 ∧ linear 29 ∧ (support (word 29)).card = 32 := by decide +kernel
theorem row30 : correct 30 ∧ linear 30 ∧ (support (word 30)).card = 32 := by decide +kernel
theorem row31 : correct 31 ∧ linear 31 ∧ (support (word 31)).card = 32 := by decide +kernel
theorem row32 : correct 32 ∧ linear 32 ∧ (support (word 32)).card = 32 := by decide +kernel
theorem row33 : correct 33 ∧ linear 33 ∧ (support (word 33)).card = 32 := by decide +kernel
theorem row34 : correct 34 ∧ linear 34 ∧ (support (word 34)).card = 32 := by decide +kernel
theorem row35 : correct 35 ∧ linear 35 ∧ (support (word 35)).card = 32 := by decide +kernel
theorem row36 : correct 36 ∧ linear 36 ∧ (support (word 36)).card = 32 := by decide +kernel
theorem row37 : correct 37 ∧ linear 37 ∧ (support (word 37)).card = 32 := by decide +kernel
theorem row38 : correct 38 ∧ linear 38 ∧ (support (word 38)).card = 32 := by decide +kernel
theorem row39 : correct 39 ∧ linear 39 ∧ (support (word 39)).card = 32 := by decide +kernel
theorem row40 : correct 40 ∧ linear 40 ∧ (support (word 40)).card = 32 := by decide +kernel
theorem row41 : correct 41 ∧ linear 41 ∧ (support (word 41)).card = 32 := by decide +kernel
theorem row42 : correct 42 ∧ linear 42 ∧ (support (word 42)).card = 32 := by decide +kernel
theorem row43 : correct 43 ∧ linear 43 ∧ (support (word 43)).card = 32 := by decide +kernel
theorem row44 : correct 44 ∧ linear 44 ∧ (support (word 44)).card = 32 := by decide +kernel
theorem row45 : correct 45 ∧ linear 45 ∧ (support (word 45)).card = 32 := by decide +kernel
theorem row46 : correct 46 ∧ linear 46 ∧ (support (word 46)).card = 32 := by decide +kernel
theorem row47 : correct 47 ∧ linear 47 ∧ (support (word 47)).card = 32 := by decide +kernel
theorem row48 : correct 48 ∧ linear 48 ∧ (support (word 48)).card = 32 := by decide +kernel
theorem row49 : correct 49 ∧ linear 49 ∧ (support (word 49)).card = 32 := by decide +kernel
theorem row50 : correct 50 ∧ linear 50 ∧ (support (word 50)).card = 32 := by decide +kernel
theorem row51 : correct 51 ∧ linear 51 ∧ (support (word 51)).card = 32 := by decide +kernel
theorem row52 : correct 52 ∧ linear 52 ∧ (support (word 52)).card = 32 := by decide +kernel
theorem row53 : correct 53 ∧ linear 53 ∧ (support (word 53)).card = 32 := by decide +kernel
theorem row54 : correct 54 ∧ linear 54 ∧ (support (word 54)).card = 32 := by decide +kernel
theorem row55 : correct 55 ∧ linear 55 ∧ (support (word 55)).card = 32 := by decide +kernel
theorem row56 : correct 56 ∧ linear 56 ∧ (support (word 56)).card = 32 := by decide +kernel
theorem row57 : correct 57 ∧ linear 57 ∧ (support (word 57)).card = 32 := by decide +kernel
theorem row58 : correct 58 ∧ linear 58 ∧ (support (word 58)).card = 32 := by decide +kernel
theorem row59 : correct 59 ∧ linear 59 ∧ (support (word 59)).card = 32 := by decide +kernel
theorem row60 : correct 60 ∧ linear 60 ∧ (support (word 60)).card = 32 := by decide +kernel
theorem row61 : correct 61 ∧ linear 61 ∧ (support (word 61)).card = 32 := by decide +kernel
theorem row62 : correct 62 ∧ linear 62 ∧ (support (word 62)).card = 32 := by decide +kernel
theorem rows (p : V) : correct p ∧ linear p ∧ (support (word p)).card = 32 := by
  fin_cases p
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
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62

theorem escape (T S : Finset V) (p q : V) (ht : 34 ≤ T.card) (hs : S.card = 32) :
    ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ r ∈ S := by
  classical
  by_contra! bad
  have sub : T ⊆ ({p,q} : Finset V) ∪ Sᶜ := by
    intro r hr
    by_cases hp : r = p
    · simp [hp]
    by_cases hq : r = q
    · simp [hq]
    exact Finset.mem_union_right _ (Finset.mem_compl.mpr (bad r hr hp hq))
  have hc := Finset.card_le_card sub
  have hu := Finset.card_union_le ({p,q} : Finset V) Sᶜ
  have hpair := Finset.card_insert_le p ({q} : Finset V)
  have hc' : Sᶜ.card = 31 := by simp [Finset.card_compl, hs, Fintype.card_fin]
  simp only [Finset.card_singleton] at hpair
  omega

theorem rich (T : Finset V) (p q : V) (ht : 34 ≤ T.card) :
    (∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r = true) ∧
    (p ≠ q → ∃ r ∈ T, r ≠ p ∧ r ≠ q ∧ B p r ≠ B q r) := by
  constructor
  · obtain ⟨r,hr,hp,hq,h⟩ := escape T _ p q ht (rows p).2.2
    exact ⟨r,hr,hp,hq,(Finset.mem_filter.mp h).2⟩
  · intro hne
    obtain ⟨r,hr,hp,hq,h⟩ := escape T _ p q ht (rows (combine p q)).2.2
    have hw : (word (combine p q)).testBit r.val = true := (Finset.mem_filter.mp h).2
    rw [← (rows p).2.1 q hne, Nat.testBit_xor] at hw
    refine ⟨r,hr,hp,hq,?_⟩
    intro eq
    change (word p).testBit r.val = (word q).testBit r.val at eq
    rw [eq] at hw
    have z (a : Bool) : (a ^^ a) = false := by cases a <;> rfl
    rw [z] at hw
    contradiction
end Crossed6

namespace PairedArchitecture
abbrev V := Fin 63
abbrev Name := Fin 64
def lift (p : V) : Name := ⟨p.val+1,by omega⟩
def perm (q : Name) : Name := ⟨min 63 (Crossed6.swap q.val),by omega⟩
def labels (u j : Name) (t : V) : Bool := decide (lift t = u ∨ perm (lift t) = j)
def G (u j : Name) := ((Crossed6.bits u.val ∩ Crossed6.bits j.val).card % 2 == 1)

theorem permFacts : (∀ x : Name, perm (perm x) = x) ∧
    (∀ x : Name, (perm x).val = Crossed6.swap x.val) := by decide +kernel

theorem lift_iff (p q : V) : lift p = lift q ↔ p=q := by
  constructor
  · intro h
    have eq := congrArg Fin.val h
    apply Fin.ext
    change p.val+1=q.val+1 at eq
    omega
  · intro h; rw [h]
theorem perm_iff (p q : Name) : perm p = perm q ↔ p=q := by
  constructor
  · intro h
    simpa only [permFacts.1] using congrArg perm h
  · intro h; rw [h]
theorem pairInputs (p q : V) : labels (lift p) (perm (lift q)) = DecoderPeel.dyad p q := by
  funext i
  simp only [labels,DecoderPeel.dyad,perm_iff,lift_iff]
theorem sameInputs (p : V) : labels (lift p) (perm (lift p)) = DecoderPeel.single p := by
  rw [pairInputs]; funext i; simp [DecoderPeel.single,DecoderPeel.dyad]
theorem diagonal : ∀ p : V, Crossed6.B p p = false := by decide +kernel

theorem cell (p q : V) : G (lift p) (perm (lift q)) = Crossed6.B p q := by
  unfold G
  rw [permFacts.2]
  exact ((Crossed6.rows p).1 q).symm

theorem paidLower (f : (V → Bool) → Bool) (s : Nat)
    (allCells : ∀ u j, f (labels u j) = G u j)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 63 f s) : 154 ≤ 63 + s := by
  have matched : DecoderPeel.Matches Crossed6.B Finset.univ f := by
    constructor
    · intro p _; exact Finset.mem_univ _
    · intro p _
      rw [← sameInputs,allCells,cell,diagonal]
    · intro p _ q _ _
      rw [← pairInputs,allCells,cell]
  have bound := DecoderPeel.crossedDecoder _ Crossed6.rich f s matched h
  omega
end PairedArchitecture
namespace PartialFusion
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open BypassPeel DecoderPeel
abbrev V := Fin 63
def raw (key : Nat → Bool × V) (p q : V) (i : Nat) :=
  if (key i).1 then decide ((key i).2 = p) else decide ((key i).2 = q)

theorem symB : ∀ p q : V, Crossed6.B p q = Crossed6.B q p := by decide +kernel

theorem zeroRow (T : Finset V) (hT : 34 ≤ T.card) (p : V) : ∃ q ∈ T, Crossed6.B p q = false := by
  by_contra! h
  have sub : T ⊆ Crossed6.support (Crossed6.word p) := by
    intro q hq
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa using h q hq⟩
  have := Finset.card_le_card sub
  have := (Crossed6.rows p).2.2
  omega

theorem partialPrice (T : Finset V) (t s : Nat) (key : Nat → Bool × V)
    (hT : 34 ≤ T.card) (outside : ∀ i, i<t → (key i).2 ∉ T)
    (uniq : ∀ i, i<t → ∀ k, k<t → key i = key k → i=k)
    (f : Cube (63+t) → Bool) (hs : HasCircuitSize (63+t) f s)
    (cells : ∀ p q : V, ∀ x : Cube 63,
      (∀ v ∈ T, x v = dyad p q v) →
      f (extend x (raw key p q) t) = PairedArchitecture.G (PairedArchitecture.lift p)
        (PairedArchitecture.perm (PairedArchitecture.lift q))) :
    2*T.card + t ≤ s + 35 := by
  have cell (p q : V) (x : Cube 63) (hx : ∀ v ∈ T, x v = dyad p q v) :
      f (extend x (raw key p q) t) = Crossed6.B p q :=
    (cells p q x hx).trans (PairedArchitecture.cell p q)
  have standard (p q : V) (hp : p ∈ T) (hq : q ∈ T) (x : Cube 63)
      (hx : ∀ v ∈ T, x v = dyad p q v) :
      f (extend x off t) = Crossed6.B p q := by
    rw [extEq x off (raw key p q) t (by
      intro j hj
      have np : (key j).2 ≠ p := fun e => outside j hj (e ▸ hp)
      have nq : (key j).2 ≠ q := fun e => outside j hj (e ▸ hq)
      simp [raw,off,np,nq])]
    exact cell p q x hx
  have singleton (p : V) (hp : p ∈ T) : f (extend (single p) off t) = false := by
    exact (standard p p hp hp _ (by intro v hv; simp [single,dyad])).trans
      (PairedArchitecture.diagonal _)
  have mixed (i : Nat) (hi : i<t) (q : V) (hq : q ∈ T) :
      f (extend (single q) (on i) t) = Crossed6.B (key i).2 q := by
    have out := outside i hi
    have diff (v : V) (hv : v ∈ T) : v ≠ (key i).2 := fun e => out (e ▸ hv)
    have dq (j : Nat) (hj : j<t) : (key j).2 ≠ q := fun e => outside j hj (e ▸ hq)
    cases hside : (key i).1 with
    | true =>
      rw [extEq (single q) (on i) (raw key (key i).2 q) t (by
        intro j hj
        by_cases eq : j=i
        · subst j; simp [on,raw,hside]
        · cases h : (key j).1 with
          | false => simp [on,raw,h,eq,dq j hj]
          | true =>
            have ne : (key j).2 ≠ (key i).2 := fun y => eq (uniq j hj i hi (Prod.ext (h.trans hside.symm) y))
            simp [on,raw,h,eq,ne])]
      exact cell _ _ _ (by intro v hv; simp [dyad,single,diff v hv])
    | false =>
      rw [extEq (single q) (on i) (raw key q (key i).2) t (by
        intro j hj
        by_cases eq : j=i
        · subst j; simp [on,raw,hside]
        · cases h : (key j).1 with
          | true => simp [on,raw,h,eq,dq j hj]
          | false =>
            have ne : (key j).2 ≠ (key i).2 := fun y => eq (uniq j hj i hi (Prod.ext (h.trans hside.symm) y))
            simp [on,raw,h,eq,ne])]
      exact (cell _ _ _ (by intro v hv; simp [dyad,single,diff v hv])).trans (symB _ _)
  obtain ⟨a,ha,_,_,_⟩ := (Crossed6.rich T 0 0 hT).1
  obtain ⟨b,hb,_,_,hit⟩ := (Crossed6.rich T a a hT).1
  obtain ⟨j,paid,net⟩ := peel t f s hs (by
    refine ⟨dyad a b,single b,?_⟩
    rw [standard _ _ ha hb _ (fun _ _ => rfl),singleton _ hb,hit]; decide) (by
    intro i hi
    obtain ⟨u,hu,_,_,bt⟩ := (Crossed6.rich T (key i).2 (key i).2 hT).1
    obtain ⟨v,hv,bf⟩ := zeroRow T hT (key i).2
    refine ⟨⟨single u,?_⟩,⟨single u,single v,?_⟩⟩
    · rw [mixed _ hi _ hu,singleton _ hu,bt]; decide
    · rw [mixed _ hi _ hu,mixed _ hi _ hv,bt,bf]; decide)
  classical
  let π : V → V := fun v => if v ∈ T then v else a
  let g : Cube 63 → Bool := fun x => f (extend (x ∘ π) off t)
  have gh : HasCircuitSize 63 g j := PermInputs.relabel_size π _ j net
  have gm : Matches Crossed6.B T g := by
    constructor
    · intro p hd
      by_contra h
      obtain ⟨x,hx⟩ := hd
      have same : (Function.update x p (!x p)) ∘ π = x ∘ π := by
        funext v
        have mem : π v ∈ T := by by_cases hv : v ∈ T <;> simp [π,hv,ha]
        exact Function.update_of_ne (fun eq => h (eq ▸ mem)) _ _
      exact hx (congrArg (fun y => f (extend y off t)) same)
    · intro p hp
      apply (standard p p hp hp _ ?_).trans (PairedArchitecture.diagonal _)
      intro v hv; simp [π,Function.comp_def,hv,single,dyad]
    · intro p hp q hq ne
      apply standard p q hp hq
      intro v hv; simp [π,Function.comp_def,hv]
  have := floor _ Crossed6.rich (T.card-34) T g j (by omega) gm gh
  omega

theorem budget (T : Finset V) (t s : Nat) (hT : 54 ≤ T.card)
    (slots : t = 2*(63-T.card)) (price : 2*T.card + t ≤ s+35) : 145 ≤ T.card+s := by
  have cap := Finset.card_le_univ T
  simp only [Fintype.card_fin] at cap
  omega
end PartialFusion
