import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167.MacroTariff
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
theorem sat_res {C D R : Clause V} (r : IsResolvent C D R) (a : V → Bool)
    (hc : ClauseSat a C) (hd : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v,_,_,rfl⟩ := r
  cases hv : a v with
  | false =>
    obtain ⟨l,hl,ev⟩ := hc
    have ne : l ≠ (v,true) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
  | true =>
    obtain ⟨l,hl,ev⟩ := hd
    have ne : l ≠ (v,false) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩


inductive Paid (B : List (Clause V)) : List (Clause V) → Prop where
  | base : Paid B B
  | step {p : List (Clause V)} {c d r : Clause V} (der : Paid B p)
      (cp : c ∈ p) (dp : d ∈ p) (rule : IsResolvent c d r) : Paid B (r::p)

theorem support {B π : List (Clause V)} (der : Paid B π)
    (G : Finset (Clause V)) (mem : ∀ c ∈ G, c ∈ π) :
    ∃ S : Finset (Clause V), (∀ c ∈ S, c ∈ B) ∧
      (∀ a, (∀ c ∈ S, ClauseSat a c) → ∀ c ∈ G, ClauseSat a c) ∧
      S.card + B.length ≤ π.length + G.card := by
  classical
  induction der generalizing G with
  | base => exact ⟨G,mem,fun _ h => h,by omega⟩
  | @step p c d r _ cp dp rule ih =>
    by_cases hr : r ∈ G
    · let H := insert c (insert d (G.erase r))
      have rest : ∀ g ∈ H, g ∈ p := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact cp
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact dp
        exact (List.mem_cons.mp (mem g (Finset.mem_of_mem_erase hg))).resolve_left
          (Finset.mem_erase.mp hg).1
      obtain ⟨S,hs,pre,sz⟩ := ih H rest
      refine ⟨S,hs,?_,?_⟩
      · intro a h g hg
        by_cases eq : g = r
        · subst g
          apply sat_res rule a
          · exact pre a h c (Finset.mem_insert_self _ _)
          · exact pre a h d (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact pre a h g (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨eq,hg⟩)))
      · have hi := Finset.card_insert_le c (insert d (G.erase r))
        have hj := Finset.card_insert_le d (G.erase r)
        have he := Finset.card_erase_add_one hr
        dsimp [H] at sz
        simp only [List.length_cons]
        omega
    · have rest : ∀ g ∈ G, g ∈ p := fun g hg =>
        (List.mem_cons.mp (mem g hg)).resolve_left (fun e => hr (e ▸ hg))
      obtain ⟨S,hs,pre,sz⟩ := ih G rest
      exact ⟨S,hs,pre,by simp only [List.length_cons]; omega⟩


theorem disjoint_lower {I : Type} [Fintype I] {B π : List (Clause V)}
    (G : Finset (Clause V)) (der : Paid B π) (mem : ∀ c ∈ G, c ∈ π)
    (board : I → V → Bool) (bad : ∀ i, ∃ g ∈ G, ¬ClauseSat (board i) g)
    (single : ∀ c ∈ B, ∀ i j, ¬ClauseSat (board i) c → ¬ClauseSat (board j) c → i=j) :
    Fintype.card I + B.length ≤ π.length + G.card := by
  classical
  obtain ⟨S,sub,im,sz⟩ := support der G mem
  have pick : ∀ i : I, ∃ c : ↥S, ¬ClauseSat (board i) c.val := by
    intro i
    by_contra! h
    obtain ⟨g,hg,wrong⟩ := bad i
    exact wrong (im _ (fun c hc => h ⟨c,hc⟩) g hg)
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    apply single (f i).val (sub _ (f i).property) i j (hf i)
    rw [eq]
    exact hf j
  have card : Fintype.card I ≤ S.card := by simpa using Fintype.card_le_of_injective f inj
  omega

abbrev Cell := Fin 5 × Fin 4
abbrev C := Clause Cell
def axioms : List C := [{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},
{((1,0),true),((1,1),true),((1,2),true),((1,3),true)},
{((2,0),true),((2,1),true),((2,2),true),((2,3),true)},
{((3,0),true),((3,1),true),((3,2),true),((3,3),true)},
{((4,0),true),((4,1),true),((4,2),true),((4,3),true)},
{((0,0),false),((1,0),false)},
{((0,0),false),((2,0),false)},
{((1,0),false),((2,0),false)},
{((0,0),false),((3,0),false)},
{((1,0),false),((3,0),false)},
{((2,0),false),((3,0),false)},
{((0,0),false),((4,0),false)},
{((1,0),false),((4,0),false)},
{((2,0),false),((4,0),false)},
{((3,0),false),((4,0),false)},
{((0,1),false),((1,1),false)},
{((0,1),false),((2,1),false)},
{((1,1),false),((2,1),false)},
{((0,1),false),((3,1),false)},
{((1,1),false),((3,1),false)},
{((2,1),false),((3,1),false)},
{((0,1),false),((4,1),false)},
{((1,1),false),((4,1),false)},
{((2,1),false),((4,1),false)},
{((3,1),false),((4,1),false)},
{((0,2),false),((1,2),false)},
{((0,2),false),((2,2),false)},
{((1,2),false),((2,2),false)},
{((0,2),false),((3,2),false)},
{((1,2),false),((3,2),false)},
{((2,2),false),((3,2),false)},
{((0,2),false),((4,2),false)},
{((1,2),false),((4,2),false)},
{((2,2),false),((4,2),false)},
{((3,2),false),((4,2),false)},
{((0,3),false),((1,3),false)},
{((0,3),false),((2,3),false)},
{((1,3),false),((2,3),false)},
{((0,3),false),((3,3),false)},
{((1,3),false),((3,3),false)},
{((2,3),false),((3,3),false)},
{((0,3),false),((4,3),false)},
{((1,3),false),((4,3),false)},
{((2,3),false),((4,3),false)},
{((3,3),false),((4,3),false)}]
def checkpoints : List C := [{((0,0),true),((0,1),true),((2,1),true),((4,3),false)},
{((1,0),true),((1,2),true),((1,3),true),((3,2),true),((3,3),true)},
{((1,2),true),((1,3),true),((3,2),true),((3,3),true)},
{((1,2),true),((1,3),true),((2,0),false)},
{((1,1),true),((3,0),true),((3,1),true),((2,2),false)},
{((2,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true)},
{((2,3),true),((3,3),true),((1,2),false)},
{((0,3),false)},
{((2,2),true),((3,2),true),((1,3),false)},
{((0,2),false)},
{((4,3),false)},
{((4,2),false)},
{((0,0),false)},
∅]
def price (s : Fin 14) : ℕ := ([13,15,15,13,13,13,13,14,13,14,14,14,16,20] : List ℕ).getD s.val 0
def masks (s : Fin 14) : Array ℕ := ([#[529440,532740,528420,524580,532756,528676,532772,532804,529444,540964,529448,532868,530468,557348],
#[268320,74760,266280,66600,5160,268321,266536,70696,268322,266792,74792,136232,268324,267304,268328,529444],
#[272400,270360,132120,9240,272401,270616,136216,74776,272402,270872,140312,272404,271384,272408,533524,74760],
#[295200,147720,16680,295201,147736,82216,295202,147752,295204,278824,295208,557860,540968,262440],
#[164880,99330,66690,33810,164881,99346,164882,164884,99394,83074,295954,164888,99458,558098],
#[270720,73800,66120,8520,270721,74056,270722,74312,139592,270724,270664,270728,532804,270616],
#[528960,135240,4680,528961,135496,70216,528962,135752,528964,74824,82504,266824,528968,66120],
#[82440,81960,16920,82456,82472,147992,82984,279064,74888,75848,98888,541208,82216,70216,66600],
#[266880,135300,4740,266881,135556,70276,266882,135812,266884,75908,98948,529028,66180,266888],
#[98820,98340,33300,98836,98852,164372,75844,74884,82564,295444,100388,557588,164116,135556,533012],
#[541200,541185,540690,541201,541202,541217,541729,529538,530498,557378,540946,528961,541208,541204,525362],
#[295440,295425,294930,295441,295442,295457,268354,267394,278914,296978,272402,295186,295448,295444,262530],
#[149505,147585,133185,9345,149521,147841,136321,74881,149537,148097,140417,149569,149633,165953,164929,295457,533537],
#[74880,83970,82050,67650,5250,83986,82306,70786,84002,82562,74882,136322,84034,84098,100418,99458,148097,164116,529474,266626,74792]] : List (Array ℕ)).getD s.val #[]

def basis (s : Fin 14) : List C := axioms ++ checkpoints.take s.val
def target (s : Fin 14) : C := checkpoints.getD s.val ∅
def board (s : Fin 14) (i : Fin (price s+1)) (v : Cell) :=
  ((masks s)[i.val]!).testBit (4*v.1.val+v.2.val)
def yes (s : Fin 14) (i : Fin (price s+1)) (c : C) := decide (∃ l ∈ c, board s i l.1 = l.2)
theorem yes_false (s : Fin 14) (i : Fin (price s+1)) (c : C) : yes s i c = false ↔ ¬ClauseSat (board s i) c := by
  simp [yes,ClauseSat]
def bad (s : Fin 14) (c : C) := Finset.univ.filter fun i : Fin (price s+1) => yes s i c = false
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem fails : ∀ s : Fin 14, ∀ i : Fin (price s+1), yes s i (target s) = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem packing : ∀ s : Fin 14, (basis s).all (fun c => decide ((bad s c).card ≤ 1)) = true := by decide +kernel
theorem local_price (s : Fin 14) (π : List C)
    (der : Paid (basis s) π) (mem : target s ∈ π) :
    price s ≤ π.length - (basis s).length := by
  have supported : ∀ c ∈ ({target s} : Finset C), c ∈ π := by simpa using mem
  have out := disjoint_lower ({target s} : Finset C) der supported (board s)
    (fun i => ⟨target s,Finset.mem_singleton_self _,(yes_false _ _ _).mp (fails s i)⟩)
    (fun c hc i j hi hj => by
      have cap : (bad s c).card ≤ 1 := of_decide_eq_true (List.all_eq_true.mp (packing s) c hc)
      exact (Finset.card_le_one.mp cap) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(yes_false _ _ _).mpr hi⟩)
        j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(yes_false _ _ _).mpr hj⟩))
  simp only [Fintype.card_fin,Finset.card_singleton] at out
  omega
theorem checkpoint_price (π : Fin 14 → List C)
    (der : ∀ s, Paid (basis s) (π s)) (mem : ∀ s, target s ∈ π s) :
    245 ≤ 45 + ∑ s, ((π s).length - (basis s).length) := by
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 14)))
    (f := price) (g := fun s => (π s).length - (basis s).length)
    (fun s _ => local_price s (π s) (der s) (mem s))
  have cost : (∑ s : Fin 14, price s) = 200 := by decide +kernel
  omega
end PEqualNP.Outside.L_pcx_167.MacroTariff
