import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743.PairedSample
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
abbrev Port := Nat × Nat
def edge (edges : List Port) (x : Nat) : Bool :=
  edges.any fun e => x.testBit e.1 && x.testBit e.2
def board : List Port := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
def runGate (st : Nat × Nat) (g : Bool × Nat × Nat) : Nat × Nat :=
  let x := st.2.testBit g.2.1
  let y := st.2.testBit g.2.2
  let z := if g.1 then x || y else x && y
  (st.1+1, if z then st.2 ||| 2^st.1 else st.2)

def host : List (Bool × Nat × Nat) := [(true,21,22),(true,27,42),(true,29,43),(true,39,44),(false,1,45),(true,26,28),(true,38,47),(true,41,48),(true,0,2),(false,49,50),(true,22,23),(true,28,52),(true,30,53),(true,40,54),(false,50,55),(true,46,51),(true,56,57),(false,0,49),(true,1,2),(false,45,60),(false,55,60),(true,59,61),(true,62,63),(false,58,64),(true,25,27),(true,37,66),(true,40,67),(true,41,68),(false,20,69),(true,24,27),(true,28,71),(true,33,72),(true,35,73),(false,7,74),(true,70,75),(true,22,32),(true,35,77),(true,36,78),(true,41,79),(false,15,80),(true,23,26),(true,27,82),(true,32,83),(true,34,84),(false,6,85),(true,81,86),(true,76,87),(true,25,28),(true,29,89),(true,34,90),(true,36,91),(false,8,92),(true,22,25),(true,26,94),(true,31,95),(true,33,96),(false,5,97),(true,93,98),(true,29,32),(true,33,100),(true,38,101),(true,40,102),(false,12,103),(true,21,31),(true,34,105),(true,35,106),(true,40,107),(false,14,108),(true,104,109),(true,99,110),(true,88,111),(true,23,25),(true,35,113),(true,38,114),(true,39,115),(false,18,116),(true,21,23),(true,33,118),(true,36,119),(true,37,120),(false,16,121),(true,117,122),(true,26,29),(true,30,124),(true,35,125),(true,37,126),(false,9,127),(true,23,24),(true,29,129),(true,31,130),(true,41,131),(false,3,132),(true,128,133),(true,123,134),(true,27,30),(true,31,136),(true,36,137),(true,38,138),(false,10,139),(true,24,26),(true,36,141),(true,39,142),(true,40,143),(false,19,144),(true,140,145),(true,28,31),(true,32,147),(true,37,148),(true,39,149),(false,11,150),(true,22,24),(true,34,152),(true,37,153),(true,38,154),(false,17,155),(true,151,156),(true,21,24),(true,25,158),(true,30,159),(true,32,160),(false,4,161),(true,30,33),(true,34,163),(true,39,164),(true,41,165),(false,13,166),(true,162,167),(true,157,168),(true,146,169),(true,135,170),(true,112,171),(true,65,172),(false,2,55),(true,0,1),(false,49,175),(false,45,175),(true,172,174),(true,176,178),(true,177,179),(false,173,180)]
def ports : Nat := 2645949332276261232009333539064205629549545182134796286
def px : Nat := 274877906945
def py : Nat := 1099511627780
def nz : Nat := 414531494294

def view (m : Nat) := ((host.foldl runGate (42,m)).2) &&& ports
def forced (s : Nat × Nat) (z : Bool) : Nat × Nat :=
  (s.1+1,if z then s.2 ||| 2^s.1 else s.2)
def out (m : Nat) (u v : Bool) : Bool :=
  ((host.foldl (fun s gate => if s.1=57 then forced s u else
    if s.1=62 then forced s v else runGate s gate) (42,m)).2).testBit 181
abbrev correctAt (m : Nat) (u v : Bool) := out m u v = edge board m
def signalMono (f : Nat → Bool) :=
  ∀ x y, x &&& y=x → f x=true → f y=true

theorem observations :
    px<2^42 ∧ py<2^42 ∧ nz<2^42 ∧ (view px &&& view nz=view px) ∧
    (view py &&& view nz=view py) := by decide +kernel
theorem needLeft : ∀ u v : Bool, correctAt px u v → u=true := by decide +kernel
theorem needRight : ∀ u v : Bool, correctAt py u v → v=true := by decide +kernel
theorem forbidden : ¬correctAt nz true true := by decide +kernel
theorem pairwise :
    (correctAt px true true ∧ correctAt py true true) ∧
    (correctAt px true false ∧ correctAt nz true false) ∧
    (correctAt py false true ∧ correctAt nz false true) := by decide +kernel
theorem allThree (f g : Nat → Bool) (fm : signalMono f) (gm : signalMono g)
    (ok : ∀ m : Nat, m<2^42 → correctAt m (f (view m)) (g (view m))) : False := by
  obtain ⟨pxs,pys,nzs,xn,yn⟩ := observations
  have x := needLeft _ _ (ok px pxs)
  have y := needRight _ _ (ok py pys)
  have z := ok nz nzs
  rw [fm _ _ xn x,gm _ _ yn y] at z
  exact forbidden z
end PEqualNP.Outside.L_meta_9743.PairedSample
