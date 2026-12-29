import Consecutive
namespace Binary.Small
open DoubleJump
abbrev Box := Nat → List Nat
def Inside (b : Nat → Nat) (p : Nat) (B : Box) := ∀ i<p+3, b i ∈ B i
def down (x k : Nat) := if x>k+2 then x-k else (phase x+k)%3
theorem down_eq (x k : Nat) : down x k=run x k := (descend x k).symm

def verifies (B : Box) (t : Nat) : List Nat → Nat → Bool
| [], i => i==t
| [k], i => down i k==t
| k::l::ws, i => (B (down i k)).all (verifies B t (l::ws))

variable {p : Nat} {b : Nat → Nat} {B : Box}
theorem correct (h : Valid (p+3) b) (M : Inside b p B) (t : Nat) (w : List Nat)
    (i : Nat) (hi : i<p+3) (a : verifies B t w i=true) : act b w i=t := by
  induction w generalizing i with
  | nil => simpa [verifies,act] using a
  | cons k w ih =>
    cases w with
    | nil => simpa [verifies,act,down_eq] using a
    | cons l w =>
      have u : run i k<p+3 := by have := cap i k; omega
      rw [verifies,down_eq,List.all_eq_true] at a
      exact ih _ (h _ u) (a _ (M _ u))

inductive Cert where
| done (t : Nat) (w : List Nat)
| fork (i v : Nat) (left right : Cert)

def restrict (B : Box) (i v : Nat) (yes : Bool) : Box :=
  fun j => if j=i then (B j).filter (fun x => (x==v)==yes) else B j

def check (p : Nat) : Cert → Box → Bool
| .done t w,B => decide (cost w≤5*p+2) && (List.range (p+3)).all (verifies B t w)
| .fork i v l r,B => check p l (restrict B i v true) && check p r (restrict B i v false)

theorem sound (h : Valid (p+3) b) (M : Inside b p B) (c : Cert)
    (a : check p c B=true) : Upper (p+3) b := by
  induction c generalizing B with
  | done t w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    exact transfer ⟨w,t,a.1,fun i hi => correct h M t w i (by omega)
      (a.2 i (List.mem_range.mpr (by omega)))⟩
  | fork i v l r il ir =>
    rw [check,Bool.and_eq_true] at a
    have q : Inside b p (restrict B i v (b i==v)) := by
      intro j hj
      unfold restrict
      split
      · subst j; simp [M i hj]
      exact M j hj
    cases e : b i==v <;> rw [e] at q
    · exact ir q a.2
    exact il q a.1

def code (p z : Nat) := (phase z+p)%3
def grow (p x y : Nat) : Nat → Nat → Nat
| 0 => fun i => if i=1 then code p x else if i=2 then code p y else 2
| n+1 => fun i => if i=n+4 then
    3 - (grow p x y n (down x (p+2-i)) + grow p x y n (down y (p+2-i)))
  else grow p x y n i

theorem recurrence (h : Valid (p+3) b) (no : ¬Upper (p+3) b)
    (z : b 0=p+2) (k : Nat) (l : 4≤k) (u : k≤p+2) :
    let x := down (b 1) (p+2-k)
    let y := down (b 2) (p+2-k)
    slot p b x ≠ slot p b y ∧ slot p b k + slot p b x + slot p b y=3 := by
  let w := jump b (p+2-k)
  have A := good (w:=w ++ [true]) (fun e => no (shortUpper h _ e (by simp [w,jump]; omega)))
  have D : Perm3 (fun i => slot p b (eval b w i)) := by
    refine ⟨fun _ _ => Nat.mod_lt _ (by decide),?_⟩
    intro i hi j hj e
    apply A.2 i hi j hj
    unfold image; rw [app,app]
    change phase (b (eval b w i))=phase (b (eval b w j))
    change slot p b (eval b w i)=slot p b (eval b w j) at e
    have := phlt (b (eval b w i))
    have := phlt (b (eval b w j))
    unfold slot at e; omega
  have sum := total D
  have diff := D.2 1 (by decide) 2 (by decide)
  have E : eval b w 0=k := by unfold w; rw [jumpEval,z,descend,if_pos (by omega)]; omega
  rw [E] at sum
  unfold w at sum diff
  simp only [jumpEval] at sum diff
  simp only [down_eq]
  omega

structure Head (p : Nat) (b : Nat → Nat) : Prop where
  hp : 3≤p
  valid : Valid (p+3) b
  no : ¬Upper (p+3) b
  z : b 0=p+2
  x : b 1<p+2
  y : b 2<p+2
  j : b 3<p+2
  s : slot p b 3=2
  opt : (slot p b 1=0 ∧ slot p b 2=1) ∨ (slot p b 1=1 ∧ slot p b 2=0)

theorem labels (H : Head p b) (n : Nat) (hn : n+3≤p+2) (i : Nat) (hi : i≤n+3) :
    grow p (b 1) (b 2) n i=slot p b i := by
  induction n generalizing i with
  | zero =>
    have hp := H.hp
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · simp [grow,slot,H.z,phase]; split <;> omega
    · rfl
    · rfl
    · exact H.s.symm
  | succ n ih =>
    simp only [grow]
    split
    · subst i
      have X := H.x
      have Y := H.y
      have a := cap (b 1) (p+2-(n+4))
      have c := cap (b 2) (p+2-(n+4))
      rw [ih (by omega) _ (by rw [down_eq]; omega),ih (by omega) _ (by rw [down_eq]; omega)]
      have := (recurrence H.valid H.no H.z (n+4) (by omega) (by omega)).2
      omega
    exact ih (by omega) _ (by omega)

def box (p x y j : Nat) : Box := fun i =>
  if i=0 then [p+2] else if i=1 then [x] else if i=2 then [y] else if i=3 then [j]
  else (List.range (p+3)).filter (fun z => code p z == grow p x y (p-1) i)

theorem inBox (H : Head p b) : Inside b p (box p (b 1) (b 2) (b 3)) := by
  intro i hi
  have hp := H.hp
  unfold box
  split
  · subst i; simp [H.z]
  split
  · subst i; simp
  split
  · subst i; simp
  split
  · subst i; simp
  rw [List.mem_filter, List.mem_range,labels H _ (by omega) _ (by omega)]
  exact ⟨H.valid _ hi,by simp [code,slot]⟩

def consistent (p x y : Nat) : Bool :=
  (List.range (p-1)).all fun n =>
    let f := grow p x y (p-1)
    f (down x (p+2-(n+4))) != f (down y (p+2-(n+4)))

theorem headOK (H : Head p b) : consistent p (b 1) (b 2)=true := by
  rw [consistent,List.all_eq_true]
  intro n hn
  have hp := H.hp
  rw [List.mem_range] at hn
  have X := H.x
  have Y := H.y
  have a := cap (b 1) (p+2-(n+4))
  have c := cap (b 2) (p+2-(n+4))
  dsimp only
  rw [labels H _ (by omega) _ (by rw [down_eq]; omega),
      labels H _ (by omega) _ (by rw [down_eq]; omega)]
  exact bne_iff_ne.mpr (recurrence H.valid H.no H.z (n+4) (by omega) (by omega)).1

abbrev Data := Nat → Nat → Nat → Cert
def test (p : Nat) (data : Data) :=
  (List.range (p+2)).all fun x => (List.range (p+2)).all fun y =>
    if ((code p x==0 && code p y==1) || (code p x==1 && code p y==0)) && consistent p x y
    then (List.range (p+2)).all fun j =>
      if code p j==2 then check p (data x y j) (box p x y j) else true
    else true

theorem direct (hp : 3≤p) (data : Data) (a : test p data=true)
    (h : Valid (p+3) b) (s : Sync (p+3) b) (top : ∃ i<3, b i=p+2) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,d,j,o⟩ := topRestriction hp h s no top
  have up (i : Nat) (hi : i<p+3) (q : slot p b i≠2) : b i<p+2 := by
    have := h i hi
    unfold slot phase at q
    split at q <;> omega
  have H : Head p b := ⟨hp,h,no,z,up 1 (by omega) (by omega),up 2 (by omega) (by omega),
    by have := h 3 (by omega); omega,d,o⟩
  rw [test,List.all_eq_true] at a
  have D := List.all_eq_true.mp (a _ (List.mem_range.mpr H.x)) _ (List.mem_range.mpr H.y)
  have ok : ((code p (b 1)==0 && code p (b 2)==1) || (code p (b 1)==1 && code p (b 2)==0))=true := by
    simpa [code,slot] using o
  simp only [ok,headOK H,Bool.and_self,if_true] at D
  have F := List.all_eq_true.mp D _ (List.mem_range.mpr H.j)
  have g : code p (b 3)=2 := d
  simp only [g,beq_self_eq_true,if_true] at F
  exact no (sound h (inBox H) _ F)
#print axioms direct
end Binary.Small
