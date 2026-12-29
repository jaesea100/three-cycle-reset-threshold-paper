import Spaced
import Consecutive
namespace Groups
open Binary DoubleJump Parity
variable {p g e R k i j : Nat} {b : Nat → Nat}
structure Setup (p g e : Nat) (b : Nat → Nat) : Prop where
  h : Valid (p+3) b
  s : Sync (p+3) b
  no : ¬Upper (p+3) b
  hg : 4≤g
  hr : g%3=1
  hp : 2*g+1≤p
  he : e=1 ∨ e=2
  b0 : b 0=p+2
  b1 : b 1=if e=2 then p+2-g else p+2-2*g
  b2 : b 2=if e=2 then p+2-2*g else p+2-g

def InG (g R x : Nat) := 3≤x ∧ (x-3)%g=R
def row (p k : Nat) : Word := true :: (List.replicate (p+2-k) false ++ [true])

theorem modStep {x : Nat} (l : g+3≤x) : (x-3)%g=(x-g-3)%g := by
  calc
    _ = (x-g-3+g)%g := by congr 1; omega
    _ = _ := Nat.add_mod_right _ _

theorem modTwice {x : Nat} (l : 2*g+3≤x) : (x-3)%g=(x-2*g-3)%g := by
  rw [modStep (by omega : g+3≤x),modStep (by omega : g+3≤x-g),show x-g-g=x-2*g by omega]

theorem congrLabel {x : Nat} (hr : g%3=1) (l : 3≤x) :
    x%3=((x-3)%g+(x-3)/g)%3 := by
  have E := Nat.mod_add_div (x-3) g
  have Q : (g*((x-3)/g))%3=((x-3)/g)%3 := by
    rw [Nat.mul_mod,hr,Nat.one_mul,Nat.mod_mod]
  omega

theorem sep (H : Setup p g e b) {w : Word} (l : w.length≤p)
    (a : i<3) (c : j<3) (n : i≠j) :
    phase (eval b w i)≠phase (eval b w j) :=
  fun q => n ((good (w:=w) (fun t => H.no (shortUpper H.h w t l))).2 i a j c q)

theorem fullGen (H : Setup p g e b) (l : 4≤k) (u : k≤p+2)
    (below : R+g+3<k-1) (t : Nat) (ht : t≤p+3-k)
    (x : Nat) (hx : x<3) (a : InG g R (eval b (jump b t) x)) :
    ∀ y<3, InG g R (eval b (jump b t) y) := by
  have hg := H.hg
  have hp := H.hp
  have M : (p+2-t-3)%g=R := by
    obtain ⟨L,E⟩ := a
    have hit := (Spaced.spacedHits H.hg H.hp e H.he H.b0 H.b1 H.b2 t _ (by omega) L).mp
      ⟨x,hx,rfl⟩
    rcases hit with q|⟨_,q⟩|⟨_,q⟩
    · rw [← q]; exact E
    · rw [modStep (by omega : g+3≤p+2-t),show p+2-t-g=p+2-g-t by omega,← q]; exact E
    rw [modTwice (by omega : 2*g+3≤p+2-t),show p+2-t-2*g=p+2-2*g-t by omega,← q]; exact E
  have big : 2*g+3≤p+2-t := by
    by_cases q : 2*g+3≤p+2-t
    · exact q
    rw [modStep (by omega : g+3≤p+2-t),Nat.mod_eq_of_lt (by omega)] at M
    omega
  intro y hy
  have B : b y=p+2 ∨ b y=p+2-g ∨ b y=p+2-2*g := by
    have : y=0 ∨ y=1 ∨ y=2 := by omega
    by_cases h : e=2 <;> rcases this with rfl|rfl|rfl <;> simp [H.b0,H.b1,H.b2,h]
  rw [jumpEval,descend,if_pos (by omega)]
  refine ⟨by omega,?_⟩
  rcases B with q|q|q
  · rw [q]; exact M
  · rw [q,show p+2-g-t=p+2-t-g by omega,← modStep (by omega : g+3≤p+2-t)]; exact M
  rw [q,show p+2-2*g-t=p+2-t-2*g by omega,← modTwice big]; exact M

def probe (g R c : Nat) : Row := fun x => decide (3≤x ∧ (x-3)%g=R ∧ phase x≠c)

theorem testFull (H : Setup p g e b) (l : 4≤k) (u : k≤p+2)
    (below : R+g+3<k-1) (c : Nat) (hc : c<3) :
    test b (row p k) (probe g R c)=false := by
  apply Spaced.rowVanish H.h H.s H.no H.hg H.hp H.b0 k l u _ (by simp [row]; omega)
  · intro t ht
    by_cases q : ∃ x<3, InG g R (eval b (jump b t) x)
    · obtain ⟨x,hx,a⟩ := q
      have A := fullGen H l u below t ht x hx a
      have E (i : Nat) (hi : i<3) : probe g R c (eval b (jump b t) i)=mask c (eval b (jump b t) i) := by
        obtain ⟨D,F⟩ := A i hi
        simp [probe,mask,D,F]
      change test b (jump b t) _=_
      unfold test
      rw [E 0 (by decide),E 1 (by decide),E 2 (by decide)]
      exact Bool.eq_false_iff.mpr fun a => H.no (shortUpper H.h (jump b t) ⟨c,hc,a⟩ (by simp [jump]; omega))
    have E (i : Nat) (hi : i<3) : probe g R c (eval b (jump b t) i)=false := by
      apply decide_eq_false
      exact fun ⟨a,d,_⟩ => q ⟨i,hi,a,d⟩
    change test b (jump b t) _=_
    unfold test; rw [E 0 (by decide),E 1 (by decide),E 2 (by decide)]; rfl
  · intro x hx; simp [probe,show ¬3≤x by omega]
  intro i hi
  constructor
  · exact (Spaced.spacedHits H.hg H.hp e H.he H.b0 H.b1 H.b2 i _ (by omega) (by omega)).mpr (.inl rfl)
  intro j hj hju hit
  have := (Spaced.spacedHits H.hg H.hp e H.he H.b0 H.b1 H.b2 j _ (by omega) (by omega : 3≤p+2-i)).mp hit
  omega

structure Facts (g k x y z : Nat) : Prop where
  dx : phase x≠phase y
  dy : phase y≠phase z
  dz : phase z≠phase x
  full : ∀ R, R+g+3<k-1 → (InG g R x ↔ InG g R y) ∧ (InG g R y ↔ InG g R z)
  bottom : ∀ R<g, R+3<k-1 →
    ((Spaced.bottomTest g R x ^^ Spaced.bottomTest g R y ^^ Spaced.bottomTest g R z)=false)

variable {x y z : Nat}

theorem Facts.rot (F : Facts g k x y z) : Facts g k y z x := by
  refine ⟨F.dy,F.dz,F.dx,?_,?_⟩
  · intro R l
    obtain ⟨a,c⟩ := F.full R l
    exact ⟨c,(a.trans c).symm⟩
  intro R u l
  rw [Bool.xor_comm,← Bool.xor_assoc]
  exact F.bottom R u l

theorem Facts.swap (F : Facts g k x y z) : Facts g k y x z := by
  refine ⟨Ne.symm F.dx,Ne.symm F.dz,Ne.symm F.dy,?_,?_⟩
  · intro R l
    obtain ⟨a,c⟩ := F.full R l
    exact ⟨a.symm,a.trans c⟩
  intro R u l
  rw [Bool.xor_comm (Spaced.bottomTest g R y)]
  exact F.bottom R u l

theorem probeVal (h : phase x≠phase y) : probe g R (phase y) x=true ↔ InG g R x := by
  simp [probe,InG,h]

theorem xorEq (a b : Bool) : ((a ^^ b)=false) ↔ a=b := by cases a <;> cases b <;> decide

theorem facts (H : Setup p g e b) (l : 4≤k) (u : k≤p+2) :
    Facts g k (eval b (row p k) 0) (eval b (row p k) 1) (eval b (row p k) 2) := by
  let Z := eval b (row p k)
  have L : (row p k).length≤p := by simp [row]; omega
  have a : phase (Z 0)≠phase (Z 1) := sep H L (by decide) (by decide) (by decide)
  have c : phase (Z 1)≠phase (Z 2) := sep H L (by decide) (by decide) (by decide)
  have d : phase (Z 2)≠phase (Z 0) := sep H L (by decide) (by decide) (by decide)
  refine ⟨a,c,d,?_,fun R r t => Spaced.bottomVanish H.h H.s H.no H.hg H.hp e H.he H.b0 H.b1 H.b2 k l u R r (by omega)⟩
  intro R below
  have E (i : Nat) : ((probe g R (phase (Z i)) (Z 0) ^^ probe g R (phase (Z i)) (Z 1) ^^
      probe g R (phase (Z i)) (Z 2))=false) := testFull H l u below _ (phlt _)
  have N (x : Nat) : probe g R (phase x) x=false := by simp [probe]
  constructor
  · have A := E 2
    rw [N,Bool.xor_false,xorEq] at A
    rw [← probeVal (Ne.symm d),← probeVal c,A]
  have A := E 0
  rw [N,Bool.false_xor,xorEq] at A
  rw [← probeVal (Ne.symm a),← probeVal d,A]

theorem bottomNo (h : ¬InG g R x) : Spaced.bottomTest g R x=false := by
  apply decide_eq_false
  exact fun ⟨a,c,_⟩ => h ⟨a,c⟩

theorem bottomYes (hr : g%3=1) (h : InG g R x) :
    Spaced.bottomTest g R x=false ↔ x%3=(R+2)%3 := by
  obtain ⟨a,rfl⟩ := h
  have := congrLabel hr a
  simp [Spaced.bottomTest,a]
  omega

theorem Facts.solo (F : Facts g k x y z) (hr : g%3=1) (r : R<g)
    (a : InG g R x) (c : ¬InG g R y) (d : ¬InG g R z) :
    k≤R+g+4 ∧ (k≤R+4 ∨ x%3=(R+2)%3) := by
  constructor
  · apply Nat.le_of_not_gt
    intro q
    exact c ((F.full R (by omega)).1.mp a)
  by_cases q : k≤R+4
  · exact .inl q
  have B := F.bottom R r (by omega)
  rw [bottomNo c,bottomNo d,Bool.xor_false,Bool.xor_false] at B
  exact .inr ((bottomYes hr a).mp B)

theorem Facts.duo (F : Facts g k x y z) (hr : g%3=1) (r : R<g)
    (a : InG g R x) (c : InG g R y) (d : ¬InG g R z) (l : 3≤z) :
    k≤R+4 ∨ z%3=(R+2)%3 := by
  by_cases q : k≤R+4
  · exact .inl q
  have B := F.bottom R r (by omega)
  rw [bottomNo d,Bool.xor_false,xorEq] at B
  have E := bottomYes hr a
  rw [B,bottomYes hr c] at E
  have A := F.dx
  have C := F.dy
  have D := F.dz
  have := a.1
  have := c.1
  unfold phase at A C D
  rw [if_neg (by omega),if_neg (by omega)] at A C D
  right
  have ab : x%3≠y%3 := by omega
  have bc : y%3≠z%3 := by omega
  have ca : z%3≠x%3 := by omega
  have : (R+2)%3=0 ∨ (R+2)%3=1 ∨ (R+2)%3=2 := by omega
  rcases this with h|h|h <;> omega

theorem Setup.swapRow (H : Setup p g e b) (l : 4≤k) (u : k≤p+2) :
    Facts g k (b k) (b (run (p+2-g) (p+2-k))) (b (run (p+2-2*g) (p+2-k))) := by
  have F := facts H l u
  have E (i : Nat) : eval b (row p k) i=b (run (b i) (p+2-k)) := by
    change eval b (jump b (p+2-k) ++ [true]) i=_
    rw [app,jumpEval]; rfl
  have T : run (p+2) (p+2-k)=k := by rw [descend,if_pos (by omega)]; omega
  rw [E,E,E,H.b0,H.b1,H.b2,T] at F
  by_cases q : e=2
  · simpa [q] using F
  simpa [q] using F.rot.swap.rot.rot

theorem Setup.whole (H : Setup p g e b) (l : 2*g+3≤k) (u : k≤p+2) :
    Facts g k (b k) (b (k-g)) (b (k-2*g)) := by
  have := H.hg
  have F := H.swapRow (by omega : 4≤k) u
  have E (v : Nat) (a : v≤2*g) : run (p+2-v) (p+2-k)=k-v := by
    rw [descend,if_pos (by omega)]; omega
  rw [E g (by omega),E (2*g) (by omega)] at F
  exact F

theorem Setup.push (H : Setup p g e b) (r : Nat) (l : 3≤r) (m : Nat)
    (u : r+m*g≤p+2) (a : InG g R (b (r+m*g))) (hr : R<g) :
    InG g R (b r) ∨ InG g R (b (r+g)) ∨ InG g R (b (r+2*g)) := by
  induction m with
  | zero => left; simpa using a
  | succ m ih =>
    rw [Nat.succ_mul] at a u
    by_cases h : m≤1
    · have : m=0 ∨ m=1 := by omega
      rcases this with rfl|rfl
      · right; left; simpa using a
      right; right; rw [show r+2*g=r+(1*g+g) by omega]; exact a
    have big := Nat.mul_le_mul_right g (by omega : 2≤m)
    have := H.hg
    have F := H.whole (k:=r+(m*g+g)) (by omega) u
    have A := (F.full R (by omega)).1.mp a
    rw [show r+(m*g+g)-g=r+m*g by omega] at A
    exact ih (by omega) A
end Groups
