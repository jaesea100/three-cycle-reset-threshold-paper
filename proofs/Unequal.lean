import Frontier
namespace Binary.Two
open DoubleJump
variable {p h l u : Nat} {b : Nat → Nat}

structure Model (p h l : Nat) (b : Nat → Nat) : Prop where
  hp : 3≤p
  size : p=h+l
  pos : 0<h
  last : 3≤l
  res : l%3=0
  valid : Valid (p+3) b
  one : b 1=h+2
  three : b 3=p+2
  except : b (h+3)=p+2
  law : ∀ i≤p+2, i≠h+3 → Law b i
  bound : ∀ i≤h+2, i≠3 → b i≤h+2

def W (b : Nat → Nat) (h l x : Nat) :=
  b (run (b (run (b x) (h-1))) (l-1))

theorem center (M : Model p h l b) : W b h l 1=p+2 := by
  have := M.size
  have := M.pos
  have := M.last
  unfold W
  rw [M.one,Adjacent.fall (x:=h+2) (by omega),show h+2-(h-1)=3 by omega,M.three,
    Adjacent.fall (by omega),show p+2-(l-1)=h+3 by omega,M.except]

theorem cycle {x k y : Nat} (a : x≤2) (q : (x+k)%3=y) : run x k=y := by
  rw [descend,if_neg (by omega),show phase x=x from if_pos a,q]

theorem outer (M : Model p h l b) (r : h%3=u) (hu : u=1 ∨ u=2)
    (z : b 0=if u=1 then 0 else 2) (t : b 2=if u=1 then 2 else 1) :
    (W b h l 0=2 ∧ W b h l 2=h+2) ∨ (W b h l 0=h+2 ∧ W b h l 2=2) := by
  have := M.res
  have := M.pos
  have := M.last
  unfold W
  rcases hu with rfl|rfl
  · simp at z t
    left
    rw [z,cycle (x:=0) (y:=0) (by decide) (by omega),z,cycle (x:=0) (y:=2) (by decide) (by omega),t,
      cycle (x:=2) (y:=2) (by decide) (by omega),t,cycle (x:=2) (y:=1) (by decide) (by omega),M.one]
    trivial
  simp at z t
  right
  rw [z,cycle (x:=2) (y:=0) (by decide) (by omega),z,cycle (x:=2) (y:=1) (by decide) (by omega),M.one,
    t,cycle (x:=1) (y:=2) (by decide) (by omega),t,cycle (x:=1) (y:=0) (by decide) (by omega),z]
  trivial

theorem trans (M : Model p h l b) (r : h%3=u) (hu : u=1 ∨ u=2)
    (z : b 0=if u=1 then 0 else 2) (t : b 2=if u=1 then 2 else 1)
    {i : Nat} (hi : i≤p+2) (n : i≠h+3) :
    phase (b i)=(phase i+4-u)%3 := by
  have L := M.law i hi n
  have P := phlt i
  have := M.pos
  unfold Law at L
  rw [L]
  have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
  rcases this with a|a|a <;> rw [a] <;> rcases hu with rfl|rfl <;>
    simp [z,t,M.one,phase] <;> (repeat' split) <;> omega

theorem ordinary (M : Model p h l b) (r : h%3=u) (hu : u=1 ∨ u=2)
    (z : b 0=if u=1 then 0 else 2) (t : b 2=if u=1 then 2 else 1)
    {i : Nat} (hi : i≤p+2) (q : phase i=(1+u)%3) : phase (W b h l i)=2-u := by
  have := M.size
  have := M.pos
  have := M.last
  have := M.res
  have N : phase (h+3)=(4-u)%3 := by unfold phase; split <;> omega
  have A := trans M r hu z t hi (by intro e; rw [e,N] at q; omega)
  have U := M.valid i (by omega)
  let x := run (b i) (h-1)
  have X : x≤p+2 := by unfold x; have := cap (b i) (h-1); omega
  have F : phase x=(1+u)%3 := by unfold x; rw [rotate,A,q]; omega
  have B := trans M r hu z t X (by intro e; rw [e,N] at F; omega)
  have V := M.valid x (by omega)
  let y := run (b x) (l-1)
  have Y : y≤p+2 := by unfold y; have := cap (b x) (l-1); omega
  have G : phase y=1 := by unfold y; rw [rotate,B,F]; omega
  have C := trans M r hu z t Y (by intro e; rw [e,N] at G; omega)
  change phase (b y)=_
  rw [C,G]; omega

theorem middle (M : Model p h l b) (r : h%3=u) (hu : u=1 ∨ u=2)
    (z : b 0=if u=1 then 0 else 2) (t : b 2=if u=1 then 2 else 1)
    {i : Nat} (hi : i=p+2 ∨ i=h+2 ∨ i=2) :
    let x := run (b (run i (l-1))) (h+u-1)
    x=1 ∨ x≤p+2 ∧ phase x=(1+u)%3 := by
  have := M.res
  have := M.size
  have := M.pos
  have := M.last
  dsimp only
  rcases hi with e|e|e
  · right
    rw [e,Adjacent.fall (x:=p+2) (by omega),show p+2-(l-1)=h+3 by omega,M.except,rotate]
    have := cap (p+2) (h+u-1)
    unfold phase; split <;> omega
  · left
    let a := run (h+2) (l-1)
    have D : a≤h+2 ∧ a≠3 := by
      unfold a; rw [descend]; split <;> omega
    have V := M.bound _ D.1 D.2
    have F := trans M r hu z t (i:=a) (by omega) (by omega)
    have E : phase a=(4-u)%3 := by unfold a; rw [rotate]; unfold phase; split <;> omega
    rw [e]
    change run (b a) _=_
    rw [descend,if_neg (by omega),F,E]; omega
  right
  rw [e,cycle (x:=2) (y:=1) (by decide) (by omega),M.one,rotate]
  have := cap (h+2) (h+u-1)
  unfold phase; split <;> omega

theorem Wbound (M : Model p h l b) {i : Nat} (hi : i≤p+2) : W b h l i≤p+2 := by
  have A := M.valid i (by omega)
  have := cap (b i) (h-1)
  have B := M.valid (run (b i) (h-1)) (by omega)
  have := cap (b (run (b i) (h-1))) (l-1)
  unfold W
  have := M.valid (run (b (run (b i) (h-1))) (l-1)) (by omega); omega

theorem translation (M : Model p h l b) (r : h%3=u) (hu : u=1 ∨ u=2)
    (z : b 0=if u=1 then 0 else 2) (t : b 2=if u=1 then 2 else 1) :
    Upper (p+3) b := by
  have := M.hp
  have := M.res
  have := M.size
  have := M.pos
  have := M.last
  let Y := fun x => W b h l (run (b (run (W b h l (run x p)) (l-1))) (h+u-1))
  have ends (x : Nat) (hx : x≤p+2) : Y x≤p+2 ∧ phase (Y x)=2-u := by
    have c : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
    have d := outer M r hu z t
    have e := center M
    have D : W b h l (run x p)=p+2 ∨ W b h l (run x p)=h+2 ∨ W b h l (run x p)=2 := by
      rcases c with f|f|f <;> rw [f] <;> omega
    unfold Y
    rcases middle M r hu z t D with g|⟨g,a⟩
    · rw [g,e]; unfold phase; split <;> omega
    exact ⟨Wbound M g,ordinary M r hu z t g a⟩
  apply transfer
  rcases hu with rfl|rfl
  · refine ⟨[p,h-1,l-1,l-1,h+1-1,h-1,l-1,p],2,by simp [cost]; omega,?_⟩
    intro x hx
    obtain ⟨U,F⟩ := ends x hx
    change run (Y x) p=2
    rw [descend,if_neg (by omega),F]; omega
  refine ⟨[p,h-1,l-1,l-1,h+2-1,h-1,l-1,0,p-2],2,by simp [cost]; omega,?_⟩
  intro x hx
  obtain ⟨U,F⟩ := ends x hx
  change run (b (Y x)) (p-2)=2
  have G := trans M r (.inr rfl) z t U (by intro e; rw [e] at F; unfold phase at F; split at F <;> omega)
  have V := M.valid (Y x) (by omega)
  rw [F] at G
  have L : b (Y x)≤p := by unfold phase at G; (repeat' split at G) <;> omega
  rw [descend,if_neg (by omega),G]; omega
#print axioms translation

theorem reflectA (M : Model p h l b) (r : h%3=1) (z : b 0=2) (t : b 2=0) :
    Upper (p+3) b := by
  have := M.hp
  have := M.res
  have := M.size
  have := M.pos
  have := M.last
  have A : W b h l 0=0 := by
    unfold W
    rw [z,cycle (x:=2) (y:=2) (by decide) (by omega),t,cycle (x:=0) (y:=2) (by decide) (by omega),t]
  have B : W b h l 2=h+2 := by
    unfold W
    rw [t,cycle (x:=0) (y:=0) (by decide) (by omega),z,cycle (x:=2) (y:=1) (by decide) (by omega),M.one]
  have C := center M
  have D : run (p+2) p=2 := by rw [Adjacent.land (by omega) (by omega)]; omega
  have E : run (h+2) p=2 := by rw [Adjacent.land (by omega) (by omega)]; omega
  have F : run 0 p=1 := cycle (by decide) (by omega)
  apply transfer
  refine ⟨[p,h-1,l-1,p,h-1,l-1,p],2,by simp [cost]; omega,?_⟩
  intro x hx
  change run (W b h l (run (W b h l (run x p)) p)) p=2
  have c : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  rcases c with e|e|e <;> simp only [e,A,B,C,D,E,F]

theorem reflectB (M : Model p h l b) (r : h%3=2) (z : b 0=1) (t : b 2=2) :
    Upper (p+3) b := by
  have := M.hp
  have := M.res
  have := M.size
  have := M.pos
  have := M.last
  have A : W b h l 0=h+2 := by
    unfold W
    rw [z,cycle (x:=1) (y:=2) (by decide) (by omega),t,cycle (x:=2) (y:=1) (by decide) (by omega),M.one]
  have B : W b h l 2=1 := by
    unfold W
    rw [t,cycle (x:=2) (y:=0) (by decide) (by omega),z,cycle (x:=1) (y:=0) (by decide) (by omega),z]
  have C := center M
  have D : run (p+2) p=2 := by rw [Adjacent.land (by omega) (by omega)]; omega
  have E : run (h+2) p=2 := by rw [Adjacent.land (by omega) (by omega)]; omega
  have F : run 1 (p-2)=1 := cycle (by decide) (by omega)
  have G : run (p+2) (p-2)=4 := by rw [Adjacent.fall (by omega)]; omega
  have J : run (h+2) (p-2)=0 := by rw [Adjacent.land (by omega) (by omega)]; omega
  have K : W b h l 4=W b h l 0 := by
    have V := M.bound 4 (by omega) (by decide)
    have L := M.law 4 (by omega) (by omega)
    unfold Law at L
    rw [show phase 4=0 by decide,z,show phase 1=1 by decide] at L
    have ne : b 4≠h+2 := by intro e; rw [e] at L; unfold phase at L; split at L <;> omega
    have Y : run (b 4) (h-1)=run (b 0) (h-1) := by
      rw [descend,if_neg (by omega),L,z,descend,if_neg (by omega)]; rfl
    unfold W; rw [Y]
  apply transfer
  refine ⟨[p,h-1,l-1,p-2,h-1,l-1,p],2,by simp [cost]; omega,?_⟩
  intro x hx
  change run (W b h l (run (W b h l (run x p)) (p-2))) p=2
  have c : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  rcases c with e|e|e <;> simp only [e,A,B,C,D,E,F,G,J,K]
#print axioms reflectA
#print axioms reflectB
end Binary.Two
