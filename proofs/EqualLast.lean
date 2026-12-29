import EqualWords
namespace Binary.EqBlock
open DoubleJump Two
variable {h : Nat} {b : Nat → Nat}

theorem case012 (M : Model h b) (big : 6≤h) (r : h%3=2)
    (z : b 0=h+2) (a : b 1=1) (t : b 2=2)
    (A : W b h h 0=b (h+3)) (B : W b h h 1=h+2) (C : W b h h 2=2*h+2) :
    Upper (2*h+3) b := by
  obtain ⟨_,V,F⟩ := narrow M
  have f : phase (2*h+2)=1 := by unfold phase; split <;> omega
  rw [f] at F
  have q : phase (h+2)=0 := by unfold phase; split <;> omega
  have g : phase (h+3)=2 := by unfold phase; split <;> omega
  have law (i : Nat) (hi : i≤2*h+2) (n : i≠h+3) : phase (b i)=phase i := by
    have L := M.law i hi n
    unfold Law at L
    have := phlt i
    have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
    rw [L]
    rcases this with e|e|e <;> rw [e] <;> simp [a,t,z,q] <;> decide
  let Y := fun x => W b h h (run x (2*h))
  have first (x : Nat) (hx : x≤2*h+2) : Y x=b (h+3) ∨ Y x=h+2 ∨ Y x=2*h+2 := by
    unfold Y
    rcases initial h x hx with e|e|e <;> rw [e] <;> omega
  apply transfer
  by_cases lo : b (h+3)≤h+2
  · refine ⟨[2*h,h-1,h-1,h-1,1,h-1,h-1,2*h],2,by simp [cost]; omega,?_⟩
    intro x hx
    let i := run (b (run (Y x) (h-1))) 1
    have I : i=0 ∨ (i≤2*h+2 ∧ i≠h+3 ∧ phase i=2) := by
      unfold i
      rcases first x hx with E|E|E
      · have D : b (h+3)≠h+2 := by intro e; rw [e,q] at F; contradiction
        have L : run (b (h+3)) (h-1)=2 := by rw [descend,if_neg (by omega),F]; omega
        left; rw [E,L,t]; rfl
      · right
        rw [E,Adjacent.fall (x:=h+2) (by omega),show h+2-(h-1)=3 by omega,M.three,
          rotate,f,Adjacent.fall (by omega)]; omega
      right
      rw [E,Adjacent.fall (x:=2*h+2) (by omega),show 2*h+2-(h-1)=h+3 by omega,rotate,F]
      have := cap (b (h+3)) 1; omega
    change run (W b h h i) (2*h)=2
    have U : W b h h i≤2*h+2 := by
      have := M.valid i (by omega)
      have := cap (b i) (h-1)
      have := M.valid (run (b i) (h-1)) (by omega)
      have := cap (b (run (b i) (h-1))) (h-1)
      have := M.valid (run (b (run (b i) (h-1))) (h-1)) (by omega)
      unfold W; omega
    rw [descend,if_neg (by omega)]
    rcases I with e|⟨H,N,R⟩
    · rw [e,A,F]; omega
    have K := law i H N
    let y := run (b i) (h-1)
    have YP : phase y=0 := by unfold y; rw [rotate,K,R]; omega
    have YU : y≤2*h+2 := by unfold y; have := cap (b i) (h-1); have := M.valid i (by omega); omega
    have L := law y YU (by intro e; rw [e,g] at YP; contradiction)
    let w := run (b y) (h-1)
    have WP : phase w=1 := by unfold w; rw [rotate,L,YP]; omega
    have WU : w≤2*h+2 := by unfold w; have := cap (b y) (h-1); have := M.valid y (by omega); omega
    have D := law w WU (by intro e; rw [e,g] at WP; contradiction)
    change (phase (b w)+2*h)%3=2
    rw [D,WP]; omega
  let d := b (h+3)-h-3
  have J : b (h+3)%3=0 := by unfold phase at F; split at F <;> omega
  refine ⟨[2*h,h-1,h-1,midLen h b,h-1,h-1,d,b (h+3)-2],2,
    by simp [cost,d,midLen]; split <;> omega,?_⟩
  intro x hx
  let y := W b h h (run (Y x) (midLen h b))
  have E : y=h+2 ∨ y=b (h+3) := by
    unfold y
    by_cases e : Y x=h+2
    · have K : run (h+2) (midLen h b)=0 := by
        rw [descend,if_neg (by unfold midLen; split <;> omega),q]
        unfold midLen; split <;> omega
      rw [e,K,A]; omega
    have := first x hx
    rw [midTwo M big r a (i:=Y x) (by omega),t,cycle (x:=2) (y:=0) (by decide) (by omega),z]
    omega
  change run (b (run y d)) (b (h+3)-2)=2
  rcases E with e|e
  · let v := run (h+2) d
    have L : v≤h+2 ∧ v≠3 := by unfold v d; rw [Adjacent.fall (by omega)]; omega
    have P : phase v=1 := by unfold v d; rw [rotate,q]; omega
    have D := law v (by omega) (by omega)
    have := M.bound _ L.1 L.2
    rw [e]
    change run (b v) _=2
    rw [descend,if_neg (by omega),D,P]; omega
  rw [e,Adjacent.fall (x:=b (h+3)) (by unfold d; omega),
    show b (h+3)-d=h+3 by unfold d; omega,descend,if_neg (by omega),F]; omega

theorem large (M : Model h b) (big : 6≤h) : Upper (2*h+3) b := by
  rcases (narrow M).1 with ⟨r,z,a,_,A,B,C⟩|⟨r,z,a,t,A,B,C⟩|⟨r,z,a,t,A,B,C⟩
  · exact case102 M big r z a A B C
  · exact case012 M big r z a t A B C
  exact case210 M big r z a t A B C
#print axioms large
end Binary.EqBlock
