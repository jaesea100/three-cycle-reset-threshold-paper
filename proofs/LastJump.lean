import IteratedSandwich
open DoubleJump
namespace Adjacent.LastJump
set_option maxHeartbeats 3000000

private theorem lastIndex (P : Nat → Prop) (n : Nat) (ex : ∃ i, i ≤ n ∧ P i) :
    ∃ a, a ≤ n ∧ P a ∧ ∀ i, a < i → i ≤ n → ¬ P i := by
  induction n with
  | zero =>
    obtain ⟨i,h,e⟩ := ex
    exact ⟨i,h,e,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,by intros; omega⟩
    have hn : ¬ P (n+1) := h
    obtain ⟨i,u,e⟩ := ex
    have ne : i ≠ n+1 := by rintro rfl; contradiction
    obtain ⟨a,l,f,g⟩ := ih ⟨i,by omega,e⟩
    refine ⟨a,by omega,f,?_⟩
    intro x hx ux
    by_cases q : x = n+1
    · rwa [q]
    exact g x hx (by omega)

/-- The last jump by at least h overshoots strictly. From a+h on, the
normalized map is the identity. -/
private theorem tail {T h : Nat} {c : Nat → Nat}
    (big : 2*h+2 ≤ T) (gap : 6 ≤ h) (modh : h%3=0) (four : 4+h ≤ c 4)
    (bound : ∀ i, 4 ≤ i → i ≤ T → i ≤ c i ∧ c i ≤ T+1 ∧ c i%3=i%3)
    (basic : ∀ i, h+3 ≤ i → i ≤ T →
      c i ≠ c (i-h) ∧ c (i-1) < max (c i) (c (i-h))) :
    ∃ a, 4 ≤ a ∧ a+h ≤ T ∧ a+h < c a ∧
      (∀ i, a+h ≤ i → i ≤ T → c i=i) ∧
      (∀ i, a < i → i ≤ T → c i+3 ≤ i+h) := by
  obtain ⟨a,u,⟨l,e⟩,last⟩ := lastIndex (fun i => 4 ≤ i ∧ i+h ≤ c i) T
    ⟨4,by omega,by omega,by omega⟩
  have short (i) (hi : a < i) (ui : i ≤ T) : c i+3 ≤ i+h := by
    have := bound i (by omega) ui
    have := last i hi ui
    omega
  have := bound a l u
  have top : a+h ≤ T := by
    apply Classical.byContradiction
    intro bad
    have q := basic (a+1) (by omega) (by omega)
    have := bound (a+1) (by omega) (by omega)
    have := bound (a+1-h) (by omega) (by omega)
    rw [show a+1-1=a by omega] at q
    omega
  have fixed (x) (lx : a+h ≤ x) (ux : x ≤ T) : c x=x := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,hi,⟨li,ne⟩,mx⟩ := lastIndex (fun i => a+h ≤ i ∧ c i ≠ i) T
      ⟨x,ux,lx,bad⟩
    have := bound i (by omega) hi
    have q := basic (i+1) (by omega) (by omega)
    have := mx (i+1) (by omega) (by omega)
    have := short (i+1-h) (by omega) (by omega)
    rw [show i+1-1=i by omega] at q
    omega
  have ne := (basic (a+h) (by omega) top).1
  rw [show a+h-h=a by omega,fixed _ (by omega) top] at ne
  exact ⟨a,l,top,by omega,fixed,short⟩

variable {p j : Nat} {b : Nat → Nat}

/-- Two equal-residue outputs at most M and an output strictly above M
of the preceding residue can be finished together. -/
private theorem finish (H : Model p j b) {M Y Z : Nat}
    (l : 3 ≤ Y) (u : Y ≤ p+2) (lo : Y ≤ M ∧ Y%3=M%3 ∨ Y=Z)
    (pos : 1 ≤ M) (hi : M < Z) (r : M%3=(Z+1)%3) :
    run (b (run Y (M-1))) p=2 := by
  apply finish0 H
  · have := cap Y (M-1); omega
  rcases lo with ⟨le,eq⟩|eq
  · rw [land (by omega) l]; omega
  · rw [fall (by omega)]; omega

/-- The extra transition sends the low endpoint through k-1 while both
other inputs lie in the identity suffix. The next descent aligns the
middle input with the last jump at a. -/
private theorem extra (H : Model p j b)
    {a h k g v t : Nat} (hj : j+h=p+2) (hk : k=a+h) (uk : k ≤ p+2)
    (la : 4 ≤ a) (lh : 6 ≤ h) (lt : t ≤ 1)
    (lv : 3 ≤ v) (vg : v ≤ g) (gr : g%3=0) (vr : v%3=0)
    (ba : b a+t=k+g) (bk : b k+t=k) (bm : b (k-1)+t=k-1+v)
    (fixed : ∀ i, k ≤ i → i ≤ p+2 → b i+t=i)
    (short : ∀ i, a < i → i ≤ p+2 → b i+t+3 ≤ i+h) : Goal p b := by
  have U := (H.bounds a (by omega)).2.1
  let d := 1-t
  let e := h+v-2-t
  let M := k+g-v-2-t
  have de : d+t=1 := by unfold d; omega
  have ee : e+2+t=h+v := by unfold e; omega
  have me : M+v+2+t=k+g := by unfold M; omega
  have fm := fixed (k+v-2) (by omega) (by omega)
  have fg := fixed (k+g-1) (by omega) (by omega)
  have path (x : Nat) (hx : x=p+2 ∨ x=p+1 ∨ x=j) :
      run (b (run (b (run x (p+2-k))) d)) e = a+1 ∨
      run (b (run (b (run x (p+2-k))) d)) e = a ∨
      run (b (run (b (run x (p+2-k))) d)) e = a+g-v+1 := by
    rw [fall (x:=x) (n:=p+2-k) (by omega)]
    rcases hx with q|q|q <;> rw [q]
    · left
      rw [show p+2-(p+2-k)=k by omega,fall (n:=d) (by omega),
          show b k-d=k-1 by omega,fall (by omega)]
      omega
    · right; left
      rw [show p+1-(p+2-k)=k-1 by omega,fall (n:=d) (by omega),
          show b (k-1)-d=k+v-2 by omega,fall (by omega)]
      omega
    · right; right
      rw [show j-(p+2-k)=a by omega,fall (n:=d) (by omega),
          show b a-d=k+g-1 by omega,fall (by omega)]
      omega
  apply first H (p+2-k) [d,e,M-1,p] 2 (by simp [cost]; omega)
  intro x hx
  let i := run (b (run (b (run x (p+2-k))) d)) e
  have cases : i=a+1 ∨ i=a ∨ i=a+g-v+1 := path x hx
  have I := H.bounds i (by omega)
  have A := H.bounds a (by omega)
  apply finish H (Y:=b i) (M:=M) (Z:=b a) I.1 I.2.1 _ (by omega) (by omega) (by omega)
  by_cases q : i=a
  · exact .inr (congrArg b q)
  have := short i (by omega) (by omega)
  left
  omega

theorem goal (H : Model p j b) (high : p+3 < 2*j)
    (res : p%3=0 ∨ p%3=1) (four : j+1 ≤ b 4)
    (apart : ∀ k, p+5-j ≤ k → k ≤ p+2 → b k ≠ b (k+j-(p+2))) :
    Goal p b := by
  apply Classical.byContradiction
  intro no
  let h := p+2-j
  let t := 1-p%3
  let c := fun i => b i+t
  have hp := H.size
  have hj := H.high
  have jr' := jr H
  have eq : j+h=p+2 := by unfold h; omega
  have lh : 6 ≤ h := by omega
  have hr : h%3=0 := by omega
  have lt : t ≤ 1 := by unfold t; omega
  have init : 4+h ≤ c 4 := by unfold c t; omega
  have bound (i) (l : 4 ≤ i) (u : i ≤ p+2) :
      i ≤ c i ∧ c i ≤ p+2+1 ∧ c i%3=i%3 := by
    have := H.bounds i u
    have := H.lower i u l
    unfold c t
    omega
  have basic (i) (l : h+3 ≤ i) (u : i ≤ p+2) :
      c i ≠ c (i-h) ∧ c (i-1) < max (c i) (c (i-h)) := by
    have ne := apart i (by omega) u
    have q := (sandwichIter H no (k:=i) (m:=0) (by omega) u (by omega)).2
    simp only [iter,show i+j-(p+2)=i-h by omega] at ne q
    unfold c
    omega
  obtain ⟨a,la,uk,jump,fixed,short⟩ := tail (by omega) lh hr init bound basic
  let k := a+h
  have hk : k=a+h := rfl
  have bk : c k=k := fixed k (by omega) uk
  have A := bound a la (by omega)
  have B := bound (k-1) (by omega) (by omega)
  have ord := (basic k (by omega) uk).2
  rw [show k-h=a by omega] at ord
  let g := c a-k
  let v := c (k-1)-(k-1)
  have ba : c a=k+g := by unfold g; omega
  have bm : c (k-1)=k-1+v := by unfold v; omega
  have gr : g%3=0 := by omega
  have vr : v%3=0 := by omega
  have vg : v ≤ g := by omega
  by_cases small : v=0
  · let d := h-1-t
    have de : d+1+t=h := by unfold d; omega
    have U := H.bounds a (by omega)
    have S := short (a+1) (by omega) (by omega)
    have R := short (a+g+1) (by omega) (by omega)
    unfold c at bk ba bm S R
    have q := (sandwich2 H no (k:=k) (d:=d) (by omega) uk (by omega)
      (by omega) (by omega) (by rw [show k+j-(p+2)=a by omega]; omega)).2
      (.inl (by omega))
    rw [show k+j-(p+2)=a by omega,show b k-d=a+1 by omega,
        show b (k-1)-d=a by omega,show b a-d=a+g+1 by omega] at q
    omega
  exact no (extra H eq hk uk la lh lt (by omega : 3 ≤ v) vg gr vr ba bk bm fixed short)

#print axioms goal
end Adjacent.LastJump
