import Barrier
namespace Binary
open DoubleJump
variable {p t m : Nat} {b : Nat → Nat}

def Reach (b : Nat → Nat) (t z : Nat) := ∃ u : Word, u.length≤t ∧ Hits b u z
def Covered (b : Nat → Nat) (t : Nat) :=
  ∀ z, 3≤z → z≤t+2 → ∃ u : Word, u.length≤t ∧ Hits b u z ∧ ∀ i < 3, eval b u i≤z

theorem reachable (C : Covered b t) (x : Nat) (hx : x≤t+2) : Reach b t x := by
  by_cases e : x<3
  · exact ⟨[],by simp,x,e,rfl⟩
  obtain ⟨u,l,a,_⟩ := C x (by omega) hx
  exact ⟨u,l,a⟩

theorem fence (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (C : Covered b t) (ht : t≤p) {z : Nat} (R : Reach b t z) : z≤t+2 := by
  apply Classical.byContradiction
  intro high
  obtain ⟨u,l,a⟩ := R
  have build (i : Nat) : ∃ v : Word, i<t →
      v.length≤t ∧ Hits b v (i+3) ∧ ∀ x < 3, eval b v x≤i+3 := by
    by_cases e : i<t
    · obtain ⟨v,H⟩ := C (i+3) (by omega) (by omega)
      exact ⟨v,fun _ => H⟩
    exact ⟨[],fun q => absurd q e⟩
  let V := fun i => Classical.choose (build i)
  have P (i : Nat) (hi : i<t) : (V i).length≤t ∧ Hits b (V i) (i+3) ∧
      ∀ x < 3, eval b (V i) x≤i+3 := Classical.choose_spec (build i) hi
  apply barrier h s no ht (fun i => if i<t then V i else u) (fun i => if i<t then i+3 else z)
  · intro i hi; split
    · exact (P i (by omega)).1
    exact l
  · intro i hi; split <;> omega
  · intro i hi; split
    · exact (P i (by omega)).2.1
    exact a
  intro i hi j hj
  rintro ⟨x,hx,e⟩
  rw [if_pos (show j<t by omega)] at e
  have := (P j (by omega)).2.2 x hx
  split at e <;> omega

theorem escape (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (ht : t<p) : ∃ x ≤ t+2, t+2<b x := by
  apply Classical.byContradiction
  intro trapped
  have v : Valid (t+3) b := by
    intro x hx
    exact Nat.lt_succ_of_le (Nat.le_of_not_lt (fun q => trapped ⟨x,by omega,q⟩))
  obtain ⟨w,z,r⟩ := s
  have S : Sync (t+3) b := ⟨w,z,fun i hi => r i (by omega)⟩
  obtain ⟨u,bad,short⟩ := shortest S
  have := dimension v u bad short
  exact no (shortUpper h u bad (by omega))

theorem climb (C : Covered b t) {x : Nat} (hx : x≤t+2)
    (_L : t+2<b x) {y : Nat} (lo : 3≤y) (hi : y≤b x) :
    Reach b (t+1+(b x-y)) y := by
  obtain ⟨u,l,i,a,e⟩ := reachable C x hx
  refine ⟨u ++ jump b (b x-y),by simp [jump]; omega,i,a,?_⟩
  rw [app,e,jumpEval,descend,if_pos (by omega)]; omega

def Peak (b : Nat → Nat) (t m : Nat) :=
  t<m ∧ (∃ x ≤ t+2, b x=m+2) ∧ ∀ x ≤ t+2, b x≤m+2

theorem nextPeak (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (ht : t<p) : ∃ m ≤ p, Peak b t m := by
  have best (i : Nat) : ∃ x ≤ i, ∀ y ≤ i, b y≤b x := by
    induction i with
    | zero =>
      refine ⟨0,by omega,?_⟩
      intro y hy; rw [show y=0 by omega]; omega
    | succ i ih =>
      obtain ⟨x,hx,H⟩ := ih
      by_cases e : b x≤b (i+1)
      · refine ⟨i+1,by omega,?_⟩
        intro y hy
        by_cases q : y≤i
        · exact Nat.le_trans (H _ q) e
        rw [show y=i+1 by omega]; omega
      refine ⟨x,by omega,?_⟩
      intro y hy
      by_cases q : y≤i
      · exact H _ q
      rw [show y=i+1 by omega]; omega
  obtain ⟨x,hx,H⟩ := best (t+2)
  obtain ⟨y,hy,Y⟩ := escape h s no ht
  have := H y hy
  have := h x (by omega)
  refine ⟨b x-2,by omega,by omega,⟨x,hx,by omega⟩,?_⟩
  intro z hz; have := H z hz; omega

theorem extend (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b) (ht : t≤p) (C : Covered b t) (P : Peak b t m) : Covered b m := by
  obtain ⟨lt,⟨x,hx,X⟩,mx⟩ := P
  intro z l u
  by_cases e : z≤t+2
  · obtain ⟨w,a,d,f⟩ := C z l e
    exact ⟨w,by omega,d,f⟩
  obtain ⟨w,a,i,hi,I⟩ := reachable C x hx
  refine ⟨w ++ jump b (m+2-z),by simp [jump]; omega,⟨i,hi,?_⟩,?_⟩
  · rw [app,I,jumpEval,X,descend,if_pos (by omega)]; omega
  intro j hj
  have E : eval b w j ≤ t+2 := by
    exact fence h s no C ht ⟨w,a,j,hj,rfl⟩
  have := mx _ E
  rw [app,jumpEval,descend]; split <;> omega

theorem gate (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (C : Covered b t) (P : Peak b t m) (hm : m<p) :
    m+2 < b (t+3) ∧ (∀ y ≤ m+2, y≠t+3 → b y≤m+2) ∧
      (∀ y ≤ t+2, t+2<b y → b y=m+2) := by
  have lt := P.1
  have D := extend h s no (by omega) C P
  obtain ⟨x,hx,X⟩ := P.2.1
  have prior (z : Nat) (R : Reach b (m-1) z) : b z≤m+2 := by
    obtain ⟨w,l,i,a,I⟩ := R
    apply fence h s no D (by omega)
    exact ⟨w ++ [true],by simp; omega,i,a,by rw [app,I]; rfl⟩
  have other (y : Nat) (hy : y≤m+2) (ne : y≠t+3) : b y≤m+2 := by
    by_cases e : y≤t+2
    · exact P.2.2 y e
    obtain ⟨w,l,a⟩ := climb C hx (by omega) (y:=y) (by omega) (by omega)
    exact prior y ⟨w,by omega,a⟩
  obtain ⟨v,hv,V⟩ := escape h s no hm
  have E : v=t+3 := by
    by_cases e : v=t+3
    · exact e
    have := other v hv e
    omega
  subst v
  refine ⟨V,other,?_⟩
  intro y hy Y
  have u := P.2.2 y hy
  by_cases e : b y=m+2
  · exact e
  obtain ⟨w,l,a⟩ := climb C hy Y (y:=t+3) (by omega) (by omega)
  have := prior (t+3) ⟨w,by omega,a⟩
  omega

theorem indirect (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (hp : 3≤p) (miss : ∀ x < 3, b x≠p+2) :
    ∃ m, 0<m ∧ m<p ∧ m+2<b 3 ∧ ∃ x < 3, b x=m+2 ∧ ∀ y < 3, y≠x → b y≤2 := by
  obtain ⟨m,u,P⟩ := nextPeak h s no (t:=0) (by omega)
  obtain ⟨x,hx,X⟩ := P.2.1
  have a := miss x (by omega)
  have lt : m<p := by omega
  have C : Covered b 0 := by intro z l r; omega
  obtain ⟨E,_,J⟩ := gate h s no C P lt
  refine ⟨m,P.1,lt,E,x,by omega,X,?_⟩
  intro y hy ne
  have inj := good (b:=b) (w:=[true]) (fun e => no (shortUpper h _ e (by simp; omega)))
  by_cases e : b y≤2
  · exact e
  have eq := J y (by omega) (by omega)
  apply False.elim
  apply ne
  apply inj.2 y hy x (by omega)
  change phase (b y)=phase (b x)
  rw [eq,X]
#print axioms indirect
end Binary
