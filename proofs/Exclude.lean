import Groups
namespace Groups
open DoubleJump Binary
variable {p g e A B r x y z : Nat} {b : Nat → Nat}

structure Link (p g e A B : Nat) : Prop where
  a : A=(p+2-3)%g
  c : B=(p+2-e-3)%g

theorem Link.info (H : Setup p g e b) (L : Link p g e A B) :
    A<g ∧ B<g ∧ A≠B ∧ (A=B+e ∨ A+g=B+e) := by
  have hg := H.hg
  have hp := H.hp
  have he := H.he
  have a : A<g := L.a ▸ Nat.mod_lt _ (by omega)
  have c : B<g := L.c ▸ Nat.mod_lt _ (by omega)
  have E : A=(B+e)%g := by
    rw [L.a,L.c,Nat.mod_add_mod,show p+2-e-3+e=p+2-3 by omega]
  by_cases q : B+e<g
  · rw [Nat.mod_eq_of_lt q] at E; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at E
  omega

theorem incompatible (h : InG g A x) (ne : A≠B) : ¬InG g B x :=
  fun q => ne (h.2.symm.trans q.2)

theorem Setup.edge (H : Setup p g e b) (L : Link p g e A B) (lo : 3≤r) (hi : r≤g+2) :
    ∃ W, Facts g (r+g) (b (r+g)) (b r) W ∧ InG g A W ∧
      (r=3 → W=b 2) ∧ (r=4 → W=b 1) := by
  have hg := H.hg
  have hp := H.hp
  have hr := H.hr
  have F := H.swapRow (k:=r+g) (by omega) (by omega)
  have U : run (p+2-g) (p+2-(r+g))=r := by rw [descend,if_pos (by omega)]; omega
  let q := run (p+2-2*g) (p+2-(r+g))
  have E : q=(4+2*(p+2-2*g)+(p+2-(r+g)))%3 := by
    unfold q; rw [descend,if_neg (by omega)]; unfold phase; split <;> omega
  rw [U] at F
  refine ⟨b q,F,?_,fun h => by rw [show q=2 by omega],fun h => by rw [show q=1 by omega]⟩
  have V : b q=p+2 ∨ b q=p+2-g ∨ b q=p+2-2*g := by
    have : q=0 ∨ q=1 ∨ q=2 := by omega
    by_cases h : e=2 <;> rcases this with hq|hq|hq <;> simp [hq,H.b0,H.b1,H.b2,h]
  refine ⟨by omega,?_⟩
  rw [L.a]
  rcases V with h|h|h
  · rw [h]
  · rw [h]; exact (modStep (by omega)).symm
  rw [h]; exact (modTwice (by omega)).symm

theorem Setup.hitChain (H : Setup p g e b) (L : Link p g e A B) (lo : 3≤r) (hi : r≤g+2)
    (m : Nat) (u : r+m*g≤p+2) (hit : b (r+m*g)=p+2-e) :
    (r=3 ∧ B=g-1 ∧ (3≤b 3 → InG g B (b 3)) ∧
      ¬InG g A (b 3) ∧ ¬InG g A (b (3+g))) ∨
      (InG g B (b r) ∧ InG g B (b (r+g))) := by
  have hg := H.hg
  have hp := H.hp
  have hr := H.hr
  have he := H.he
  obtain ⟨a,c,ne,_⟩ := Link.info H L
  have M : InG g B (b (r+m*g)) := by rw [hit]; exact ⟨by omega,L.c.symm⟩
  by_cases t : r+2*g≤p+2
  · have F := H.whole (k:=r+2*g) (by omega) t
    rw [show r+2*g-g=r+g by omega,show r+2*g-2*g=r by omega] at F
    have q := H.push r lo m u M c
    by_cases w : B+g+3<r+2*g-1
    · obtain ⟨E,V⟩ := F.full B w
      right
      rcases q with q|q|q
      · exact ⟨q,V.mpr q⟩
      · exact ⟨V.mp q,q⟩
      exact ⟨V.mp (E.mp q),E.mp q⟩
    have rr : r=3 := by omega
    subst r
    have outside (R : Nat) (l : R<B) :
        ¬InG g R (b 3) ∧ ¬InG g R (b (3+g)) := by
      obtain ⟨E,V⟩ := F.full R (by omega)
      have n : ¬InG g R (b (3+g)) := by
        intro h
        rcases q with q|q|q
        · exact incompatible q (by omega : B≠R) (V.mp h)
        · exact incompatible q (by omega : B≠R) h
        exact incompatible q (by omega : B≠R) (E.mpr h)
      exact ⟨fun h => n (V.mpr h),n⟩
    left
    refine ⟨rfl,by omega,?_,outside A (by omega)⟩
    intro h
    have := Nat.mod_lt (b 3-3) (by omega : 0<g)
    by_cases q : (b 3-3)%g<B
    · exact False.elim ((outside _ q).1 ⟨h,rfl⟩)
    exact ⟨h,by omega⟩
  have mlo : m<2 := by
    by_cases q : m<2
    · exact q
    have := Nat.mul_le_mul_right g (by omega : 2≤m)
    omega
  obtain ⟨W,F,D,_⟩ := H.edge L lo hi
  have notB := incompatible D ne
  have bad : ¬(r+g≤B+g+4 ∧ (r+g≤B+4 ∨ (p+2-e)%3=(B+2)%3)) := by
    intro q
    have E := L.c
    by_cases l : 2*g+3≤p+2-e
    · rw [modTwice l,Nat.mod_eq_of_lt (by omega)] at E
      omega
    rw [modStep (by omega : g+3≤p+2-e),Nat.mod_eq_of_lt (by omega)] at E
    omega
  right
  have : m=0 ∨ m=1 := by omega
  rcases this with rfl|rfl
  · simp only [Nat.zero_mul,Nat.add_zero] at M hit
    refine ⟨M,?_⟩
    apply Classical.byContradiction
    intro n
    have Q := F.swap.solo hr c M n notB
    rw [hit] at Q
    exact bad Q
  simp only [Nat.one_mul] at M hit
  refine ⟨?_,M⟩
  apply Classical.byContradiction
  intro n
  have Q := F.solo hr c M n notB
  rw [hit] at Q
  exact bad Q

theorem Setup.second (H : Setup p g e b) : b 2%3=(p+2-e)%3 := by
  have := H.hr
  have := H.hp
  rcases H.he with h|h <;> rw [H.b2,h] <;> simp <;> omega

theorem Setup.boundary (H : Setup p g e b) (L : Link p g e A B)
    (m : Nat) (u : 3+m*g≤p+2) (hit : b (3+m*g)=p+2-e) :
    A≠p%3 ∧ (3≤b 3 → (b 3-3)%g≠p%3) := by
  have hg := H.hg
  have hp := H.hp
  have hr := H.hr
  have he := H.he
  obtain ⟨a,c,ne,V⟩ := Link.info H L
  obtain ⟨W,F,D,E,_⟩ := H.edge L (r:=3) (by omega) (by omega)
  have w := E rfl
  have M : W%3=(p+2-e)%3 := w ▸ H.second
  have C := H.hitChain L (r:=3) (by omega) (by omega) m u hit
  have J : 3≤b 3 → (b 3-3)%g=B := by
    intro h
    rcases C with q|q
    · exact (q.2.2.1 h).2
    exact q.1.2
  have P : ¬InG g A (b 3) ∧ ¬InG g A (b (3+g)) := by
    rcases C with q|q
    · exact q.2.2.2
    exact ⟨incompatible q.1 (Ne.symm ne),incompatible q.2 (Ne.symm ne)⟩
  have A' := (F.rot.rot.solo hr a D P.2 P.1).2
  have B' : B=g-1 ∨ W%3=(B+2)%3 := by
    rcases C with q|q
    · exact .inl q.2.1
    have := F.duo hr c q.2 q.1 (incompatible D ne) D.1
    omega
  suffices A≠p%3 ∧ B≠p%3 from ⟨this.1,fun h => (J h).symm ▸ this.2⟩
  clear J
  rcases he with h|h <;> omega

theorem Setup.exceptional (H : Setup p g e b) (L : Link p g e A B)
    (ae : A=0) (eq : e=1) (d : p%3=2) : InG g A (b 3) := by
  have hg := H.hg
  have hp := H.hp
  have hr := H.hr
  have F := H.whole (k:=3+2*g) (by omega) (by omega)
  rw [show 3+2*g-g=3+g by omega,show 3+2*g-2*g=3 by omega] at F
  obtain ⟨W,G,D,E,_⟩ := H.edge L (r:=3) (by omega) (by omega)
  have M : W%3=(p+2-e)%3 := by rw [E rfl]; exact H.second
  apply Classical.byContradiction
  intro n
  have N : ¬InG g A (b (3+g)) := fun h => n ((F.full A (by omega)).2.mp h)
  have := (G.rot.rot.solo hr (by omega) D N n).2
  omega

theorem Setup.mid (H : Setup p g e b) (L : Link p g e A B) (lo : 4≤r) (hi : r≤g+2)
    (m : Nat) (u : r+m*g≤p+2) (hit : b (r+m*g)=p+2-e) :
    A=0 ∧ r=4 ∧ p%3=2 ∧ InG g A (b 3) := by
  have hg := H.hg
  have hp := H.hp
  have hr := H.hr
  have he := H.he
  obtain ⟨a,c,ne,V⟩ := Link.info H L
  obtain ⟨W,F,D,_,E⟩ := H.edge L (by omega : 3≤r) hi
  have C := H.hitChain L (by omega : 3≤r) hi m u hit
  rcases C with C|⟨x,y⟩
  · omega
  have A' := F.rot.rot.solo hr a D (incompatible y (Ne.symm ne)) (incompatible x (Ne.symm ne))
  have B' := F.duo hr c y x (incompatible D ne) D.1
  have eq : e=1 ∧ A=0 ∧ r=4 := by omega
  have w := E eq.2.2
  rw [H.b1,if_neg (by omega)] at w
  have d : p%3=2 := by omega
  exact ⟨eq.2.1,eq.2.2,d,H.exceptional L eq.2.1 eq.1 d⟩

theorem Setup.miss (H : Setup p g e b) (hx : x=p+2 ∨ x=b 3) (u : x≤p+2)
    (ph : (phase x+p)%3=2) : b (run x (p%3))≠p+2-e := by
  have hg := H.hg
  have hp := H.hp
  have he := H.he
  intro hit
  rw [descend] at hit
  split at hit
  · rename_i l
    let r := 3+(x-p%3-3)%g
    let m := (x-p%3-3)/g
    have E : r+m*g=x-p%3 := by
      unfold r m
      rw [Nat.mul_comm _ g]
      have := Nat.mod_add_div (x-p%3-3) g
      omega
    have R : 3≤r ∧ r≤g+2 := by
      unfold r; have := Nat.mod_lt (x-p%3-3) (by omega : 0<g); omega
    let A := (p+2-3)%g
    let B := (p+2-e-3)%g
    have L : Link p g e A B := ⟨rfl,rfl⟩
    rw [← E] at hit
    have M : (x-3)%g=(r-3+p%3)%g := by
      rw [show x-3=r-3+p%3+m*g by omega,Nat.add_mul_mod_self_right]
    by_cases q : r=3
    · rw [q,Nat.sub_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega : p%3<g)] at M
      rw [q] at hit
      have C := H.boundary L m (by omega) hit
      rcases hx with a|a
      · rw [a] at M; exact C.1 M
      rw [a] at M; exact C.2 (by omega) M
    obtain ⟨a,c,d,j⟩ := H.mid L (by omega : 4≤r) R.2 m (by omega) hit
    rw [Nat.mod_eq_of_lt (by omega : r-3+p%3<g)] at M
    have X : (x-3)%g=A := by rcases hx with q|q <;> rw [q]; exact j.2
    omega
  rw [show (phase x+p%3)%3=2 by omega,H.b2] at hit
  split at hit <;> omega

#print axioms Setup.miss
end Groups
