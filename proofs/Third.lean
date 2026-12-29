import Adjacent
open DoubleJump
namespace Adjacent
set_option maxHeartbeats 3000000
variable {p j : Nat} {b : Nat → Nat}

theorem right (H : Model p j b) (no : ¬Goal p b) : b 5 ≤ b 4+1 := by
  have hj:=H.low
  have ht:=H.high
  have hr:=jr H
  obtain ⟨l,u,v⟩:=H.bounds 4 (by omega)
  obtain ⟨a,c,e⟩:=H.bounds 5 (by omega)
  apply Classical.byContradiction
  intro bad
  apply no
  apply first H (p-3) [b 4,p-2] 2 (by simp [cost]; omega)
  intro x hx
  let z:=b (run x (p-3))
  have hz : z=b 5 ∨ z=b 4 ∨ z=p+1 := by
    unfold z
    rcases hx with h|h|h
    · have w : run x (p-3)=5 := by rw [fall (by omega)]; omega
      rw [w]; omega
    · have w : run x (p-3)=4 := by rw [fall (by omega)]; omega
      rw [w]; omega
    · have w : run x (p-3)=2 := by rw [land (by omega) (by omega)]; omega
      rw [w,H.two]; omega
  change run (b (run z (b 4))) (p-2)=2
  apply finish1 H
  · have := cap z (b 4); omega
  by_cases h : z=b 4
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

theorem triple (H : Model p j b) (d : Nat) (w : List Nat)
    (budget : cost (p::(p-3)::d::w) ≤ 5*p+2)
    (ok : ∀ x, x=j ∨ x=b 4 ∨ x=b 5 → act b (d::w) x=2) : Goal p b := by
  have hp:=H.size
  apply start H _ _ _ budget
  intro x lo hi
  rw [act,fall (by omega)]
  apply ok
  have e : x-(p-3)=3 ∨ x-(p-3)=4 ∨ x-(p-3)=5 := by omega
  rcases e with h|h|h <;> rw [h] <;> simp [H.three]

theorem tall (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p)
    {i : Nat} (lo : 4≤i) (hi : i+j≤p+3) (f : i%3=1) :
    j+4≤b i ∧ b i≤p ∧ b i%3=p%3 := by
  have jl:=H.low
  have hr:=jr H
  have lt:=large H no lo hi f
  obtain ⟨_,u,v⟩:=H.bounds i (by omega)
  omega

theorem fifth (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p) :
    p+3 < b 5+j := by
  have hp:=H.size
  have jl:=H.low
  have hr:=jr H
  have lt:=large H no (i:=4) (by omega) (by omega) (by omega)
  obtain ⟨xl,xu,xr⟩:=tall H no hj (i:=4) (by omega) (by omega) (by omega)
  obtain ⟨yl,yu,yr⟩:=H.bounds 5 (by omega)
  apply Classical.byContradiction
  intro bad
  let m:=max j (b 5-2)
  have hm : j≤m ∧ b 5≤m+2 ∧ 4+m≤b 4 ∧ m%3=j%3 ∧ m+j≤p+5 := by
    unfold m; omega
  obtain ⟨wl,wu,wr⟩:=tall H no hj (i:=b 4-m) (by omega) (by omega) (by omega)
  apply no
  apply triple H m [p-3,j,p-2] (by simp [cost]; omega)
  intro x hx
  let z:=b (run x m)
  have hz : z=p ∨ z=b (b 4-m) ∨ z=p+1 := by
    unfold z
    rcases hx with h|h|h
    · have e : run x m=1 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.one]; omega
    · rw [fall (by omega),h]; omega
    · have e : run x m=2 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.two]; omega
  let y:=b (run z (p-3))
  have hy : y=j ∨ y=p ∨ y=b 4 := by
    have e : run z (p-3)=3 ∨ run z (p-3)=1 ∨ run z (p-3)=4 := by
      by_cases h : z≤p-1
      · rw [land (by omega) (by omega)]; omega
      rw [fall (by omega)]; omega
    unfold y
    rcases e with h|h|h <;> rw [h] <;> simp [H.three,H.one]
  change run (b (run y j)) (p-2)=2
  apply finish1 H
  · have := cap y j; omega
  by_cases h : y=j
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

-- Every source of class 1 above the cycle has a high image.
theorem wide (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p)
    {i : Nat} (lo : 4≤i) (hi : i≤p+2) (f : i%3=1) :
    j+4≤b i ∧ b i≤p ∧ b i%3=p%3 := by
  by_cases a : i+j≤p+3
  · exact tall H no hj lo a f
  have t:=H.lower i hi lo
  have h:=jr H
  obtain ⟨_,u,v⟩:=H.bounds i hi
  omega

theorem secondFinish (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p)
    {i k : Nat} (ie : i+j=p+3) (hk : k+b i=p+5)
    (il : 4≤i) (ir : i%3=1) (ku : k≤j)
    (ck : b k<j) (space : j+8≤2*k) : Goal p b := by
  have hp:=H.size
  have jl:=H.low
  have hr:=jr H
  obtain ⟨zl,zu,zr⟩:=tall H no hj il (by omega) ir
  obtain ⟨cl,cu,cr⟩:=H.bounds k (by omega)
  have a:=H.lower (i-1) (by omega) (by omega)
  obtain ⟨al,au,ar⟩:=H.bounds (i-1) (by omega)
  let d:=b i-k
  have dd : d≤p+2 ∧ d+k=b i ∧ d%3=(p+1)%3 ∧ d+4≤b (i-1) := by
    unfold d; omega
  apply shift H il (by omega) ir [j-2,p] d (by simp [cost]; omega)
  intro x hx
  let z:=b (run x d)
  have hz : z=b k ∨ (j+4≤z ∧ z≤p ∧ z%3=p%3) := by
    unfold z
    rw [fall (by omega)]
    by_cases h : x=b i
    · left; rw [show x-d=k by omega]
    right
    apply wide H no hj <;> omega
  change run (b (run z (j-2))) p=2
  apply finish0 H
  · have := cap z (j-2); omega
  by_cases h : z=b k
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

theorem twoFifths (H : Model p j b) (size : 5*j≤2*p) : Goal p b := by
  have hj : 2*j≤p := by omega
  apply Classical.byContradiction
  intro no
  have hp:=H.size
  have jl:=H.low
  have hr:=jr H
  have yup:=right H no
  have ylo:=fifth H no hj
  obtain ⟨xl,xu,xr⟩:=tall H no hj (i:=4) (by omega) (by omega) (by omega)
  obtain ⟨yl,yu,yr⟩:=H.bounds 5 (by omega)
  let i:=p+3-j
  have ih : 4≤i ∧ i+j≤p+3 ∧ i%3=1 ∧ j≤i := by unfold i; omega
  obtain ⟨zl,zu,zr⟩:=tall H no hj ih.1 ih.2.1 ih.2.2.1
  have zb:=large H no ih.1 ih.2.1 ih.2.2.1
  let k:=p+5-b i
  have hk : 5≤k ∧ k≤j ∧ k%3=2 := by unfold k; omega
  have ck : b k<j := returnCut H no ih.1 ih.2.1 ih.2.2.1 (by omega)
  obtain ⟨cl,cu,cr⟩:=H.bounds k (by omega)
  by_cases space : j+8≤2*k
  · apply no
    exact secondFinish H no hj (show i+j=p+3 by unfold i; omega)
      (show k+b i=p+5 by unfold k; omega) ih.1 ih.2.2.1 hk.2.1 ck space
  let d:=b 5-k
  have hd : j≤d ∧ d%3=j%3 ∧ d+4≤b 4 ∧ b 5-d=k := by unfold d; omega
  obtain ⟨wl,wu,wr⟩:=tall H no hj (i:=b 4-d) (by omega) (by omega) (by omega)
  apply no
  apply triple H d [j-2,p] (by simp [cost]; unfold d; omega)
  intro x hx
  let z:=b (run x d)
  have hz : z=p ∨ z=b (b 4-d) ∨ z=b k := by
    unfold z
    rcases hx with h|h|h
    · have e : run x d=1 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.one]; omega
    · rw [fall (by omega),h]; omega
    · rw [fall (by omega),h,hd.2.2.2]; omega
  change run (b (run z (j-2))) p=2
  apply finish0 H
  · have := cap z (j-2); omega
  by_cases h : z=b k
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

theorem third (H : Model p j b) (hj : 3*j≤p) : Goal p b :=
  twoFifths H (by omega)

#print axioms twoFifths
#print axioms third
end Adjacent
