import Third
open DoubleJump
namespace Adjacent
set_option maxHeartbeats 3200000
variable {p j : Nat} {b : Nat → Nat}

theorem rimTall (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p+3)
    {i : Nat} (lo : 4≤i) (hi : i+j≤p+3) (f : i%3=1) :
    j+4≤b i ∧ b i≤p ∧ b i%3=p%3 := by
  have jl:=H.low
  have hr:=jr H
  have lt:=large H no lo hi f
  obtain ⟨_,u,v⟩:=H.bounds i (by omega)
  omega

theorem rimWide (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p+3)
    {i : Nat} (lo : 4≤i) (hi : i≤p+2) (f : i%3=1) :
    j+4≤b i ∧ b i≤p ∧ b i%3=p%3 := by
  by_cases a : i+j≤p+3
  · exact rimTall H no hj lo a f
  have t:=H.lower i hi lo
  have h:=jr H
  obtain ⟨_,u,v⟩:=H.bounds i hi
  omega

theorem lastTriple (H : Model p j b) {i : Nat} (ie : i+j=p+3)
    (d : Nat) (w : List Nat)
    (budget : cost (p::(j-1)::d::w) ≤ 5*p+2)
    (ok : ∀ x, x=b (i-2) ∨ x=b (i-1) ∨ x=b i → act b (d::w) x=2) : Goal p b := by
  have ht:=H.high
  have jl:=H.low
  apply start H _ _ _ budget
  intro x lo hi
  rw [act,fall (by omega)]
  apply ok
  have e : x-(j-1)=i-2 ∨ x-(j-1)=i-1 ∨ x-(j-1)=i := by omega
  rcases e with h|h|h <;> rw [h] <;> simp

theorem highEnd (H : Model p j b) {c z : Nat} (cl : 3≤c) (ck : c<j)
    (cr : c%3=(p+1)%3) (hz : z=c ∨ (j+4≤z ∧ z≤p ∧ z%3=p%3)) :
    run (b (run z (j-2))) p=2 := by
  have jl:=H.low
  have hr:=jr H
  have ht:=H.high
  apply finish0 H
  · have := cap z (j-2); omega
  rcases hz with h|h
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

theorem upperB (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p+3)
    {i k : Nat} (ie : i+j=p+3) (hk : k+b i=p+5)
    (il : 4≤i) (ir : i%3=1)
    (ck : b k<j) (big : b (i-1)+k≤b (i-2)) : Goal p b := by
  have jl:=H.low
  have hr:=jr H
  obtain ⟨zl,zu,zr⟩:=rimTall H no hj il (by omega) ir
  obtain ⟨cl,cu,cr⟩:=H.bounds k (by omega)
  obtain ⟨al,au,ar⟩:=H.bounds (i-1) (by omega)
  obtain ⟨bl,bu,br⟩:=H.bounds (i-2) (by omega)
  obtain ⟨d,dd⟩ : ∃ d : Nat, d≤p+2 ∧ d+k=b (i-2) ∧ d%3=j%3 ∧ d+4≤b i ∧ b (i-1)≤d := by
    exact ⟨b (i-2)-k,by omega⟩
  apply lastTriple H ie d [j-2,p] (by simp [cost]; omega)
  intro x hx
  let z:=b (run x d)
  have hz : z=b k ∨ (j+4≤z ∧ z≤p ∧ z%3=p%3) := by
    unfold z
    rcases hx with h|h|h
    · left; rw [fall (by omega),show x-d=k by omega]
    · right
      have e : run x d=1 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.one]; omega
    · right
      rw [fall (by omega)]
      apply rimWide H no hj <;> omega
  exact highEnd H cl ck (by omega) hz

theorem lowEnd (H : Model p j b) {z w : Nat} (xl : j+4≤b 4) (xr : b 4%3=p%3)
    (wl : j+4≤w) (wu : w≤p) (wr : w%3=p%3) (hz : z=p ∨ z=w ∨ z=p+1) :
    run (b (run (b (run z (p-3))) j)) (p-2)=2 := by
  have jl:=H.low
  have hr:=jr H
  have ht:=H.high
  obtain ⟨_,xu,_⟩:=H.bounds 4 (by omega)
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

theorem lowBoth (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p+3)
    {i k : Nat} (ie : i+j=p+3) (hk : k+b i=p+5)
    (il : 4≤i) (ir : i%3=1)
    (smallA : b (i-1)+k<b i+4) (smallB : b (i-2)<b (i-1)+k) : Goal p b := by
  have jl:=H.low
  have hr:=jr H
  obtain ⟨xl,xu,xr⟩:=rimTall H no hj (i:=4) (by omega) (by omega) (by omega)
  obtain ⟨zl,zu,zr⟩:=rimTall H no hj il (by omega) ir
  obtain ⟨al,au,ar⟩:=H.bounds (i-1) (by omega)
  obtain ⟨bl,bu,br⟩:=H.bounds (i-2) (by omega)
  obtain ⟨m,hm⟩ : ∃ m : Nat, b (i-1)≤m ∧ b (i-2)≤m+2 ∧ 4+m≤b i ∧ m%3=j%3 := by
    have a : b (i-1)%3=j%3 := by omega
    have c : b (i-2)%3=(j+2)%3 := by omega
    have u : b (i-1)+4≤b i := by omega
    have v : b (i-2)+2≤b i := by omega
    clear smallA smallB hk ar br zr hr
    by_cases e : b (i-2)≤b (i-1)+2
    · exact ⟨b (i-1),by omega⟩
    exact ⟨b (i-2)-2,by omega⟩
  clear smallA smallB hk
  obtain ⟨wl,wu,wr⟩:=rimWide H no hj (i:=b i-m) (by omega) (by omega) (by omega)
  apply lastTriple H ie m [p-3,j,p-2] (by simp [cost]; omega)
  intro x hx
  let z:=b (run x m)
  have hz : z=p ∨ z=b (b i-m) ∨ z=p+1 := by
    unfold z
    rcases hx with h|h|h
    · have e : run x m=2 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.two]; omega
    · have e : run x m=1 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.one]; omega
    · rw [fall (by omega),h]; omega
  exact lowEnd H xl xr wl wu wr hz

theorem upperA (H : Model p j b) (no : ¬Goal p b) (hj : 2*j≤p+3)
    {i k : Nat} (ie : i+j=p+3) (hk : k+b i=p+5)
    (il : 4≤i) (ir : i%3=1) (ku : k≤j)
    (ck : b k<j) (space : b i+4≤b (i-1)+k) : Goal p b := by
  have hp:=H.size
  have jl:=H.low
  have hr:=jr H
  obtain ⟨zl,zu,zr⟩:=rimTall H no hj il (by omega) ir
  obtain ⟨cl,cu,cr⟩:=H.bounds k (by omega)
  obtain ⟨al,au,ar⟩:=H.bounds (i-1) (by omega)
  obtain ⟨d,dd⟩ : ∃ d : Nat, d≤p+2 ∧ d+k=b i ∧ d%3=(p+1)%3 ∧ d+4≤b (i-1) := by
    exact ⟨b i-k,by omega⟩
  apply shift H il (by omega) ir [j-2,p] d (by simp [cost]; omega)
  intro x hx
  let z:=b (run x d)
  have hz : z=b k ∨ (j+4≤z ∧ z≤p ∧ z%3=p%3) := by
    unfold z
    rw [fall (by omega)]
    by_cases h : x=b i
    · left; rw [show x-d=k by omega]
    right
    apply rimWide H no hj <;> omega
  exact highEnd H cl ck (by omega) hz

theorem halfPlus (H : Model p j b) (hj : 2*j≤p+3) : Goal p b := by
  apply Classical.byContradiction
  intro no
  have hp:=H.size
  have jl:=H.low
  have hr:=jr H
  let i:=p+3-j
  have ie : i+j=p+3 := by unfold i; omega
  have il : 4≤i := by omega
  have ir : i%3=1 := by omega
  have big:=large H no il (by omega) ir
  obtain ⟨_,zu,zr⟩:=rimTall H no hj il (by omega) ir
  let k:=p+5-b i
  have hk : k+b i=p+5 := by unfold k; omega
  have ku : k≤j := by omega
  have ck : b k<j := returnCut H no il (by omega) ir (by omega)
  apply no
  by_cases highA : b i+4≤b (i-1)+k
  · exact upperA H no hj ie hk il ir ku ck highA
  by_cases highB : b (i-1)+k≤b (i-2)
  · exact upperB H no hj ie hk il ir ck highB
  exact lowBoth H no hj ie hk il ir (by omega) (by omega)

theorem half (H : Model p j b) (hj : 2*j≤p) : Goal p b :=
  halfPlus H (by omega)

#print axioms halfPlus
#print axioms half
end Adjacent
