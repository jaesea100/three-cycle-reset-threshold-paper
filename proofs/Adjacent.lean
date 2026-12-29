import Double
open DoubleJump
namespace Adjacent
set_option maxHeartbeats 1600000

structure Model (p j : Nat) (b : Nat → Nat) : Prop where
  size : 12 ≤ p
  low : 5 ≤ j
  high : j+4 ≤ p
  zero : b 0 = p+2
  one : b 1 = p
  two : b 2 = p+1
  three : b 3 = j
  bounds : ∀ i ≤ p+2, 3 ≤ b i ∧ b i ≤ p+2 ∧ b i % 3 = (i+p+2)%3
  lower : ∀ i ≤ p+2, 4 ≤ i → i+p%3 ≤ b i+1

def Goal (p : Nat) (b : Nat → Nat) := ∃ w t, reset p b w t
variable {p j : Nat} {b : Nat → Nat}

theorem jr (H : Model p j b) : j%3=(p+2)%3 := by
  have hp:=H.size
  have e:=(H.bounds 3 (by omega)).2.2
  rw [H.three] at e
  omega

theorem fall {x n : Nat} (h : n+3≤x) : run x n=x-n := by
  rw [descend]; split <;> omega

theorem land {x n : Nat} (h : x≤n+2) (l : 3≤x) :
    run x n=(4+2*x+n)%3 := by
  rw [descend]; unfold phase; (repeat' split) <;> omega

theorem finish0 (H : Model p j b) {i : Nat} (h : i≤p+2) (f : i%3=0) :
    run (b i) p=2 := by
  obtain ⟨l,u,v⟩:=H.bounds i h
  rw [land (by omega) l]; omega

theorem finish1 (H : Model p j b) {i : Nat} (h : i≤p+2) (f : i%3=1) :
    run (b i) (p-2)=2 := by
  have hp:=H.size
  obtain ⟨l,u,v⟩:=H.bounds i h
  rw [land (by omega) l]; omega

-- If all three cycle images are covered by a suffix, prefix by a^p.
theorem start (H : Model p j b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p::d::w) ≤ 5*p+2)
    (ok : ∀ i, p≤i → i≤p+2 → act b (d::w) i=t) : Goal p b := by
  refine ⟨p::d::w,t,budget,?_⟩
  intro x hx
  have hx' : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  rw [act]; apply ok <;> rcases hx' with h|h|h <;> rw [h] <;>
    simp only [H.zero,H.one,H.two] <;> omega

theorem first (H : Model p j b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p::(p-1)::d::w) ≤ 5*p+2)
    (ok : ∀ i, i=p+2 ∨ i=p+1 ∨ i=j → act b (d::w) i=t) : Goal p b := by
  have hp:=H.size
  apply start H _ _ _ budget
  intro i lo hi
  rw [act]; apply ok
  by_cases e : i=p+2
  · have a : run i (p-1)=3 := by rw [fall (by omega)]; omega
    rw [a,H.three]; omega
  rw [land (by omega) (by omega)]
  have a : (4+2*i+(p-1))%3=0 ∨ (4+2*i+(p-1))%3=2 := by omega
  rcases a with a|a <;> rw [a] <;> simp [H.zero,H.two]

theorem shift (H : Model p j b) {i : Nat} (lo : 4≤i) (hi : i+j≤p+3)
    (f : i%3=1) (w : List Nat) (d : Nat)
    (budget : cost (p::(p-1)::(p+2-i)::d::w) ≤ 5*p+2)
    (ok : ∀ u, u=p+2 ∨ u=b i ∨ u=b (i-1) → act b (d::w) u=2) : Goal p b := by
  have hj:=H.low
  have hr:=jr H
  apply first H _ _ _ budget
  intro x hx
  rw [act]; apply ok
  rcases hx with h|h|h
  · have e : run x (p+2-i)=i := by rw [fall (by omega)]; omega
    rw [e]; omega
  · have e : run x (p+2-i)=i-1 := by rw [fall (by omega)]; omega
    rw [e]; omega
  · have e : run x (p+2-i)=0 := by rw [land (by omega) (by omega)]; omega
    rw [e,H.zero]; omega

theorem left (H : Model p j b) (no : ¬Goal p b) {i : Nat} (lo : 4≤i)
    (hi : i+j≤p+3) (f : i%3=1) : b (i-1)<b i := by
  have hj:=H.low
  obtain ⟨l,u,v⟩:=H.bounds i (by omega)
  obtain ⟨a,c,e⟩:=H.bounds (i-1) (by omega)
  apply Classical.byContradiction
  intro bad
  apply no
  apply shift H lo hi f [p] (b i-1) (by simp [cost]; omega)
  intro x hx
  simp only [act]
  apply finish0 H
  · have := cap x (b i-1); omega
  rcases hx with h|h|h
  · rw [fall (by omega)]; omega
  · rw [land (by omega) (by omega)]; omega
  · rw [fall (by omega)]; omega

theorem returnCut (H : Model p j b) (no : ¬Goal p b) {i : Nat} (lo : 4≤i)
    (hi : i+j≤p+3) (f : i%3=1) (budget : b i+j≤p+i) :
    b (p+5-b i)<j := by
  have hp:=H.size
  have hj:=H.low
  have ht:=H.high
  have hr:=jr H
  have a:=left H no lo hi f
  obtain ⟨l,u,v⟩:=H.bounds i (by omega)
  obtain ⟨al,au,av⟩:=H.bounds (i-1) (by omega)
  obtain ⟨kl,ku,kv⟩:=H.bounds (p+5-b i) (by omega)
  apply Classical.byContradiction
  intro bad
  apply no
  apply shift H lo hi f [j-1,p] (b i-3) (by simp [cost]; omega)
  intro x hx
  let z:=b (run x (b i-3))
  have hz : z=b (p+5-b i) ∨ z=j ∨ z=p+1 := by
    unfold z
    rcases hx with h|h|h
    · have e : run x (b i-3)=p+5-b i := by rw [fall (by omega)]; omega
      rw [e]; omega
    · have e : run x (b i-3)=3 := by rw [fall (by omega)]; omega
      rw [e,H.three]; omega
    · have e : run x (b i-3)=2 := by rw [land (by omega) (by omega)]; omega
      rw [e,H.two]; omega
  change run (b (run z (j-1))) p=2
  apply finish0 H
  · have := cap z (j-1); omega
  by_cases h : z=j
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

theorem large (H : Model p j b) (no : ¬Goal p b) {i : Nat} (lo : 4≤i)
    (hi : i+j≤p+3) (f : i%3=1) : p+2+p%3 < b i+j := by
  have hj:=H.low
  obtain ⟨l,u,v⟩:=H.bounds i (by omega)
  have k:=H.lower (p+5-b i) (by omega) (by omega)
  apply Classical.byContradiction
  intro bad
  have := returnCut H no lo hi f (by omega)
  omega
#print axioms large
end Adjacent
