import Std
namespace DoubleJump

def a (x : Nat) := if x < 2 then x+1 else if x=2 then 0 else x-1
def run (x : Nat) : Nat → Nat
| 0 => x
| n+1 => a (run x n)
def phase (x : Nat) := if x≤2 then x else (4+2*x)%3
theorem descend (x n : Nat) :
    run x n = if x>n+2 then x-n else (phase x+n)%3 := by
  induction n with
  | zero => simp [run,phase];  (repeat' split) <;> omega
  | succ n ih =>
    rw [run,ih]
    unfold a phase
    (repeat' split) <;> omega

def act (b : Nat → Nat) : List Nat → Nat → Nat
| [], x => x
| [n], x => run x n
| n::m::l, x => act b (m::l) (b (run x n))
def cost (l : List Nat) := l.sum + (l.length - 1)
def reset (p : Nat) (b : Nat → Nat) (l : List Nat) (z : Nat) :=
  cost l ≤ 5*p+2 ∧ ∀ x ≤ p+2, act b l x = z

theorem reflection (g j : Nat) (b : Nat → Nat)
    (hg : 4 ≤ g) (hr : g%3=1) (hj : j≤g+1) (hf : (phase j+2*g)%3=2)
    (b0 : b 0=2*g+2) (b1 : b 1=2) (b2 : b 2=g+2) (b3 : b 3=j)
    (bu : b (g+2)=2) :
    reset (2*g) b [2*g,2*g-1,g,g-1,g-1,g,0] 2 := by
  constructor
  · simp [cost]; omega
  intro x hx
  have h0 : run x (2*g) = 0 ∨ run x (2*g) = 1 ∨ run x (2*g) = 2 := by
    rw [descend]; split <;> omega
  have ht : run (2*g+2) (2*g-1) = 3 := by rw [descend]; split <;> omega
  have hu : run (g+2) (2*g-1) = 2 := by rw [descend]; unfold phase;  (repeat' split) <;> omega
  have hc : run 2 (2*g-1) = 0 := by rw [descend]; unfold phase;  (repeat' split) <;> omega
  have hT : run (2*g+2) g = g+2 := by rw [descend]; split <;> omega
  have hU : run (g+2) g = 2 := by rw [descend]; unfold phase;  (repeat' split) <;> omega
  have hJ : run j g = 1 := by rw [descend]; split <;> omega
  have h3 : run (g+2) (g-1) = 3 := by rw [descend]; split <;> omega
  have h2 : run 2 (g-1) = 2 := by rw [descend]; unfold phase;  (repeat' split) <;> omega
  have hj' : run j (g-1) = 0 := by rw [descend]; split <;> omega
  rcases h0 with h | h | h <;>
    simp only [act,h,ht,hu,hc,hT,hU,hJ,h3,h2,hj',b0,b1,b2,b3,bu] <;> rfl
#print axioms reflection

theorem rotate (x n : Nat) : phase (run x n) = (phase x+n)%3 := by
  rw [descend]; unfold phase; (repeat' split) <;> omega

theorem cap (x n : Nat) : run x n ≤ 2 ∨ run x n = x-n := by
  rw [descend]; split <;> omega

set_option maxHeartbeats 2000000
theorem translation (p g j c : Nat) (b : Nat → Nat)
    (hg : 4≤g) (hr : g%3=1) (hl : g<p) (hh : p≤2*g)
    (hj : j<p) (hf : (phase j+p)%3=2) (hs : j≤2 ∨ g+2≤j)
    (hc : c≤2) (hcf : (c+p)%3=1)
    (b0 : b 0=p+2) (b1 : b 1=p+2-g) (b2 : b 2=c) (b3 : b 3=j)
    (valid : ∀ i ≤ p+2, b i ≤ p+2)
    (two : ∀ i ≤ p+2, phase i=2 → (phase (b i)+p)%3=1)
    (zero : ∀ i ≤ g+1, phase i=0 → (phase (b i)+p)%3=2) :
    reset p b ([p,p-1,p%3,p-g-1] ++
      (if j≤2 then [(p+1)%3,p-1,p] else [j-3,p])) 2 := by
  constructor
  · split <;> simp [cost] <;> omega
  intro x hx
  let P := fun i => i≤p+2 ∧ (phase i+p)%3=1
  have next (i k : Nat) (hi : i≤p+2) (hk : (phase i+k)%3=2) : P (b (run i k)) := by
    have h := cap i k
    exact ⟨valid _ (by omega),two _ (by omega) (by rw [rotate]; exact hk)⟩
  have ht : run (p+2) (p-1) = 3 := by rw [descend]; split <;> omega
  have hu : run (p+2-g) (p-1) = 2 := by
    rw [descend]; unfold phase; (repeat' split) <;> omega
  have h0 : run c (p-1) = 0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have h1 : run c (p%3) = 1 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have h3 : run (p+2-g) (p-g-1) = 3 := by rw [descend]; split <;> omega
  have ft : (phase (p+2)+p)%3=2 := by unfold phase; split <;> omega
  have last (i : Nat) (hi : i≤p+2) (he : (phase i+p)%3=2) : run i p=2 := by
    rw [descend]; split <;> omega
  let y := b (run (b (run x p)) (p-1))
  have hy : y=j ∨ y=c ∨ y=p+2 := by
    have h : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
    unfold y
    rcases h with h|h|h <;> simp [h,b0,b1,b2,b3,ht,hu,h0]
  let z := b (run y (p%3))
  have hz : z=p+2-g ∨ P z := by
    unfold z
    rcases hy with h|h|h
    · right; rw [h]; apply next <;> omega
    · left; rw [h,h1,b1]
    · right; rw [h]; apply next <;> omega
  let v := b (run z (p-g-1))
  have hv : v=j ∨ P v := by
    unfold v
    rcases hz with h|⟨h,k⟩
    · left; rw [h,h3,b3]
    · right; apply next <;> omega
  split
  · change run (b (run (b (run v ((p+1)%3))) (p-1))) p=2
    rcases hv with h|⟨h,k⟩
    · have r : run j ((p+1)%3)=0 := by rw [descend]; split <;> omega
      rw [h,r,b0,ht,b3]; exact last j (by omega) hf
    · obtain ⟨l,m⟩ := next v ((p+1)%3) h (by omega)
      have small : b (run v ((p+1)%3)) ≠ p+2 := by intro e; rw [e] at m; omega
      have r : run (b (run v ((p+1)%3))) (p-1)=0 := by rw [descend]; split <;> omega
      rw [r,b0]; exact last _ (by omega) ft
  · change run (b (run v (j-3))) p=2
    rcases hv with h|⟨h,k⟩
    · have r : run j (j-3)=3 := by rw [descend]; split <;> omega
      rw [h,r,b3]; exact last _ (by omega) hf
    · have small : v≤p := by
        unfold phase at k
        split at k <;> omega
      have hcap := cap v (j-3)
      apply last _ (valid _ (by omega))
      apply zero _ (by omega)
      rw [rotate]
      unfold phase at hf
      split at hf <;> omega
#print axioms translation
end DoubleJump
