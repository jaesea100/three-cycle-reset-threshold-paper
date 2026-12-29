import Consecutive
namespace Binary
open DoubleJump

-- Order X and Y by projected image 0 and 1. Only one can have the first gap.
structure DirectCase (p : Nat) (b : Nat → Nat) (X Y : Nat) : Prop where
  size : 12≤p
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  no : ¬Upper (p+3) b
  zero : b 0=p+2
  order : (X=b 1 ∧ Y=b 2) ∨ (X=b 2 ∧ Y=b 1)
  sx : (phase X+p)%3=0
  sy : (phase Y+p)%3=1
  three : slot p b 3=2
  smaller : b 3<p+2

variable {p X Y : Nat} {b : Nat → Nat}

-- Swap 0 and 1 in case 210 so the discrepancy at 3 has magnitude two.
def color (p : Nat) (b : Nat → Nat) (i : Nat) :=
  if slot p b 1=0 then slot p b i else (4+2*slot p b i)%3
def delta (p : Nat) (b : Nat → Nat) (i : Nat) : Int :=
  (color p b i : Int) - ((2+phase i)%3 : Nat)

theorem colorBound (p : Nat) (b : Nat → Nat) (i : Nat) : color p b i < 3 := by
  unfold color; split <;> exact Nat.mod_lt _ (by decide)

theorem DirectCase.base (H : DirectCase p b X Y) :
    slot p b 0=2 ∧ ((slot p b 1=0 ∧ slot p b 2=1) ∨ (slot p b 1=1 ∧ slot p b 2=0)) := by
  constructor
  · have := H.size
    unfold slot; rw [H.zero]; unfold phase; split <;> omega
  have a := H.sx
  have c := H.sy
  rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨a,c⟩
  · exact .inr ⟨c,a⟩

theorem DirectCase.initial (H : DirectCase p b X Y) :
    (∀ i≤2, delta p b i=0) ∧ delta p b 3=2 := by
  obtain ⟨z,A⟩ := H.base
  have E := H.three
  constructor
  · intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> rcases A with ⟨a,c⟩|⟨a,c⟩ <;>
      simp [delta,color,z,a,c,phase]
  rcases A with ⟨a,c⟩|⟨a,c⟩ <;> simp [delta,color,E,a,phase]

theorem DirectCase.range (H : DirectCase p b X Y) :
    X<p+2 ∧ Y<p+2 ∧ (3≤X → (p+2-X)%3=1) ∧ (3≤Y → (p+2-Y)%3=2) := by
  have A := H.valid 1 (by omega)
  have B := H.valid 2 (by omega)
  have C := H.sx
  have D := H.sy
  have hp := H.size
  have R : X≤p+2 ∧ Y≤p+2 := by rcases H.order with h|h <;> omega
  unfold phase at C D
  split at C <;> split at D <;> omega

theorem DirectCase.recur (H : DirectCase p b X Y) (k : Nat) (l : 4≤k) (u : k≤p+2) :
    delta p b k + delta p b (k-(p+2-X)) + delta p b (k-(p+2-Y))=0 := by
  let w := jump b (p+2-k)
  have G (v : Word) (a : v.length≤p) := good (b:=b) (w:=v)
    (fun e => H.no (shortUpper H.valid v e a))
  have B := G (w ++ [true]) (by simp [w,jump]; omega)
  have A := G w (by simp [w,jump]; omega)
  have C : Perm3 (fun i => color p b (eval b w i)) := by
    refine ⟨fun _ _ => colorBound _ _ _,?_⟩
    intro i hi j hj e
    apply B.2 i hi j hj
    unfold image; rw [app,app]
    change phase (b (eval b w i))=phase (b (eval b w j))
    have L := phlt (b (eval b w i))
    have R := phlt (b (eval b w j))
    change color p b (eval b w i)=color p b (eval b w j) at e
    unfold color slot at e
    split at e <;> omega
  have D : Perm3 (fun i => (2+phase (eval b w i))%3) := by
    refine ⟨fun _ _ => Nat.mod_lt _ (by decide),?_⟩
    intro i hi j hj e
    apply A.2 i hi j hj
    change (2+phase (eval b w i))%3=(2+phase (eval b w j))%3 at e
    unfold image
    have := phlt (eval b w i)
    have := phlt (eval b w j)
    omega
  have sum : delta p b (eval b w 0)+delta p b (eval b w 1)+delta p b (eval b w 2)=0 := by
    have c := total C
    have d := total D
    unfold delta
    omega
  have step (i : Nat) (hi : i<3) :
      delta p b (eval b w i)=delta p b (k-(p+2-b i)) := by
    have := H.valid i (by omega)
    rw [jumpEval,descend]
    split
    · congr 1; omega
    rw [H.initial.1 _ (by omega),H.initial.1 _ (by omega)]
  rw [step 0 (by decide),step 1 (by decide),step 2 (by decide),H.zero,Nat.sub_self,Nat.sub_zero] at sum
  rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem deltaSign {k : Nat} (l : 3≤k) :
    (delta p b k = -2 → k%3=1) ∧ (delta p b k = 2 → k%3=0) := by
  have := colorBound p b k
  unfold delta phase
  rw [if_neg (by omega)]
  omega

theorem DirectCase.lead (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y) :
    3≤X ∧ p+2-X < p+2-Y ∧ (p+2-X)%3=1 := by
  obtain ⟨a,c,d,e⟩ := H.range
  by_cases q : p+2-X < p+2-Y
  · exact ⟨by omega,q,d (by omega)⟩
  have f := e (by omega)
  have lt : p+2-Y < p+2-X := by
    by_cases small : X<3
    · omega
    have := d (by omega)
    omega
  let k := 3+(p+2-Y)
  have K : k=3+(p+2-Y) := rfl
  have R := H.recur k (by omega) (by omega)
  rw [H.initial.1 _ (by omega : k-(p+2-X)≤2),show k-(p+2-Y)=3 by omega,H.initial.2] at R
  have := (deltaSign (p:=p) (b:=b) (k:=k) (by omega)).1 (by omega)
  omega

theorem DirectCase.firstBand (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y)
    {g : Nat} (G : g=p+2-X) :
    (∀ i≤g+2, i≠3 → delta p b i=0) ∧ delta p b (g+3)= -2 := by
  obtain ⟨a,c,d⟩ := H.lead extra
  have t := H.range.1
  constructor
  · intro i hi ne
    by_cases e : i≤2
    · exact H.initial.1 _ e
    have R := H.recur i (by omega) (by omega)
    rw [H.initial.1 _ (by omega : i-(p+2-X)≤2),H.initial.1 _ (by omega : i-(p+2-Y)≤2)] at R
    omega
  have R := H.recur (g+3) (by omega) (by omega)
  rw [show g+3-(p+2-X)=3 by omega,H.initial.2,H.initial.1 _ (by omega : g+3-(p+2-Y)≤2)] at R
  omega

theorem DirectCase.spacing (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y)
    {g : Nat} (G : g=p+2-X) :
    (p≤2*g ∧ Y≤2) ∨ (2*g<p ∧ Y=p+2-2*g) := by
  obtain ⟨a,c,d⟩ := H.lead extra
  obtain ⟨low,f⟩ := H.firstBand extra G
  have small := H.range.1
  by_cases q : p+2-Y<2*g ∧ 3≤Y
  · have B := H.range.2.2.2 q.2
    let k := 3+(p+2-Y)
    have K : k=3+(p+2-Y) := rfl
    have R := H.recur k (by omega) (by omega)
    rw [low _ (by omega : k-(p+2-X)≤g+2) (by omega),show k-(p+2-Y)=3 by omega,H.initial.2] at R
    have := (deltaSign (p:=p) (b:=b) (k:=k) (by omega)).1 (by omega)
    omega
  by_cases r : 2*g<p ∧ 2*g<p+2-Y
  · have R := H.recur (2*g+3) (by omega) (by omega)
    rw [show 2*g+3-(p+2-X)=g+3 by omega,f,H.initial.1 _ (by omega : 2*g+3-(p+2-Y)≤2)] at R
    have := (deltaSign (p:=p) (b:=b) (k:=2*g+3) (by omega)).2 (by omega)
    omega
  omega

theorem DirectCase.doubleBand (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y)
    {g : Nat} (G : g=p+2-X) (cut : p≤2*g) (i : Nat) (hi : i≤p+2)
    (n : i≠3) (m : i≠g+3) : delta p b i=0 := by
  have A := (H.firstBand extra G).1
  have B := H.spacing extra G
  by_cases e : i≤g+2
  · exact A i e n
  have R := H.recur i (by omega) hi
  rw [A _ (by omega : i-(p+2-X)≤g+2) (by omega), H.initial.1 _ (by omega : i-(p+2-Y)≤2)] at R
  omega

theorem DirectCase.evenDelta (H : DirectCase p b X Y) (k : Nat) (u : k≤p+2) :
    delta p b k % 2=0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k≤2
    · rw [H.initial.1 _ e]; rfl
    by_cases n : k=3
    · rw [n,H.initial.2]; rfl
    obtain ⟨a,c,_⟩ := H.range
    have G := H.recur k (by omega) u
    have A := ih (k-(p+2-X)) (by omega) (by omega)
    have B := ih (k-(p+2-Y)) (by omega) (by omega)
    omega

theorem DirectCase.phaseTwo (H : DirectCase p b X Y) (k : Nat) (u : k≤p+2)
    (e : phase k=2) : color p b k=1 := by
  have := H.evenDelta k u
  unfold delta at this
  rw [e] at this
  have := colorBound p b k
  omega
#print axioms DirectCase.spacing
#print axioms DirectCase.phaseTwo
end Binary
