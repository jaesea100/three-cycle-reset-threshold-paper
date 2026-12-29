import UniformDone
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H : Nat → Nat} {b : Nat → Nat}

structure Model (p m : Nat) (H b : Nat → Nat) : Prop where
  size : 3≤p
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  no : ¬Upper (p+3) b
  miss : ∀ i<3, b i≠p+2
  many : 3≤m
  start : H 0=0
  stop : H m=p
  peak : ∀ i<m, Peak b (H i) (H (i+1))
  cover : ∀ i<m, Covered b (H i)
  one : b 1=H 1+2
  low : ∀ i<3, i≠1 → b i≤2

theorem ordered (P : ∀ i<m, Peak b (H i) (H (i+1))) {i j : Nat}
    (l : i<j) (u : j≤m) : H i<H j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have A := (P j (by omega)).1
    by_cases e : i=j
    · subst i; exact A
    have := ih (by omega) (by omega); omega

theorem modelOf (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2) (one : 3≤b 1)
    (next : b 3<p+2) : ∃ m H, Model p m H b := by
  obtain ⟨hs,F,L,N,Q⟩ := Indirect.exists_block_endpoints v s no hp
  let m := hs.length-1
  let H := fun (i : Nat) => hs[i]?.getD 0
  have h (i : Nat) (u : i≤m) : H i=hs[i]'(by unfold m at u; omega) := by
    unfold H; rw [List.getElem?_eq_getElem (by unfold m at u; omega)]; rfl
  have Z : H 0=0 := by unfold H; rw [← List.head?_eq_getElem?,F]; rfl
  have E : H m=p := by unfold H m; rw [← List.getLast?_eq_getElem?,L]; rfl
  have P (i : Nat) (hi : i<m) : Peak b (H i) (H (i+1)) := by
    rw [h i (by omega),h (i+1) (by omega)]
    exact (Q i (by unfold m at hi; omega)).2.1
  have C (i : Nat) (hi : i<m) : Covered b (H i) := by
    rw [h i (by omega)]
    exact (Q i (by unfold m at hi; omega)).1
  have pos : 0<m := by unfold m; omega
  obtain ⟨d,_,_,_,i,hi,I,O⟩ := indirect v s no hp miss
  have eq : i=1 := by
    apply Classical.byContradiction; intro e
    have := O 1 (by decide) (Ne.symm e); omega
  subst i
  have X := P 0 pos
  rw [Z] at X
  have B : b 1=H 1+2 := by
    obtain ⟨j,hj,J⟩ := X.2.1
    by_cases e : j=1
    · rwa [e] at J
    have := O j (by omega) e
    have := X.1; omega
  have U := miss 1 (by decide)
  have two : 1<m := by
    by_cases e : m=1
    · rw [e] at E; omega
    omega
  have D := ordered P two (Nat.le_refl _)
  have C0 := C 0 pos
  rw [Z] at C0
  change Peak b 0 (H 1) at X
  obtain ⟨_,J,_⟩ := gate v s no C0 X (by omega)
  obtain ⟨j,hj,A⟩ := (P 1 two).2.1
  change b j=H 2+2 at A
  have : H 1<H 2 := (P 1 two).1
  have R : j=3 := by
    apply Classical.byContradiction; intro e
    have := J j hj e; omega
  refine ⟨m,H,hp,v,s,no,miss,?_,Z,E,P,C,B,O⟩
  by_cases e : m=2
  · rw [e] at E; rw [R] at A; omega
  omega

def q (H : Nat → Nat) : Nat → Nat
| 0 => 1
| i+1 => H i+3

namespace Model
variable (M : Model p m H b)
include M

theorem lt {i j : Nat} (l : i<j) (u : j≤m) : H i<H j := ordered M.peak l u

theorem le {i j : Nat} (l : i≤j) (u : j≤m) : H i≤H j := by
  by_cases e : i=j
  · rw [e]; omega
  exact Nat.le_of_lt (M.lt (by omega) u)

theorem ub {i : Nat} (hi : i<m) : H i<p := by rw [← M.stop]; exact M.lt hi (Nat.le_refl _)

theorem gateAt {i : Nat} (hi : i<m) (y : Nat) (hy : y≤H i+2)
    (n : y≠q H i) : b y≤H i+2 := by
  cases i with
  | zero => rw [M.start] at hy ⊢; exact M.low y (by omega) n
  | succ i => exact (gate M.valid M.sync M.no (M.cover i (by omega))
      (M.peak i (by omega)) (M.ub hi)).2.1 y hy n

theorem advance {i : Nat} (hi : i<m) : b (q H i)=H (i+1)+2 := by
  obtain ⟨l,⟨j,hj,E⟩,_⟩ := M.peak i hi
  by_cases e : j=q H i
  · rwa [e] at E
  have := M.gateAt hi j hj e; omega
end Model

def len (H : Nat → Nat) (i : Nat) := H (i+1)-H i
def path (H b : Nat → Nat) : Nat → Word
| 0 => []
| i+1 => path H b i ++ jump b (len H i-1)
def w (H b : Nat → Nat) (m : Nat) := path H b m ++ [true]

namespace Model
variable (M : Model p m H b)
include M

theorem qBound {i : Nat} (u : i≤m) : q H i≤H i+2 := by
  cases i with
  | zero => simp [q]
  | succ i => have := (M.peak i (by omega)).1; rw [q]; omega

theorem length {i : Nat} (u : i≤m) : (path H b i).length=H i := by
  induction i with
  | zero => exact M.start.symm
  | succ i ih =>
    have := (M.peak i (by omega)).1
    rw [path]; simp [jump,ih (by omega),len]; omega

theorem track {i : Nat} (u : i≤m) : eval b (path H b i) 1=q H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := (M.peak i (by omega)).1
    rw [path,app,jumpEval,ih (by omega),M.advance (by omega),q]
    unfold len; rw [Adjacent.fall (by omega)]; omega

theorem last : q H m=H (m-1)+3 ∧ H (m-1)<p ∧ Peak b (H (m-1)) p ∧ Sole b (H (m-1)) := by
  have := M.many
  have G := M.peak (m-1) (by omega)
  have A := M.advance (i:=m-1) (by omega)
  have E : m-1+1=m := by omega
  rw [E,M.stop] at G A
  refine ⟨?_,G.1,G,q H (m-1),M.qBound (by omega),by have := G.1; omega,M.gateAt (by omega)⟩
  exact (congrArg (q H) E.symm).trans (q.eq_2 H (m-1))

theorem law (i : Nat) (u : i≤p+2) (ne : i≠q H m) : Law b i := by
  obtain ⟨E,l,P,S⟩ := M.last
  rw [E] at ne
  have := M.many
  exact exceptLast M.valid M.sync M.no (M.cover _ (by omega)) l S P i u ne

theorem defect : ¬Law b (q H m) ∧ b (q H m)=p+2 := by
  obtain ⟨t,_,l,_,_,_,N,_,Q⟩ := (indirectResidual M.size M.valid M.sync M.no M.miss).defect
  have E : q H m=t+3 := by
    apply Classical.byContradiction; intro e
    exact N (M.law _ (by omega) (Ne.symm e))
  have := M.many
  have := M.start
  have := M.one
  have := M.lt (i:=0) (j:=1) (by omega) (by omega)
  rw [E]; exact ⟨N,Q (by omega)⟩

theorem pattern : Pattern (proj p b (w H b m)) := by
  obtain ⟨E,l,P,S⟩ := M.last
  have := M.many
  have L := (M.length (Nat.le_refl m)).trans M.stop
  have bad := defectBad M.size M.valid M.sync M.no M.miss (M.cover _ (by omega)) P S _ L
    ⟨1,by decide,(M.track (Nat.le_refl m)).trans E⟩
  exact restrictWord M.size M.valid M.no (w H b m) (by simp [w,L]) bad

theorem lag {i c : Nat} (hc : c<3) (n : c≠1) (l : 0<i) (u : i≤m) :
    b (eval b (path H b i) c)<q H i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [path,app,jumpEval,q]
    apply Nat.lt_succ_of_le
    apply M.gateAt (by omega)
    · have := cap (b (eval b (path H b i) c)) (len H i-1)
      by_cases e : i=0
      · subst i
        have : b (eval b (path H b 0) c)≤2 := M.low c hc n
        omega
      have := ih (by omega) (by omega)
      have := M.qBound (i:=i) (by omega); omega
    by_cases e : i=0
    · subst i
      have V := good (w:=path H b 1) (fun e => M.no (shortUpper M.valid _ e
        (by rw [M.length u]; have := M.ub (i:=0+1) (by have := M.many; omega); omega)))
      intro eq
      apply n (V.2 c hc 1 (by decide) _)
      unfold image
      rw [M.track u,show q H 1=3 by rw [q,M.start]]
      rw [path,app,jumpEval,eq]; rfl
    have := ih (by omega) (by omega)
    have := cap (b (eval b (path H b i) c)) (len H i-1)
    have Q : 3≤q H i := by cases i <;> simp [q] <;> omega
    omega
#print axioms lag
end Model
end Binary.Seq
