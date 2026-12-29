import Fixed
import FirstOne
import DirectFinal
import UniformPath
namespace Binary
open DoubleJump
variable {p d : Nat} {b : Nat → Nat}

theorem Grid.second (G : Grid b d p) (lt : d<p) : Peak b d (d+d) := by
  induction G with
  | start => omega
  | @step t g P ih =>
    by_cases e : d<t
    · exact ih e
    have Q : t=d := by
      cases g with
      | start => omega
      | step => omega
    rwa [Q] at P

def IndirectShape (p : Nat) (b : Nat → Nat) :=
  (b 0≤2 ∧ b 2≤2 ∧ 3≤b 1 ∧ b 1+3≤b 3 ∧ b 3%3=b 1%3) ∨
  (∃ d, 2≤d ∧ d<p ∧ p%d=0 ∧ d%3≠0 ∧ Grid b d p ∧ b 3=d+d+2 ∧
    ∃ i<3, i≠1 ∧ b i=d+2 ∧ ∀ j<3, j≠i → b j≤2)

theorem indirectShape (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2) : IndirectShape p b := by
  obtain ⟨t,l,_,_,_,_,_,R⟩ := uniqueDefect h s no hp miss
  have L := R 3 (by omega) (by omega)
  unfold Law at L
  rw [show phase 3=1 by decide] at L
  by_cases low : b 1≤2
  · right
    obtain ⟨d,D,u,M,G,i,hi,I,O⟩ := uniformJump hp h s no miss low
    have P : Peak b 0 d := by
      refine ⟨by omega,⟨i,by omega,I⟩,?_⟩
      intro y hy
      by_cases e : y=i
      · rw [e]; omega
      have := O y (by omega) e; omega
    obtain ⟨_,J,_⟩ := gate h s no (by intro z a c; omega) P u
    obtain ⟨y,hy,H⟩ := (G.second u).2.1
    have E : y=3 := by
      apply Classical.byContradiction
      intro e
      have := J y hy e; omega
    subst y
    have ne : i≠1 := by intro e; subst i; omega
    refine ⟨d,D,u,M,?_,G,H,i,hi,ne,I,O⟩
    intro z
    have base : Perm3 (fun a => phase (b a)) :=
      good (w:=[true]) (fun a => no (shortUpper h _ a (by simp; omega)))
    apply ne (base.2 i hi 1 (by decide) _)
    change phase (b i)=phase (b 1)
    rw [I,← L,H]
    unfold phase; (repeat' split) <;> omega
  left
  obtain ⟨m,hm,_,A,i,hi,I,O⟩ := indirect h s no hp miss
  have E : i=1 := by
    apply Classical.byContradiction
    intro e
    exact low (O 1 (by decide) (Ne.symm e))
  subst i
  refine ⟨O 0 (by decide) (by decide),O 2 (by decide) (by decide),by omega,?_⟩
  unfold phase at L
  (repeat' split at L) <;> omega

theorem indirectOutside (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (miss : ∀ i<3, b i≠p+2)
    (outside : b 3≤5 ∨ (b 1≤2 ∧ (b 3%2=1 ∨ ∀ d, 2≤d → d<p → p%d≠0))) :
    Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  rcases indirectShape hp h s no miss with A|⟨d,D,u,M,_,_,H,_⟩
  · omega
  rcases outside with _|⟨_,_ | R⟩
  · omega
  · omega
  exact R _ D u M
#print axioms indirectShape
#print axioms indirectOutside

structure IndirectResidual (p : Nat) (b : Nat → Nat) : Prop where
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  miss : ∀ i<3, b i≠p+2
  shape : IndirectShape p b
  large : 6≤b 3
  jump : ∃ m, 0<m ∧ m<p ∧ m+2<b 3 ∧ ∃ x<3, b x=m+2 ∧ ∀ y<3, y≠x → b y≤2
  defect : ∃ t, 0<t ∧ t<p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
    ¬Law b (t+3) ∧ (∀ z≤p+2, z≠t+3 → Law b z) ∧ (3≤b 1 → b (t+3)=p+2)
  top : ∀ w : Word, w.length≤p+1 → Bad b w → Hits b w (p+2) ∧ Pattern (proj p b w)

theorem indirectResidual (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2) : IndirectResidual p b := by
  refine ⟨h,s,miss,indirectShape hp h s no miss,?_,indirect h s no hp miss,?_,
    fun w l a => ⟨mustHitTop hp h no w l a,restrictWord hp h no w l a⟩⟩
  · apply Classical.byContradiction
    intro e
    exact no (indirectOutside hp h s miss (.inl (by omega)))
  obtain ⟨t,L,U,C,S,P,N,R⟩ := uniqueDefect h s no hp miss
  refine ⟨t,L,U,C,S,P,N,R,?_⟩
  intro one
  obtain ⟨q,_,l,D,O,Q,H⟩ := oneDefect hp h s no miss one
  have E : t=q := by
    apply Classical.byContradiction
    intro e
    exact N (exceptLast h s no D l O Q _ (by omega) (by omega))
  rw [E,H]

structure DirectResidual (p : Nat) (b : Nat → Nat) : Prop extends HighResidual p b where
  fixed : p%3=1 → ∀ r≤2, ∃ y, b 3≤y+r ∧ y+3+r≤p+2 ∧ y%3=(b 3-r)%3 ∧ b y=y
  six : b 3=p-4 → b 4=b 3+1 → b 5=b 3-1 → b 6≤15 → b 3<b 6+3

theorem directFrontier (hp : 12≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (top : ∃ x<3, b x=p+2) : DirectResidual p b := by
  have M := directHigh hp h s no top
  refine ⟨M,fun res => fixedBelow M.model M.high res no,?_⟩
  intro a c d e
  apply Nat.lt_of_not_ge
  intro l
  exact no (sixFiveClose M.model a c d e l)
#print axioms directFrontier

theorem sharp_of_frontier (n : Nat) (hn : 6≤n)
    (smallDirect : ∀ p, 3≤p → p<12 → ∀ b, Valid (p+3) b → Sync (p+3) b →
      (∃ x<3, b x=p+2) → Upper (p+3) b)
    (high : ∀ p b, DirectResidual p b → Upper (p+3) b)
    (other : ∀ p, 3≤p → ∀ b, IndirectResidual p b → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) := by
  refine ⟨(bounds n hn).1,?_⟩
  obtain ⟨p,rfl⟩ : ∃ p, n=p+3 := ⟨n-3,by omega⟩
  intro b h s
  apply upper_to_atMost
  apply Classical.byContradiction
  intro no
  by_cases top : ∃ x<3, b x=p+2
  · by_cases l : p<12
    · exact no (smallDirect p (by omega) l b h s top)
    exact no (high p b (directFrontier (by omega) h s no top))
  exact no (other p (by omega) b (indirectResidual (by omega) h s no
    (fun i hi e => top ⟨i,hi,e⟩)))
#print axioms indirectResidual
#print axioms sharp_of_frontier
end Binary
