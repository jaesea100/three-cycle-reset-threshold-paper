import CheckThree
import Sink

/-! Formal interfaces for the full-tail proof and the sink extension. -/
namespace Paper
open Binary

theorem direct (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat)
    (valid : Valid (p+3) b) (sync : Sync (p+3) b)
    (top : ∃ i < 3, b i = p+2) : Upper (p+3) b := by
  by_cases small : p < 12
  · exact smallDirect p hp small b valid sync top
  apply Classical.byContradiction; intro no
  have H := directHigh (by omega) valid sync no top
  apply no
  exact transfer (Adjacent.LastJump.goal H.model H.high H.residue H.four.1 H.apart)

theorem indirect (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat)
    (valid : Valid (p+3) b) (sync : Sync (p+3) b)
    (miss : ∀ i < 3, b i ≠ p+2) : Upper (p+3) b := by
  apply Classical.byContradiction; intro no
  obtain ⟨m,H,M⟩ := sequenceOf hp valid sync no miss
  obtain ⟨r,hr,lo,hi⟩ := M.region
  exact M.conflict hr lo hi

theorem fullTail (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat)
    (valid : Valid (p+3) b) (sync : Sync (p+3) b) :
    ∃ w : List Bool, w.length ≤ 5*p+2 ∧ ∃ z, ∀ i < p+3, eval b w i = z := by
  have upper : Upper (p+3) b := by
    by_cases top : ∃ i < 3, b i = p+2
    · exact direct p hp b valid sync top
    · exact indirect p hp b valid sync (fun i hi eq => top ⟨i,hi,eq⟩)
  obtain ⟨w,hw,z,hz⟩ := upper
  exact ⟨w,by omega,z,hz⟩

theorem witnessRun (m : Nat) (w : List Bool) (i : Nat) :
    Sink.run (Sink.witness m) w i = Audit.eval m w i := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    change Sink.run _ w (Sink.witness m c i) = Audit.eval m w (if c then Audit.b m i else Audit.a i)
    rw [ih]
    cases c <;> match i with
    | 0 | 1 | 2 | _+3 => rfl

theorem sharpPadding (m d : Nat) (hm : 6 ≤ m) :
    Sink.Exact (Sink.extend (Sink.witness m) m (Sink.missingState m)) (m+d)
      (5*m-13+d) := by
  apply Sink.witnessPadding hm
  obtain ⟨⟨w,hw,h⟩,low⟩ := Audit.sharp m hm
  constructor
  · exact ⟨w,fun x hx y hy => by rw [witnessRun,witnessRun,h x hx,h y hy],hw⟩
  · intro v hv
    apply Classical.byContradiction; intro short
    obtain ⟨x,hx,y,hy,ne⟩ := low v (by omega)
    apply ne
    rw [← witnessRun,← witnessRun]
    exact hv x hx y hy

/-- The sink is presented by an embedding of the restricted automaton.
The entrance-time assumption uses only the distinguished letter. -/
theorem sinkUpper {n m d : Nat} (hm : 6 ≤ m)
    (a b : ThreeCycle.Letter n) (aS bS : ThreeCycle.Letter m)
    (embed : Fin m → Fin n) (injective : ∀ x y, embed x = embed y → x = y)
    (left : ∀ x, a (embed x) = embed (aS x))
    (right : ∀ x, b (embed x) = embed (bS x))
    (one : ThreeCycle.OneCluster aS) (sync : ThreeCycle.Sync a b)
    (enter : ∀ x, ∃ y, ThreeCycle.power a d x = embed y) :
    ThreeCycle.Within a b (5*m-13+d) := by
  have transport (w : List Bool) (x : Fin m) :
      ThreeCycle.run a b w (embed x) = embed (ThreeCycle.run aS bS w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons c w ih =>
      cases c <;> simp [ThreeCycle.run,left,right,ih]
  obtain ⟨u,hu⟩ := sync
  have sub : ThreeCycle.Sync aS bS := by
    refine ⟨u,fun x y => injective _ _ ?_⟩
    rw [← transport,← transport,hu]
  obtain ⟨w,hw,len⟩ := ThreeCycle.upper hm one sub
  refine ⟨ThreeCycle.steps d ++ w,?_,by simp [ThreeCycle.steps]; omega⟩
  intro x y
  obtain ⟨i,hi⟩ := enter x
  obtain ⟨j,hj⟩ := enter y
  rw [ThreeCycle.run_append,ThreeCycle.run_append,ThreeCycle.run_steps,
    ThreeCycle.run_steps,hi,hj,transport,transport,hw]

#print axioms sinkUpper
#print axioms fullTail
#print axioms sharpPadding
end Paper
