import Direct
namespace Binary
open DoubleJump
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def step (a c d i : Nat) := pick c a d i

theorem topTable : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3, ∀ e < 3,
    a≠b → a≠c → b≠c →
    (e = pick c a b d ∨ (d=2 ∧ e=d)) →
    Pattern (lookup (step a c d a) (step a c d b) (step a c d c) e) →
    a=2 ∧ d=2 ∧ e≠2 := by
  unfold Pattern
  intro a ha
  have A : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases A with rfl|rfl|rfl <;> decide +kernel

def slot (p : Nat) (b : Nat → Nat) (x : Nat) := (phase (b x)+p)%3

theorem topRestriction {p : Nat} {b : Nat → Nat} (hp : 3≤p) (h : Valid (p+3) b)
    (s : Sync (p+3) b) (no : ¬Upper (p+3) b) (top : ∃ x < 3, b x=p+2) :
    b 0=p+2 ∧ slot p b 3=2 ∧ b 3≠p+2 ∧
      ((slot p b 1=0 ∧ slot p b 2=1) ∨ (slot p b 1=1 ∧ slot p b 2=0)) := by
  let w := jump b (p-1) ++ [true]
  have pat := restrictWord hp h no w (by simp [w,jump]; omega) (directBad hp h s no top)
  let f := slot p b
  have sm (i : Nat) : f i < 3 := Nat.mod_lt _ (by decide)
  have base : Perm3 (fun x => phase (b x)) :=
    good (w:=[true]) (fun e => no (shortUpper h _ e (by simp; omega)))
  have inj (i j : Nat) (hi : i<3) (hj : j<3) (eq : f i=f j) : i=j := by
    apply base.2 i hi j hj
    have A := phlt (b i)
    have B := phlt (b j)
    unfold f slot at eq
    change phase (b i)=phase (b j)
    omega
  have T (i : Nat) (e : b i=p+2) : f i=2 := by
    unfold f slot; rw [e]; unfold phase; split <;> omega
  obtain ⟨x,hx,tx⟩ := top
  have topAt (i : Nat) (hi : i<3) (e : f i=2) : b i=p+2 := by
    rw [inj i x hi hx (e.trans (T x tx).symm),tx]
  have formula (i : Nat) : proj p b w i = f (run (b i) (p-1)) := by
    unfold proj w
    rw [app,jumpEval]
    rfl
  have fall (i : Nat) (e : b i=p+2) : proj p b w i = f 3 := by
    rw [formula,e,descend,if_pos (by omega),show p+2-(p-1)=3 by omega]
  have land (i : Nat) (hi : i≤3) (e : b i≠p+2) :
      proj p b w i = pick (f 2) (f 0) (f 1) (f i) := by
    have := h i (by omega)
    rw [formula,descend,if_neg (by omega)]
    have F : f i=(phase (b i)+p)%3 := rfl
    unfold pick
    split
    · rw [show (phase (b i)+(p-1))%3=2 by omega]
    split
    · rw [show (phase (b i)+(p-1))%3=0 by omega]
    rw [show (phase (b i)+(p-1))%3=1 by omega]
  have S (i : Nat) (hi : i<3) : proj p b w i = step (f 0) (f 2) (f 3) (f i) := by
    by_cases e : f i=2
    · rw [fall i (topAt i hi e),e]; rfl
    rw [land i (by omega) (fun a => e (T i a))]
    have m := sm i
    have : f i=0 ∨ f i=1 := by omega
    rcases this with q|q <;> rw [q] <;> rfl
  have E : proj p b w 3 = pick (f 2) (f 0) (f 1) (f 3) ∨
      (f 3=2 ∧ proj p b w 3=f 3) := by
    by_cases q : b 3=p+2
    · exact Or.inr ⟨T 3 q,fall 3 q⟩
    exact Or.inl (land 3 (by decide) q)
  have a := inj 0 1 (by decide) (by decide)
  have c := inj 0 2 (by decide) (by decide)
  have d := inj 1 2 (by decide) (by decide)
  have B := sm 1
  have C := sm 2
  unfold Pattern at pat
  rw [S 0 (by decide),S 1 (by decide),S 2 (by decide)] at pat
  obtain ⟨z,y,n⟩ := topTable _ (sm 0) _ B _ C _ (sm 3) (proj p b w 3)
    (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega) E pat
  refine ⟨topAt _ (by decide) z,y,fun q => n ((fall 3 q).trans y),?_⟩
  change (f 1=0 ∧ f 2=1) ∨ (f 1=1 ∧ f 2=0)
  omega
#print axioms topRestriction
end Binary
