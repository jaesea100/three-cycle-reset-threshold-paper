import Std

namespace Sink

abbrev Word := List Bool
abbrev Action := Bool → Nat → Nat

def run (f : Action) (w : Word) (x : Nat) : Nat :=
  w.foldl (fun i c => f c i) x

def Reset (f : Action) (m : Nat) (w : Word) :=
  ∀ x < m, ∀ y < m, run f w x = run f w y

def Exact (f : Action) (m k : Nat) :=
  (∃ w, Reset f m w ∧ w.length = k) ∧ ∀ w, Reset f m w → k ≤ w.length

def extend (f : Action) (m : Nat) (missing : Bool → Nat) : Action :=
  fun c x => if x < m then f c x else if x = m then missing c else x-1

variable {f : Action} {m k : Nat} {missing : Bool → Nat}

theorem agree (closed : ∀ c x, x < m → f c x < m) (w : Word) (x : Nat) (hx : x < m) :
    run (extend f m missing) w x = run f w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    change run _ w (extend f m missing c x) = run _ w (f c x)
    rw [extend,if_pos hx]
    exact ih _ (closed c x hx)

theorem layer (closed : ∀ c x, x < m → f c x < m)
    (inside : ∀ c, missing c < m)
    (fill : ∀ c y, y < m → y = missing c ∨ ∃ x < m, f c x = y)
    (t : Nat) (c : Bool) (y : Nat) :
    (∃ x < m+t+1, extend f m missing c x = y) ↔ y < m+t := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    unfold extend
    split
    · have := closed c x ‹_›
      omega
    · split
      · have := inside c
        omega
      · omega
  · intro hy
    by_cases h : y < m
    · rcases fill c y h with e|⟨x,hx,e⟩
      · exact ⟨m,by omega,by simp [extend,e]⟩
      · exact ⟨x,by omega,by simp [extend,hx,e]⟩
    · exact ⟨y+1,by omega,by simp [extend,show ¬y+1<m by omega,show y+1≠m by omega]⟩

/-- Every prefix of length t has exactly the original state set as
its image after t additional states are attached. -/
theorem prefixImage (closed : ∀ c x, x < m → f c x < m)
    (inside : ∀ c, missing c < m)
    (fill : ∀ c y, y < m → y = missing c ∨ ∃ x < m, f c x = y)
    (w : Word) (y : Nat) :
    (∃ x < m+w.length, run (extend f m missing) w x = y) ↔ y < m := by
  induction w with
  | nil => simp [run]
  | cons c w ih =>
    constructor
    · rintro ⟨x,hx,e⟩
      exact ih.mp ⟨_,(layer closed inside fill w.length c _).mp ⟨x,hx,rfl⟩,e⟩
    · intro hy
      obtain ⟨z,hz,e⟩ := ih.mpr hy
      obtain ⟨x,hx,p⟩ := (layer closed inside fill w.length c z).mpr hz
      exact ⟨x,hx,by change run _ w (extend f m missing c x) = y; rw [p,e]⟩

theorem padded (size : 2 ≤ m) (closed : ∀ c x, x < m → f c x < m)
    (inside : ∀ c, missing c < m)
    (fill : ∀ c y, y < m → y = missing c ∨ ∃ x < m, f c x = y)
    (exactBase : Exact f m k) (t : Nat) :
    Exact (extend f m missing) (m+t) (k+t) := by
  let g := extend f m missing
  have app (u v : Word) (x : Nat) : run g (u ++ v) x = run g v (run g u x) := by
    simp [run,List.foldl_append]
  have equiv (u v : Word) (hu : u.length = t) :
      Reset g (m+t) (u ++ v) ↔ Reset f m v := by
    subst t
    constructor
    · intro h x hx y hy
      obtain ⟨i,hi,ei⟩ := (prefixImage closed inside fill u x).mpr hx
      obtain ⟨j,hj,ej⟩ := (prefixImage closed inside fill u y).mpr hy
      have e := h i hi j hj
      rw [app,app,ei,ej,agree closed v x hx,agree closed v y hy] at e
      exact e
    · intro h x hx y hy
      have ex := (prefixImage closed inside fill u _).mp ⟨x,hx,rfl⟩
      have ey := (prefixImage closed inside fill u _).mp ⟨y,hy,rfl⟩
      rw [app,app,agree closed v _ ex,agree closed v _ ey]
      exact h _ ex _ ey
  constructor
  · obtain ⟨v,hv,lv⟩ := exactBase.1
    exact ⟨List.replicate t false ++ v,(equiv _ _ (by simp)).mpr hv,by simp [lv]; omega⟩
  · intro w hw
    by_cases long : t ≤ w.length
    · have h := (equiv (w.take t) (w.drop t) (by simp; omega)).mp
        (by rw [List.take_append_drop]; exact hw)
      have := exactBase.2 _ h
      simp at this
      omega
    · have e := (equiv (w ++ List.replicate (t-w.length) false) [] (by simp; omega)).mp
        (by intro x hx y hy; rw [List.append_nil,app,app,hw x hx y hy])
      have eq := e 0 (by omega) 1 (by omega)
      contradiction

/-- A word taking the entire state set into the closed component
adds at most its length to the component's reset threshold. -/
theorem upper (g : Action) (n : Nat)
    (u : Word) (into : ∀ x < n, run g u x < m)
    (v : Word) (base : Reset g m v) :
    Reset g n (u ++ v) ∧ (u ++ v).length = u.length + v.length := by
  refine ⟨?_,List.length_append⟩
  intro x hx y hy
  simp only [run,List.foldl_append]
  exact base _ (into x hx) _ (into y hy)

def witness (m : Nat) : Action
  | false, 0 => 1
  | false, 1 => 2
  | false, 2 => 0
  | false, i+3 => i+2
  | true, 0 => 2
  | true, 1 => 0
  | true, i+2 => if i+3 = m then (5 - (m%3))%3 else i+3

def missingState (m : Nat) : Bool → Nat
  | false => m-1
  | true => 1

theorem witnessPadding (size : 6 ≤ m) (base : Exact (witness m) m k) (t : Nat) :
    Exact (extend (witness m) m (missingState m)) (m+t) (k+t) := by
  apply padded (by omega) _ _ _ base
  · intro c x hx
    cases c <;> match x with
    | 0 | 1 | 2 => simp [witness] <;> (try split) <;> omega
    | i+3 => simp [witness] <;> (try split) <;> omega
  · intro c
    cases c <;> simp [missingState] <;> omega
  · intro c y hy
    cases c
    · match y with
      | 0 => exact .inr ⟨2,by omega,rfl⟩
      | 1 => exact .inr ⟨0,by omega,rfl⟩
      | 2 => exact .inr ⟨1,by omega,rfl⟩
      | i+3 =>
        by_cases h : i+3 = m-1
        · exact .inl h
        · exact .inr ⟨i+4,by omega,rfl⟩
    · match y with
      | 0 => exact .inr ⟨1,by omega,rfl⟩
      | 1 => exact .inl rfl
      | 2 => exact .inr ⟨0,by omega,rfl⟩
      | i+3 => exact .inr ⟨i+2,by omega,by simp [witness,show i+3 ≠ m by omega]⟩
end Sink
