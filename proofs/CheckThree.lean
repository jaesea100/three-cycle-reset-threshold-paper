import ThreeCycle

/- Cross-check using a list fold, an in-range target and reachability
   of a single state of least period three. -/
namespace ThreeSpec
variable {n : Nat}

def eval (a b : Fin n → Fin n) (w : List Bool) (s : Fin n) :=
  w.foldl (fun x bit => if bit then b x else a x) s

def cluster (a : Fin n → Fin n) :=
  ∃ x, a (a (a x)) = x ∧ a x ≠ x ∧
    ∀ s, ∃ k, eval a a (List.replicate k false) s = x

def reset (a b : Fin n → Fin n) (w : List Bool) :=
  ∃ t : Fin n, ∀ s, eval a b w s = t

open ThreeCycle
variable {a b : Fin n → Fin n}

theorem runs (a b : Fin n → Fin n) (w : List Bool) (s : Fin n) :
    eval a b w s = run a b w s := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => cases c <;> simp [eval,run] at * <;> apply ih

theorem cluster_iff : cluster a ↔ OneCluster a := by
  unfold cluster
  simp only [runs, ← show ∀ k, steps k = List.replicate k false from fun _ => rfl, run_steps]
  constructor
  · rintro ⟨x,p,ne,h⟩
    have e : x ≠ a (a x) := fun q => ne ((congrArg a q).trans p)
    have f : a x ≠ a (a x) := fun q => ne (q.trans ((congrArg a q).trans p))
    refine ⟨⟨x,a x,a (a x),Ne.symm ne,e,f,rfl,rfl,p⟩,?_⟩
    intro s
    obtain ⟨k,hk⟩ := h s
    exact ⟨k,.inl hk⟩
  · rintro ⟨C,h⟩
    refine ⟨C.x,by rw [C.ax,C.ay,C.az],by rw [C.ax]; exact Ne.symm C.xy,?_⟩
    intro s
    obtain ⟨k,hk⟩ := h s
    rcases hk with q|q|q
    · exact ⟨k,q⟩
    · exact ⟨k+2,by rw [power,power,q,C.ay,C.az]⟩
    · exact ⟨k+1,by rw [power,q,C.az]⟩

theorem reset_iff (hn : 6 ≤ n) (w : List Bool) : reset a b w ↔ Reset a b w := by
  simp only [reset,runs,Reset]
  constructor
  · rintro ⟨t,h⟩ x y
    exact (h x).trans (h y).symm
  · intro h
    exact ⟨_,fun s => h s ⟨0,by omega⟩⟩

theorem sharp (n k : Nat) (hn : 6 ≤ n) :
    (∀ a b : Fin n → Fin n, (cluster a ∨ cluster b) →
      (∃ u, reset a b u) → ∃ w, reset a b w ∧ w.length ≤ k) ↔ 5*n-13 ≤ k := by
  simp only [cluster_iff,reset_iff hn]
  exact threshold n k hn

#check sharp
#print axioms cluster_iff
#print axioms sharp
end ThreeSpec
