import Std
namespace Parity
abbrev Row := Nat → Bool
def plus (x y : Row) : Row := fun i => x i ^^ y i

-- Each test sees its own row and vanishes on every earlier row.
theorem triangular (m n : Nat) (v : Nat → Row) (t : Nat → Row → Bool)
    (add : ∀ i x y, t i (plus x y) = (t i x ^^ t i y))
    (locality : ∀ i x y, (∀ a < n, x a = y a) → t i x = t i y)
    (diag : ∀ i < m, t i (v i) = true)
    (below : ∀ i < m, ∀ j < i, t i (v j) = false) : m ≤ n := by
  induction m generalizing n v t with
  | zero => omega
  | succ m ih =>
    have dz := diag 0 (by omega)
    have zz := add 0 (v 0) (v 0)
    rw [dz] at zz
    have pivot : ∃ a < n, v 0 a = true := by
      apply Classical.byContradiction
      intro h
      have e := locality 0 (v 0) (plus (v 0) (v 0)) (by
        intro a ha
        have f : v 0 a = false := Bool.eq_false_iff.mpr (fun e => h ⟨a,ha,e⟩)
        simp [plus,f])
      rw [dz,zz] at e
      contradiction
    obtain ⟨a,ha,pa⟩ := pivot
    let norm := fun x : Row => if x a then plus x (v 0) else x
    let pack := fun x : Row => fun i => x (if i < a then i else i+1)
    let lift := fun x : Row => fun i => if i = a then false else x (if i < a then i else i-1)
    let w := fun i => pack (norm (v (i+1)))
    let s := fun i x => t (i+1) (lift x)
    have eq (i j : Nat) (hi : i<m) : s i (w j) = t (i+1) (v (j+1)) := by
      unfold s w
      have E : lift (pack (norm (v (j+1)))) = norm (v (j+1)) := by
        funext k
        by_cases e : k=a
        · subst k
          cases q : v (j+1) a <;> simp [lift,norm,plus,pa,q]
        unfold lift pack
        rw [if_neg e]; congr 1; (repeat' split) <;> omega
      rw [E]
      unfold norm
      split
      · rw [add,below _ (by omega) 0 (by omega),Bool.xor_false]
      · rfl
    have res : m ≤ n-1 := by
      apply ih (n-1) w s
      · intro i x y
        unfold s
        rw [← add]
        congr 1
        funext k
        by_cases e : k=a <;> simp [lift,plus,e]
      · intro i x y h
        apply locality
        intro k hk
        unfold lift
        split
        · rfl
        apply h
        split <;> omega
      · intro i hi
        rw [eq i i hi,diag _ (by omega)]
      · intro i hi j hj
        rw [eq i j hi,below _ (by omega) _ (by omega)]
    omega
end Parity
