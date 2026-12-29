import Std
namespace Cluster
set_option maxHeartbeats 1000000
-- Coordinates on the b path are 1,0,2,3,... in the original labels.
abbrev W := List Bool
def D (p : Nat) := ((p+2)%3)
def step (p : Nat) (c : Bool) (x : Nat) :=
  if c then if x = p+2 then D p else x+1
  else if x = 0 then 2 else x-1
def hit (p : Nat) (c : Bool) (x : Nat) := if c && decide (x=p+2) then 1 else 0
def R (p : Nat) : W → Nat → Nat
| [], x => x
| c::w, x => R p w (step p c x)
def H (p : Nat) : W → Nat → Nat
| [], _ => 0
| c::w, x => hit p c x + H p w (step p c x)
def A (w : W) := w.count false
def B (w : W) := w.count true
variable {p x y : Nat} {w : W}
theorem counts (w : W) : w.length = A w + B w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp [A,B,List.count_cons] at * <;> omega
theorem valid (hx : x ≤ p+2) (c : Bool) : step p c x ≤ p+2 := by
  cases c <;> simp [step,D] <;> split <;> omega
theorem rvalid (hx : x ≤ p+2) (w : W) : R p w x ≤ p+2 := by
  induction w generalizing x with
  | nil => exact hx
  | cons c w ih => exact ih (valid hx c)
theorem rapp (p : Nat) (u v : W) (x : Nat) : R p (u++v) x = R p v (R p u x) := by
  induction u generalizing x <;> simp_all [R]
theorem happ (p : Nat) (u v : W) (x : Nat) : H p (u++v) x = H p u x + H p v (R p u x) := by
  induction u generalizing x <;> simp_all [H,R,Nat.add_assoc]
theorem phase (hx : x ≤ p+2) (w : W) :
    (R p w x + A w + H p w x)%3 = (x + B w)%3 := by
  induction w generalizing x with
  | nil => simp [R,H,A,B]
  | cons c w ih =>
    specialize ih (valid hx c)
    cases c <;> simp [A,B,R,H,hit,step,List.count_cons,D] at * <;>
      split at ih <;> simp_all <;> omega

theorem cost (hx : x ≤ p+2) (w : W) :
    (p+1)*H p w x ≤ B w + (x-2) := by
  induction w generalizing x with
  | nil => simp [H]
  | cons c w ih =>
    specialize ih (valid hx c)
    cases c <;> simp [B,H,hit,step,List.count_cons,D,Nat.mul_add] at *
    · split at ih <;> simp_all <;> omega
    · split at ih <;> simp_all <;> omega

theorem lower (hx : x ≤ p+2) {k : Nat} (hk : k ≤ H p w x) :
    (p+1)*k ≤ B w + (x-2) :=
  Nat.le_trans (Nat.mul_le_mul_left _ hk) (cost hx w)

def Reset (p : Nat) (w : W) := ∀ x y, x ≤ p+2 → y ≤ p+2 → R p w x = R p w y

theorem distinctMap (l : List Nat) (f : Nat → Nat) (nd : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      exact ha ((inj z (by simp [hz]) x (by simp) he) ▸ hz)
    · exact ih hb (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))

theorem rank (p : Nat) (w : W) :
    ∀ l : List Nat, l.Nodup → (∀ x ∈ l, D p ≤ x ∧ x ≤ p+2) →
      (∀ x ∈ l, ∀ y ∈ l, R p w x = R p w y) → l.length ≤ A w + 1 := by
  induction w with
  | nil =>
    intro l nd _ eq
    match l with
    | [] | [_] => simp
    | x::y::xs =>
      have e : x = y := eq x (by simp) y (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [e]))
  | cons c w ih =>
    intro l nd hl eq
    let s := if c then l else l.erase (D p)
    have sub : ∀ z ∈ s, z ∈ l := by
      cases c
      · exact fun _ h => List.mem_of_mem_erase h
      · exact fun _ h => h
    have sn : s.Nodup := by
      cases c
      · exact nd.erase _
      · exact nd
    have good : ∀ z ∈ s, D p ≤ z ∧ z ≤ p+2 ∧ (c = false → z ≠ D p) := by
      intro z hz
      obtain ⟨ha,hb⟩ := hl z (sub z hz)
      refine ⟨ha,hb,?_⟩
      intro hc he
      subst z
      cases c
      · exact nd.not_mem_erase hz
      · contradiction
    have inj : ∀ x ∈ s, ∀ y ∈ s, step p c x = step p c y → x = y := by
      intro x hx y hy
      have gx := good x hx
      have gy := good y hy
      intro e
      cases c <;> simp [step] at gx gy e <;> split at e <;> split at e <;> omega
    have inD : ∀ z ∈ s.map (step p c), D p ≤ z ∧ z ≤ p+2 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have gx := good x hx
      refine ⟨?_,valid gx.2.1 c⟩
      cases c <;> simp [step] at gx ⊢ <;> split <;> omega
    have e : ∀ x ∈ s.map (step p c), ∀ y ∈ s.map (step p c), R p w x = R p w y := by
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact eq u (sub u hu) v (sub v hv)
    have h := ih _ (distinctMap s _ sn inj) inD e
    rw [List.length_map] at h
    cases c
    · by_cases hm : D p ∈ l
      · simp [s,List.length_erase_of_mem hm,A,List.count_cons] at h ⊢
        omega
      · simp [s,List.erase_of_not_mem hm,A,List.count_cons] at h ⊢
        omega
    · simpa [s,A,List.count_cons] using h

theorem minA (_hp : 3 ≤ p) (hr : Reset p w) : p ≤ A w := by
  let l := (List.range (p+1)).map (fun i => i+2)
  have nd : l.Nodup := distinctMap _ _ List.nodup_range (by intros; omega)
  have inside : ∀ x ∈ l, D p ≤ x ∧ x ≤ p+2 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp [D,List.mem_range] at *
    omega
  have h := rank p w l nd inside (fun x hx y hy => hr x y (inside x hx).2 (inside y hy).2)
  simp [l] at h
  omega
theorem occupied (hx : x ≤ p+2) (hb : max x 2+B w ≤ p+2)
    (hy : R p w x ≤ y) {t : Nat} (ht : y+A w ≤ t) (cap : t ≤ p+2) :
    ∃ z, x ≤ z ∧ z ≤ t ∧ R p w z = y := by
  induction w generalizing x t with
  | nil => exact ⟨y,hy,by omega,rfl⟩
  | cons c w ih =>
    have hb' : max (step p c x) 2+B w ≤ p+2 := by
      cases c <;> simp [step,B,List.count_cons] at hb ⊢ <;> split <;> omega
    -- keep the preimage above the tracked state
    obtain ⟨z,hz,zt,eq⟩ := ih (valid hx c) hb' hy (t := t - (if c then 0 else 1)) (by cases c <;> simp [A,List.count_cons] at * <;> omega) (by omega)
    cases c
    · refine ⟨z+1,?_,?_,?_⟩
      · simp [step] at hz
        split at hz <;> omega
      · simp [A,List.count_cons] at *
        omega
      · simpa [R,step] using eq
    · have xx : x < p+2 := by simp [B,List.count_cons] at hb; omega
      simp [step,Nat.ne_of_lt xx] at hz
      refine ⟨z-1,by omega,?_,?_⟩
      · simp [A,List.count_cons] at *
        omega
      · have e : step p true (z-1) = z := by simp [step]; split <;> omega
        rw [R,e,eq]
structure Climb (p : Nat) (v : W) (x : Nat) : Prop where
  hitOne : H p v x = 1
  back : R p v x ≤ 2
  behind : ∀ y, y ≤ p+2 → H p v y = 0 →
    y < x ∧ (x ≤ y+2 → R p v y + x = p+3+y)

theorem first (hp : 3 ≤ p) (hx : x ≤ p+2) (hh : 0 < H p w x) :
    ∃ u v t : W, w = u++v++t ∧ H p u x = 0 ∧
      (R p u x = 2 ∨ (u=[] ∧ 3 ≤ x)) ∧ Climb p v (R p u x) := by
  induction w generalizing x with
  | nil => simp [H] at hh
  | cons c w ih =>
    by_cases e : c = true ∧ x = p+2
    · obtain ⟨rfl,rfl⟩ := e
      refine ⟨[],[true],w,rfl,rfl,Or.inr ⟨rfl,by omega⟩,?_⟩
      change Climb p [true] (p+2)
      constructor
      · simp [H,hit]
      · simp [R,step,D]; omega
      · intro y hy h
        simp [H,hit] at h
        simp [R,step,h]
        omega
    have hc : hit p c x = 0 := by simpa [hit] using (show c = true → x ≠ p+2 from fun h h2 => e ⟨h,h2⟩)
    rw [H,hc,Nat.zero_add] at hh
    obtain ⟨u,v,t,rfl,hu,he,hv⟩ := ih (valid hx c) hh
    by_cases cut : R p u (step p c x) = 2
    · exact ⟨c::u,v,t,rfl,by rw [H,hc,hu],Or.inl cut,hv⟩
    obtain ⟨rfl,hx'⟩ := he.resolve_left cut
    have dx : 2 ≤ x := by
      cases c <;> simp [step] at hx' <;> split at hx' <;> omega
    change Climb p v (step p c x) at hv
    refine ⟨[],c::v,t,rfl,rfl,?_,?_⟩
    · simp [R]; omega
    change Climb p (c::v) x
    constructor
    · rw [H,hc,hv.hitOne]
    · exact hv.back
    · intro y hy h
      rw [H] at h
      have h1 : hit p c y = 0 := by omega
      obtain ⟨lt,imp⟩ := hv.behind _ (valid hy c) (by omega)
      rw [R]
      cases c
      · simp [step,show x ≠ 0 by omega] at hx' lt imp ⊢
        split at lt <;> simp_all <;> omega
      · have ex : x ≠ p+2 := by simp_all
        have ey : y ≠ p+2 := by simpa [hit] using h1
        simp [step,ex,ey] at lt imp ⊢
        omega
theorem descent (h : H p w y = 0) : y ≤ R p w y + A w := by
  induction w generalizing y with
  | nil => simp [R]
  | cons c w ih =>
    rw [H] at h
    specialize ih (y:=step p c y) (by omega)
    cases c <;> simp [R,step,H,A,hit,List.count_cons] at h ih ⊢
    · split at ih <;> simp_all <;> omega
    · split at ih <;> simp_all <;> omega

theorem finish (hx : x < y) (hy : 2 ≤ y) (vy : y ≤ p+2) (h : H p w y = 0)
    (eq : R p w x = R p w y) : y ≤ A w + 2 := by
  induction w generalizing x y with
  | nil => simp [R] at eq; omega
  | cons c w ih =>
    by_cases sm : y = 2
    · omega
    rw [H] at h
    by_cases small : c = false ∧ y = 3
    · obtain ⟨rfl,rfl⟩ := small
      simp [A,List.count_cons]
    have lt : step p c x < step p c y := by
      cases c <;> simp [step,hit] at h ⊢
      · simp at small; split <;> split <;> omega
      · split <;> split <;> omega
    have hi : 2 ≤ step p c y := by
      cases c <;> simp [step,hit] at h ⊢ <;> split <;> omega
    specialize ih lt hi (valid vy c) (by omega) eq
    cases c <;> simp [A,step,hit,List.count_cons] at h ih ⊢ <;> split at ih <;> omega

theorem congrHits (hx : x ≤ p+2) (hy : y ≤ p+2)
    (eq : R p w x = R p w y) :
    (x + H p w y)%3 = (y + H p w x)%3 := by
  have e := phase hx w
  have f := phase hy w
  omega

theorem splitHit (hp : 3 ≤ p) (hx : x ≤ 2) (hh : 0 < H p w x) :
    ∃ u v t : W, w = u++(v++t) ∧ H p u x = 0 ∧ R p u x = 2 ∧ Climb p v 2 := by
  obtain ⟨u,v,t,e,h,g,c⟩ := first hp (by omega) hh
  have r : R p u x = 2 := by rcases g with a|⟨_,b⟩ <;> omega
  rw [r] at c
  exact ⟨u,v,t,by rw [e,List.append_assoc],h,r,c⟩

theorem trail {v t : W} (hp : 3 ≤ p) (cl : Climb p v 2)
    (hy : y ≤ p+2) (z : H p v y = 0)
    (eq : R p (v++t) 2 = R p (v++t) y)
    (diff : H p (v++t) 2 = H p (v++t) y + x)
    (hx : x = 1 ∨ x = 2) :
    y+x = 2 ∧ R p v y + x = p+3 := by
  obtain ⟨lt,g⟩ := cl.behind y hy z
  specialize g (by omega)
  have h := congrHits (by omega) hy eq
  omega

theorem one (hp : 3 ≤ p) (hx : x ≤ 2) (hy : y ≤ p+2)
    (eq : R p w x = R p w y) (h : H p w x = 1) (z : H p w y = 0) :
    y+p ≤ A w + 1 ∧ p ≤ A w := by
  obtain ⟨u,v,t,rfl,hu,ru,cl⟩ := splitHit hp hx (by omega : 0 < H p w x)
  rw [rapp,rapp p u,ru] at eq
  rw [happ,hu,ru] at h
  rw [happ] at z
  have zv := z
  rw [happ] at zv
  obtain ⟨g,f⟩ := trail (x:=1) hp cl (rvalid hy u) (by omega) eq (by omega) (by omega)
  have d := descent (by omega : H p u y = 0)
  rw [rapp,rapp] at eq
  have back := cl.back
  have e := finish (x:=R p v 2) (by omega) (by omega) (rvalid (rvalid hy u) v) (by omega) eq
  simp only [A,List.count_append] at *
  omega
theorem two (hp : 3 ≤ p) (hx : x ≤ 2) (hy : y ≤ p+2)
    (eq : R p w x = R p w y) (h : H p w x = 2) (z : H p w y = 0) :
    2*p ≤ A w := by
  obtain ⟨u,v,t,rfl,hu,ru,cl⟩ := splitHit hp hx (by omega : 0 < H p w x)
  rw [rapp,rapp p u,ru] at eq
  rw [happ,hu,ru] at h
  rw [happ] at z
  have zv := z
  rw [happ] at zv
  obtain ⟨g,f⟩ := trail (x:=2) hp cl (rvalid hy u) (by omega) eq (by omega) (by omega)
  rw [rapp,rapp] at eq
  rw [happ,cl.hitOne] at h
  have e := one hp cl.back (rvalid (rvalid hy u) v) eq (by omega) (by omega)
  simp only [A,List.count_append] at *
  omega

theorem intermediate (hp : 3 ≤ p) (hx : x ≤ 2)
    (eq : R p w x = R p w (p+1)) (h : H p w x = 2) (z : H p w (p+1) = 1) :
    p ≤ A w := by
  obtain ⟨u,v,t,rfl,hu,ru,cl⟩ := splitHit hp hx (by omega : 0 < H p w x)
  rw [rapp,rapp p u,ru] at eq
  rw [happ,hu,ru] at h
  rw [happ] at z
  have hy := rvalid (by omega : p+1 ≤ p+2) u
  by_cases early : H p u (p+1) > 0
  · have e := two hp (by omega) hy eq (by omega) (by omega)
    simp only [A,List.count_append] at *
    omega
  have zv := z
  rw [happ] at zv
  by_cases mid : H p v (R p u (p+1)) > 0
  · rw [rapp,rapp] at eq
    rw [happ,cl.hitOne] at h
    have e := one hp cl.back (rvalid hy v) eq (by omega) (by omega)
    -- The last ascent alone costs p, even if the other state is 0.
    simp only [A,List.count_append] at *
    omega
  obtain ⟨g,_⟩ := trail (x:=1) hp cl hy (by omega) eq (by omega) (by omega)
  have d := descent (by omega : H p u (p+1) = 0)
  simp only [A,List.count_append] at *
  omega
theorem forcePrefix {u v t : W} (hp : 3 ≤ p) (hx : x ≤ 2)
    (hr : Reset p (u++(v++t))) (ru : R p u x = 2) (cl : Climb p v 2)
    (hb : B u < p) (hk : (H p (v++t) 2 = 2 ∧ B (v++t) ≤ 3*p+1) ∨
      (H p (v++t) 2 = 3 ∧ B (v++t) ≤ 4*p+1 ∧ A t < 2*p)) :
    p ≤ A u := by
  by_cases ha : p ≤ A u
  · exact ha
  obtain ⟨z,_,hz,e⟩ := occupied (x:=x) (p:=p) (w:=u) (y:=3) (t:=p+2)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq := hr x z (by omega) (by omega)
  rw [rapp,rapp p u,ru,e] at eq
  have g := congrHits (by omega) (by omega) eq
  have pos : 0 < H p v 3 := by
    apply Classical.byContradiction
    intro h
    have f := (cl.behind 3 (by omega) (by omega)).1
    omega
  have sum := happ p v t 3
  rcases hk with h|h
  · have cost3 := lower (x:=3) (p:=p) (w:=v++t) (k:=3) (by omega) (by omega)
    omega
  · have small : H p (v++t) 3 < 4 := by
      apply Classical.byContradiction
      intro h4
      have cost4 := lower (x:=3) (p:=p) (w:=v++t) (k:=4) (by omega) (by omega)
      omega
    have s := happ p v t 2
    rw [cl.hitOne] at s
    rw [rapp,rapp] at eq
    have d := two hp cl.back (rvalid (by omega : 3 ≤ p+2) v) eq (by omega) (by omega)
    omega

theorem shortImpossible (hp : 3 ≤ p) (hr : Reset p w) (short : w.length < 5*p+2)
    (hx : x ≤ 2) (hy : y ≤ 2)
    (caseH : (H p w x = 2 ∧ H p w y = 0) ∨ (H p w x = 3 ∧ H p w y = 1)) : False := by
  have total := counts w
  have amin := minA hp hr
  have vx : x ≤ p+2 := by omega
  have vy : y ≤ p+2 := by omega
  have eq := hr x y vx vy
  obtain ⟨u,v,t,rfl,hu,ru,cl⟩ := splitHit hp hx (by omega : 0 < H p w x)
  have tx := happ p u (v++t) x
  rw [ru,hu] at tx
  have ty := happ p u (v++t) y
  have yv := rvalid vy u
  have yvt := rvalid yv v
  have spA : A (u++(v++t)) = A u + A (v++t) := by simp [A]
  have spB : B (u++(v++t)) = B u + B (v++t) := by simp [B]
  have vt : A (v++t) = A v + A t := by simp [A]
  rw [rapp,rapp p u,ru] at eq
  rcases caseH with c|c
  · have a2 := two hp (by omega) yv eq (by omega) (by omega)
    have b2 := lower (x:=2) (p:=p) (w:=v++t) (k:=2) (by omega) (by omega)
    have au := forcePrefix hp hx hr ru cl (by omega) (Or.inl ⟨by omega,by omega⟩)
    omega
  · have b3 := lower (x:=2) (p:=p) (w:=v++t) (k:=3) (by omega) (by omega)
    have au := forcePrefix hp hx hr ru cl (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
    have sy := happ p v t (R p u y)
    have sx := happ p v t 2
    rw [cl.hitOne] at sx
    have eq' := eq
    rw [rapp,rapp] at eq'
    by_cases late : H p t (R p v (R p u y)) = 0
    · have e := two hp cl.back yvt eq' (by omega) late
      omega
    obtain ⟨_,f⟩ := trail (x:=2) hp cl yv (by omega) eq (by omega) (by omega)
    have ey : R p v (R p u y) = p+1 := by omega
    rw [ey] at eq' sy late
    have e := intermediate hp cl.back eq' (by omega) (by omega)
    omega
theorem familyLower (p : Nat) (hp : 3 ≤ p) (w : W) (hr : Reset p w) :
    5*p+2 ≤ w.length := by
  apply Nat.le_of_not_gt
  intro short
  have bounded : ∀ i, i ≤ 2 → H p w i ≤ 3 := by
    intro i hi
    apply Nat.le_of_not_gt
    intro high
    have h := lower (x:=i) (p:=p) (w:=w) (k:=4) (by omega) high
    have a := minA hp hr
    have l := counts w
    omega
  have h0 := bounded 0 (by decide)
  have h1 := bounded 1 (by decide)
  have h2 := bounded 2 (by decide)
  have h01 := congrHits (by omega) (by omega) (hr 0 1 (by omega) (by omega))
  have h02 := congrHits (by omega) (by omega) (hr 0 2 (by omega) (by omega))
  have bad (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
      ¬ ((H p w i = 2 ∧ H p w j = 0) ∨ (H p w i = 3 ∧ H p w j = 1)) :=
    shortImpossible hp hr short hi hj

  have b01 := bad 0 1 (by decide) (by decide)
  have b12 := bad 1 2 (by decide) (by decide)
  have b20 := bad 2 0 (by decide) (by decide)
  have h : H p w 0 = 0 ∨ H p w 0 = 1 ∨ H p w 0 = 2 ∨ H p w 0 = 3 := by omega
  rcases h with e|e|e|e
  · apply b20; omega
  · by_cases c : H p w 2 = 0
    · apply b12; omega
    · apply b20; omega
  · by_cases c : H p w 1 = 0
    · apply b01; omega
    · apply b12; omega
  · apply b01; omega
#print axioms familyLower
def down (k : Nat) := List.replicate k false
def up (k : Nat) := List.replicate k true
def block (p : Nat) := up (p+1) ++ down p
def witness (p : Nat) := down p ++ block p ++ block p

theorem downSpec (p k x : Nat) (h : x ≤ k+2) :
    R p (down k) x = (x+2*k)%3 := by
  induction k generalizing x with
  | zero => simp [down,R]; omega
  | succ k ih =>
    simp only [down,List.replicate_succ,R]
    rw [show R p (List.replicate k false) (step p false x) = _ from
      ih (step p false x) (by simp [step]; split <;> omega)]
    simp [step]
    split <;> omega

theorem upSpec (p k x : Nat) (h : x+k ≤ p+2) :
    R p (up k) x = x+k := by
  induction k generalizing x with
  | zero => simp [up,R]
  | succ k ih =>
    simp only [up,List.replicate_succ,R]
    have e : step p true x = x+1 := by simp [step]; omega
    rw [e,show R p (List.replicate k true) (x+1) = _ from ih (x+1) (by omega)]
    omega

theorem blockSpec (p x : Nat) (h : x ≤ 2) :
    R p (block p) x = if x = 0 then 1 else 2 := by
  rw [block,rapp,downSpec p p _ (rvalid (by omega) _)]
  by_cases e : x = 2
  · subst x
    have u : up (p+1) = up p ++ [true] := by simp [up,List.replicate_succ']
    rw [u,rapp,upSpec p p 2 (by omega)]
    simp [R,step,D,show 2+p=p+2 by omega]
    omega
  · rw [upSpec p (p+1) x (by omega)]
    split <;> omega

theorem resetTwo (p x : Nat) (hx : x ≤ p+2) : R p (witness p) x = 2 := by
  rw [witness,rapp,rapp,downSpec p p x hx,blockSpec p ((x+2*p)%3) (by omega)]
  split <;> rw [blockSpec p _ (by decide)] <;> rfl

theorem witnessLength (p : Nat) : (witness p).length = 5*p+2 := by
  simp [witness,block,down,up]
  omega
-- Original state labels. False is a, true is b.
def original (n : Nat) (c : Bool) (i : Nat) : Nat :=
  if c then
    if i = 0 then 2 else if i = 1 then 0 else
    if i = n-1 then 2-((n-3)%3) else i+1
  else if i < 3 then (i+1)%3 else i-1

def run (n : Nat) : W → Nat → Nat
  | [], i => i
  | c::w, i => run n w (original n c i)

def swap (i : Nat) := if i = 0 then 1 else if i = 1 then 0 else i

theorem swapSwap (i : Nat) : swap (swap i) = i := by
  by_cases a : i = 0
  · subst i; rfl
  by_cases b : i = 1
  · subst i; rfl
  simp [swap,a,b]

theorem swapValid (p i : Nat) (hi : i ≤ p+2) : swap i ≤ p+2 := by
  unfold swap
  repeat first | split | omega

theorem conjugate (p i : Nat) (hp : 3 ≤ p) (c : Bool) :
    original (p+3) c (swap i) = swap (step p c i) := by
  by_cases a : i = 0
  · subst i
    cases c <;> rfl
  by_cases b : i = 1
  · subst i
    cases c <;> rfl
  by_cases d : i = 2
  · subst i
    cases c
    · rfl
    · simp [original,step,swap,show 2 ≠ p+2 by omega]
  cases c
  · simp [original,swap,step,a,b,show ¬i<3 by omega,show i-1≠0 by omega,show i-1≠1 by omega]
  · by_cases e : i = p+2
    · subst i
      simp [original,step,swap,D]
      repeat first | split | omega
    · simp [original,step,swap,a,b,e]

theorem convertRun (p : Nat) (hp : 3 ≤ p) (w : W) (i : Nat) :
    run (p+3) w (swap i) = swap (R p w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih => rw [run,conjugate p i hp c,ih,R]

theorem exactFamily (n : Nat) (hn : 6 ≤ n) :
    (∃ w : List Bool, w.length = 5*n-13 ∧ ∀ i < n, run n w i = 2) ∧
    (∀ w : List Bool, (∀ i < n, ∀ j < n, run n w i = run n w j) → 5*n-13 ≤ w.length) := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+3 := ⟨n-3,by omega⟩
  have hp : 3 ≤ p := by omega
  constructor
  · refine ⟨witness p,by rw [witnessLength]; omega,?_⟩
    intro i hi
    have h := convertRun p hp (witness p) (swap i)
    rw [swapSwap,resetTwo p _ (swapValid p i (by omega))] at h
    exact h
  · intro w eq
    have hr : Reset p w := by
      intro i j hi hj
      have si := swapValid p i hi
      have sj := swapValid p j hj
      have e := eq (swap i) (by omega) (swap j) (by omega)
      rw [convertRun p hp,convertRun p hp] at e
      have g := congrArg swap e
      rwa [swapSwap,swapSwap] at g
    have h := familyLower p hp w hr
    omega

#print axioms exactFamily
end Cluster
