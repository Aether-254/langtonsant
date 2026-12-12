import GapTriangleReplay
import ExposedBallot
import ExposedPorts

/-!
# Lift the exposed-column floor by two levels

The five-column lower corner implies that no visit to the exposed
column X occurs at B, B+1 or B+2, and none to X-1 occurs at B.
The initial board need only be white in the corner, and the raw
floor need only hold from X-5 onward.  In particular an exposed
span-fourteen cut inherits span-twelve capacity and the span-twelve
ballot language after removing the two lowest levels.
-/
namespace LangtonsAnt.ExposedColumn.Lift
open WhiteBarrier Oblique.Gap.Corner

private def safe : Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | k+1, b, x, h, d =>
    if focus x h then
      if h = 0 then true
      else
        let j := addr x h
        let e := turn (b.testBit j) d
        decide ((x = 4 → 4 ≤ h) ∧ (x = 3 → 2 ≤ h)) &&
          safe k (b ^^^ 2^j) (x + dx e) (h + dy e) e
    else if 4 < x then true else masks.contains b

private def row (b : Nat) :=
  safe 32 b 0 2 .south && safe 32 b 1 2 .south && safe 32 b 3 4 .south

set_option maxHeartbeats 3000000 in
private theorem verified : masks.all row = true := by decide +kernel

private theorem entry_safe {x h : Int} {b : Nat} (hp : port x h) (hb : masks.contains b = true) :
    safe 32 b x h .south = true := by
  have he := List.all_eq_true.mp verified b (by simpa using hb)
  simp only [row,Bool.and_eq_true] at he
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he.1.1
  · exact he.1.2
  · exact he.2

variable {A Y X B : Int} {s : State} {m n : Nat}

private def Valid (A Y : Int) (s : State) :=
  ∃ b, Tracks A Y s.board b ∧
    if focus (s.pos.1-A) (weight s.pos-Y) then
      ∃ f, safe f b (s.pos.1-A) (weight s.pos-Y) s.dir = true
    else masks.contains b = true

private theorem next (h : Valid A Y s) (ha : Y%2 = axisParity (step s))
    (hs : A-1 ≤ s.pos.1 → Y+1 ≤ weight s.pos)
    (hw : s.pos.1 < A+5) (hn : (step s).pos.1 < A+5) :
    Valid A Y (step s) := by
  obtain ⟨b,hb,he⟩ := h
  by_cases hp : focus (s.pos.1-A) (weight s.pos-Y)
  · have hy : weight s.pos-Y ≠ 0 := by unfold focus at hp;omega
    rw [ite_eq_left hp] at he
    obtain ⟨k,hk⟩ := he
    cases k with
    | zero => contradiction
    | succ k =>
      let c := b ^^^ 2^addr (s.pos.1-A) (weight s.pos-Y)
      have ht : safe k c ((step s).pos.1-A) (weight (step s).pos-Y) (step s).dir = true := by
        rw [safe,ite_eq_left hp,ite_eq_right hy,Bool.and_eq_true] at hk
        simp only [step,move_x,move_y,hb s.pos hp,c]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        rw [show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega]
        exact hk.2
      refine ⟨c,hb.bump hp,?_⟩
      split
      · exact ⟨k,ht⟩
      next hne =>
        cases k with
        | zero => contradiction
        | succ k =>
          rw [safe,ite_eq_right hne,ite_eq_right (by omega)] at ht
          exact ht
  · rw [ite_eq_right hp] at he
    refine ⟨b,hb.keep hp,?_⟩
    split
    next hf =>
      obtain ⟨hd,he'⟩ := enter ha hs hw hp hf
      rw [hd]
      exact ⟨32,entry_safe he' he⟩
    · exact he

/-- An aligned raw floor on the final six columns.  Whiteness is
required only at the five-column lower corner. -/
structure Guard (s : State) (X B : Int) (n : Nat) : Prop where
  parity : (B+1)%2 = axisParity s
  west : s.pos.1 < X-4
  white : ∀ p : Point, focus (p.1-(X-4)) (weight p-(B-1)) → s.board p = false
  edge : ∀ t, t ≤ n → (run s t).pos.1 ≤ X
  floor : ∀ t, t ≤ n → X-5 ≤ (run s t).pos.1 → B ≤ weight (run s t).pos

theorem Guard.lag (g : Guard s X B n) (t : Nat) (ht : t ≤ n) :
    ((run s t).pos.1 = X → B+3 ≤ weight (run s t).pos) ∧
      ((run s t).pos.1 = X-1 → B+1 ≤ weight (run s t).pos) := by
  have h (j : Nat) (hj : j ≤ n) : Valid (X-4) (B-1) (run s j) := by
    induction j with
    | zero =>
      rw [run_zero]
      refine ⟨0,?_,?_⟩
      · intro p hp
        simp [g.white p hp]
      · rw [ite_eq_right (by have := g.west;unfold focus; omega)]
        decide
    | succ j ih =>
      refine next (ih (by omega)) ?_ ?_ ?_ ?_
      · have ha := g.parity
        rw [axisParity_step,axisParity_run]
        omega
      · have := g.floor j (by omega)
        omega
      · have := g.edge j (by omega)
        omega
      · change (run s (j+1)).pos.1 < _
        have := g.edge (j+1) hj
        omega
  obtain ⟨b,_,hr⟩ := h t ht
  have hs := g.floor t ht
  by_cases hp : focus ((run s t).pos.1-(X-4)) (weight (run s t).pos-(B-1))
  · rw [ite_eq_left hp] at hr
    obtain ⟨k,hk⟩ := hr
    cases k with
    | zero => contradiction
    | succ k =>
      have hy : weight (run s t).pos-(B-1) ≠ 0 := by unfold focus at hp;omega
      rw [safe,ite_eq_left hp,ite_eq_right hy,Bool.and_eq_true] at hk
      have := of_decide_eq_true hk.1
      omega
  · unfold focus at hp
    omega

theorem Guard.exposed (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*(m+1)) :
    Exposed s X (B+2) m n := by
  intro t ht
  refine ⟨g.edge t ht,fun hx => ?_⟩
  have := (g.lag t ht).1 hx
  have := hr t ht hx
  omega

private theorem lift_fresh (hf : Fresh X B (m+1) s.board) :
    Fresh X (B+2) m s.board := by
  intro i hi
  rw [show site X (B+2) i = site X B (i+2) by unfold site; apply Prod.ext <;> simp <;> omega]
  exact hf _ (by omega)

theorem Guard.capacity (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*(m+1))
    (hf : Fresh X B (m+1) s.board) :
    2*returns X s n ≤ m*(m+1) :=
  fresh_capacity (by have := g.parity;omega) (by have := g.west;omega)
    (g.exposed hr) (lift_fresh hf)

theorem Guard.ports (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*(m+1))
    (hf : Fresh X B (m+1) s.board) (hw : (run s n).pos.1 < X)
    {h : Nat} (hl : 2 ≤ h) (hu : h ≤ 2*(m+1)) (hp : h%2=0) :
    arrivals X (B+h) s n ≤ min (h-2) (2*(m+1)-h+1) := by
  have hq := arrival_quota (h:=h-2) (by have := g.parity;omega)
    (by have := g.west;omega) (g.exposed hr) hw (lift_fresh hf) (by omega) (by omega)
  rw [show B+2+((h-2:Nat):Int) = B+h by omega,
      show 2*m-(h-2)+1 = 2*(m+1)-h+1 by omega] at hq
  exact hq

/-- The first two bits must still be white, while all remaining bits
form a shorter ballot word. -/
theorem Guard.endpoint (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*(m+1))
    (hf : Fresh X B (m+1) s.board) (hw : (run s n).pos.1 < X) :
    column X B (m+1) (run s n).board ∈
      (language m).map (fun L => false :: false :: L) := by
  have hb (j : Nat) (hj : j ≤ 1) : (run s n).board (site X B j) = false := by
    have hp (k : Nat) (hk : k ≤ n) :
        (run s k).board (site X B j) = s.board (site X B j) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hne : site X B j ≠ (run s k).pos := by
          intro e
          have hx := (g.lag k (by omega)).1 (by rw [←e];rfl)
          rw [← e] at hx
          simp only [site,weight] at hx
          omega
        change flip _ _ _ = _
        rw [flip_other _ hne,ih (by omega)]
    rw [hp _ (Nat.le_refl _),hf _ (by omega)]
  have aux (i k : Nat) : segment X B (run s n).board (i+2) k =
      segment X (B+2) (run s n).board i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [segment,segment,show (i+2)+1=i+1+2 by omega,ih]
      rw [show site X B (i+2) = site X (B+2) i by unfold site;apply Prod.ext <;> simp <;> omega]
  have he := endpoint_mem (by have := g.parity;omega) (by have := g.west;omega)
    (g.exposed hr) hw (lift_fresh hf)
  refine List.mem_map.mpr ⟨_,he,?_⟩
  unfold column
  rw [show 2*(m+1)+1=2*m+1+1+1 by omega]
  change _ = (run s n).board (site X B 0) :: (run s n).board (site X B 1) ::
    segment X B (run s n).board (0+2) (2*m+1)
  rw [hb _ (by decide),hb _ (by decide),aux 0]

/-- Exact W14 preflight: 21 returns, 429 candidate masks, and launch
quotas at heights 2,4,…,14 given by 0,2,4,6,5,3,1. -/
theorem Guard.fourteen (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+14)
    (hf : Fresh X B 7 s.board) (hw : (run s n).pos.1 < X) :
    returns X s n ≤ 21 ∧
    (∀ h : Nat, 2 ≤ h → h ≤ 14 → h%2=0 →
      arrivals X (B+h) s n ≤ min (h-2) (15-h)) ∧
    column X B 7 (run s n).board ∈ (language 6).map (fun L => false :: false :: L) ∧
    (language 6).length = 429 := by
  have hh : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*((6:Nat)+1) := hr
  refine ⟨?_,?_,g.endpoint (m:=6) hh hf hw,sizes.2.2.1⟩
  · have := g.capacity (m:=6) hh hf
    omega
  · intro h hl hu hp
    have := g.ports (m:=6) hh hf hw hl hu hp
    omega

/-- Count the final, still outstanding entry as well. -/
theorem Guard.entry_bound (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+2*(m+1))
    (hf : Fresh X B (m+1) s.board) :
    2*(entries X s n).length ≤ m*(m+1)+2 :=
  entry_capacity (by have := g.parity;omega) (by have := g.west;omega)
    (g.exposed hr) (lift_fresh hf)

/-- At the very tick of the next record there have been at most 22
eastbound entrances into the former record column of span fourteen. -/
theorem record_fourteen (g : Guard s X B n)
    (hr : ∀ t, t ≤ n → (run s t).pos.1 = X → weight (run s t).pos ≤ B+14)
    (hf : Fresh X B 7 s.board) (he : (run s (n+1)).pos.1 = X+1) :
    (entries X s (n+1)).length = returns X s (n+1)+1 ∧
      (entries X s (n+1)).length ≤ 22 := by
  have hx := g.exposed (m:=6) hr
  have h := first_record_capacity (m:=6) (B:=B+2) (by have := g.parity;omega)
    (by have := g.west;omega) (lift_fresh hf) he
    (fun i hi => by have := g.edge i (by omega);omega)
    (fun j hj => (hx j (by omega)).2)
  omega

#print axioms Guard.entry_bound
#print axioms record_fourteen

#print axioms Guard.lag
#print axioms Guard.exposed
#print axioms Guard.capacity
#print axioms Guard.ports
#print axioms Guard.endpoint
#print axioms Guard.fourteen

end LangtonsAnt.ExposedColumn.Lift

