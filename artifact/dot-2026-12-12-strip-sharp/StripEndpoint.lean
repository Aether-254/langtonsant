import StripOccupancy

/-!
# Boundary pair occupancy in a three-column strip

Compress excursions out of the lowest two rows to the forced middle
re-entry. In the aligned orientation, a path starting outside this
pair can account for at most 10 positions there if it also ends outside,
or 13 if it ends inside. Starting inside gives 14 or 17 instead.
Reversal exchanges the endpoint flags in the opposite orientation.
-/

namespace LangtonsAnt.StripRow.Endpoint
open StripTile

def cap (first last : Bool) : Nat :=
  10 + (if first then 4 else 0) + (if last then 3 else 0)

def back (t : Tile) : Tile := ⟨-1,0,.south,t.bits⟩

def check (first : Bool) : Nat → Tile → Nat → Bool
  | 0,_,_ => false
  | f+1,t,c =>
    if t.x < -2 ∨ 0 < t.x ∨ t.y < -1 then true
    else if 0 < t.y then
      decide (c ≤ cap first false) && check first f (back t) c
    else decide (c+1 ≤ cap first true) && check first f (play 0 t) (c+1)

set_option maxHeartbeats 4000000 in
theorem outside_table :
    ∀ m : Fin 64, check false 21 ⟨-1,0,.south,m.val⟩ 0 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem north_table :
    ∀ m : Fin 64, check true 22 ⟨-1,0,.north,m.val⟩ 0 = true ∧
      check true 22 ⟨-2,-1,.north,m.val⟩ 0 = true ∧
      check true 22 ⟨0,-1,.north,m.val⟩ 0 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem south_table :
    ∀ m : Fin 64, check true 22 ⟨-1,0,.south,m.val⟩ 0 = true ∧
      check true 22 ⟨-2,-1,.south,m.val⟩ 0 = true ∧
      check true 22 ⟨0,-1,.south,m.val⟩ 0 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem east_table :
    ∀ m : Fin 64, check true 22 ⟨-2,0,.east,m.val⟩ 0 = true ∧
      check true 22 ⟨0,0,.east,m.val⟩ 0 = true ∧
      check true 22 ⟨-1,-1,.east,m.val⟩ 0 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem west_table :
    ∀ m : Fin 64, check true 22 ⟨-2,0,.west,m.val⟩ 0 = true ∧
      check true 22 ⟨0,0,.west,m.val⟩ 0 = true ∧
      check true 22 ⟨-1,-1,.west,m.val⟩ 0 = true := by
  decide +kernel

def count (p : Int → Bool) (s : State) (n : Nat) : Nat :=
  ((List.range n).filter fun i => p (run s i).pos.2).length

theorem count_add (p : Int → Bool) (s : State) (n k : Nat) :
    count p s (n+k) = count p s n + count p (run s n) k := by
  unfold count
  rw [List.range_add,List.filter_append,List.length_append]
  simp only [List.filter_map,List.length_map,Function.comp_def,run_add]

theorem count_single (p : Int → Bool) (s : State) :
    count p s 1 = if p s.pos.2 then 1 else 0 := by
  cases hp : p s.pos.2 <;> simp [count,show List.range 1 = [0] by decide,hp]

theorem count_zero {p : Int → Bool} {s : State} {n : Nat}
    (h : ∀ i, i<n → p (run s i).pos.2=false) : count p s n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_add,count_single,ih (fun i hi => h i (by omega)),h n (by omega)]
    rfl

theorem count_backward (p : Int → Bool) (s : State) (n : Nat) :
    count p (backward s n) n = count p s n := by
  have hr : (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_reverse]
  unfold count
  conv => rhs; rw [← List.length_reverse,← List.filter_reverse,hr,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  simp only [Function.comp_apply,backward_pos s (List.mem_range.mp hi)]

def low (Y y : Int) : Bool := decide (y ≤ Y)

def high (Y y : Int) : Bool := decide (Y ≤ y)

theorem count_high (Y : Int) (s : State) (n : Nat) :
    count (high Y) s n = count (low (-Y)) (view true true s) n := by
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  rw [view_run]
  simp [view,point,signed,low,high]

variable {s : State} {n : Nat} {X Y : Int}

structure Span (X Y : Int) (s : State) (n : Nat) : Prop where
  band : Band X s (n+1)
  lower : ∀ i, i≤n → Y-1 ≤ (run s i).pos.2
  axis : axisParity s = (X+Y)%2

theorem Span.skip (h : Span X Y s n) {i : Nat} (hi : i≤n) :
    Span X Y (run s i) (n-i) := by
  refine ⟨?_,?_,(axisParity_run s i).trans h.axis⟩
  · rw [show n-i+1=n+1-i by omega]
    exact h.band.tail _
  · intro j hj
    rw [← run_add]
    exact h.lower _ (by omega)

private theorem untouched {k : Nat}
    (h : ∀ i, i<k → Y < (run s i).pos.2) (p : Point) (hp : p.2 ≤ Y) :
    (run s k).board p = s.board p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : p ≠ (run s k).pos := by
      intro he
      have := h k (by omega)
      rw [he] at hp
      omega
    exact (flip_other _ hn).trans (ih (fun i hi => h i (by omega)))

private theorem Span.reenter {t : Tile} (h : Span X Y s n)
    (hm : Matches 0 (X+1) Y s t) (hy : 0<t.y)
    (hv : ∃ i, i≤n ∧ (run s i).pos.2≤Y) :
    ∃ k, k≤n ∧ Matches 0 (X+1) Y (run s k) (back t) ∧ count (low Y) s k = 0 := by
  obtain ⟨i,hi,ht⟩ := hv
  obtain ⟨k,_,hk,hp,hd,hb⟩ := first_down (show Y < s.pos.2 by have := hm.y; omega) ht
  have haxis := (axisParity_run s k).trans h.axis
  have hx := h.band k (by omega)
  simp [axisParity,weight,hd,hp,Direction.horizontal] at haxis
  refine ⟨k,by omega,⟨?_,?_,hd,?_⟩,?_⟩
  · change (run s k).pos.1=X+1+(-1); omega
  · change (run s k).pos.2=Y+0; omega
  · intro i j h₁ h₂ h₃ h₄
    rw [untouched hb _ (show Y+j ≤ Y by omega)]
    exact hm.board i j h₁ h₂ h₃ h₄
  · apply count_zero
    intro i hi
    exact decide_eq_false (Int.not_le_of_gt (hb i hi))

private theorem check_sound {f c : Nat} {t : Tile} {first : Bool}
    (h : Span X Y s n) (hm : Matches 0 (X+1) Y s t) (hc : check first f t c = true) :
    c + count (low Y) s (n+1) ≤ cap first (low Y (run s n).pos.2) := by
  induction f generalizing c t s n with
  | zero => contradiction
  | succ f ih =>
    have h₁ := h.band 0 (by omega)
    have h₂ := h.lower 0 (by omega)
    rw [run_zero] at h₁ h₂
    have hx := hm.x
    have hy := hm.y
    rw [check,ite_eq_right (by omega)] at hc
    by_cases ht : 0<t.y
    · rw [ite_eq_left ht,Bool.and_eq_true,decide_eq_true_eq] at hc
      by_cases hv : ∃ i, i≤n ∧ (run s i).pos.2≤Y
      · obtain ⟨k,hk,hk',hz⟩ := h.reenter hm ht hv
        have he := ih (h.skip hk) hk' hc.2
        rw [← run_add,show k+(n-k)=n by omega] at he
        have hh := count_add (low Y) s k (n-k+1)
        rw [show k+(n-k+1)=n+1 by omega,hz,Nat.zero_add] at hh
        rw [hh]
        exact he
      have ha (i : Nat) (hi : i<n+1) : low Y (run s i).pos.2 = false :=
        decide_eq_false (fun h' => hv ⟨i,by omega,h'⟩)
      rw [count_zero ha,ha n (by omega),Nat.add_zero]
      exact hc.1
    rw [ite_eq_right ht,Bool.and_eq_true,decide_eq_true_eq] at hc
    have he : low Y s.pos.2 = true := decide_eq_true (by omega)
    cases n with
    | zero =>
      rw [run_zero,count_single,he,ite_eq_left rfl]
      exact hc.1
    | succ n =>
      have hn : Span X Y (step s) n := by
        simpa using h.skip (i:=1) (by omega)
      have hh := ih hn (hm.play (Or.inl rfl) (by omega) (by omega)) hc.2
      have hc' := count_add (low Y) s 1 (n+1)
      rw [show 1+(n+1)=n+1+1 by omega,count_single,he,ite_eq_left rfl] at hc'
      rw [hc',show run s (n+1)=run (run s 1) n by rw [← run_add,Nat.add_comm]]
      change c+1+count (low Y) (run s 1) (n+1) ≤ cap first (low Y (run (run s 1) n).pos.2) at hh
      omega

private theorem inside_table (x y : Int) (d : Direction) (m : Fin 64)
    (hx : -2 ≤ x ∧ x ≤ 0) (hy : -1 ≤ y ∧ y ≤ 0)
    (ha : (x+y+1+(if d.horizontal then 1 else 0))%2=0) :
    check true 22 ⟨x,y,d,m.val⟩ 0 = true := by
  cases d <;> simp [Direction.horizontal] at ha
  · have he : (x = -1 ∧ y = 0) ∨ (x = -2 ∧ y = -1) ∨ (x = 0 ∧ y = -1) := by omega
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (north_table m).1
    · exact (north_table m).2.1
    · exact (north_table m).2.2
  · have he : (x = -2 ∧ y = 0) ∨ (x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = -1) := by omega
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (east_table m).1
    · exact (east_table m).2.1
    · exact (east_table m).2.2
  · have he : (x = -1 ∧ y = 0) ∨ (x = -2 ∧ y = -1) ∨ (x = 0 ∧ y = -1) := by omega
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (south_table m).1
    · exact (south_table m).2.1
    · exact (south_table m).2.2
  · have he : (x = -2 ∧ y = 0) ∨ (x = 0 ∧ y = 0) ∨ (x = -1 ∧ y = -1) := by omega
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (west_table m).1
    · exact (west_table m).2.1
    · exact (west_table m).2.2

theorem Span.bound (h : Span X Y s n) :
    count (low Y) s (n+1) ≤ cap (low Y s.pos.2) (low Y (run s n).pos.2) := by
  let x := s.pos.1-(X+1)
  let y := s.pos.2-Y
  obtain ⟨m,hm⟩ := encode (s:=s) (hi:=0) (X:=X+1) (Y:=Y) (x:=x) (y:=y)
    (Or.inl rfl) (by unfold x; omega) (by unfold y; omega) rfl (by intro he; contradiction)
  have h₁ := h.band 0 (by omega)
  have h₂ := h.lower 0 (by omega)
  rw [run_zero] at h₁ h₂
  have hx : -2 ≤ x ∧ x ≤ 0 := by unfold x; omega
  have hy : -1 ≤ y := by unfold y; omega
  have he : check (low Y s.pos.2) 22 ⟨x,y,s.dir,m.val⟩ 0 = true := by
    by_cases hs : s.pos.2≤Y
    · rw [show low Y s.pos.2 = true from decide_eq_true hs]
      apply inside_table _ _ _ _ hx ⟨hy,by unfold y; omega⟩
      have ha := h.axis
      unfold x y
      simp only [axisParity,weight] at ha
      omega
    rw [show low Y s.pos.2 = false from decide_eq_false hs,check]
    simp only [ite_eq_right (show ¬(x < -2 ∨ 0 < x ∨ y < -1) by omega),
      ite_eq_left (show 0<y by unfold y; omega)]
    rw [Bool.and_eq_true]
    exact ⟨by decide,outside_table m⟩
  simpa only [Nat.zero_add] using check_sound h hm he

def fee (a f : Bool) : Nat := if f then if a then 4 else 3 else 0

def aligned (s : State) (X Y : Int) : Bool := decide (axisParity s = (X+Y)%2)

theorem low_bound (hb : Band X s (n+1))
    (hlo : ∀ i, i≤n → Y-1 ≤ (run s i).pos.2) :
    count (low Y) s (n+1) ≤ 10 + fee (aligned s X Y) (low Y s.pos.2) +
      fee (!(aligned s X Y)) (low Y (run s n).pos.2) := by
  by_cases ha : axisParity s = (X+Y)%2
  · have h : Span X Y s n := ⟨hb,hlo,ha⟩
    exact (by simpa [aligned,fee,cap,ha] using h.bound)
  have h : Span X Y (backward s (n+1)) n := by
    refine ⟨hb.backward_band,?_,?_⟩
    · intro i hi
      rw [backward_pos s (show i<n+1 by omega)]
      exact hlo _ (by omega)
    have := backward_axis s (n+1)
    unfold axisParity at *
    omega
  have he := h.bound
  rw [count_backward,backward_pos s (show n<n+1 by omega)] at he
  have ht := backward_pos s (show 0<n+1 by omega)
  rw [run_zero] at ht
  rw [ht] at he
  simp [aligned,fee,cap,ha] at he ⊢
  omega

theorem high_bound (hb : Band X s (n+1))
    (hhi : ∀ i, i≤n → (run s i).pos.2 ≤ Y+1) :
    count (high Y) s (n+1) ≤ 10 + fee (aligned s X Y) (high Y s.pos.2) +
      fee (!(aligned s X Y)) (high Y (run s n).pos.2) := by
  have hb' : Band X (view true true s) (n+1) := by
    intro i hi
    rw [view_run]
    exact hb i hi
  have hy : ∀ i, i≤n → -Y-1 ≤ (run (view true true s) i).pos.2 := by
    intro i hi
    rw [view_run]
    change -Y-1 ≤ -(run s i).pos.2
    have := hhi i hi
    omega
  have ha : aligned (view true true s) X (-Y) = aligned s X Y := by
    unfold aligned
    rw [view_axis,show (X+ -Y)%2=(X+Y)%2 by omega]
  have he := low_bound hb' hy
  rw [ha,view_run] at he
  rw [count_high]
  simpa [view,point,signed,low,high] using he

end LangtonsAnt.StripRow.Endpoint
