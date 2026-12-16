import SignGridCompare

/-!
# One-sided transport of every query coincidence

A same-site, same-phase pair would propagate to returns at every
multiple of its time gap. The intervening head path remains inside
one fixed finite square, which is impossible on *any* ant board.
-/

namespace LangtonsAnt.SignTrace.Grid

def Forward (s : State) (T P : Nat) :=
  ∀ i j, T≤i → T≤j → (run s i).pos=(run s j).pos →
    (run s (i+P)).pos=(run s (j+P)).pos

variable {s : State} {T P i j d : Nat} {v : Point}

theorem next (h : Equal s s T (T+P)) : Forward s T P := by
  intro i j hi hj he
  obtain ⟨a,rfl⟩ := Nat.le.dest hi
  obtain ⟨b,rfl⟩ := Nat.le.dest hj
  rw [show T+a+P=T+P+a by omega,show T+b+P=T+P+b by omega]
  exact (partition.mp h a b).mp he

theorem push (h : Forward s T P) (hi : T≤i) (hj : T≤j)
    (he : (run s i).pos=(run s j).pos) (hd : P∣d) :
    (run s (i+d)).pos=(run s (j+d)).pos := by
  obtain ⟨k,rfl⟩ := hd
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact h _ _ (by omega) (by omega) ih

theorem trap (s : State) (i d : Nat) (hd : 0<d)
    (h : ∀ k, (run s (i+d*k)).pos=(run s i).pos) : False := by
  let X := (List.range i).map (fun k => (run s k).pos)
  let B := Wall.square (run s i).pos d
  obtain ⟨m,hm⟩ := escapes_finite_set s (X++B.grid)
  apply hm
  apply List.mem_append.mpr
  by_cases hi : m<i
  · exact Or.inl (List.mem_map.mpr ⟨m,List.mem_range.mpr hi,rfl⟩)
  right
  apply Wall.grid_mem
  apply Wall.inside.mpr
  let k := (m-i)/d
  have hm₀ : i+d*k≤m ∧ m≤i+d*k+2*d := by
    unfold k
    have he := Nat.mod_add_div (m-i) d
    have ht := Nat.mod_lt (m-i) hd
    omega
  have hx := Wall.travel true true s hm₀.1 hm₀.2
  have hy := Wall.travel false true s hm₀.1 hm₀.2
  simp only [Wall.level,Wall.axis,ite_true,Bool.false_eq_true,ite_false,h k] at hx hy
  unfold Wall.Within
  omega

theorem distinct (h : Forward s T P) (hi : T≤i) (hd : 0<d) (hm : P∣d) :
    (run s i).pos≠(run s (i+d)).pos := by
  intro he
  apply trap s i d hd
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hx := push h hi (by omega) he (Nat.dvd_trans hm (Nat.dvd_mul_right d k))
    rw [Nat.mul_succ,show i+(d*k+d)=i+d+d*k by omega,←hx,ih]

theorem injective (h : Forward s T P) (hi : T≤i) (hj : T≤j)
    (he : (run s i).pos=(run s j).pos) (hm : i%P=j%P) : i=j := by
  by_cases ha : i<j
  · have hh := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm.symm)
    exact (distinct h hi (by omega) hh (by rwa [Nat.add_sub_cancel' (by omega : i≤j)])).elim
  by_cases hb : j<i
  · have hh := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
    exact (distinct h hj (by omega) hh
      (by rw [Nat.add_sub_cancel' (by omega : j≤i),he])).elim
  omega

end LangtonsAnt.SignTrace.Grid
