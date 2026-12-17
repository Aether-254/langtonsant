import SignRouteRise

/-!
# Sublinear displacement, including running maxima

The center o is arbitrary: its initial offset need not vanish. A
sublinear retention law in the oriented trace forces sublinear radius
in the lattice. A nonzero translating tail gives the opposite bound.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

def radius (o p : Point) : Nat := max (p.1-o.1).natAbs (p.2-o.2).natAbs

def high (s : State) (o : Point) : Nat → Nat
  | 0 => radius o (site s 0)
  | t+1 => max (high s o t) (radius o (site s (t+1)))

theorem attained (s : State) (o : Point) (t : Nat) :
    ∃ j, j≤t ∧ high s o t=radius o (site s j) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ t ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [high]
    by_cases hs : high s o t≤radius o (site s (t+1))
    · exact ⟨t+1,Nat.le_refl _,Nat.max_eq_right hs⟩
    exact ⟨j,by omega,(Nat.max_eq_left (by omega)).trans he⟩

theorem current (s : State) (o : Point) (t : Nat) :
    radius o (site s t)≤high s o t := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t => rw [high]; exact Nat.le_max_right _ _

theorem Trace.distance (h : Trace s a t xs) (o : Point) :
    radius o (site s t)≤radius o (site s a)+xs.length := by
  have hh := h.near
  unfold radius
  unfold Near at hh
  omega

theorem Slow.calm (h : Slow s) (o : Point) (K : Nat) :
    ∃ L, ∀ t, L≤t → K*high s o t≤t := by
  obtain ⟨L,hh⟩ := h.fan 0 (2*K)
  let d := radius o (site s 0)
  refine ⟨max L (2*K*d),?_⟩
  intro t ht
  obtain ⟨j,hj,he⟩ := attained s o t
  obtain ⟨p,xs,_,hp,hx,hl⟩ := hh 0 t (Nat.le_refl _) (by omega) j
    (Nat.zero_le _) hj
  have hr : p=0 := by omega
  subst p
  have ho : 2*K*d≤t := by omega
  rw [Nat.mul_assoc] at hl ho
  have hv := Nat.mul_le_mul_left K (hx.distance o)
  rw [Nat.mul_add] at hv
  rw [he]
  unfold d at ho
  omega

def Escapes (s : State) (o : Point) :=
  ∃ K, ∀ L, ∃ t, L≤t ∧ t<K*radius o (site s t)

def Peaks (s : State) (o : Point) :=
  ∃ K, ∀ L, ∃ t, L≤t ∧ t<K*high s o t

theorem Escapes.peaks {o : Point} (h : Escapes s o) : Peaks s o := by
  obtain ⟨K,hk⟩ := h
  refine ⟨K,?_⟩
  intro L
  obtain ⟨t,ht,he⟩ := hk L
  exact ⟨t,ht,Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ (current _ _ _))⟩

theorem Peaks.escapes {o : Point} (h : Peaks s o) : Escapes s o := by
  obtain ⟨K,hk⟩ := h
  refine ⟨K,?_⟩
  intro L
  obtain ⟨t,ht,he⟩ := hk (K*(radius o (site s 0)+L))
  obtain ⟨j,hj,hr⟩ := attained s o t
  rw [hr] at he
  suffices L≤j from ⟨j,this,by omega⟩
  apply Nat.le_of_not_lt
  intro hu
  have hx := (straight s 0 j).distance o
  rw [Nat.zero_add,size] at hx
  have := Nat.mul_le_mul_left K (show radius o (site s j)≤radius o (site s 0)+L by omega)
  omega

theorem Peaks.not_slow {o : Point} (h : Peaks s o) : ¬Slow s := by
  obtain ⟨K,hk⟩ := h
  intro hs
  obtain ⟨L,hl⟩ := hs.calm o K
  obtain ⟨t,ht,he⟩ := hk L
  exact (Nat.not_le_of_lt he) (hl _ ht)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
