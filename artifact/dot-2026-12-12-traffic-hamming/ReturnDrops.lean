import ReturnPressure

/-!
# Each exposed edge crossing leaves one discrepancy on each exposed side

The field used here is the checkerboard particle field, including the
pending horizontal arrival at the head. No finiteness or recurrence
assumption is made on this finite-window statement.
-/
namespace LangtonsAnt.Returns

/-- Right rays start strictly to the right of the edge indexed by x;
left rays contain its left endpoint. -/
def Side (east : Bool) (x u : Int) : Prop := if east then x < u else u ≤ x

def edge (east : Bool) (x : Int) (i : Nat) := if east then x+i else x-i

def site (east : Bool) (x y : Int) (i : Nat) : Point :=
  (if east then x+i+1 else x-i,y)

def Drop (east : Bool) (s t : State) (p : Point) : Prop :=
  if east then particle s p = 1 ∧ particle t p = 0
  else particle s p = 0 ∧ particle t p = 1

def RaySwap (s : State) (east : Bool) (x y : Int) (T n : Nat) : Prop :=
  ∀ i : Nat, ∀ t, T ≤ t → t < T+n →
    Traverses (run s t) (edge east x i) y → LeftSwap (run s t) (edge east x i) y

theorem silent_outside (s : State) (y : Int) (T n : Nat) :
    ∃ D : Nat, ∀ x : Int, D < x.natAbs → traffic s x y T n = 0 := by
  induction n with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D+(run s (T+n)).pos.1.natAbs+1,fun x hx => ?_⟩
    have hn : ¬ Traverses (run s (T+n)) x y := by
      simp only [Traverses,Prod.ext_iff];omega
    rw [traffic,hD _ (by omega),pulse,ite_eq_right hn]

variable {s : State} {east : Bool} {x y : Int} {T n : Nat}

theorem RaySwap.drop (h : RaySwap s east x y T n) (i : Nat)
    (ht : traffic s (edge east x (i+1)) y T n < traffic s (edge east x i) y T n) :
    Drop east (run s T) (run s (T+n)) (site east x y i) ∧
    traffic s (edge east x i) y T n = traffic s (edge east x (i+1)) y T n + 1 := by
  have hp := particle_bit (run s T) (site east x y i)
  have hq := particle_bit (run s (T+n)) (site east x y i)
  cases east
  · have hl := window_balance (h i) (by
      rw [show edge false x i-1 = edge false x (i+1) by simp [edge];omega]
      exact h (i+1))
    rw [show edge false x i-1 = edge false x (i+1) by simp [edge];omega] at hl
    simp only [Drop,site,edge,Bool.false_eq_true,ite_false] at hp hq hl ht ⊢
    omega
  · have hl := window_balance (h (i+1)) (by
      rw [show edge true x (i+1)-1 = edge true x i by simp [edge];omega]
      exact h i)
    rw [show edge true x (i+1)-1 = edge true x i by simp [edge];omega,
        show edge true x (i+1) = x+i+1 by simp [edge];omega] at hl
    rw [show edge true x (i+1) = x+i+1 by simp [edge];omega] at ht ⊢
    simp only [Drop,site,edge,ite_true] at hp hq hl ht ⊢
    omega

/-- If a nonnegative integer current falls to zero, with each drop
of size at most one, it has at least as many distinct drops as its
starting value. -/
private theorem count_drops (f : Nat → Nat) (P : Nat → Prop)
    (hd : ∀ i, f (i+1) < f i → P i ∧ f i = f (i+1)+1) (d : Nat) :
    ∀ i, f (i+d) = 0 → ∃ xs : List Nat, xs.Nodup ∧ f i ≤ xs.length ∧
      ∀ j ∈ xs, i ≤ j ∧ P j := by
  induction d with
  | zero =>
    intro i hi
    exact ⟨[],List.nodup_nil,by simpa using Nat.le_of_eq hi,by simp⟩
  | succ d ih =>
    intro i hi
    obtain ⟨xs,hx,hl,hm⟩ := ih (i+1) (by rw [show i+1+d = i+(d+1) by omega];exact hi)
    by_cases hh : f (i+1) < f i
    · obtain ⟨hp,he⟩ := hd _ hh
      have hn : i ∉ xs := fun hi => Nat.not_succ_le_self i (hm i hi).1
      refine ⟨i::xs,List.nodup_cons.mpr ⟨hn,hx⟩,by rw [List.length_cons];omega,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm'
      · exact ⟨Nat.le_refl _,hp⟩
      · exact ⟨by have := (hm j hm').1;omega,(hm j hm').2⟩
    · refine ⟨xs,hx,by omega,fun j hj => ?_⟩
      exact ⟨by have := (hm j hj).1;omega,(hm j hj).2⟩

theorem RaySwap.witnesses (h : RaySwap s east x y T n) :
    ∃ xs : List Point, xs.Nodup ∧ traffic s x y T n ≤ xs.length ∧
      ∀ p ∈ xs, p.2 = y ∧ Side east x p.1 ∧ Drop east (run s T) (run s (T+n)) p := by
  obtain ⟨D,hD⟩ := silent_outside s y T n
  let d := D + x.natAbs + 1
  have hz : traffic s (edge east x (0+d)) y T n = 0 := by
    apply hD
    unfold edge d;split <;> omega
  obtain ⟨xs,hd,hl,hm⟩ := count_drops (fun i => traffic s (edge east x i) y T n)
    (fun i => Drop east (run s T) (run s (T+n)) (site east x y i)) h.drop d 0 hz
  refine ⟨xs.map (site east x y),?_,?_,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map (site east x y)
    intro a b hn he
    apply hn
    cases east <;> simp [site] at he <;> omega
  · simpa [edge] using hl
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl,by cases east <;> simp [Side,site] <;> omega,(hm i hi).2⟩

end LangtonsAnt.Returns
