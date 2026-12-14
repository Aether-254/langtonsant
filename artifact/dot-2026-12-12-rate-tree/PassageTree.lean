import PassageSquares

/-!
# Constant-one powers for the complete stack tree

At a finite observation each nonempty normalized prefix w can have
at most N^(1−2^(-h)) distinct cuts with h further pushes. This is
stated as an integer power comparison; there are no logarithms,
unspecified constants or minimum-size assumptions.
-/
namespace LangtonsAnt.FinitePassage.Catalogue

/-- A small executable upper bound, using exact integer square roots
rather than raising the observation time to a double-exponential power. -/
def branchCap (N : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => gained N (branchCap N h)

private theorem power_step {r B N h : Nat}
    (h1 : r*r≤N*B) (h2 : B^(2^h)≤N^(2^h-1)) :
    r^(2^(h+1))≤N^(2^(h+1)-1) := by
  have hp := Nat.two_pow_pos h
  calc
    _ = (r*r)^(2^h) := by
      rw [Nat.pow_succ 2 h,Nat.mul_comm (2^h),Nat.pow_mul,Nat.pow_two]
    _ ≤ (N*B)^(2^h) := Nat.pow_le_pow_left h1 _
    _ = N^(2^h)*B^(2^h) := Nat.mul_pow _ _ _
    _ ≤ N^(2^h)*N^(2^h-1) := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [←Nat.pow_add,Nat.pow_succ 2 h,show 2^h+(2^h-1)=2^h*2-1 by omega]

theorem branchCap_power (N h : Nat) :
    (branchCap N h)^(2^h)≤N^(2^h-1) := by
  induction h with
  | zero => simp [branchCap]
  | succ h ih => exact power_step (gained_square N (branchCap N h)) ih

/-- The h=0 case is uniqueness of an occupied slot. Each induction
step charges the parent slot for the distance to the relevant child.
Distinct children may use their own independent time budgets later. -/
theorem descendant_cap {s : State} {A : Int} {M N h : Nat}
    (h₀ : s.pos.1<A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A M) (hi : N≤M)
    {w : List Int} (hp : w≠[]) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ Desc s N w h X) :
    xs.length ≤ branchCap N h := by
  induction h generalizing w xs with
  | zero =>
    have hh := slot_bound h₀ hw hd hi (F := [w]) (by simp [hp]) hn (by
      intro X hX
      exact ⟨(hx X hX).1,List.mem_singleton.mpr (hx X hX).2.now⟩)
    simpa [branchCap] using hh
  | succ h ih =>
    by_cases he : xs=[]
    · rw [he,List.length_nil];exact Nat.zero_le _
    have hb : 0<branchCap N h := by
      obtain ⟨X,hX⟩ := List.exists_mem_of_ne_nil xs he
      obtain ⟨_,z,hz,_⟩ := (hx X hX).2.next hp
      have hh := ih (w := child w z) (by simp [child]) (xs := [X]) (by simp) (by
        intro Y hY
        obtain rfl := List.mem_singleton.mp hY
        exact ⟨(hx _ hX).1,hz⟩)
      exact hh
    have ht := totalFee_bound h₀ hw hd hi (F := [w]) (by simp [hp]) hn
      (fun X hX => (hx X hX).1)
    rw [List.length_singleton,Nat.mul_one] at ht
    rw [branchCap]
    apply weighted_cap (P := fun z X => Desc s N (child w z) h X)
      (f := fun X => fee s X [w] N) hn ht
      (fun X hX => (hx X hX).2.next hp) _ hb
    intro z ys hy hy'
    have hs : ys⊆xs := fun {X} hX => (hy' X hX).1
    refine ih (w := child w z) (by simp [child]) hy ?_
    intro X hX
    exact ⟨(hx X (hs hX)).1,(hy' X hX).2⟩

theorem descendant_power {s : State} {A : Int} {M N h : Nat}
    (h₀ : s.pos.1<A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A M) (hi : N≤M)
    {w : List Int} (hp : w≠[]) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ Desc s N w h X) :
    xs.length^(2^h) ≤ N^(2^h-1) :=
  Nat.le_trans (Nat.pow_le_pow_left (descendant_cap h₀ hw hd hi hp hn hx) _)
    (branchCap_power N h)

theorem level_cap {s : State} {A : Int} {M N h : Nat}
    (h₀ : s.pos.1<A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A M) (hi : N≤M) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ (stack X s N).length=h+1) :
    xs.length ≤ branchCap N h :=
  descendant_cap h₀ hw hd hi (w := [0]) (by simp) hn
    (fun X hX => ⟨(hx X hX).1,top_desc (hx X hX).2⟩)

/-- In particular, r distinct fresh cuts of exactly h+1 entries cost
r^(2^h)≤N^(2^h−1). There is no assumption on the heights themselves. -/
theorem level_power {s : State} {A : Int} {M N h : Nat}
    (h₀ : s.pos.1<A) (hw : ∀ p : Point, A≤p.1 → s.board p=false)
    (hd : DistinctThrough s A M) (hi : N≤M) {xs : List Int} (hn : xs.Nodup)
    (hx : ∀ X∈xs, A≤X ∧ (stack X s N).length=h+1) :
    xs.length^(2^h) ≤ N^(2^h-1) :=
  descendant_power h₀ hw hd hi (w := [0]) (by simp) hn
    (fun X hX => ⟨(hx X hX).1,top_desc (hx X hX).2⟩)

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.branchCap_power
#print axioms LangtonsAnt.FinitePassage.Catalogue.descendant_cap
#print axioms LangtonsAnt.FinitePassage.Catalogue.descendant_power
#print axioms LangtonsAnt.FinitePassage.Catalogue.level_cap
#print axioms LangtonsAnt.FinitePassage.Catalogue.level_power
