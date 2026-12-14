import FoldQueue

/-!
# Exact phase content of the folded tape

Keep only actual observations in the half-open block of columns
[X,X+m). Removing the translated observations to its right cancels
the whole prehistory, leaving one copy of each period phase. The
order on the tape is physical time, not generally cyclic phase order.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

variable {s : State} {T P n i e : Nat} {v : Point} {X R : Int}

private theorem lower_bound (s : State) (n : Nat) :
    s.pos.1-(n:Int)≤(run s n).pos.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (x_step_bounds s n).1
    omega

theorem Panel.last (h : Panel s T P v X) : ∃ e, LastEastCrossing s X e := by
  let K := (X-s.pos.1).toNat+T+P
  have he (j : Nat) (hj : T+K*P≤j) : East X (run s j) := by
    let k := (j-T)/P
    let i := (j-T)%P
    have h0 : T≤j := by omega
    have hk : K≤k := (Nat.le_div_iff_mul_le h.period).2 (by omega)
    have hi : i<P := Nat.mod_lt _ h.period
    have hrep : T+P*k+i=j := by
      have := Nat.div_add_mod (j-T) P
      dsimp [i,k];omega
    have hh (t : Nat) (ht : T≤t) : (run s (t+P)).pos.1=(run s t).pos.1+v.1 :=
      congrArg Prod.fst (h.shift t ht).1
    have hx := x_period_blocks hh k i
    rw [hrep] at hx
    have hm := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from h.advance) (Int.natCast_nonneg k)
    rw [Int.mul_one] at hm
    have := lower_bound s (T+i)
    dsimp [K] at hk
    unfold East
    omega
  obtain ⟨j,_,hh,hfirst⟩ := least_witness
    (fun i => ∀ j, i≤j → East X (run s j)) (T+K*P) he
  have hj : j≠0 := by
    intro hz
    exact Int.not_le_of_gt (h.far 0 (Nat.zero_le _)) (hh 0 (by omega))
  obtain ⟨e,rfl⟩ : ∃ e, j=e+1 := ⟨j-1,by omega⟩
  refine ⟨e,⟨?_,hh _ (Nat.le_refl _)⟩,hh⟩
  intro hx
  apply hfirst e (by omega)
  intro i hi
  by_cases eq : e=i
  · exact eq ▸ hx
  exact hh i (by omega)

def inBlock (s : State) (X R : Int) (t : Nat) : Bool :=
  decide (X≤(run s t).pos.1 ∧ (run s t).pos.1<R)

def tape (s : State) (X R : Int) (n : Nat) : List Nat :=
  (List.range n).filter (inBlock s X R)

private def afterCut (s : State) (X : Int) (n : Nat) : List Nat :=
  (List.range n).filter (fun t => decide (X≤(run s t).pos.1))

theorem mem_tape : i∈tape s X R n ↔ i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<R := by
  simp only [tape,inBlock,List.mem_filter,List.mem_range,decide_eq_true_eq]

private theorem partition (hm : X≤R) :
    (afterCut s R n ++ tape s X R n).Perm (afterCut s X n) := by
  have hh := List.filter_append_perm (fun t => decide (R≤(run s t).pos.1)) (afterCut s X n)
  unfold afterCut at *
  rw [List.filter_filter,List.filter_filter] at hh
  have h₁ (i : Nat) : (decide (R≤(run s i).pos.1) && decide (X≤(run s i).pos.1)) =
      decide (R≤(run s i).pos.1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have h₂ (i : Nat) : ((!decide (R≤(run s i).pos.1)) && decide (X≤(run s i).pos.1)) =
      inBlock s X R i := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,inBlock]
    omega
  simp only [h₁,h₂] at hh
  exact hh

private theorem Panel.remove (h : Panel s T P v X) (n : Nat) :
    afterCut s (X+v.1) (n+P)=(afterCut s X n).map (·+P) := by
  induction n with
  | zero =>
    simp only [afterCut,List.range_zero,List.filter_nil,List.map_nil]
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have := h.far i (show i≤T+P by have := List.mem_range.mp hi;omega)
    have := h.advance
    simp only [decide_eq_true_eq]
    omega
  | succ n ih =>
    have he : (X+v.1 ≤ (run s (n+P)).pos.1) ↔ X≤(run s n).pos.1 := by
      by_cases ht : T≤n
      · have hx := congrArg Prod.fst (h.shift n ht).1
        change (run s (n+P)).pos.1=(run s n).pos.1+v.1 at hx
        omega
      have := h.far n (by omega)
      have := h.far (n+P) (by omega)
      have := h.advance
      omega
    unfold afterCut at *
    rw [show n+1+P=n+P+1 by omega,List.range_succ,List.range_succ,
      List.filter_append,List.filter_append,List.map_append,ih]
    simp only [List.filter_cons,List.filter_nil,decide_eq_true_eq,he]
    split <;> rfl

private theorem past (hl : LastEastCrossing s X e) (P : Nat) :
    afterCut s X (e+1+P) = afterCut s X (e+1) ++ (List.range P).map (e+1+·) := by
  unfold afterCut
  rw [List.range_add,List.filter_append]
  congr 1
  apply List.filter_eq_self.mpr
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact decide_eq_true (hl.2 _ (by omega))

/-- Any observable invariant under a full period has exactly its
one-period multiset on the tape. This also applies to combined tags. -/
theorem Panel.tape_perm {α : Type} (h : Panel s T P v X)
    (hl : LastEastCrossing s X e) (tag : Nat → α)
    (ht : ∀ i, T≤i → tag (i+P)=tag i) :
    ((tape s X (X+v.1) (e+1+P)).map tag).Perm
      ((List.range P).map (fun i => tag (e+1+i))) := by
  have hm := h.advance
  have hh := (partition (s:=s) (n:=e+1+P) (show X≤X+v.1 by omega)).map tag
  have he : ((afterCut s X (e+1)).map (·+P)).map tag=(afterCut s X (e+1)).map tag := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
    exact ht i (Nat.le_of_not_lt (fun hg =>
      Int.not_le_of_gt (h.far i (by omega)) hi'))
  rw [List.map_append,h.remove,he,past hl,List.map_append,List.map_map] at hh
  exact (List.perm_append_left_iff _).1 hh

theorem Panel.tape_length (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    (tape s X (X+v.1) (e+1+P)).length=P := by
  have hh := (h.tape_perm hl (fun _ => ()) (fun _ _ => rfl)).length_eq
  simpa only [List.length_map,List.length_range] using hh

theorem Panel.tape_phases (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    ((tape s X (X+v.1) (e+1+P)).map (·%P)).Perm
      ((List.range P).map (fun i => (e+1+i)%P)) :=
  h.tape_perm hl (·%P) (fun i _ => Nat.add_mod_right i P)

#print axioms Panel.last
#print axioms Panel.tape_perm
#print axioms Panel.tape_length
#print axioms Panel.tape_phases

end LangtonsAnt.FreshPieces.Fold
