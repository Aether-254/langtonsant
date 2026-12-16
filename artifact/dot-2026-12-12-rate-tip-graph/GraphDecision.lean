import GraphLoop

/-!
# Global existence equals a bounded cycle, or a walk of the vertex bound
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m i k n : Nat} {s : State} {X Y : Int}

theorem label_add (m : Nat) (s : State) (X Y : Int) (i k : Nat) :
    label m (run s (ticks m i)) (X+i) (Y-i) k=label m s X Y (i+k) := by
  unfold label
  rw [←run_add,←ticks_add,
    show X+↑i+↑k=X+↑(i+k) by omega,show Y-↑i-↑k=Y-↑(i+k) by omega]

theorem loop_iff (hm : 0<m) :
    Occurs m ↔ ∃ a : Letter, Bounded m a ∧ ∃ k : Nat,
      0<k ∧ k≤slots m ∧ walk m k a=some a := by
  constructor
  · intro h
    obtain ⟨s,X,Y,p⟩ := h.trail (2*slots m)
    have hb (i : Nat) (hi : i≤slots m) := label_bound hm p (i:=i) (by omega)
    obtain ⟨i,j,hij,hj,he⟩ := repeat_index
      (f:=fun i => index m (label m s X Y i)) (N:=slots m)
      (fun i hi => index_lt (hb i hi))
    have ha := index_inj (hb i (by omega)) (hb j hj) he
    have q := shift p (i:=i) (by omega)
    refine ⟨_,hb i (by omega),j-i,by omega,by omega,?_⟩
    apply (walk_actual hm (first q (by omega))).mpr
    exact ⟨truncate q (by omega),by rw [label_add,Nat.add_sub_of_le (by omega)];exact ha.symm⟩
  rintro ⟨a,_,k,hk,_,he⟩
  obtain ⟨_,hl,ht,_⟩ := loop_model hm hk he
  refine ⟨box m (harvest m a),delay m-1,hl,?_⟩
  intro j
  rw [ht,show delay m-1+j+1=j+delay m by unfold delay;omega,Nat.add_mod_right]

/-- Integer recursion with early success, not a materialized list
whose length is the entire potentially enormous search space. -/
def someBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => f n || someBelow f n

theorem someBelow_iff {f : Nat → Bool} :
    someBelow f n=true ↔ ∃ i<n, f i=true := by
  induction n with
  | zero => simp [someBelow]
  | succ n ih =>
    rw [someBelow,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      exact ⟨i,by omega,h⟩
    rintro ⟨i,hi,h⟩
    by_cases he : i=n
    · exact .inl (he ▸ h)
    exact .inr ⟨i,by omega,h⟩

def anyLetter (m : Nat) (f : Letter → Bool) : Bool :=
  someBelow (fun i => someBelow (fun w => f (i,w)) (2^area (m-1))) ((m+1)/2)

theorem anyLetter_iff {f : Letter → Bool} :
    anyLetter m f=true ↔ ∃ a, Bounded m a ∧ f a=true := by
  simp only [anyLetter,someBelow_iff]
  exact ⟨fun ⟨i,hi,w,hw,he⟩ => ⟨(i,w),⟨hi,hw⟩,he⟩,
    fun ⟨⟨i,w⟩,h,he⟩ => ⟨i,h.1,w,h.2,he⟩⟩

def possible (m : Nat) := anyLetter m (fun a => (walk m (slots m) a).isSome)

theorem possible_iff (hm : 0<m) : possible m=true ↔ Occurs m := by
  rw [possible,anyLetter_iff,path_iff hm]

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.label_add
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.loop_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.someBelow_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.anyLetter_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.possible_iff
