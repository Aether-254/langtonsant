import PassageHotRows

/-!
# Bounded vertical fibers and eventual hot rows

The vertical interval for each x may be centered arbitrarily. Continuity
of the walk controls its variation over a fixed-length block. On an orbit
reaching arbitrarily far east, nonperiodicity then forces high local time
on *two entire adjacent rows* in every sufficiently far block of fixed
width. The witnessing times and rows may depend on the block.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

variable {s : State} {A B X : Int} {D H N K : Nat}

def FiberBound (s : State) (A : Int) (H : Nat) : Prop :=
  ∀ i j : Nat, A ≤ (run s i).pos.1 → (run s i).pos.1 = (run s j).pos.1 →
    ((run s i).pos.2 - (run s j).pos.2).natAbs ≤ H

def CofinalEast (s : State) : Prop := ∀ B : Int, ∃ n, B ≤ (run s n).pos.1

theorem FiberBound.raise (hf : FiberBound s A H) (h : A ≤ X) :
    FiberBound s X H := fun i j hi => hf i j (Int.le_trans h hi)

theorem crossing_height {X : Int} {s : State} {e : Nat} (hc : Crossing X s e) :
    (run s e).pos.1 = X-1 ∧ (run s e).pos.2 = (run s (e+1)).pos.2 := by
  have he : (run s (e+1)).pos = move (run s e).pos (run s (e+1)).dir := rfl
  rw [(crossing_pose hc).2] at he
  have hh := congrArg Prod.fst he
  rw [(crossing_pose hc).1] at hh
  simp only [move] at hh
  exact ⟨by omega,by rw [he];rfl⟩

/-- Same-column spread only during the observed prefix and within this band. -/
def BandFibers (s : State) (A B : Int) (H N : Nat) : Prop :=
  ∀ i j : Nat, i < N → j < N → A ≤ (run s i).pos.1 → (run s i).pos.1 < B →
    (run s i).pos.1 = (run s j).pos.1 → ((run s i).pos.2 - (run s j).pos.2).natAbs ≤ H

theorem FiberBound.band (hf : FiberBound s A H) (B : Int) (N : Nat) :
    BandFibers s A B H N := fun i j _ _ ha _ => hf i j ha

theorem BandFibers.lipschitz (hf : BandFibers s A B H N) (h₀ : s.pos.1 < A)
    {i j d : Nat} (hii : i < N) (hjj : j < N)
    (hi : A ≤ (run s i).pos.1) (hj : (run s j).pos.1 < B)
    (hd : (run s j).pos.1 = (run s i).pos.1 + d) :
    ((run s j).pos.2 - (run s i).pos.2).natAbs ≤ H*(d+1) := by
  induction d generalizing j with
  | zero =>
    have := hf i j hii hjj hi (by omega) (by omega)
    rw [Nat.zero_add,Nat.mul_one]
    omega
  | succ d ih =>
    let X := (run s j).pos.1
    obtain ⟨e,_,hen,hc⟩ := crossing_after (s:=s) (X:=X) (i:=0) (N:=j)
      (Nat.zero_le _) (by rw [run_zero];dsimp [X];omega) (Int.le_refl _)
    have ⟨hx,hy⟩ := crossing_height hc
    have hh : (run s (e+1)).pos.1 = X := by rw [(crossing_pose hc).1]
    dsimp only [X] at hx hh
    have h₁ := hf (e+1) j (by omega) hjj (by omega) (by omega) hh
    have he := ih (j:=e) (by omega) (by omega) (by omega)
    rw [Nat.mul_succ H (d+1)]
    omega

theorem BandFibers.flat (hf : BandFibers s A B H N) (h₀ : s.pos.1 < A)
    (hx : A ≤ X) (D : Nat) (hd : X+D ≤ B) (he : B ≤ (run s N).pos.1) :
    ∃ Y : Int, Flat s X (X+D) Y (2*(H*D)+1) N := by
  obtain ⟨e,_,hen,hc⟩ := crossing_after (s:=s) (X:=X) (i:=0) (N:=N)
    (Nat.zero_le _) (by rw [run_zero];omega) (by omega)
  have hp : (run s (e+1)).pos.1 = X := by rw [(crossing_pose hc).1]
  refine ⟨(run s (e+1)).pos.2 - ↑(H*D),?_⟩
  intro j hj hl hu
  have ht : e+1 < N := by
    by_cases h : e+1=N
    · rw [h] at hp;omega
    · omega
  let d := ((run s j).pos.1-X).toNat
  have hb := hf.lipschitz h₀ (i:=e+1) (j:=j) (d:=d) ht hj (by omega) (by omega)
    (by dsimp only [d];omega)
  have hm := Nat.mul_le_mul_left H (show d+1 ≤ D by dsimp only [d];omega)
  omega

theorem bounded_bad_starts (bad : Int → Prop) (A : Int) (K : Nat)
    (h : ∀ xs : List Int, xs.Nodup → (∀ X ∈ xs, A ≤ X ∧ bad X) → xs.length ≤ K) :
    ∃ B : Int, A ≤ B ∧ ∀ X : Int, B ≤ X → ¬bad X := by
  apply Classical.byContradiction
  intro hn
  have cofinal (B : Int) (hb : A ≤ B) : ∃ X : Int, B ≤ X ∧ bad X := by
    apply Classical.byContradiction
    intro he
    exact hn ⟨B,hb,fun X hx hbad => he ⟨X,hx,hbad⟩⟩
  have many (k : Nat) (B : Int) (hb : A ≤ B) :
      ∃ xs : List Int, xs.Nodup ∧ xs.length = k ∧ ∀ X ∈ xs, B ≤ X ∧ bad X := by
    induction k generalizing B with
    | zero => exact ⟨[],List.nodup_nil,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨X,hx,hh⟩ := cofinal B hb
      obtain ⟨xs,hd,hl,hs⟩ := ih (X+1) (by omega)
      refine ⟨X::xs,List.nodup_cons.mpr ⟨?_,hd⟩,by simp [hl],?_⟩
      · intro hmem; have := (hs X hmem).1; omega
      · intro Y hY
        rcases List.mem_cons.mp hY with he | he
        · subst Y;exact ⟨hx,hh⟩
        · obtain ⟨ha,hb⟩ := hs Y he
          exact ⟨by omega,hb⟩
  obtain ⟨xs,hd,hl,hs⟩ := many (K+1) A (Int.le_refl _)
  have := h xs hd hs
  omega

private theorem common_crossing (he : CofinalEast s) (xs : List Int) (D : Nat) :
    ∃ N : Nat, ∀ X ∈ xs, X+D ≤ (run s N).pos.1 := by
  have hi : ∃ B : Int, ∀ X ∈ xs, X+D ≤ B := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨max (a+D) B,?_⟩
      intro X hx
      rcases List.mem_cons.mp hx with hx | hx
      · omega
      · have := hB X hx;omega
  obtain ⟨B,hB⟩ := hi
  obtain ⟨N,hN⟩ := he B
  exact ⟨N,fun X hx => Int.le_trans (hB X hx) hN⟩

/-- For each fixed positive width D and threshold K, every sufficiently
far block has a hot pair at some finite horizon. No fixed cell is asserted
to be recurrent. -/
def HotTail (s : State) : Prop :=
  ∀ D K : Nat, 0 < D → ∃ B : Int, ∀ X : Int, B ≤ X →
    ∃ N : Nat, HotPair s X (X+D) K N

theorem FiberBound.hot_tail (hf : FiberBound s A H) (hs : FiniteSupport s.board)
    (he : CofinalEast s) (hp : ¬ PeriodicTail s) : HotTail s := by
  obtain ⟨A₀,h₀,hw⟩ := fresh_east_cut hs
  let Z := max A A₀
  have hZ : s.pos.1 < Z := by dsimp [Z];omega
  have hwZ (p : Point) (hq : Z ≤ p.1) : s.board p = false := hw p (by dsimp [Z] at hq;omega)
  have hfZ : FiberBound s Z H := hf.raise (by dsimp [Z];omega)
  intro D K hD
  let bad := fun X : Int => ¬ ∃ N : Nat, HotPair s X (X+D) K N
  have hb (xs : List Int) (hd : xs.Nodup) (hx : ∀ X ∈ xs, Z ≤ X ∧ bad X) :
      xs.length ≤ exceptionBound (2*(H*D)+1) D K := by
    obtain ⟨N,hN⟩ := common_crossing he xs D
    apply cold_column_bound (N:=N) hp hZ hwZ hd
    intro X h
    obtain ⟨ha,hbad⟩ := hx X h
    have hu := hN X h
    obtain ⟨Y,hY⟩ := (hfZ.band (X+D) N).flat hZ ha D (Int.le_refl _) hu
    exact ⟨ha,X,X+D,Y,Int.le_refl _,by omega,Int.le_refl _,hu,hY,fun hz => hbad ⟨N,hz⟩⟩
  obtain ⟨B,_,hB⟩ := bounded_bad_starts bad Z _ hb
  exact ⟨B,fun X hx => Classical.byContradiction (hB X hx)⟩

/-- Each periodic phase visits a given cell at most once, in addition
to at most T transient visits. -/
theorem periodic_visit_bound {T P : Nat} {v : Point} (hP : 0 < P)
    (hh : HighwayFrom s T P v) (p : Point) (N : Nat) :
    (visitTimes s p N).length ≤ T+P := by
  have ht : HighwayFrom (run s T) 0 P v := by
    intro i _
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact hh _ (by omega)
  let f (j : Nat) := if j < T then j else T+(j-T)%P
  have inj {i j : Nat} (hi : i ∈ visitTimes s p N) (hj : j ∈ visitTimes s p N)
      (he : f i = f j) : i = j := by
    have h₁ := (mem_visitTimes.mp hi).2
    have h₂ := (mem_visitTimes.mp hj).2
    dsimp [f] at he
    split at he <;> split at he <;> try omega
    have hr : (run (run s T) (i-T)).pos = (run (run s T) (j-T)).pos := by
      rw [← run_add,← run_add,show T+(i-T)=i by omega,show T+(j-T)=j by omega,h₁,h₂]
    have := ht.phase_injective (hh.drift_ne_zero hP) hr (by omega)
    omega
  have hn : ((visitTimes s p N).map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map (R := fun a b => f a ≠ f b) f (fun _ _ h => h)
    exact (List.nodup_iff_pairwise_ne.mp (visitTimes_nodup ..)).imp_of_mem
      (fun ha hb hne he => hne (inj ha hb he))
  have hs : (visitTimes s p N).map f ⊆ List.range (T+P) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    apply List.mem_range.mpr
    have := Nat.mod_lt (i-T) hP
    dsimp [f]; split <;> omega
  simpa only [List.length_map,List.length_range] using hn.length_le_of_subset hs

theorem HotTail.not_periodic (h : HotTail s) : ¬ PeriodicTail s := by
  rintro ⟨T,P,v,hP,hh⟩
  obtain ⟨B,hB⟩ := h 1 (T+P) (by decide)
  obtain ⟨N,y,hy⟩ := hB B (Int.le_refl _)
  exact Nat.not_lt_of_ge (periodic_visit_bound hP hh (B,y) N)
    (hy B (Int.le_refl _) (by omega)).1

theorem FiberBound.hot_iff_nonperiodic (hf : FiberBound s A H) (hs : FiniteSupport s.board)
    (he : CofinalEast s) : HotTail s ↔ ¬ PeriodicTail s :=
  ⟨HotTail.not_periodic,hf.hot_tail hs he⟩

end LangtonsAnt.FinitePassage

