import LangtonsAnt

/-!
# A switch in a two-row strip

Entering an interior column from outside forces the ant to process
both cells before leaving. Equal bits cause reflection, opposite bits
give a through crossing. The two bits toggle together, so the kind
of switch is preserved.
-/
namespace LangtonsAnt.Hamming.Rails

def Band (y : Int) (s : State) := y ≤ s.pos.2 ∧ s.pos.2 ≤ y+1

def Stay (s : State) (n : Nat) (y : Int) := ∀ i ≤ n, Band y (run s i)

/-- Only constrain the queried column, not the neighboring ones. -/
def StayOn (s : State) (n : Nat) (x y : Int) :=
  ∀ i ≤ n, (run s i).pos.1=x → Band y (run s i)

def entry (s : State) : Int :=
  match s.dir with
  | .east => s.pos.1-1
  | _ => s.pos.1+1

private theorem approach {s : State} {x : Int} (ha : s.pos.1≠x) (hb : (step s).pos.1=x) :
    (step s).dir.horizontal=true ∧ entry (step s)=s.pos.1 := by
  unfold entry
  unfold step at hb ⊢
  generalize turn (s.board s.pos) s.dir = d at hb ⊢
  cases d <;> simp [move,Direction.horizontal] at hb ⊢ <;> omega

private theorem vertical {u : State} (h : u.dir.horizontal=true) :
    (step u).pos.1=u.pos.1 := by
  cases hd : u.dir <;> cases hb : u.board u.pos <;>
    simp [step,move,turn,hb,hd,Direction.horizontal,Direction.left,Direction.right] at h ⊢

private theorem paired (u : State) (x y : Int) (hx : u.pos.1=x) (hh : u.dir.horizontal=true)
    (hu : Band y u) (hv : Band y (step u)) :
    (step (step u)).board (x,y) = !u.board (x,y) ∧
    (step (step u)).board (x,y+1) = !u.board (x,y+1) ∧
    (step (step u)).pos.1 =
      (if u.board (x,y) = u.board (x,y+1) then entry u else 2*x-entry u) := by
  obtain ⟨b,⟨a,z⟩,d⟩ := u
  change a=x at hx
  subst a
  have hz : z=y ∨ z=y+1 := by change y≤z ∧ z≤y+1 at hu;omega
  have he : y≠y+1 := by omega
  rcases hz with hz|hz <;> subst z <;> cases d <;> simp [Direction.horizontal] at hh
  all_goals
    cases ha : b (x,y) <;> cases hb : b (x,y+1) <;>
      simp [Band,step,turn,move,Direction.left,Direction.right,ha,hb,flip,entry,he,Ne.symm he]
        at hv ⊢ <;> omega

private theorem external {s : State} {x : Int} (ha : s.pos.1≠x) (y : Int) :
    (step s).board (x,y)=s.board (x,y) := by
  apply flip_other
  exact fun h => ha (congrArg Prod.fst h.symm)

private theorem room (s : State) :
    s.pos.1-1 ≤ (step s).pos.1 ∧ (step s).pos.1 ≤ s.pos.1+1 := by
  unfold step
  cases turn (s.board s.pos) s.dir <;> simp [move] <;> omega

private theorem onward {s : State} {n k : Nat} {x y : Int} (h : StayOn s (k+n) x y) :
    StayOn (run s k) n x y := by
  intro i hi
  rw [← run_add]
  exact h _ (by omega)

private theorem toggle {a b : Bool} {u v : Int} {x : Int}
    (h : a = !b ↔ (u<x ↔ ¬ v<x)) : a=b ↔ (u<x ↔ v<x) := by
  cases a <;> cases b <;> simp at h ⊢ <;> omega

theorem column_gate (s : State) (n : Nat) (x y : Int) (hs : StayOn s n x y)
    (ha : s.pos.1≠x) (hb : (run s n).pos.1≠x) :
    (s.board (x,y)=s.board (x,y+1) → s.pos.1<x → ∀ i ≤ n, (run s i).pos.1≤x) ∧
    (s.board (x,y)≠s.board (x,y+1) →
      ((run s n).board (x,y)=s.board (x,y) ↔ ((run s n).pos.1<x ↔ s.pos.1<x))) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h₀ : n=0
    · subst n
      refine ⟨fun _ h i hi => ?_,fun _ => by simp⟩
      rw [show i=0 by omega,run_zero]
      omega
    have hl := external ha y
    have hu := external ha (y+1)
    by_cases he : (step s).pos.1=x
    · obtain ⟨hh,hent⟩ := approach ha he
      have hv := (vertical hh).trans he
      have hn : 3≤n := by
        have h₁ : n≠1 := by intro h;subst n;exact hb he
        have h₂ : n≠2 := by intro h;subst n;exact hb hv
        omega
      obtain ⟨m,rfl⟩ : ∃ m, n=3+m := ⟨n-3,by omega⟩
      obtain ⟨ha₁,ha₂,hp⟩ := paired (step s) x y he hh (hs 1 (by omega) he) (hs 2 (by omega) hv)
      rw [hl] at ha₁
      rw [hu] at ha₂
      rw [hl,hu,hent] at hp
      change (run s 3).board (x,y)=_ at ha₁
      change (run s 3).board (x,y+1)=_ at ha₂
      change (run s 3).pos.1=_ at hp
      have hne : (run s 3).pos.1 ≠ x := by rw [hp];split <;> omega
      rw [run_add] at hb
      have ht := ih m (by omega) (run s 3) (onward hs) hne hb
      constructor
      · intro hc hd i hi
        have hf : (run s 3).pos.1<x := by rw [hp,ite_eq_left hc];exact hd
        have ht' := ht.1 (by rw [ha₁,ha₂,hc]) hf
        by_cases hj : i<3
        · have hh : i=0 ∨ i=1 ∨ i=2 := by omega
          rcases hh with rfl|rfl|rfl
          · exact Int.le_of_lt hd
          · exact Int.le_of_eq he
          · exact Int.le_of_eq hv
        · rw [show i=3+(i-3) by omega,run_add]
          exact ht' _ (by omega)
      · intro hc
        have ho : (run s 3).pos.1 < x ↔ ¬ s.pos.1 < x := by rw [hp,ite_eq_right hc];omega
        rw [run_add]
        apply toggle
        have hx := ht.2 (by rw [ha₁,ha₂];simpa using hc)
        rwa [ha₁,ho] at hx
    · obtain ⟨m,rfl⟩ : ∃ m, n=1+m := ⟨n-1,by omega⟩
      rw [run_add] at hb
      have ht := ih m (by omega) (step s) (onward (k := 1) hs) he hb
      have ho : (step s).pos.1<x ↔ s.pos.1<x := by have := room s;omega
      constructor
      · intro hc hd i hi
        cases i with
        | zero => exact Int.le_of_lt hd
        | succ i =>
          rw [show i+1=1+i by omega,run_add]
          exact ht.1 (by rw [hl,hu,hc]) (ho.mpr hd) i (by omega)
      · intro hc
        have hx := ht.2 (by rw [hl,hu];exact hc)
        rw [run_add]
        rwa [hl,ho] at hx

theorem gate (s : State) (n : Nat) (x y : Int) (hs : Stay s n y)
    (ha : s.pos.1≠x) (hb : (run s n).pos.1≠x) :
    (s.board (x,y)=s.board (x,y+1) → s.pos.1<x → ∀ i ≤ n, (run s i).pos.1≤x) ∧
    (s.board (x,y)≠s.board (x,y+1) →
      ((run s n).board (x,y)=s.board (x,y) ↔ ((run s n).pos.1<x ↔ s.pos.1<x))) :=
  column_gate s n x y (fun i hi _ => hs i hi) ha hb

theorem column_clear {s : State} {n : Nat} {x y : Int} (hs : StayOn s n x y)
    (ha : s.pos.1<x) (hb : (run s n).pos.1<x) {i : Nat} (hi : i≤n) (he : x < (run s i).pos.1) :
    s.board (x,y)=(run s n).board (x,y) := by
  have ht := column_gate s n x y hs (Int.ne_of_lt ha) (Int.ne_of_lt hb)
  have hn : s.board (x,y) ≠ s.board (x,y+1) :=
    fun h => Int.not_le_of_gt he (ht.1 h ha i hi)
  exact ((ht.2 hn).mpr ⟨fun _ => ha,fun _ => hb⟩).symm

theorem interior_clear {s : State} {n : Nat} {x y : Int} (hs : Stay s n y)
    (ha : s.pos.1<x) (hb : (run s n).pos.1<x) {i : Nat} (hi : i≤n) (he : x < (run s i).pos.1) :
    s.board (x,y)=(run s n).board (x,y) :=
  column_clear (fun j hj _ => hs j hj) ha hb hi he

end LangtonsAnt.Hamming.Rails
