import DiagonalStripPeriodicity

/-!
# A finite passage test for translating tails

Record entry heights at a vertical cut on the *observed prefix*, newest
first. If two fresh cuts have the same stack when the ant is east of both,
all completed excursions replay. The remaining, unfinished excursions agree
on their initial east half-planes. Their start times delimit a guard interval,
which propagates its own guard by induction. There is no assumption about a
future stay, an escape direction, a strip, or even finite initial support.
-/
namespace LangtonsAnt.FinitePassage

open EastExcursionReplay DiagonalStrip

/-- Eastward entry heights at times 1 through N, most recent first. -/
def stack (X : Int) (s : State) : Nat → List Int
  | 0 => []
  | n+1 => if (run s n).pos.1 < X ∧ X ≤ (run s (n+1)).pos.1 then
      height s n :: stack X s n else stack X s n

def key (X H : Int) (s : State) (N : Nat) : List Int :=
  (stack X s N).map fun h => h-H

abbrev frame (X H : Int) (s : State) : State := translate (-X,X-H) s

theorem in_frame (X H : Int) (s : State) : East 0 (frame X H s) ↔ East X s := by
  change 0 ≤ -X + s.pos.1 ↔ X ≤ s.pos.1
  omega

theorem height_in_frame (X H : Int) (s : State) (n : Nat) :
    height (frame X H s) n = height s n - H := by
  unfold height
  rw [translate_run]
  change weight (addPoint (-X,X-H) (run s (n+1)).pos) = _
  rw [weight_addPoint]
  unfold weight
  omega

theorem stack_in_frame (X H : Int) (s : State) (n : Nat) :
    stack 0 (frame X H s) n = key X H s n := by
  unfold key
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : ((run (frame X H s) n).pos.1 < 0 ∧ 0 ≤ (run (frame X H s) (n+1)).pos.1) ↔
        ((run s n).pos.1 < X ∧ X ≤ (run s (n+1)).pos.1) := by
      rw [translate_run, translate_run]; simp only [translate, addPoint]
      omega
    simp only [stack, he, ih, height_in_frame, List.map_cons, apply_ite (List.map _)]

/-- The board after replaying a list of completed excursions.
West-side cells are deliberately unconstrained. -/
inductive Closed (X : Int) (a : Board) : List Int → Board → Prop
  | nil {b} (eq : Boards X a b) : Closed X a [] b
  | cons {prev b h s n c} (old : Closed X a prev b)
      (ent : Entry X h b s) (out : Exit X s n)
      (eq : Boards X (run s n).board c) : Closed X a (h :: prev) c

theorem Closed.changeBoard {X : Int} {a b c : Board} {hs : List Int}
    (h : Closed X a hs b) (eq : Boards X b c) : Closed X a hs c := by
  cases h with
  | nil e => exact .nil (e.trans eq)
  | cons old ent out e => exact .cons old ent out (e.trans eq)

theorem Closed.uniqueEast {X : Int} {a b a' b' : Board} {hs : List Int}
    (ha : Boards X a a') (h : Closed X a hs b) (h' : Closed X a' hs b') :
    Boards X b b' := by
  induction h generalizing b' with
  | nil e =>
    cases h' with
    | nil e' => exact e.symm.trans (ha.trans e')
  | cons old ent out e ih =>
    cases h' with
    | cons old' ent' out' e' =>
      have he := ent.agrees (ih old') ent'
      have hn := equal_exit he out out'
      cases hn
      exact e.symm.trans ((prefix_agrees he _ out.inside).2.2.trans e')

/-- A stack whose newest excursion has started but need not have ended. -/
def Pending (X : Int) (a : Board) (xs : List Int) (s : State) : Prop :=
  ∃ h prev b, xs = h :: prev ∧ Closed X a prev b ∧ Entry X h b s

theorem Pending.x {X : Int} {a : Board} {xs : List Int} {s : State}
    (h : Pending X a xs s) : s.pos.1 = X := by
  obtain ⟨_,_,_,_,_,e⟩ := h
  exact congrArg Prod.fst e.1

theorem Pending.agrees {X : Int} {a a' : Board} {xs : List Int} {s s' : State}
    (ha : Boards X a a') (h : Pending X a xs s) (h' : Pending X a' xs s') :
    Agrees X s s' := by
  obtain ⟨u,us,b,rfl,c,e⟩ := h
  obtain ⟨v,vs,b',eq,c',e'⟩ := h'
  cases eq
  exact e.agrees (c.uniqueEast ha c') e'

theorem finite_trace (s : State) (X : Int) (h₀ : ¬ East X s) (N : Nat) :
    (¬ East X (run s N) → Closed X s.board (stack X s N) (run s N).board) ∧
    (East X (run s N) → ∃ t ≤ N, Pending X s.board (stack X s N) (run s t) ∧
      ∀ j, t ≤ j → j ≤ N → East X (run s j)) := by
  induction N with
  | zero => exact ⟨fun _ => .nil (fun _ _ => rfl), fun h => (h₀ h).elim⟩
  | succ n ih =>
    by_cases hi : East X (run s n)
    · have hsame : stack X s (n+1) = stack X s n := by
        rw [stack, ite_eq_right]
        unfold East at hi
        omega
      rw [hsame]
      obtain ⟨t,ht,hp,hs⟩ := ih.2 hi
      constructor
      · intro he
        obtain ⟨h,prev,b,eq,c,e⟩ := hp
        rw [eq]
        have out : Exit X (run s t) (n+1-t) := by
          constructor
          · intro j hj
            rw [← run_add]
            exact hs _ (by omega) (by omega)
          · rw [← run_add, show t + (n+1-t) = n+1 by omega]
            exact he
        apply Closed.cons c e out
        rw [← run_add, show t + (n+1-t) = n+1 by omega]
        exact fun _ _ => rfl
      · intro he
        refine ⟨t,by omega,hp,fun j hj hj' => ?_⟩
        by_cases h : j = n+1
        · rwa [h]
        · exact hs _ hj (by omega)
    · have hw := ih.1 hi
      constructor
      · intro he
        rw [stack, ite_eq_right (fun h => he h.2)]
        apply hw.changeBoard
        exact west_gap_preserves (run s n) 1 (fun j hj => by
          have : j = 0 := by omega
          subst j
          exact hi)
      · intro he
        have hc : Crossing X s n := ⟨hi,he⟩
        have hp := crossing_pose hc
        have hn : (run s n).pos.1 < X := Int.lt_of_not_ge hi
        rw [stack, ite_eq_left ⟨hn,he⟩]
        refine ⟨n+1,Nat.le_refl _,⟨height s n, stack X s n, (run s n).board, rfl,
          hw,hp.1,hp.2,?_⟩,?_⟩
        · exact west_gap_preserves (run s n) 1 (fun j hj => by
            have : j = 0 := by omega
            subst j
            exact hi)
        · intro j hj hj'
          rwa [show j = n+1 by omega]

/-- East-half-plane agreement at the two aligned start states propagates.
The inductive guard on the first interval is the only bound needed. -/
theorem guard_propagates {s : State} {X Y H J : Int} {u v : Nat}
    (hXY : X < Y) (huv : u < v)
    (ha : Agrees 0 (frame X H (run s u)) (frame Y J (run s v)))
    (guard : ∀ j, u ≤ j → j < v → East X (run s j)) :
    ∀ k, East 0 (run (frame X H (run s u)) k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [translate_run, in_frame, ← run_add]
    by_cases hk : u+k < v
    · exact guard _ (by omega) hk
    let j := u+k-v
    have hsmall : j < k := by dsimp [j]; omega
    have hc := prefix_agrees ha j (fun i hi => ih i (by omega))
    have hh := ih j hsmall
    unfold East at hh
    rw [hc.1] at hh
    have he := (in_frame Y J (run s (u+k))).mp (by
      rw [translate_run, ← run_add, show v+j=u+k by dsimp [j]; omega] at hh
      exact hh)
    unfold East at he ⊢
    omega

/-- Two equal recentered finite stacks force periodic reads and a nonzero
translation. The onset and one full period fit inside the observed prefix. -/
theorem finite_passage_shift {s : State} {X Y H J : Int} {N : Nat}
    (h₀ : s.pos.1 < X) (hXY : X < Y)
    (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (hn : Y ≤ (run s N).pos.1) (eq : key X H s N = key Y J s N) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧ HighwayFrom s u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s (u+k+P) = readColor s (u+k) := by
  have aux (Z L : Int) (hz : X ≤ Z) (hz' : Z ≤ Y) :
      ∃ t ≤ N, Pending 0 (frame Z L s).board (key Z L s N) (frame Z L (run s t)) ∧
        ∀ j, t ≤ j → j ≤ N → East Z (run s j) := by
    have hstart : ¬ East 0 (frame Z L s) := by rw [in_frame]; unfold East; omega
    have hend : East 0 (run (frame Z L s) N) := by
      rw [translate_run, in_frame]
      unfold East; omega
    obtain ⟨t,ht,hp,hg⟩ := (finite_trace _ _ hstart N).2 hend
    rw [stack_in_frame, translate_run] at hp
    refine ⟨t,ht,hp,fun j hj hj' => ?_⟩
    have hh := hg j hj hj'
    rwa [translate_run,in_frame] at hh
  obtain ⟨u,hu,pu,gu⟩ := aux X H (by omega) (by omega)
  obtain ⟨v,hv,pv,gv⟩ := aux Y J (by omega) (by omega)
  rw [eq] at pu
  have hb : Boards 0 (frame X H s).board (frame Y J s).board := by
    intro p hp
    change s.board (subPoint p (-X,X-H)) = s.board (subPoint p (-Y,Y-J))
    rw [hw _ (by dsimp [subPoint]; omega), hw _ (by dsimp [subPoint]; omega)]
  have ha := pu.agrees hb pv
  have huv : u < v := by
    by_cases h : v ≤ u
    · have hp := pu.x
      change -X + (run s u).pos.1 = 0 at hp
      have hx := gv u h hu
      unfold East at hx
      omega
    · omega
  have he := guard_propagates hXY huv ha (fun j hj hj' => gu j hj (by omega))
  have hall (k : Nat) := prefix_agrees ha k (fun i _ => he i)
  refine ⟨u,v-u,by omega,by omega,?_,?_⟩
  · intro n hnu
    let k := n-u
    have hc := hall k
    rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
      show u+k=n by dsimp [k]; omega,
      show v+k=n+(v-u) by dsimp [k]; omega] at hc
    obtain ⟨hpos,hdir,_⟩ := hc
    simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro k
    have hc := read_of_agrees (hall k) (he k)
    have hrd : readColor (frame X H (run s u)) k = readColor (frame Y J (run s v)) k := hc
    rw [translate_readColor, translate_readColor] at hrd
    have heq' : readColor s (u+k) = readColor s (v+k) := by
      simpa only [readColor, run_add s u k, run_add s v k] using hrd
    rw [show u+k+(v-u)=v+k by omega]
    exact heq'.symm

/-- With absolute heights in place of recentered heights, drift is diagonal. -/
theorem finite_passage {s : State} {X Y : Int} {N : Nat}
    (h₀ : s.pos.1 < X) (hXY : X < Y)
    (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (hn : Y ≤ (run s N).pos.1) (eq : stack X s N = stack Y s N) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧ HighwayFrom s u P (Y-X,-(Y-X)) ∧
      ∀ k, readColor s (u+k+P) = readColor s (u+k) := by
  simpa using finite_passage_shift (H := 0) (J := 0) h₀ hXY hw hn (by unfold key; rw [eq])

#print axioms finite_trace
#print axioms finite_passage_shift
#print axioms guard_propagates
#print axioms finite_passage
end LangtonsAnt.FinitePassage

