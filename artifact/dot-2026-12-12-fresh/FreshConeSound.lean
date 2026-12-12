import FreshConeKernel

/-! From the finite cone's inductive invariant to an actual infinite
trajectory. We make no assumption on how the ant behaves between visits. -/
namespace LangtonsAnt.DiagonalStrip.Fresh.Cone

def rel (o p : Point) : Point := (p.1-o.1, p.2-o.2)
def Outside (o p : Point) : Prop := (rel o p).1 < 0 ∨ (rel o p).2 < 0
def Inside (n : Nat) (o p : Point) : Prop :=
  ¬ Outside o p ∧ weight p ≤ weight o + n

def Agree (n : Nat) (o : Point) (a : Board) (b : Nat) : Prop :=
  ∀ p, Inside n o p → a p = b.testBit (idx (rel o p))

theorem rel_move (o p : Point) (d : Direction) :
    rel o (move p d) = move (rel o p) d := by
  cases d <;> simp [rel,move,Prod.ext_iff] <;> omega

private theorem index_inj {n : Nat} {o p q : Point} (hn : n ≤ 4)
    (hp : Inside n o p) (hq : Inside n o q) (he : idx (rel o p) = idx (rel o q)) :
    p = q := by
  simp only [Inside,Outside,idx,rel,weight] at hp hq he
  have small (x : Nat) (hx : x ≤ 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases small (p.1-o.1+(p.2-o.2)).toNat (by omega) with h|h|h|h|h <;>
    rcases small (q.1-o.1+(q.2-o.2)).toNat (by omega) with h'|h'|h'|h'|h' <;>
    simp [h,h'] at he <;> apply Prod.ext <;> omega

theorem agree_flip {n : Nat} {o p : Point} {a : Board} {b : Nat} (hn : n ≤ 4)
    (ha : Agree n o a b) (hp : Inside n o p) :
    Agree n o (flip a p) (b ^^^ 2 ^ idx (rel o p)) := by
  intro q hq
  have he : idx (rel o p) = idx (rel o q) ↔ q = p :=
    ⟨fun h => (index_inj hn hp hq h).symm,fun h => by rw [h]⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,← ha q hq]
  by_cases h : q = p
  · subst q; simp
  · simp [flip_other _ h, mt he.mp h]

theorem agree_outside {n : Nat} {o p : Point} {a : Board} {b : Nat}
    (ha : Agree n o a b) (hp : Outside o p) : Agree n o (flip a p) b := by
  intro q hq
  have he : q ≠ p := by rintro rfl; exact hq.1 hp
  rw [flip_other _ he,ha q hq]

theorem scan_mono {n f b x y : Nat} {c : Nat → Nat} {v : Bool}
    {p : Point} {d : Direction} (hxy : x ≤ y) (h : scan n v c f b p d y = true) :
    scan n v c f b p d x = true := by
  induction f generalizing b x y p d with
  | zero => contradiction
  | succ f ih =>
    rw [scan] at h ⊢
    split at h <;> rename_i hq
    · rw [ite_eq_left hq]
    rw [ite_eq_right hq]
    split at h <;> rename_i hp
    · rw [ite_eq_left hp]
      exact decide_eq_true (Nat.le_trans hxy (of_decide_eq_true h))
    rw [ite_eq_right hp]
    exact ih (Nat.add_le_add_right hxy _) h

def cost (o : Point) (v : Bool) (s : State) :=
  toll v (rel o s.pos) s.dir (step s).dir

def payments (s : State) (o : Point) (v : Bool) (t : Nat) :=
  via s o t (if v then outgoing s else incoming s) false

theorem payments_succ (s : State) (o : Point) (v : Bool) (t : Nat) :
    (payments s o v (t+1)).length =
      (payments s o v t).length + cost o v (run s t) := by
  have he : rel o (run s t).pos = (0,0) ↔ (run s t).pos = o := by
    simp only [rel, Prod.ext_iff]; omega
  have hd : (step (run s t)).dir = (run s (t+1)).dir := rfl
  unfold payments via visitTimes cost toll
  rw [List.range_succ,List.filter_append,List.filter_append,List.length_append,hd]
  congr 1
  by_cases hp : (run s t).pos = o
  · rw [ite_eq_left (he.mpr hp)]
    cases v <;> simp only [incoming,outgoing,Bool.false_eq_true,↓reduceIte] <;>
      cases h : fromAbove (run s t).dir <;> cases h' : fromAbove (run s (t+1)).dir <;>
      simp [hp,h,h',-run_succ]
  · simp [hp,he]

theorem outside_cost {s : State} {o : Point} {v : Bool} (h : Outside o s.pos) :
    cost o v s = 0 := by
  have hne : rel o s.pos ≠ (0,0) := by
    intro he
    unfold Outside at h
    rw [he] at h
    omega
  simp [cost,toll,hne]

theorem scan_out {n f b k : Nat} {s : State} {o : Point} {v : Bool} {c : Nat → Nat}
    (hc : scan n v c f b (rel o s.pos) s.dir k = true)
    (hx : Outside o s.pos) (hw : weight s.pos ≤ weight o + n) : k ≤ c b := by
  have he : ¬ (n:Int) < weight (rel o s.pos) := by unfold weight rel at *; omega
  cases f with
  | zero => contradiction
  | succ f =>
    unfold Outside at hx
    rw [scan,ite_eq_right he,ite_eq_left hx] at hc
    exact of_decide_eq_true hc

theorem scan_step {n f b k : Nat} {s : State} {o : Point} {v : Bool} {c : Nat → Nat}
    (hc : scan n v c (f+1) b (rel o s.pos) s.dir k = true)
    (ha : Agree n o s.board b) (hx : Inside n o s.pos) :
    scan n v c f (b ^^^ 2 ^ idx (rel o s.pos)) (rel o (step s).pos) (step s).dir
      (k+cost o v s) = true := by
  have he : ¬ (n:Int) < weight (rel o s.pos) := by
    have hs := hx.2
    unfold weight rel at *
    omega
  have hh := hx.1
  unfold Outside at hh
  rw [scan,ite_eq_right he,ite_eq_right hh] at hc
  simp only [cost,step,rel_move,ha s.pos hx]
  exact hc

theorem scan_cost_le {n f b k K F : Nat} {s : State} {o : Point} {v : Bool} {c : Nat → Nat}
    (hn : n ≤ 4) (hsafe : Safe n v K c F)
    (hw : ∀ t, weight (run s t).pos ≤ weight o + n)
    (hc : scan n v c f b (rel o s.pos) s.dir k = true) (ha : Agree n o s.board b) :
    k ≤ K+1 := by
  induction f generalizing s b k with
  | zero => contradiction
  | succ f ih =>
    by_cases hx : Outside o s.pos
    · exact Nat.le_trans (scan_out hc hx (hw 0)) (hsafe.bound _)
    have hin : Inside n o s.pos := ⟨hx,hw 0⟩
    have hstep (t : Nat) : weight (run (step s) t).pos ≤ weight o + n := by
      simpa only [run_add s 1 t, run_succ, run_zero] using hw (1+t)
    have h := ih hstep (scan_step hc ha hin) (agree_flip hn ha hin)
    omega


/-- Every actual entry into the triangle uses one of the checked ports. -/
theorem port {n : Nat} {s : State} {o : Point} {v : Bool}
    (hx : Outside o s.pos) (hin : ¬ Outside o (step s).pos)
    (hw : weight (step s).pos ≤ weight o+n) (hv : upperColor s o = v) :
    (∃ i : Nat, i < n+1 ∧ rel o (step s).pos = (0,(i:Int)) ∧ (step s).dir = .east ∧
      i%2 = (if v then 1 else 0)) ∨
    (∃ i : Nat, i < n+1 ∧ rel o (step s).pos = ((i:Int),0) ∧ (step s).dir = .north ∧
      i%2 ≠ (if v then 1 else 0)) := by
  have ha : (weight (step s).pos + if (step s).dir.horizontal then 1 else 0)%2 = axisParity s :=
    axisParity_step s
  have hv' : weight o % 2 = axisParity s ↔ v = true := by rw [← hv]; simp [upperColor]
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  simp only [Outside,rel] at hx hin
  cases hd : (step s).dir with
  | north =>
    right
    refine ⟨((step s).pos.1-o.1).toNat,?_,?_,rfl,?_⟩ <;>
      rw [hd] at hm ha <;> cases v <;>
      simp [hm, move, rel, weight, Direction.horizontal, Prod.ext_iff] at hw hin ha hv' ⊢ <;>
      omega
  | east =>
    left
    refine ⟨((step s).pos.2-o.2).toNat,?_,?_,rfl,?_⟩ <;>
      rw [hd] at hm ha <;> cases v <;>
      simp [hm, move, rel, weight, Direction.horizontal, Prod.ext_iff] at hw hin ha hv' ⊢ <;>
      omega
  | south | west =>
    rw [hd] at hm
    simp only [hm, move] at hin
    omega

def Inv (n : Nat) (o : Point) (v : Bool) (c : Nat → Nat) (s : State) (k : Nat) : Prop :=
  ∃ b f, Agree n o s.board b ∧ scan n v c f b (rel o s.pos) s.dir k = true

theorem inv_step {n k K F : Nat} {s : State} {o : Point} {v : Bool} {c : Nat → Nat}
    (hn : n ≤ 4) (hsafe : Safe n v K c F) (hpos : 0 < k)
    (hw : weight s.pos ≤ weight o+n) (hw' : weight (step s).pos ≤ weight o+n)
    (hv : upperColor s o = v) (hi : Inv n o v c s k) :
    Inv n o v c (step s) (k+cost o v s) := by
  obtain ⟨b,f,ha,hc⟩ := hi
  by_cases hx : Outside o s.pos
  · rw [outside_cost hx, Nat.add_zero]
    have hle := scan_out hc hx hw
    have hsame : Agree n o (step s).board b := agree_outside ha hx
    by_cases hx' : Outside o (step s).pos
    · refine ⟨b,1,hsame,?_⟩
      have he : ¬ (n:Int) < weight (rel o (step s).pos) := by unfold weight rel at *; omega
      unfold Outside at hx'
      rw [scan,ite_eq_right he,ite_eq_left hx']
      exact decide_eq_true hle
    · have hf := hsafe.safe b
      rw [closedAt,ite_eq_right (show c b ≠ 0 by omega),List.all_eq_true] at hf
      refine ⟨b,F,hsame,scan_mono hle ?_⟩
      rcases port hx hx' hw' hv with ⟨i,hi,he,hd,hr⟩|⟨i,hi,he,hd,hr⟩
      · have hh := hf i (List.mem_range.mpr hi)
        rw [launch,ite_eq_left hr] at hh
        rw [he,hd]; exact hh
      · have hh := hf i (List.mem_range.mpr hi)
        rw [launch,ite_eq_right hr] at hh
        rw [he,hd]; exact hh
  · have hin : Inside n o s.pos := ⟨hx,hw⟩
    cases f with
    | zero => contradiction
    | succ f => exact ⟨_,f,agree_flip hn ha hin,scan_step hc ha hin⟩

/-- At a clean site, the count proved by the finite cone applies to
every prefix of an actual orbit under the upper wall. -/
theorem paid_bound {n K F : Nat} {s : State} {o : Point} {v : Bool} {c : Nat → Nat}
    (hn : n ≤ 4) (hsafe : Safe n v K c F)
    (hw : ∀ t, weight (run s t).pos ≤ weight o+n)
    (hf : Clean s o n) (hv : upperColor s o = v) (t : Nat) :
    (payments s o v t).length ≤ K := by
  have h0 : Outside o s.pos := by
    apply Classical.byContradiction
    intro h
    have hw0 : weight s.pos ≤ weight o+n := hw 0
    simp only [Outside,rel,weight] at h hw0
    exact (hf s.pos (by omega) (by omega)).2 rfl
  have hi (k : Nat) : Inv n o v c (run s k) ((payments s o v k).length+1) := by
    induction k with
    | zero =>
      change Inv n o v c s 1
      refine ⟨0,1,?_,?_⟩
      · intro p hp
        have hl : o.1 ≤ p.1 := by simp only [Inside,Outside,rel] at hp; omega
        have hu : p.1 ≤ o.1 + n := by simp only [Inside,Outside,rel,weight] at hp; omega
        simp [(hf p (by omega) hu).1]
      · have he : ¬ (n:Int) < weight (rel o s.pos) := by
          have hw0 : weight s.pos ≤ weight o+n := hw 0
          unfold weight rel at *
          omega
        unfold Outside at h0
        rw [scan,ite_eq_right he,ite_eq_left h0]
        exact decide_eq_true hsafe.initial
    | succ k ih =>
      have hv' : upperColor (run s k) o = v := by
        unfold upperColor at hv ⊢
        rw [axisParity_run,hv]
      have h := inv_step hn hsafe (by omega) (hw k) (hw (k+1)) hv' ih
      rw [payments_succ,Nat.add_right_comm _ (cost o v (run s k)) 1]
      exact h
  obtain ⟨b,f,ha,hc⟩ := hi t
  have ht (i : Nat) : weight (run (run s t) i).pos ≤ weight o+n := by
    rw [← run_add]
    exact hw _
  have h := scan_cost_le hn hsafe ht hc ha
  omega

#print axioms paid_bound
end LangtonsAnt.DiagonalStrip.Fresh.Cone
