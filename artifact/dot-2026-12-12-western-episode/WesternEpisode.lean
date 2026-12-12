import WesternEpisodeData

namespace LangtonsAnt.Twelve.Western

def select (h : Int) : Table := if h=0 then floor else if h=2 then near else high

theorem select_good (h : Int) : (select h).good = true := by
  unfold select
  split
  · exact floor_good
  split
  · exact near_good
  · exact high_good

private theorem mono {a b i : Nat} (h : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have he := congrArg (fun q : Nat => q.testBit i) h
  simpa only [Nat.testBit_and,ha,Bool.true_and] using he

private theorem Table.move_inside {T : Table} {p : Point} {d : Direction} {m : Nat}
    (hg : T.good = true) (hi : inside p = true) (hm : m < 1024)
    (hl : (T.permit p d).testBit m = true)
    (hs : 0 ≤ weight (move p (turn (m.testBit (index p)) d))) :
    (T.permit (move p (turn (m.testBit (index p)) d))
      (turn (m.testBit (index p)) d)).testBit (m ^^^ 2^(index p)) = true := by
  simp only [Table.good,Bool.and_eq_true] at hg
  have hc := List.all_eq_true.mp hg.1.1.1.1.1 p (inside_points hi)
  have hd : d ∈ dirs := by cases d <;> simp [dirs]
  have h := List.all_eq_true.mp hc d hd
  simp only [Table.permit,hi,↓reduceIte] at hl
  have hn : T.live (index p) d ≠ 0 := by intro hz; simp [hz] at hl
  simp only [Bool.or_eq_true,beq_iff_eq,hn,false_or] at h
  simpa only [Table.closes,hl,Bool.not_true,Bool.false_or,decide_eq_false (Int.not_lt.mpr hs)]
    using List.all_eq_true.mp h m (List.mem_range.mpr hm)

private theorem Table.move_top {T : Table} {p : Point} {d : Direction} {m : Nat}
    (hg : T.good = true) (hi : inside p = false) (hf : 0 ≤ weight p)
    (hx : p.1<0)
    (ha : (weight (move p d) + if d.horizontal then 1 else 0) % 2 = 1)
    (hl : T.top.testBit m = true) : (T.permit (move p d) d).testBit m = true := by
  have ho : ¬(p.1 < 0 ∧ p.2 ≤ 4 ∧ 0 ≤ weight p) := of_decide_eq_false hi
  by_cases ht : inside (move p d) = true
  · have ht' := of_decide_eq_true ht
    have hin : (move p d = (-3,4) ∧ d = .south) ∨ (move p d = (-1,4) ∧ d = .south) := by
      cases d <;> simp [move,Direction.horizontal,weight] at ho hf ha ht' ⊢ <;> omega
    simp only [Table.good,Bool.and_eq_true,beq_iff_eq] at hg
    rcases hin with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h,h']
    · exact mono hg.1.1.1.1.2 hl
    · exact mono hg.1.1.1.2 hl
  · have hn : ¬(move p d = (0,2) ∧ d = .east) ∧ ¬(move p d = (0,4) ∧ d = .east) := by
      cases d <;> simp [weight,move] at ho hf ⊢ <;> omega
    simp only [Table.permit,ht,hn.1,hn.2,↓reduceIte]
    exact hl

def Live (T : Table) (X B : Int) (s : State) : Prop :=
  ∃ m, m < 1024 ∧ Triangle X B s.board m ∧
    (T.permit (localPt X B s.pos) s.dir).testBit m = true

private theorem first {s : State} {X B : Int}
    (ha : (B+1)%2=axisParity s) (hb : B≤weight s.pos) (h : Admissible X B s)
    (hx : s.pos.1=X-1) (hd : s.dir=.west) :
    Live (select (weight s.pos-B)) X B s := by
  obtain ⟨m,hm,ht,hl⟩ := h
  refine ⟨m,hm,ht,?_⟩
  simp only [axisParity,hd,Direction.horizontal,↓reduceIte] at ha
  rw [hd] at hl ⊢
  unfold select
  split
  next he =>
    have hp : localPt X B s.pos = (-1,1) := by unfold weight at he;simp [localPt];omega
    rw [hp] at hl ⊢
    exact hl
  split
  next he =>
    have hp : localPt X B s.pos = (-1,3) := by unfold weight at he;simp [localPt];omega
    rw [hp] at hl ⊢
    exact hl
  have hh : B+4≤weight s.pos := by omega
  have ho : inside (localPt X B s.pos)=false := by
    apply decide_eq_false
    unfold weight at hh
    simp [localPt]
    omega
  simp [permits,Table.permit,ho] at hl ⊢
  exact hl

private theorem triangle_flip {X B : Int} {b : Board} {m : Nat} {p : Point}
    (ht : Triangle X B b m) (hi : inside (localPt X B p) = true) :
    Triangle X B (flip b p) (m ^^^ 2^(index (localPt X B p))) := by
  intro q hq
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ht q hq]
  by_cases he : q=p
  · subst q; simp
  · have hn : index (localPt X B p) ≠ index (localPt X B q) := by
      intro h
      have h' := index_unique hi hq h
      simp only [localPt,Prod.mk.injEq] at h'
      exact he (Prod.ext (by omega) (by omega))
    simp [flip_other _ he,hn]

private theorem triangle_outside {X B : Int} {b : Board} {m : Nat} {p : Point}
    (ht : Triangle X B b m) (hi : inside (localPt X B p) = false) :
    Triangle X B (flip b p) m := by
  intro q hq
  have hn : q ≠ p := by intro h; subst q; rw [hq] at hi; contradiction
  rw [flip_other _ hn,ht q hq]

private theorem Live.next {s : State} {X B : Int} {T : Table}
    (h : Live T X B s) (hg : T.good = true) (ha : (B+1)%2=axisParity s)
    (hx : s.pos.1<X) (h₀ : B≤weight s.pos) (h₁ : B≤weight (step s).pos) :
    Live T X B (step s) := by
  obtain ⟨m,hm,ht,hl⟩ := h
  have hm' : localPt X B (step s).pos = move (localPt X B s.pos) (step s).dir :=
    local_move X B s.pos _
  cases hi : inside (localPt X B s.pos) with
  | false =>
    refine ⟨m,hm,triangle_outside ht hi,?_⟩
    rw [hm']
    have hx' : (localPt X B s.pos).1 < 0 := by simp [localPt];omega
    have hn : localPt X B s.pos ≠ (0,2) := by
      intro h;have := congrArg Prod.fst h;simp only at this;omega
    have hn' : localPt X B s.pos ≠ (0,4) := by
      intro h;have := congrArg Prod.fst h;simp only at this;omega
    simp [Table.permit,hi,hn,hn'] at hl
    refine Table.move_top hg hi (by rw [local_weight];omega) hx' ?_ hl
    rw [←hm',local_weight]
    rw [←axisParity_step s] at ha
    unfold axisParity at ha
    omega
  | true =>
    have hb : 2^index (localPt X B s.pos)<2^10 :=
      Nat.pow_lt_pow_right (by decide) (index_bound hi)
    refine ⟨_,Nat.xor_lt_two_pow hm hb,triangle_flip ht hi,?_⟩
    have hd : (step s).dir = turn (m.testBit (index (localPt X B s.pos))) s.dir := by
      change turn (s.board s.pos) s.dir = _
      rw [ht _ hi]
    rw [hm',hd]
    apply Table.move_inside hg hi hm hl
    rw [←hd,←hm',local_weight]
    omega

/-- Until the next east crossing, status on the west side depends on
the original west height class 0, 2 or ≥4. The mask can be changed by
upper entries but never by another arbitrary east-to-west launch. -/
theorem episode {s : State} {X B : Int} {t u : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i ≤ u → B ≤ weight (run s i).pos)
    (ht : t≤u) (hp : (run s t).pos.1=X-1) (hd : (run s t).dir=.west)
    (hwalk : ∀ i, t≤i → i<u → (run s i).pos.1<X) :
    Live (select (weight (run s t).pos-B)) X B (run s u) := by
  induction u with
  | zero =>
    rw [show t=0 by omega] at hp hd ⊢
    exact first (ha.trans (axisParity_run s 0).symm) (hs 0 (by omega))
      (admissible_run hx hw ha hs) hp hd
  | succ u ih =>
    by_cases he : t=u+1
    · subst t
      exact first (ha.trans (axisParity_run s _).symm) (hs _ (by omega))
        (admissible_run hx hw ha hs) hp hd
    have h := ih (fun i hi => hs i (by omega)) (by omega)
      (fun i hi hi' => hwalk i hi (by omega))
    exact h.next (select_good _) (ha.trans (axisParity_run s u).symm)
      (hwalk u (by omega) (by omega)) (hs u (by omega)) (hs (u+1) (by omega))

private theorem verified {e masks choices m : Nat}
    (h : Table.good.verifyAt e masks choices = true)
    (hm : m < 1024) (hl : masks.testBit m = true) :
    choices.testBit (fingerprint (fun j => target e j - rear m j)) = true := by
  simpa [hl] using List.all_eq_true.mp h m (List.mem_range.mpr hm)

private theorem exit_legal {T : Table} {m e : Nat} (hg : T.good = true)
    (hm : m < 1024) (he : 2 ≤ e) (ha : e%2 = 0)
    (hx : (T.permit (0,e) .east).testBit m = true) :
    (T.legal e).testBit (fingerprint (fun j => target e j - rear m j)) = true := by
  simp only [Table.good,Bool.and_eq_true] at hg
  by_cases h₂ : e=2
  · subst e
    exact verified hg.1.1.2 hm hx
  by_cases h₄ : e=4
  · subst e
    exact verified hg.1.2 hm hx
  have hhigh : 4 < e := by omega
  have htop : T.top.testBit m=true := by
    simpa [Table.permit,inside,show (e:Int)≠2 by omega,show (e:Int)≠4 by omega] using hx
  have h₆ := verified hg.2 hm htop
  have te : ∀ j, j≤4 → target e j=target 6 j := by
    intro j hj
    simp [target,show ¬e<j by omega,show e≠j by omega,show ¬6<j by omega,show 6≠j by omega]
  simpa only [Table.legal,h₂,h₄,↓reduceIte,fingerprint,te 1 (by decide),te 2 (by decide),
    te 3 (by decide),te 4 (by decide)] using h₆

theorem return_mask {s : State} {X B : Int} {t u e : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i ≤ u → B ≤ weight (run s i).pos)
    (ht : t<u) (hp : (run s t).pos.1=X-1) (hd : (run s t).dir=.west)
    (hwalk : ∀ i, t≤i → i<u → (run s i).pos.1<X)
    (hc : (run s u).pos.1=X) (he : (run s u).dir=.east)
    (hh : weight (run s u).pos=B+e) :
    2 ≤ e ∧ e%2 = 0 ∧ ∃ m,
      Triangle X B (run s u).board m ∧
      ((select (weight (run s t).pos-B)).legal e).testBit
        (fingerprint (fun j => target e j - rear m j)) = true := by
  have hpar := ha.trans (axisParity_run s u).symm
  simp only [axisParity,he,Direction.horizontal,↓reduceIte,hh] at hpar
  have hw' := hs (u-1) (by omega)
  have hm : (run s u).pos = move (run s (u-1)).pos .east := by
    rw [←he]
    cases u with
    | zero => omega
    | succ u => rfl
  have hf : weight (run s u).pos=weight (run s (u-1)).pos+1 := by
    rw [hm];simp [weight,move];omega
  obtain ⟨m,hbound,ht',hl⟩ := episode hx hw ha hs (Nat.le_of_lt ht) hp hd hwalk
  have hloc : localPt X B (run s u).pos = (0,(e:Int)) := by
    unfold weight at hh
    simp [localPt];omega
  rw [he,hloc] at hl
  exact ⟨by omega,by omega,m,ht',exit_legal (select_good _) hbound (by omega) (by omega) hl⟩

#print axioms episode
#print axioms return_mask

end LangtonsAnt.Twelve.Western
