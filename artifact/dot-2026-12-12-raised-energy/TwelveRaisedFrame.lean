import TwelveRaisedGate
import TwelveEnergyWest
import TwelveAdvance

/-!
# Controlling the two exceptional western launches

An east arrival at height 14 can only turn south and then west,
entirely outside the remembered tape. At height 12 a black launch
can only turn north and then west; it toggles the single top bit.
-/

namespace LangtonsAnt.Twelve.Energy.Raised

structure Frame (s : State) (X B : Int) (N : Nat) : Prop where
  west : s.pos.1 < X-4
  fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  guard : Ribbon s X B N

theorem Frame.later {s : State} {X Y B : Int} {N : Nat}
    (h : Frame s X B N) (hxy : X ≤ Y) : Frame s Y B N :=
  ⟨by have := h.west;omega,fun p hp => h.fresh p (by omega),h.axis,
    h.guard.weaken hxy (Nat.le_refl _)⟩

theorem Frame.gate {s : State} {X B : Int} {t b N : Nat}
    (h : Frame s X B N) (ht : t ≤ N)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=X)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape X B (run s t).board b) :
    LangtonsAnt.Twelve.gate b (weight (run s t).pos-B).toNat = true := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  exact gate_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) ht)
    he hp (by omega) (by omega) hm


private theorem outside_far {X B : Int} {p : Point} (h : p.1 ≤ X-5) :
    inside (localPt X B p) = false := by
  apply decide_eq_false
  simp only [localPt,weight];omega

private theorem outside_top {X B : Int} {p : Point} {d : Direction} {T : Western.Table}
    (hx : p.1 < X) (ho : inside (localPt X B p) = false) :
    T.permit (localPt X B p) d = T.top := by
  have h₀ : (localPt X B p).1 ≠ 0 := by simp [localPt];omega
  have h₂ : localPt X B p ≠ (0,2) := by intro hh; exact h₀ (congrArg Prod.fst hh)
  have h₄ : localPt X B p ≠ (0,4) := by intro hh; exact h₀ (congrArg Prod.fst hh)
  simp [Western.Table.permit,ho,h₂,h₄]

theorem Frame.start {s : State} {X B : Int} {N : Nat} (h : Frame s X B N) :
    Flag .top X B (run s 0) := by
  right
  have hx : (run s 0).pos.1 ≤ X-5 := by rw [run_zero];have := h.west;omega
  obtain ⟨m,hm,ht,hl⟩ :=
    admissible_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) (Nat.zero_le _))
  refine ⟨m,hm,ht,?_⟩
  rw [local_far hx] at hl
  rw [outside_top (by omega) (outside_far hx)]
  exact hl

theorem Frame.arrive {s : State} {X B : Int} {t N : Nat} (h : Frame s X B N)
    (ht : t ≤ N) (hx : (run s t).pos.1=X-1) (hd : (run s t).dir=.west) :
    Flag (arrival (weight (run s t).pos-B)) X B (run s t) := by
  right
  have he (y : Int) : (arrival y).table = Western.select y := by
    unfold arrival Western.select
    split <;> first | rfl | split <;> rfl
  rw [he]
  exact Western.first (h.axis.trans (axisParity_run s t).symm)
    (h.guard t ht (by omega)).1
    (admissible_local h.west h.fresh h.axis (h.guard.weaken (Int.le_refl _) ht)) hx hd

theorem Frame.project {s : State} {X B : Int} {t N d : Nat} (h : Frame s X B N)
    (ht : t ≤ N) (hd : 0 < d) (hx : (run s t).pos.1=X) (hw : (run s t).dir=.west) :
    Flag (dropped d (weight (run s t).pos-B)) (X+d) B (run s t) := by
  have h' := h.later (show X ≤ X+(d:Int) by omega)
  rw [dropped]
  split
  next he => exact h'.arrive ht (by omega) hw
  split
  next he =>
    right
    obtain ⟨m,hm,ht',hl⟩ :=
      admissible_local h'.west h'.fresh h'.axis (h'.guard.weaken (Int.le_refl _) ht)
    have ho : inside (localPt (X+d) B (run s t).pos) = false := by
      apply decide_eq_false
      unfold weight at he
      simp only [localPt];omega
    refine ⟨m,hm,ht',?_⟩
    rw [outside_top (by omega) ho]
    exact outer_permits ho hl
  exact Or.inl rfl

theorem flagAdvance {s : State} {X B : Int} {t N : Nat} {k : Kind}
    (hf : Flag k X B (run s t)) (ctx : Frame s X B N)
    (ht : t+1 ≤ N) (hx : (run s t).pos.1<X) :
    Flag k X B (run s (t+1)) := by
  rcases hf with h|h
  · exact Or.inl h
  right
  by_cases hp : X-5 ≤ (run s t).pos.1 ∧ X-5 ≤ (run s (t+1)).pos.1
  · exact h.next k.good (ctx.axis.trans (axisParity_run s t).symm) hx
      (ctx.guard t (by omega) hp.1).1 (ctx.guard (t+1) ht hp.2).1
  have hstep : (run s (t+1)).pos.1 ≤ (run s t).pos.1+1 ∧
      (run s t).pos.1 ≤ (run s (t+1)).pos.1+1 := by
    have he : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [he]; cases (run s (t+1)).dir <;> simp only [move] <;> omega
  obtain ⟨m,hm,htri,hl⟩ := h
  have h₀ := outside_far (B:=B) (show (run s t).pos.1 ≤ X-5 by omega)
  have h₁ := outside_far (B:=B) (show (run s (t+1)).pos.1 ≤ X-5 by omega)
  refine ⟨m,hm,Western.triangle_outside htri h₀,?_⟩
  rw [outside_top hx h₀] at hl
  rw [outside_top (by omega) h₁]
  exact hl

theorem flagExit {s : State} {X B : Int} {t N b : Nat} {k : Kind}
    (hf : Flag k X B (run s t)) (ctx : Frame s X B N) (ht : t ≤ N)
    (he : (run s t).dir=.east) (hp : (run s t).pos.1=X)
    (hh : weight (run s t).pos-B ∈ ports)
    (hm : Tape X B (run s t).board b) :
    licensed k b (weight (run s t).pos-B).toNat = true := by
  unfold licensed
  by_cases hk : k = .plain
  · rw [ite_eq_left hk]
    exact ctx.gate ht he hp hh hm
  rw [ite_eq_right hk]
  obtain ⟨m,hb,ht',hl⟩ := hf.resolve_left hk
  let e := (weight (run s t).pos-B).toNat
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hh
  have hw : weight (run s t).pos = B+e := by dsimp [e];omega
  have hp' : localPt X B (run s t).pos = (0,(e:Int)) := by
    unfold weight at hw
    simp only [localPt,Prod.mk.injEq]
    omega
  rw [he,hp'] at hl
  have hsig : fingerprint (eastSum b) = fingerprint (fun j => target e j - rear m j) := by
    have h := fun {j : Nat} (hj : j≤4) => local_eastSum_mod ctx.west ctx.fresh ctx.axis
      (ctx.guard.weaken (Int.le_refl _) ht) he hp hw hm ht' hj
    simp only [fingerprint,h (by decide : 1≤4),h (by decide : 2≤4),
      h (by decide : 3≤4),h (by decide : 4≤4)]
  rw [hsig]
  exact Western.exit_legal k.good hb (by omega) (by omega) hl

open WidthTen (pairStep)
open DiagonalStrip EastExcursionReplay


variable {X B : Int} {s : State} {u N : Nat} {k : Kind} {a b : Nat}

private theorem high_top {p : Point} {d : Direction} {T : Western.Table}
    (hx : p.1 ≤ X) (hy : B+4 < weight p) :
    T.permit (localPt X B p) d = T.top := by
  have h₀ : 4 < (localPt X B p).2 := by
    unfold weight at hy
    simp only [localPt];omega
  have h₂ : localPt X B p ≠ (0,2) := by
    intro hh
    rw [hh] at h₀;omega
  have h₄ : localPt X B p ≠ (0,4) := by
    intro hh
    rw [hh] at h₀;omega
  have ho : inside (localPt X B p)=false := by
    apply decide_eq_false
    omega
  simp [Western.Table.permit,ho,h₂,h₄]

private theorem hidden_flip {q : Board} {p : Point} {m : Nat}
    (h : Tape X B q m) (hy : weight p > B+12) : Tape X B (flip q p) m := by
  intro r hr hlo hhi
  rw [flip_other _ (by intro e;subst r;omega : r ≠ p)]
  exact h r hr hlo hhi

private theorem flag_high {r : State} (h : Flag k X B r) (hx : r.pos.1 = X)
    (hy : B+4 < weight r.pos) (hx' : (step r).pos.1 ≤ X)
    (hy' : B+4 < weight (step r).pos) : Flag k X B (step r) := by
  rcases h with h|⟨m,hm,ht,hl⟩
  · exact Or.inl h
  right
  have ho : inside (localPt X B r.pos) = false := by
    apply decide_eq_false
    simp only [localPt]
    omega
  refine ⟨m,hm,Western.triangle_outside ht ho,?_⟩
  rw [high_top (X:=X) (by omega) hy] at hl
  rw [high_top hx' hy']
  exact hl

/-- An intermediate at 13 must exit west. An eastern turn
would place the ant at height 14 in the next column. -/
theorem high_step (h : Frame s X B N) (ht : u+1≤N) (hx : (run s u).pos.1=X)
    (hy : weight (run s u).pos=B+13) (hd : (run s u).dir.horizontal=false) :
    (run s (u+1)).pos.1=X-1 ∧ (run s (u+1)).dir=.west ∧
      weight (run s (u+1)).pos=B+12 := by
  have hh : (run s (u+1)).dir.horizontal=true := by
    change (turn _ (run s u).dir).horizontal = true
    cases (run s u).board (run s u).pos <;> cases he : (run s u).dir <;>
      rw [he] at hd <;> first | contradiction | rfl
  have hm : (run s (u+1)).pos = move (run s u).pos (run s (u+1)).dir := rfl
  cases he : (run s (u+1)).dir <;> rw [he] at hh hm <;> try contradiction
  · have hb := h.guard.right ht (by rw [hm];simp [move];omega)
    rw [hm] at hb
    simp [move,weight] at hb hy
    omega
  · rw [hm]
    simp [move,weight] at hy ⊢
    omega

theorem skip_fourteen (h : Frame s X B N) (ht : u+2≤N)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir=.east)
    (hy : weight (run s u).pos=B+14)
    (hb : Tape X B (run s u).board b) (hf : Flag k X B (run s u)) :
    (run s (u+2)).pos.1<X ∧ Tape X B (run s (u+2)).board b ∧
      Flag k X B (run s (u+2)) := by
  have hm : (run s (u+1)).pos = move (run s u).pos (run s (u+1)).dir := rfl
  have hv : (run s (u+1)).dir.horizontal=false := by
    change (turn _ (run s u).dir).horizontal = false
    rw [hd];cases (run s u).board (run s u).pos <;> rfl
  have hx' : (run s (u+1)).pos.1=X :=
    (same_x_after_turn (by rw [hd];rfl : (run s u).dir.horizontal=true)).trans hx
  have hy' : weight (run s (u+1)).pos=B+13 := by
    have hu := (h.guard (u+1) (by omega) (by omega)).2.1 hx'
    rw [hm] at hu ⊢
    cases he : (run s (u+1)).dir <;> rw [he] at hv hu <;>
      first | contradiction | (simp [move,weight] at hu hy ⊢;omega)
  obtain ⟨hx'',_,hy''⟩ := high_step h ht hx' hy' hv
  change (run s (u+2)).pos.1=X-1 at hx''
  refine ⟨by omega,hidden_flip (hidden_flip hb (by omega : weight (run s u).pos>B+12))
    (by omega : weight (run s (u+1)).pos>B+12),?_⟩
  have hf' : Flag k X B (run s (u+1)) :=
    flag_high hf hx (by omega) (by rw [←run_succ];omega) (by rw [←run_succ];omega)
  exact flag_high hf' hx' (by omega) (by change (run s (u+2)).pos.1 ≤ X;omega)
    (by rw [←run_succ];omega)

theorem black_twelve (h : Frame s X B N) (ht : u+2≤N)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir=.east)
    (hy : weight (run s u).pos=B+12)
    (hc : ColMask X B (run s u).board a) (hz : Tape (X+1) B (run s u).board b)
    (hb : a.testBit 12=true) :
    (run s (u+2)).pos.1<X ∧ ColMask X B (run s (u+2)).board (a ^^^ 2^12) ∧
      Tape (X+1) B (run s (u+2)).board b ∧ Flag .top X B (run s (u+2)) := by
  have hc' := hc.flip_here hx (by omega) (by omega)
  have hbit := hc _ hx (by omega) (by omega)
  rw [show (weight (run s u).pos-B).toNat=12 by omega] at hc' hbit
  rw [hb] at hbit
  have hd' : (run s (u+1)).dir=.north := by
    change turn _ (run s u).dir=_
    rw [hd,hbit]
    rfl
  have hm : (run s (u+1)).pos = move (run s u).pos .north := by rw [←hd'];rfl
  have hx' : (run s (u+1)).pos.1=X := by rw [hm];exact hx
  have hy' : weight (run s (u+1)).pos=B+13 := by
    rw [hm];simp [move,weight] at hy ⊢;omega
  obtain ⟨hx'',hd'',hy''⟩ := high_step h ht hx' hy' (by rw [hd'];rfl)
  change (run s (u+2)).pos.1=X-1 at hx''
  change weight (run s (u+2)).pos=B+12 at hy''
  have hz' : Tape (X+1) B (run s (u+1)).board b := hz.west (by omega)
  refine ⟨by omega,?_,hz'.west (by omega),?_⟩
  · intro p hp hl hu
    have hn : p ≠ (run s (u+1)).pos := by intro e;subst p;omega
    exact (flip_other _ hn).trans (hc' p hp hl hu)
  · have ha := h.arrive (t:=u+2) ht hx'' hd''
    rw [show weight (run s (u+2)).pos-B=12 by omega] at ha
    exact ha

end LangtonsAnt.Twelve.Energy.Raised
