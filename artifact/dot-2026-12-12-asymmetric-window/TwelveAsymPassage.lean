import TwelveAsymGate
import TwelveEnergyWest
import TwelveAdvance

/-!
# Transporting the span-twelve energy proof through a sloped guard

Western masks are propagated with a floor alone. A transfer over x=X
can land outside the upper guard only if it moves west, which decreases
the height at the last step and therefore supplies its own upper bound.
All uses of the row checker and all certified data are unchanged.
-/

namespace LangtonsAnt.Twelve.Energy.Sloped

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

private structure WesternPoint (s : State) (X B : Int) (r : Item) (u a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s u).board a
  tape : Tape (X+1) B (run s u).board r.z
  xpos : (run s u).pos.1 < X
  bit : ∃ k, Flag k X B (run s u) ∧ (r.west k).testBit a = true

private def Here (s : State) (X B : Int) (r : Item) (t : Nat) : Prop :=
  ∃ a, AtRight s X B ⟨r.z,r.l⟩ t a ∨ WesternPoint s X B r t a

private theorem guard_port {s : State} {X B : Int} {u N : Nat}
    (ctx : Ribbon s X B N) (axis : (B+1)%2=axisParity s) (hu : 0<u)
    (ht : u≤N) (hx : X ≤ (run s u).pos.1) (he : (run s u).dir=.east) :
    weight (run s u).pos-B ∈ ports := by
  have hm : (run s u).pos = move (run s (u-1)).pos (run s u).dir := by
    cases u with
    | zero => omega
    | succ u => rfl
  rw [he] at hm
  have hw : weight (run s u).pos = weight (run s (u-1)).pos+1 := by
    rw [hm]; simp [weight,move];omega
  have hp := axis.trans (axisParity_run s u).symm
  simp only [axisParity,he,Direction.horizontal,ite_true] at hp
  have hx' : (run s u).pos.1 = (run s (u-1)).pos.1+1 := by rw [hm];rfl
  have hl := ctx (u-1) (by omega) (by omega)
  have hh := ctx.right ht hx
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega


private theorem guarded_pair {s : State} {X B : Int} {r : Item} {u a A N : Nat}
    (hctx : Frame s X B N) (htime : u+2≤N) (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s u).board a) (hz : Tape (X+1) B (run s u).board r.z)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir.horizontal = true)
    (ht : transfer A r (weight (run s u).pos-B) (run s u).dir = true) :
    Here s X B r (u+2) := by
  have ctx := hctx.guard
  have h := ctx.right (i:=u) (by omega) (by omega)
  have hx' : (run s (u+1)).pos.1 = X := (same_x_after_turn hd).trans hx
  have hx'' : X-5 ≤ (run s (u+2)).pos.1 := by
    change X-5 ≤ (move (run s (u+1)).pos (run s (u+2)).dir).1
    cases (run s (u+2)).dir <;> simp only [move] <;> omega
  have h₁ := ctx.right (i:=u+1) (by omega) (by omega)
  have h₂ : B ≤ weight (run s (u+2)).pos ∧ weight (run s (u+2)).pos ≤ B+12 := by
    refine ⟨(ctx _ htime hx'').1,?_⟩
    by_cases hr : X ≤ (run s (u+2)).pos.1
    · exact (ctx.right htime hr).2
    have hm : (run s (u+2)).pos = move (run s (u+1)).pos (run s (u+2)).dir := rfl
    rw [hm] at hr ⊢
    unfold weight at h₁ ⊢
    cases hcase : (run s (u+2)).dir <;> rw [hcase] at hr <;> simp only [move] at hr ⊢ <;> omega
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd h h₁ h₂
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  let out := pairStep a (weight (run s u).pos-B) (run s u).dir
  refine ⟨out.1,?_⟩
  change (run s (u+2)).pos.1=X+WidthTen.dx out.2.2 at hx'
  change (run s (u+2)).dir=out.2.2 at hd'
  change out.2.2.horizontal=true at hh
  change weight (run s (u+2)).pos-B=out.2.1 at hy'
  change (r.target out.2.2 out.2.1).testBit out.1=true at hA'
  cases he : out.2.2 <;> rw [he] at hh hx' hd' hA'
  · contradiction
  · exact Or.inl ⟨ha',hc',hz',hx',hd',by rw [hy']; exact hA'⟩
  · contradiction
  · change (run s (u+2)).pos.1=X+(-1) at hx'
    refine Or.inr ⟨ha',hc',hz',by omega,_,hctx.arrive htime (by omega) hd',?_⟩
    rw [hy']; exact hA'



private theorem entry_before {s : State} {X B : Int} {b t N : Nat} {k : Kind}
    (hctx : Frame s X B N) (hf : Flag k X B (run s t))
    (hw : (run s t).pos.1 < X) (ht : t ≤ N) (hn : X ≤ (run s N).pos.1)
    (hb : Tape X B (run s t).board b) :
    ∃ u, t < u ∧ u ≤ N ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Tape X B (run s u).board b ∧ Flag k X B (run s u) := by
  obtain ⟨u,hu,⟨ht',hx⟩,hp⟩ := least_witness (fun i => t ≤ i ∧ X ≤ (run s i).pos.1)
    N ⟨ht,hn⟩
  have htu : t < u := by
    by_cases he : t=u
    · subst u;omega
    omega
  have hw' (i : Nat) (hi : t ≤ i) (hi' : i < u) : (run s i).pos.1 < X :=
    Int.lt_of_not_ge (fun h => hp i hi' ⟨hi,h⟩)
  have hm (i : Nat) (hi : t ≤ i) (hi' : i ≤ u) : Tape X B (run s i).board b ∧ Flag k X B (run s i) := by
    induction i with
    | zero =>
      rw [show t=0 by omega] at hb hf
      exact ⟨hb,hf⟩
    | succ i ih =>
      by_cases he : t=i+1
      · rw [←he];exact ⟨hb,hf⟩
      obtain ⟨hb',hf'⟩ := ih (by omega) (by omega)
      have hw'' := hw' i (by omega) (by omega)
      exact ⟨hb'.west hw'',flagAdvance hf' hctx (by omega) hw''⟩
  cases u with
  | zero => omega
  | succ u =>
    have hh := eastEntry_positions (cut:=X-1) (s:=s) (t:=u)
      ⟨by have := hw' u (by omega) (by omega);omega,by omega⟩
    exact ⟨u+1,htu,hu,by omega,hh.2.2,hm _ ht' (by omega)⟩



private theorem western_launch {s : State} {X B : Int} {r : Item} {t N a : Nat}
    (h : Frame s X B N) (ht : t ≤ N) (hn : X < (run s N).pos.1)
    (hl : leftCheck r = true)
    (hw : WesternPoint s X B r t a) :
    ∃ v, t < v ∧ v ≤ N ∧ Here s X B r v := by
  obtain ⟨k,hf,hbit⟩ := hw.bit
  obtain ⟨u,hu,hu',hx,hd,hm,hf'⟩ := entry_before h hf hw.xpos ht (Int.le_of_lt hn)
    (hw.col.join hw.tape hw.small)
  have hp := guard_port h.guard h.axis (by omega) hu' (by omega) hd
  have hg := flagExit hf' h hu' hd hx hp hm
  obtain ⟨A,hA,htr⟩ := leftCheck_sound hl hw.small hbit hp hg
  rw [←hd] at htr
  obtain ⟨hc,hz⟩ := Tape.splitColumn hm
  rw [low_lead _ hw.small] at hc
  rw [suffix_lead _ hw.small] at hz
  have hor : (run s u).dir.horizontal=true := by rw [hd];rfl
  have ht' := room_for_pair hu' hor (by omega)
  exact ⟨u+2,by omega,ht',guarded_pair h ht' hw.small hA hc hz hx hor htr⟩

private theorem shifted_west {s : State} {X B : Int} {r : Item} {t b d N : Nat}
    (ctx : Frame s X B N) (ht : t ≤ N) (hw : (run s t).dir=.west)
    (h : Tape (X+1) B (run s t).board b) (hx : (run s t).pos.1=X) (hd : 0 < d)
    (hf : Fits r (dropped d (weight (run s t).pos-B)) (b >>> (13*(d-1)))) :
    Here s (X+d) B r t := by
  have hm := h.shift (show X+1 ≤ X+(d:Int) by omega)
  rw [show (X+(d:Int)-(X+1)).toNat=d-1 by omega] at hm
  obtain ⟨hc,hz⟩ := Tape.splitColumn hm
  rw [hf.1] at hz
  exact ⟨_,Or.inr ⟨Nat.mod_lt _ (by decide),hc,hz,by omega,_,ctx.project ht hd hx hw,hf.2⟩⟩


private theorem follow {s : State} {X B : Int} {n k i t N : Nat}
    {rows : Nat → Item} {target : Hints}
    (h : Rated n k rows target) (ctx : Frame s X B N) (hi : i < n)
    (ht : t ≤ N) (hn : X + (rows i).q ≤ (run s N).pos.1)
    (ha : Here s X B (rows i) t) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  suffices aux : ∀ m, N-t ≤ m → ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) from
    aux _ (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn generalizing X i t with
  | ind m ih =>
    intro hm
    have hroom := (h.row hi).1.1
    obtain ⟨a,act | west⟩ := ha
    case inr =>
      obtain ⟨v,hv,hv',ha'⟩ := western_launch ctx ht (by omega) (h.row hi).1.2 west
      exact ih (N-v) (by omega) ctx hi hv' hn ha' (Nat.le_refl _)
    have hp := Lanes.east_mem act.bit
    have hg := (ctx.later (show X ≤ X+1 by omega)).gate ht act.dir act.xpos hp act.tape
    obtain ⟨hj,hc⟩ := (h.row hi).2 _ hp
    let e := weight (run s t).pos-B
    let j := target i e / 16
    let d := target i e % 16
    change j < n at hj
    change rightCheck k (rows i) (rows j) e d = true at hc
    have he := timed_launch (k:=k) ctx.guard ht hn act.xpos act.dir act.col act.tape
    change Timed s X B a t N (launch (rows i).q k (rows i).z e) at he
    obtain ⟨hno,hw⟩ := rightCheck_valid hc act.bit hg
    cases ho : launch (rows i).q k (rows i).z e with
    | timeout => exact False.elim (hno ho)
    | wall => rw [ho] at he; exact False.elim he
    | seed =>
      rw [ho] at he
      obtain ⟨v,_,hv,hs⟩ := he
      exact ⟨v,hv,hs⟩
    | west z y =>
      rw [ho] at he
      obtain ⟨v,hv,hv',hx,hdir,hy,hcol,hz⟩ := he
      have htv : t < v := by
        have := act.xpos
        by_cases heq : t=v
        · subst v;omega
        omega
      obtain ⟨hpays,hret⟩ := hw z y ho
      rcases hret with ⟨h₀,hz',htr⟩ | ⟨hd',hf⟩
      · subst z
        rw [←hy,←hdir] at htr
        have hor : (run s v).dir.horizontal=true := by rw [hdir];rfl
        have htime := room_for_pair hv' hor (by omega)
        have hnext := guarded_pair ctx htime act.small act.bit hcol hz hx hor htr
        exact ih (N-(v+2)) (by omega) ctx hj htime (by omega) hnext (Nat.le_refl _)
      · rw [←hy] at hf
        have hnext := shifted_west ctx hv' hdir hz hx hd' hf
        exact ih (N-v) (by omega) (ctx.later (show X ≤ X+(d:Int) by omega))
          hj hv' (by omega) hnext (Nat.le_refl _)

/-- A bounded guarded passage forces a real seed no later than its end.
Only weights within the observed x interval are constrained. The entire
suffix from X−4 is initially white, as required by the seed test. -/
theorem passage {s : State} {X B : Int} {n k N : Nat}
    {rows : Nat → Item} {target : Hints}
    (h : Rated n k rows target) (hn : 0<n) (hz : (rows 0).z=0)
    (hw : (rows 0).top.testBit 0 = true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+(rows 0).q →
      B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12))
    (reach : X+(rows 0).q ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  obtain ⟨t,ht,hx,hp⟩ := least_witness (fun i => X+(rows 0).q ≤ (run s i).pos.1) N reach
  have hub (i : Nat) (hi : i ≤ t) : (run s i).pos.1 ≤ X+(rows 0).q := by
    by_cases he : i=t
    · subst i
      cases t with
      | zero => rw [run_zero];omega
      | succ t =>
        have he' := eastEntry_positions (cut:=X+(rows 0).q-1) (s:=s) (t:=t)
          ⟨by have := hp t (by omega);omega,by omega⟩
        omega
    have := hp i (by omega)
    omega
  have ctx : Frame s X B t :=
    ⟨hwest,fresh,axis,fun i hi hX => band i (by omega) hX (hub i hi)⟩
  have start : Here s X B (rows 0) 0 := by
    refine ⟨0,Or.inr ⟨by decide,?_,?_,by rw [run_zero];omega,.top,ctx.start,hw⟩⟩
    · intro p hx _ _
      rw [run_zero,fresh p (by omega)]
      simp
    · intro p hx _ _
      rw [run_zero,fresh p (by omega),hz]
      simp
  obtain ⟨j,hj,he⟩ := follow h ctx hn (Nat.zero_le _) hx start
  exact ⟨j,by omega,he⟩

#print axioms passage

end LangtonsAnt.Twelve.Energy.Sloped

