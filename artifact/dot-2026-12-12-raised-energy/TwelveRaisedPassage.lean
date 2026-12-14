import TwelveRaisedFrame
import TwelveRaisedCheck

/-!
# Passage with a single raised roof

Follow the checked energy rows until the first seed. Only zero-shift
transfers retain the extra leading-column cases. A positive shift
always returns to the ordinary roof.
-/
namespace LangtonsAnt.Twelve.Energy.Raised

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
    (ht : u≤N) (hx : X ≤ (run s u).pos.1) (he : (run s u).dir=.east)
    (hh : weight (run s u).pos ≤ B+12) :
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
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega


private theorem guarded_pair {s : State} {X B : Int} {r : Item} {u a A N : Nat}
    (hctx : Frame s X B N) (htime : u+2≤N) (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s u).board a) (hz : Tape (X+1) B (run s u).board r.z)
    (hx : (run s u).pos.1=X) (hd : (run s u).dir.horizontal = true)
    (hu : weight (run s u).pos ≤ B+12)
    (htop : weight (run s u).pos = B+12 → (run s u).dir=.east ∧ a.testBit 12=false)
    (ht : transfer A r (weight (run s u).pos-B) (run s u).dir = true) :
    Here s X B r (u+2) := by
  have ctx := hctx.guard
  have h := And.intro (ctx u (by omega) (by omega)).1 hu
  have hx' : (run s (u+1)).pos.1 = X := (same_x_after_turn hd).trans hx
  have hx'' : X-5 ≤ (run s (u+2)).pos.1 := by
    change X-5 ≤ (move (run s (u+1)).pos (run s (u+2)).dir).1
    cases (run s (u+2)).dir <;> simp only [move] <;> omega
  have h₁ : B ≤ weight (run s (u+1)).pos ∧ weight (run s (u+1)).pos ≤ B+12 := by
    refine ⟨(ctx _ (by omega) (by omega)).1,?_⟩
    have hm : (run s (u+1)).pos = move (run s u).pos (run s (u+1)).dir := rfl
    by_cases hh : weight (run s u).pos=B+12
    · obtain ⟨he,hb⟩ := htop hh
      have hv := hc _ hx (by omega) hu
      rw [show (weight (run s u).pos-B).toNat=12 by omega,hb] at hv
      have hs : (run s (u+1)).dir=.south := by
        change turn _ (run s u).dir=_
        rw [hv,he];rfl
      rw [hm,hs];simp [move,weight] at hh ⊢;omega
    rw [hm]
    unfold weight at hh hu ⊢
    cases (run s (u+1)).dir <;> simp [move] <;> omega
  have h₂ : B ≤ weight (run s (u+2)).pos ∧ weight (run s (u+2)).pos ≤ B+12 := by
    refine ⟨(ctx _ htime hx'').1,?_⟩
    by_cases hr : X < (run s (u+2)).pos.1
    · exact (ctx.right htime hr).2
    have hm : (run s (u+2)).pos = move (run s (u+1)).pos (run s (u+2)).dir := rfl
    have hor : (run s (u+2)).dir.horizontal = true := by
      have aux (a b : Bool) : (turn a (turn b (run s u).dir)).horizontal=true := by
        cases a <;> cases b <;> cases he : (run s u).dir <;>
          rw [he] at hd <;> first | contradiction | rfl
      exact aux ((run s (u+1)).board (run s (u+1)).pos) ((run s u).board (run s u).pos)
    rw [hm] at hr ⊢
    unfold weight at h₁ ⊢
    cases hcase : (run s (u+2)).dir <;> rw [hcase] at hr hor <;>
      first | contradiction | (simp only [move] at hr ⊢; omega)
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



/-- Skip all completely hidden height-fourteen launches. -/
private theorem first_in_tape {s : State} {X B : Int} {b t N : Nat} {k : Kind}
    (hctx : Frame s X B N) (hf : Flag k X B (run s t))
    (hw : (run s t).pos.1 < X) (ht : t ≤ N) (hn : X < (run s N).pos.1)
    (hb : Tape X B (run s t).board b) :
    ∃ u, t < u ∧ u ≤ N ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
      Tape X B (run s u).board b ∧ Flag k X B (run s u) ∧ weight (run s u).pos ≤ B+12 := by
  suffices aux : ∀ m, N-t ≤ m →
      ∃ u, t < u ∧ u ≤ N ∧ (run s u).pos.1=X ∧ (run s u).dir=.east ∧
        Tape X B (run s u).board b ∧ Flag k X B (run s u) ∧ weight (run s u).pos ≤ B+12
      from aux _ (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    intro hm
    obtain ⟨u,hu,hu',hx,hd,hb',hf'⟩ := entry_before hctx hf hw ht (Int.le_of_lt hn) hb
    by_cases hlow : weight (run s u).pos ≤ B+12
    · exact ⟨u,hu,hu',hx,hd,hb',hf',hlow⟩
    have hhigh : weight (run s u).pos=B+14 := by
      have hy := (hctx.guard u hu' (by omega)).2.1 hx
      have hp := hctx.axis.trans (axisParity_run s u).symm
      simp only [axisParity,hd,Direction.horizontal,ite_true] at hp
      omega
    have hor : (run s u).dir.horizontal=true := by rw [hd];rfl
    have hr := room_for_pair hu' hor (by omega)
    obtain ⟨hx',hb'',hf''⟩ := skip_fourteen hctx hr hx hd hhigh hb' hf'
    obtain ⟨v,hv,hv'⟩ := ih (N-(u+2)) (by omega) hf'' hx' hr hb'' (Nat.le_refl _)
    exact ⟨v,by omega,hv'⟩

private theorem western_launch {s : State} {X B : Int} {r : Item} {t N a : Nat}
    (h : Frame s X B N) (ht : t ≤ N) (hn : X < (run s N).pos.1)
    (hl : leftCheck r = true)
    (hex : (∀ j, j ≤ N → (run s j).pos.1 = X → weight (run s j).pos ≤ B+12) ∨
      (∀ (a : Nat) (c : Kind), a < 8192 → (r.west c).testBit a = true →
        licensed c (2^13*r.z+a) 12 = true →
        a.testBit 12=true → r.top.testBit (a ^^^ 2^12) = true))
    (hw : WesternPoint s X B r t a) :
    ∃ v, t < v ∧ v ≤ N ∧ Here s X B r v := by
  obtain ⟨k,hf,hbit⟩ := hw.bit
  obtain ⟨u,hu,hu',hx,hd,hm,hf',hwt⟩ := first_in_tape h hf hw.xpos ht hn
    (hw.col.join hw.tape hw.small)
  have hp := guard_port h.guard h.axis (by omega) hu' (by omega) hd hwt
  have hg := flagExit hf' h hu' hd hx hp hm
  obtain ⟨A,hA,htr⟩ := leftCheck_sound hl hw.small hbit hp hg
  rw [←hd] at htr
  obtain ⟨hc,hz⟩ := Tape.splitColumn hm
  rw [low_lead _ hw.small] at hc
  rw [suffix_lead _ hw.small] at hz
  have hor : (run s u).dir.horizontal=true := by rw [hd];rfl
  have ht' := room_for_pair hu' hor (by omega)
  refine ⟨u+2,by omega,ht',?_⟩
  by_cases hb : weight (run s u).pos=B+12 ∧ a.testBit 12=true
  · obtain ⟨hwt',hblack⟩ := hb
    obtain ⟨hx',hc',hz',hf''⟩ := black_twelve h ht' hx hd hwt' hc hz hblack
    rw [show (weight (run s u).pos-B).toNat=12 by omega] at hg
    have hupp : a ^^^ 2^12 < 8192 := by
      have he := WidthTen.single_xor 12 a
      rw [ite_eq_left hblack] at he
      change (a ^^^ 2^12) + 4096 = a at he
      have := hw.small
      omega
    refine ⟨_,Or.inr ⟨hupp,hc',hz',hx',.top,hf'',?_⟩⟩
    rcases hex with hlow|hlock
    · have hread := hc _ hx (by omega) hwt
      rw [show (weight (run s u).pos-B).toNat=12 by omega,hblack] at hread
      have hm' : (run s (u+1)).pos = move (run s u).pos .north := by
        change move _ (turn _ (run s u).dir) = _
        rw [hd,hread];rfl
      have hh := hlow (u+1) (by omega) (by rw [hm'];exact hx)
      rw [hm'] at hh
      simp [move,weight] at hwt' hh
      omega
    · exact hlock a k hw.small hbit hg hblack
  exact guarded_pair h ht' hw.small hA hc hz hx hor hwt
    (fun he => ⟨hd,Bool.eq_false_iff.mpr (fun hh => hb ⟨he,hh⟩)⟩) htr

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


private theorem follow {s : State} {X B : Int} {n k i t N extras : Nat}
    {rows : Nat → Item} {target : Hints}
    (h : Padded n k extras rows target) (ctx : Frame s X B N) (hi : i < n)
    (ht : t ≤ N) (hn : X + (rows i).q ≤ (run s N).pos.1)
    (hxtra : i < extras ∨ (∀ j, j ≤ N → (run s j).pos.1 = X → weight (run s j).pos ≤ B+12))
    (ha : Here s X B (rows i) t) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  suffices aux : ∀ m, N-t ≤ m → ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) from
    aux _ (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn generalizing X i t with
  | ind m ih =>
    intro hm
    have hroom := (h.rated.row hi).1.1
    obtain ⟨a,act | west⟩ := ha
    case inr =>
      obtain ⟨v,hv,hv',ha'⟩ := western_launch ctx ht (by omega) (h.rated.row hi).1.2
        (hxtra.elim (fun he => Or.inr (h.lock i he)) Or.inl) west
      exact ih (N-v) (by omega) ctx hi hv' hn hxtra ha' (Nat.le_refl _)
    have hp := Lanes.east_mem act.bit
    have hg := (ctx.later (show X ≤ X+1 by omega)).gate ht act.dir act.xpos hp act.tape
    obtain ⟨hj,hc⟩ := (h.rated.row hi).2 _ hp
    let e := weight (run s t).pos-B
    let j := target i e / 16
    let d := target i e % 16
    change j < n at hj
    change rightCheck k (rows i) (rows j) e d = true at hc
    have he := timed_launch (k:=k) ctx.guard ctx.west ht hn act.xpos act.dir act.col act.tape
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
        have hw' := ctx.guard.west ctx.west hv' (by omega) hdir
        have hnext := guarded_pair ctx htime act.small act.bit hcol hz hx hor
          (by omega) (fun _ => by omega) htr
        have hj' : j < extras ∨ (∀ l, l ≤ N → (run s l).pos.1 = X →
            weight (run s l).pos ≤ B+12) :=
          hxtra.imp_left (fun he => h.retain i he _ hp h₀)
        exact ih (N-(v+2)) (by omega) ctx hj htime (by omega) hj' hnext (Nat.le_refl _)
      · rw [←hy] at hf
        have hnext := shifted_west ctx hv' hdir hz hx hd' hf
        exact ih (N-v) (by omega) (ctx.later (show X ≤ X+(d:Int) by omega))
          hj hv' (by omega) (.inr (fun l hl hlx => (ctx.guard.right hl (by omega)).2))
          hnext (Nat.le_refl _)

/-- A bounded guarded passage forces a real seed no later than its end.
Only weights within the observed x interval are constrained. The entire
suffix from X−4 is initially white, as required by the seed test. -/
theorem passage {s : State} {X B : Int} {n k N extras : Nat}
    {rows : Nat → Item} {target : Hints}
    (h : Padded n k extras rows target) (hn : 0<n) (hxtra : 0<extras) (hz : (rows 0).z=0)
    (hw : (rows 0).top.testBit 0 = true)
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+(rows 0).q →
      B ≤ weight (run s i).pos ∧
        ((run s i).pos.1 = X → weight (run s i).pos ≤ B+14) ∧
        (X < (run s i).pos.1 → weight (run s i).pos ≤ B+12))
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
  obtain ⟨j,hj,he⟩ := follow h ctx hn (Nat.zero_le _) hx (Or.inl hxtra) start
  exact ⟨j,by omega,he⟩

#print axioms passage

end LangtonsAnt.Twelve.Energy.Raised
