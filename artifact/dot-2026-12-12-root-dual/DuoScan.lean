import DuoGrade

/-!
# Online choice of a second target

Before committing to a second site we count only visits to the
origin. At each step we check the option to commit at the current
site, as well as both possible next colors for postponing the choice.
A path with an actual pair can commit at the first query of its
second site. Nothing about that site's location is guessed in advance.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def close (T V X Y : Nat) (t : Tape) :=
  let d := delay X Y t
  decide (0<d) && decide (24*V≤5*(T+d))

def scan : Nat → Nat → Nat → Nat → Nat → Nat → Tape → Bool
  | 0,T,V,_,X,Y,t => close T V X Y t
  | m+1,T,V,r,X,Y,t =>
    close T V X Y t ||
      let w := V+mark X Y t
      let u := update T V r
      ((decide (w=V) || pass (T+1) w (fee X Y) u) &&
        t.check (fun col => scan m (T+1) w u X Y (t.advance col)))

def seek : Nat → Nat → Nat → Nat → Tape → Bool
  | 0,_,_,_,_ => false
  | m+1,T,V,r,t =>
    scan (m+1) T V r t.x t.y t &&
      let w := V+t.hit
      let u := update T V r
      (pass (T+1) w 60 u && (decide (24*w≤5*(T+1)) ||
        t.check (fun col => seek m (T+1) w u (t.advance col))))

variable {s : State} {t : Tape} {q : Point} {c L m n T V r : Nat}

theorem Ledger.done (hd : 5*L<24*c) (hg : t.Good s) (hl : Ledger q c L T V n s)
    (hc : close T V (Tape.code q.1) (Tape.code q.2) t=true) :
    inside [O,q] s n=0 := by
  simp only [close,delay_eq hg,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply before
  apply Nat.le_of_not_gt
  intro hn
  have he := hl _ (Nat.le_of_lt hn)
  rw [before (Nat.le_refl _),Nat.add_zero] at he
  exact Nat.not_lt_of_ge hc.2 (positive hd (by omega) he)

theorem scan_bounds (hc : scan m T V r (Tape.code q.1) (Tape.code q.2) t=true)
    (hd : 5*L<24*c) (hg : t.Good s) (hl : Ledger q c L T V n s)
    (hr : c*r≤L*244530) (hb : Bounds c L T V (toll O q)) :
    Bounds c L (T+n) (V+inside [O,q] s n) (toll O q) := by
  induction m generalizing T V r n s t with
  | zero =>
    rw [scan] at hc
    rw [hl.done hd hg hc,Nat.add_zero]
    exact hb.weaken (by omega) (Nat.le_refl _)
  | succ m ih =>
    rw [scan,Bool.or_eq_true] at hc
    rcases hc with he|hc
    · rw [hl.done hd hg he,Nat.add_zero]
      exact hb.weaken (by omega) (Nat.le_refl _)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,mark_eq hg] at hc
    cases n with
    | zero => exact hb
    | succ n =>
      have hu := hl.grow hr
      have hw : Bounds c L (T+1) (V+touch q s.pos) (toll O q) := by
        rcases hc.1 with he|he
        · rw [he];exact hb.weaken (by omega) (Nat.le_refl _)
        · rw [←fee_eq];exact pass_bounds he (fees _ _).2 hu
      have hx := ih (hg.check hc.2) hg.advance hl.next hu hw
      rw [count_step,←Nat.add_assoc,show T+n+1=T+1+n by omega,←Nat.add_assoc]
      exact hx

theorem seek_bounds (hc : seek m T V r t=true)
    (hd : 5*L<24*c) (hg : t.Good s) (hl : Ledger q c L T V n s)
    (hr : c*r≤L*244530) (hb : Bounds c L T V (toll O q)) :
    Bounds c L (T+n) (V+inside [O,q] s n) (toll O q) := by
  induction m generalizing T V r n s t with
  | zero => simp [seek] at hc
  | succ m ih =>
    rw [seek,Bool.and_eq_true] at hc
    by_cases he : s.pos=q
    · have ht := hc.1
      rw [hg.1,hg.2.1,he] at ht
      exact scan_bounds ht hd hg hl hr hb
    cases n with
    | zero => exact hb
    | succ n =>
      have hu := hl.grow hr
      have hh : t.hit=touch q s.pos := by rw [hg.hit];simp [tick,touch,he]
      have ht := hc.2
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,hh] at ht
      have hw := (pass_bounds ht.1 (by decide) hu).weaken (Nat.le_refl _)
        (show 60≤toll O q by rw [←fee_eq];exact (fees _ _).1)
      rcases ht.2 with hs|hs
      · have hx : c*(T+1)≤L*(V+touch q s.pos) := hl.next 0 (Nat.zero_le _)
        exact (Nat.not_lt_of_ge hs (positive hd (by omega) hx)).elim
      have hx := ih (hg.check hs) hg.advance hl.next hu hw
      rw [count_step,←Nat.add_assoc,show T+n+1=T+1+n by omega,←Nat.add_assoc]
      exact hx

end LangtonsAnt.RangePower.Root.Duo
