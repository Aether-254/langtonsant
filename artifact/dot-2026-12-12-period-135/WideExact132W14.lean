import WideChart
import WidePairGap
import WideVisitToll
import WideOddTransit

namespace LangtonsAnt.RankPorts.WideExact132W14
open Packed WideSight

abbrev bottom : Query := ⟨false,false⟩

def partner (t : Atlas) (d e o : Nat) (x : Shape) : Bool :=
  if WideChart.bound<e+o then true else
    let n := 14-d
    (t true n o e).any (compatible (odd d) x)


theorem partner_ok {t : Atlas} (ha : WideChart.TopCover t) (w : WideWord)
    (hH : w.horizon=horizon) (hP : w.P=132) (hw : w.span=14) (f : Bool) {d : Nat}
    (hd : d≤w.span) :
    partner t d (account false false-w.cost false d false)
      (account false true-w.cost false d true) (shape (w.face f false d))=true := by
  let n := w.span-d
  have he : d+n=w.span := by dsimp [n];omega
  have h₁ := w.cost_split false he true
  have h₂ := w.cost_split false he false
  have h₃ := charge_eq w hH false true
  have h₄ := charge_eq w hH false false
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  have hg : gap w=0 := by simp [gap,hP]
  simp only [hg, Nat.add_zero] at h₃ h₄
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn,hh⟩ := ha w hH (by omega) f n (by omega) (by unfold WideWord.mass; omega)
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f true n)=y := of_decide_eq_true hxy
    subst y
    apply List.any_eq_true.mpr
    have hn' : 14-d=n := by omega
    rw [hn']
    rw [show account false true-w.cost false d true=w.cost true n false by omega,
      show account false false-w.cost false d false=w.cost true n true by omega]
    refine ⟨_,hy,?_⟩
    have hs := w.face_opposite f false he
    change ports false (w.view f false d)=w.face f true n at hs
    rw [←hs,w.face_eq]
    exact compatible_ok (w.view_legal f false d)

def extra (t : Atlas) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  partner t (c.depth+1)
    (account false false-c.e j) (account false true-c.o j)
    (nextShape c.front x y (odd c.depth))

def rest (d n : Nat) : Nat := n-(d+1)+2*((n-1)/2-(d+1)/2)

def cap (c : Cursor) : Nat :=
  let spent := c.even+c.oddCost
  let now := min (bottom.cap c) (66-spent-rest c.depth 14)
  if c.depth<7 then min now (31-spent-rest c.depth 7) else now

theorem cap_sound {w : WideWord} {f : Bool} {d : Nat} {c : Cursor}
    (h : Tracks w f false d c) (hH : w.horizon=horizon) (hP : w.P=132) (hw : w.span=14)
    (hd : d<13) (hq : w.mass false 7≤31) :
    w.cross false d≤cap c := by
  have ho := Tracks.cap_long (q:=bottom) h rfl hH (by omega) hd (by simp [quota];omega)
  obtain ⟨h₀,h₁,h₂,_⟩ := h
  have hpairs : ∀ k : Nat, 0<k → k<w.span → k%2=0 → 4≤w.cross false (k-1)+w.cross false k := fun _ h₀ h₁ h₂ => w.cross_four false h₀ h₁ h₂
  have ht := w.mass_gap_of_pairs false hpairs (d:=d+1) (n:=14) (by omega) (by omega)
  have hR := w.mass_gap false (d:=14) (n:=w.span) (by omega) (by omega)
  have htot : w.mass false w.span=66 := by
    rw [WideWord.mass,w.cost_total,w.cost_total,hP]
    decide
  rw [w.mass_step,WideWord.mass] at ht
  unfold cap rest
  rw [h₀,h₁,h₂]
  split
  next hlt =>
    have h₇ := w.mass_gap_of_pairs false hpairs (d:=d+1) (n:=7) (by omega) (by omega)
    rw [w.mass_step,WideWord.mass] at h₇
    apply Nat.le_min.mpr
    refine ⟨Nat.le_min.mpr ⟨ho,by omega⟩,by omega⟩
  next _ =>
    exact Nat.le_min.mpr ⟨ho,by omega⟩

def left (c : Cursor) := choose c.front (odd c.depth) (cap c) false
def right (c : Cursor) := choose c.front (odd c.depth) (cap c) true

def options (t : Atlas) (c : Cursor) : Branches :=
  let rs := buckets (right c)
  (buckets (left c)).flatMap fun a =>
    rs.flatMap fun b =>
      if bottom.allow c a.1 b.1 && decide (c.charge a.1 b.1≤cap c) && visitOK c.depth a.1 b.1 && extra t c a.1 b.1
      then a.2.flatMap (fun x => b.2.map (x, ·)) else []


def check (next : Cursor→Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match Bulk.guardedClose (raw (two z.1 z.2)) with
  | none => true
  | some m => next (bottom.advance c z m)

def verify (t : Atlas) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1,c => (options t c).all (check (verify t n) c)

theorem verify_pos {t : Atlas} {n : Nat} {c : Cursor} (h : verify t n c=true) :
    0<n := by cases n <;> simp [verify] at h ⊢

private theorem mem_options {t : Atlas} {c : Cursor} {a b : Lane}
    (ha : a∈left c) (hb : b∈right c)
    (hu : bottom.allow c a.length b.length=true)
    (hn : c.charge a.length b.length≤cap c)
    (ht : visitOK c.depth a.length b.length=true)
    (hv : extra t c a.length b.length=true) :
    (a,b)∈options t c := by
  obtain ⟨x,hx,ex,ax⟩ := WideChart.bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := WideChart.bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex,ey,hu,hv,ht,decide_eq_true hn,Bool.and_self,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

theorem follow {w : WideWord} {f : Bool} {t : Atlas} {c : Cursor} {d n : Nat}
    (h : Tracks w f false d c) (hv : verify t (n+1) c=true)
    (hH : w.horizon=horizon) (hP : w.P=132) (hw : w.span=14) (hk : w.CutAway false)
    (hd : d<13) (hquota : w.mass false 7≤31)
    (hat : Cover) (hchart : WideChart.TopCover t) (hor : Ordered w f false) :
    ∃ c', Tracks w f false (d+1) c' ∧ verify t n c'=true := by
  have hcapOld := Tracks.cap_long (q:=bottom) h rfl hH (by omega) hd (by simp [quota];omega)
  have hcap := cap_sound h hH hP hw hd hquota
  obtain ⟨h₀,he,ho,hf⟩ := h
  have hfc : Models c.front (ports true (w.view f false d)) := by
    rw [w.face_eq] at hf
    exact hf
  obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f false d) by rw [h₀]; exact w.view_legal f false d)
    (w.view_small f false d) (cap := cap c)
    (fun i => by rw [w.view_flow]; exact hcap)
  let j := c.charge a.length b.length
  have hc : j = w.cross false d := by
    have hz := hm.size_flow hfc
    rw [w.view_flow] at hz
    change a.length+b.length=flow c.front true+w.cross false d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j=w.cost false (d+1) false := by
    rw [Cursor.e,h₀,hc,he,WideWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j=w.cost false (d+1) true := by
    rw [Cursor.o,h₀,hc,ho,WideWord.cost_step]
  have hn : nextShape c.front a.length b.length (odd d)=shape (w.face f false (d+1)) := by
    rw [w.face_step f _ _ (by omega) hk hd,WideBand.shape_send]
    exact hm.next_shape hfc false (odd d)
  have hu : bottom.allow c a.length b.length=true := by
    have hj : 0<j := hc.symm ▸ w.cross_pos false (by omega : d<w.span)
    have hk' : j≤bottom.cap c := hc.symm ▸ hcapOld
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj,decide_eq_true hk'⟩,?_⟩
    apply Bool.or_eq_true_iff.mpr
    right
    have hh := hat.partner_ok w hH (by omega) f false (show d+1≤w.span by omega)
    rw [←he',←ho',←hn,←h₀] at hh
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,hh⟩
    · apply Bool.or_eq_true_iff.mpr
      by_cases hz : d=0
      · right
        apply decide_eq_true
        have h₁ : a.length=(w.view f false d false).length := (hm.lanesEq false).size
        have h₂ : b.length=(w.view f false d true).length := (hm.lanesEq true).size
        rw [h₁,h₂,hz]
        exact hor
      · exact .inl (by simp [h₀,hz])
    · apply Bool.or_eq_true_iff.mpr
      by_cases hz : 7≤d
      · exact .inl (decide_eq_true (by omega))
      · right
        apply decide_eq_true
        change c.e j + c.o j +
          Peek.reserve (6-c.depth) (odd (c.depth+1))
            (nextShape c.front a.length b.length (odd c.depth)) ≤ quota false
        have hneed := w.need f false (d+1) (by omega) hk (by omega)
        rw [show 7-(d+1)=6-d by omega,WideWord.mass] at hneed
        rw [he',ho',h₀,hn]
        simp [quota]
        omega
  have hex : extra t c a.length b.length=true := by
    change partner t (c.depth+1) (account false false-c.e j)
      (account false true-c.o j) (nextShape c.front a.length b.length (odd c.depth))=true
    rw [h₀,he',ho',hn]
    exact partner_ok hchart w hH hP hw f (by omega)
  have hnew : j≤cap c := hc.symm ▸ hcap
  have hvisit : visitOK c.depth a.length b.length=true := by
    rw [h₀]; exact w.placed_visitOK (by omega) hf hm
  have hmem : (a,b)∈options t c := mem_options ha hb hu hnew hvisit hex
  rw [verify,List.all_eq_true] at hv
  have hchoose := hv _ hmem
  rw [check,Bulk.guardedClose_eq_on_model hm.raw_ok] at hchoose
  have hs := Bulk.close_ok hm.raw_ok
  let c' := bottom.advance c (a,b) (Bulk.close (raw (two a b)))
  have he'' : c'.even=w.cost false (d+1) false := he'
  have ho'' : c'.oddCost=w.cost false (d+1) true := ho'
  have h₀' : c'.depth=d+1 := congrArg (·+1) h₀
  have hu' : Models c'.front (w.face f false (d+1)) := by
    rw [w.face_step f _ _ (by omega) hk hd,hH]
    have hr := horizon.push_ok hm hs false (odd c.depth)
    have ht : odd d=odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c',⟨h₀',he'',ho'',hu'⟩,hchoose⟩

theorem dead {t : Atlas} (hat : Cover) (hchart : WideChart.TopCover t)
    (hcheck : verify t 11 start=true) (w : WideWord) (hH : w.horizon=horizon) (hP : w.P=132)
    (hw : w.span=14) (f : Bool) (hk : w.CutAway false)
    (hord : Ordered w f false) (hm : w.mass false 7≤31) : False := by
  have hrun (d : Nat) (hd : d≤11) : ∃ c, Tracks w f false d c ∧ verify t (11-d) c=true := by
    induction d with
    | zero => exact ⟨start,tracks_start w f false,hcheck⟩
    | succ d ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      rw [show 11-d=(11-(d+1))+1 by omega] at hv
      exact follow hc hv hH hP hw hk (by omega) hm hat hchart hord
  obtain ⟨_,_,hv⟩ := hrun 11 (by decide)
  have := verify_pos hv
  omega

#print axioms cap_sound
#print axioms partner_ok
#print axioms dead

end LangtonsAnt.RankPorts.WideExact132W14
