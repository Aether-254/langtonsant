import Paired140Chart
import WidePairGap
import WideVisitToll
import WideTwinBridge
import TwinCuts

namespace LangtonsAnt.RankPorts.Paired140CutBudget
open Packed Wide140Sight

abbrev query (side : Bool) : Query := ⟨side,false⟩

variable {side : Bool} {m : Nat}

def quotaAt (m : Nat) (side : Bool) : Nat :=
  if m=14 then (if side then 35 else 34)
  else if side then 33-2*(m-16) else 38

def partner (t : Atlas) (m : Nat) (side : Bool) (d e o : Nat) (x : Shape) : Bool :=
  if Paired140Chart.bound<e+o then true else
    let n := m-d
    (t (!side) n o e).any (compatible (odd d) x)

theorem partner_ok {t : Atlas} (ha : Paired140Chart.CoverSide t (!side)) (w : WideWord)
    (hH : w.horizon=horizon) (hP : w.P=140) (hFloor : 14≤m) (hw : w.span=m) (f : Bool) {d : Nat}
    (hd : d≤w.span) :
    partner t m side d (account side false-w.cost side d false)
      (account side true-w.cost side d true) (shape (w.face f side d))=true := by
  let n := w.span-d
  have he : d+n=w.span := by dsimp [n];omega
  have h₁ := w.cost_split side he true
  have h₂ := w.cost_split side he false
  have h₃ := charge_eq w hH side true
  have h₄ := charge_eq w hH side false
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn,hh⟩ := ha w hH (by omega) f n (by omega) (by unfold WideWord.mass; omega)
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f (!side) n)=y := of_decide_eq_true hxy
    subst y
    have hn' : m-d=n := by omega
    rw [hn']
    apply List.any_eq_true.mpr
    have hg : gap w=0 := by simp [gap,hP]
    rw [show account side true-w.cost side d true=w.cost (!side) n false by omega,
      show account side false-w.cost side d false=w.cost (!side) n true by omega]
    refine ⟨_,hy,?_⟩
    have hs := w.face_opposite f side he
    change ports false (w.view f side d)=w.face f (!side) n at hs
    rw [←hs,w.face_eq]
    exact compatible_ok (w.view_legal f side d)

def extra (t : Atlas) (m : Nat) (side : Bool) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  partner t m side (c.depth+1)
    (account side false-c.e j) (account side true-c.o j)
    (nextShape c.front x y (odd c.depth))

def rest (d n : Nat) : Nat := n-(d+1)+2*((n-1)/2-(d+1)/2)

def cap (m : Nat) (side : Bool) (c : Cursor) : Nat :=
  let spent := c.even+c.oddCost
  let allowed := if odd c.depth then account side true - c.oddCost
      else account side false - c.even
  let now := min (allowed - (m-(c.depth+1))/2) (70-spent-rest c.depth m)
  if c.depth<7 then min now (quotaAt m side-spent-rest c.depth 7) else now

def nineFloor (side : Bool) : Nat := if side then 32 else 37

def nineOK (side : Bool) (c : Cursor) (j : Nat) : Bool :=
  c.depth != 8 || decide (nineFloor side ≤ c.e j + c.o j)

theorem nineFloor_sound (w : WideWord) (s : Bool) (hw : 9≤w.span) :
    nineFloor s≤w.mass s 9 := by
  cases s
  · exact w.lower_nine TwinWall.lower_checked hw
  · change 32≤w.mass true 9
    rw [w.mass_twin_charge]
    have hc := w.span_cast
    exact TwinWall.upper_nine w.ok w.drift (by unfold layerWidth; omega)

def left (m : Nat) (side : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap m side c) false
def right (m : Nat) (side : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap m side c) true

def Pairs (w : WideWord) (side : Bool) : Prop :=
  ∀ k, 0<k → k<w.span → k%2=0 → 4≤w.cross side (k-1)+w.cross side k

theorem cap_sound {w : WideWord} {f s : Bool} {d : Nat} {c : Cursor}
    (h : Tracks w f s d c) (hH : w.horizon=horizon) (hFloor : 14≤m) (hw : w.span=m)
    (hd : d<13) (hq : w.mass s 7≤quotaAt m s) (hpairs : Pairs w s) :
    w.cross s d≤cap m s c := by
  obtain ⟨h₀,h₁,h₂,_⟩ := h
  have ht := w.mass_gap_of_pairs s hpairs (d:=d+1) (n:=m) (by omega) (by omega)
  have hR := w.mass_gap s (d:=m) (n:=w.span) (by omega) (by omega)
  have htot := mass_total w hH s
  rw [w.mass_step,WideWord.mass] at ht
  have ha := w.account_gap s (odd d) (d:=d+1) (n:=m) (by omega) (by omega)
  rw [← hw, w.cost_total, w.cost_step, ite_eq_left rfl] at ha
  simp only [hw] at ha
  have hc := charge_eq w hH s (odd d)
  have ho : w.cross s d ≤
      (if odd d then account s true - w.cost s d true
        else account s false - w.cost s d false) - (m-(d+1))/2 := by
    cases hb : odd d <;> rw [hb] at ha hc <;> simp <;> omega
  simp only [cap, rest, h₀, h₁, h₂]
  by_cases hlt : d<7
  · simp only [hlt, ↓reduceIte]
    have h₇ := w.mass_gap_of_pairs s hpairs (d:=d+1) (n:=7) (by omega) (by omega)
    rw [w.mass_step,WideWord.mass] at h₇
    apply Nat.le_min.mpr
    refine ⟨Nat.le_min.mpr ⟨ho,by omega⟩,by omega⟩
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_min.mpr ⟨ho,by omega⟩

def admit (m : Nat) (side : Bool) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  let u := nextShape c.front x y (odd c.depth)
  decide (0<j) && decide (j≤cap m side c) &&
    ((c.depth != 0 || decide (x≤y)) &&
      (decide (7≤c.depth) ||
        decide (c.e j+c.o j+Peek.reserve (6-c.depth) (odd (c.depth+1)) u≤quotaAt m side)))

def options (t : Atlas) (m : Nat) (side : Bool) (c : Cursor) : Branches :=
  let rs := buckets (right m side c)
  (buckets (left m side c)).flatMap fun a =>
    rs.flatMap fun b =>
      if admit m side c a.1 b.1 && visitOK c.depth a.1 b.1 && nineOK side c (c.charge a.1 b.1) && extra t m side c a.1 b.1
      then a.2.flatMap (fun x => b.2.map (x, ·)) else []

def check (side : Bool) (next : Cursor→Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match Bulk.guardedClose (raw (two z.1 z.2)) with
  | none => true
  | some m => next ((query side).advance c z m)

def verify (t : Atlas) (m : Nat) (side : Bool) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1,c => (options t m side c).all (check side (verify t m side n) c)

theorem verify_pos {t : Atlas} {n : Nat} {c : Cursor} (h : verify t m side n c=true) :
    0<n := by cases n <;> simp [verify] at h ⊢

private theorem mem_options {t : Atlas} {c : Cursor} {a b : Lane}
    (ha : a∈left m side c) (hb : b∈right m side c)
    (hu : admit m side c a.length b.length=true)
    (ht : visitOK c.depth a.length b.length=true)
    (hn : nineOK side c (c.charge a.length b.length)=true)
    (hv : extra t m side c a.length b.length=true) :
    (a,b)∈options t m side c := by
  obtain ⟨x,hx,ex,ax⟩ := Paired140Chart.bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := Paired140Chart.bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex,ey,hu,hv,ht,hn,Bool.and_self,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

theorem follow {w : WideWord} {f : Bool} {t : Atlas} {c : Cursor} {d n : Nat}
    (h : Tracks w f side d c) (hv : verify t m side (n+1) c=true)
    (hH : w.horizon=horizon) (hP : w.P=140) (hFloor : 14≤m) (hw : w.span=m) (hk : w.CutAway side)
    (hd : d<13) (hquota : w.mass side 7≤quotaAt m side)
    (hchart : Paired140Chart.CoverSide t (!side)) (hor : Ordered w f side) (hpairs : Pairs w side) :
    ∃ c', Tracks w f side (d+1) c' ∧ verify t m side n c'=true := by
  have hcap := cap_sound h hH hFloor hw hd hquota hpairs
  obtain ⟨h₀,he,ho,hf⟩ := h
  have hw14 : 14≤w.span := by omega
  have hfc : Models c.front (ports true (w.view f side d)) := by
    rw [w.face_eq] at hf
    exact hf
  obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f side d) by rw [h₀]; exact w.view_legal f side d)
    (w.view_small f side d) (cap := cap m side c)
    (fun i => by rw [w.view_flow]; exact hcap)
  let j := c.charge a.length b.length
  have hc : j = w.cross side d := by
    have hz := hm.size_flow hfc
    rw [w.view_flow] at hz
    change a.length+b.length=flow c.front true+w.cross side d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j=w.cost side (d+1) false := by
    rw [Cursor.e,h₀,hc,he,WideWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j=w.cost side (d+1) true := by
    rw [Cursor.o,h₀,hc,ho,WideWord.cost_step]
  have hn : nextShape c.front a.length b.length (odd d)=shape (w.face f side (d+1)) := by
    rw [w.face_step f _ _ hw14 hk hd,WideBand.shape_send]
    exact hm.next_shape hfc side (odd d)
  have hu : admit m side c a.length b.length=true := by
    have hj : 0<j := hc.symm ▸ w.cross_pos side (by omega : d<w.span)
    have hk' : j≤cap m side c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj,decide_eq_true hk'⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · apply Bool.or_eq_true_iff.mpr
      by_cases hz : d=0
      · right
        apply decide_eq_true
        have h₁ : a.length=(w.view f side d false).length := (hm.lanesEq false).size
        have h₂ : b.length=(w.view f side d true).length := (hm.lanesEq true).size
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
            (nextShape c.front a.length b.length (odd c.depth)) ≤ quotaAt m side
        have hneed := w.need f side (d+1) hw14 hk (by omega)
        rw [show 7-(d+1)=6-d by omega,WideWord.mass] at hneed
        rw [he',ho',h₀,hn]
        omega
  have hex : extra t m side c a.length b.length=true := by
    change partner t m side (c.depth+1) (account side false-c.e j)
      (account side true-c.o j) (nextShape c.front a.length b.length (odd c.depth))=true
    rw [h₀,he',ho',hn]
    exact partner_ok hchart w hH hP hFloor hw f (by omega)
  have hvisit : visitOK c.depth a.length b.length=true := by
    rw [h₀]; exact w.placed_visitOK (by omega) hf hm
  have h9 : nineOK side c j=true := by
    unfold nineOK
    apply Bool.or_eq_true_iff.mpr
    by_cases he : c.depth=8
    · right
      apply decide_eq_true
      rw [he',ho',show d+1=9 by omega]
      exact nineFloor_sound w side (by omega)
    · exact .inl (by simp [he])
  have hmem : (a,b)∈options t m side c := mem_options ha hb hu hvisit h9 hex
  rw [verify,List.all_eq_true] at hv
  have hchoose := hv _ hmem
  rw [check,Bulk.guardedClose_eq_on_model hm.raw_ok] at hchoose
  have hs := Bulk.close_ok hm.raw_ok
  let c' := (query side).advance c (a,b) (Bulk.close (raw (two a b)))
  have he'' : c'.even=w.cost side (d+1) false := he'
  have ho'' : c'.oddCost=w.cost side (d+1) true := ho'
  have h₀' : c'.depth=d+1 := congrArg (·+1) h₀
  have hu' : Models c'.front (w.face f side (d+1)) := by
    rw [w.face_step f _ _ hw14 hk hd,hH]
    have hr := horizon.push_ok hm hs side (odd c.depth)
    have ht : odd d=odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c',⟨h₀',he'',ho'',hu'⟩,hchoose⟩

theorem dead {t : Atlas} {N : Nat} (hN : N≤13) (hchart : Paired140Chart.CoverSide t (!side))
    (hcheck : verify t m side N start=true) (w : WideWord) (hH : w.horizon=horizon) (hP : w.P=140)
    (hFloor : 14≤m) (hw : w.span=m) (f : Bool) (hk : w.CutAway side)
    (hord : Ordered w f side) (hbudget : w.mass side 7≤quotaAt m side) (hpairs : Pairs w side) : False := by
  have hrun (d : Nat) (hd : d≤N) : ∃ c, Tracks w f side d c ∧ verify t m side (N-d) c=true := by
    induction d with
    | zero => exact ⟨start,tracks_start w f side,hcheck⟩
    | succ d ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      rw [show N-d=(N-(d+1))+1 by omega] at hv
      exact follow hc hv hH hP hFloor hw hk (by omega) hbudget hchart hord hpairs
  obtain ⟨_,_,hv⟩ := hrun N (by omega)
  have := verify_pos hv
  omega

#print axioms nineFloor_sound
#print axioms cap_sound
#print axioms partner_ok
#print axioms dead

end LangtonsAnt.RankPorts.Paired140CutBudget
