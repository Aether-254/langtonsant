import WideChart

namespace LangtonsAnt.RankPorts.WideFastBottom
open Packed WideSight

abbrev bottom : Query := ⟨false,false⟩

def partner (t : Atlas) (d e o : Nat) (x : Shape) : Bool :=
  if WideChart.bound<e+o then true else
    (List.range (min e o+1)).any fun delta =>
      (List.range 9).any fun n => 14≤d+n && odd d == odd n &&
        (t true n (o-delta) (e-delta)).any (compatible (odd d) x)

theorem partner_ok {t : Atlas} (ha : WideChart.TopCover t) (w : WideWord)
    (hH : w.horizon=horizon) (hw : 14≤w.span) (f : Bool) {d : Nat}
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
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn,hh⟩ := ha w hH hw f n (by omega) (by unfold WideWord.mass; omega)
    have ho : odd d=odd n := by
      have := w.span_even
      by_cases hp : d%2=1
      · simp [odd,hp,show n%2=1 by omega]
      · simp [odd,hp,show n%2≠1 by omega]
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f true n)=y := of_decide_eq_true hxy
    subst y
    apply List.any_eq_true.mpr
    refine ⟨gap w,List.mem_range.mpr (by omega),List.any_eq_true.mpr
      ⟨n,List.mem_range.mpr (by omega),?_⟩⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    rw [show account false true-w.cost false d true-gap w=w.cost true n false by omega,
      show account false false-w.cost false d false-gap w=w.cost true n true by omega]
    refine ⟨⟨by omega,ho⟩,List.any_eq_true.mpr ⟨_,hy,?_⟩⟩
    have hs := w.face_opposite f false he
    change ports false (w.view f false d)=w.face f true n at hs
    rw [←hs,w.face_eq]
    exact compatible_ok (w.view_legal f false d)

def extra (t : Atlas) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  partner t (c.depth+1)
    (account false false-c.e j) (account false true-c.o j)
    (nextShape c.front x y (odd c.depth))

def options (t : Atlas) (c : Cursor) : Branches :=
  (bottom.options c).filter fun z => extra t c z.1.length z.2.length

def check (next : Cursor→Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match Bulk.guardedClose (raw (two z.1 z.2)) with
  | none => true
  | some m => next (bottom.advance c z m)

def verify (t : Atlas) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1,c => (options t c).all (check (verify t n) c)

theorem verify_pos {t : Atlas} {n : Nat} {c : Cursor} (h : verify t n c=true) :
    0<n := by cases n <;> simp [verify] at h ⊢

private theorem mem_old {c : Cursor} {a b : Lane} (ha : a∈bottom.left c)
    (hb : b∈bottom.right c) (hu : bottom.allow c a.length b.length=true) :
    (a,b)∈bottom.options c := by
  obtain ⟨x,hx,ex,ax⟩ := WideChart.bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := WideChart.bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex,ey,hu,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

theorem follow {w : WideWord} {f : Bool} {t : Atlas} {c : Cursor} {d n : Nat}
    (h : Tracks w f false d c) (hv : verify t (n+1) c=true)
    (hH : w.horizon=horizon) (hw : 14≤w.span) (hk : w.CutAway false)
    (hd : d<13) (hquota : w.mass false 7≤quota false)
    (hat : Cover) (hchart : WideChart.TopCover t) (hor : Ordered w f false) :
    ∃ c', Tracks w f false (d+1) c' ∧ verify t n c'=true := by
  have hcap := Tracks.cap_long (q:=bottom) h rfl hH hw hd hquota
  obtain ⟨h₀,he,ho,hf⟩ := h
  have hfc : Models c.front (ports true (w.view f false d)) := by
    rw [w.face_eq] at hf
    exact hf
  obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f false d) by rw [h₀]; exact w.view_legal f false d)
    (w.view_small f false d) (cap := bottom.cap c)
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
    rw [w.face_step f _ _ hw hk hd,WideBand.shape_send]
    exact hm.next_shape hfc false (odd d)
  have hu : bottom.allow c a.length b.length=true := by
    have hj : 0<j := hc.symm ▸ w.cross_pos false (by omega : d<w.span)
    have hk' : j≤bottom.cap c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj,decide_eq_true hk'⟩,?_⟩
    apply Bool.or_eq_true_iff.mpr
    right
    have hh := hat.partner_ok w hH hw f false (show d+1≤w.span by omega)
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
        have hneed := w.need f false (d+1) hw hk (by omega)
        rw [show 7-(d+1)=6-d by omega,WideWord.mass] at hneed
        rw [he',ho',h₀,hn]
        omega
  have hex : extra t c a.length b.length=true := by
    change partner t (c.depth+1) (account false false-c.e j)
      (account false true-c.o j) (nextShape c.front a.length b.length (odd c.depth))=true
    rw [h₀,he',ho',hn]
    exact partner_ok hchart w hH hw f (by omega)
  have hmem : (a,b)∈options t c := List.mem_filter.2 ⟨mem_old ha hb hu,hex⟩
  rw [verify,List.all_eq_true] at hv
  have hchoose := hv _ hmem
  rw [check,Bulk.guardedClose_eq_on_model hm.raw_ok] at hchoose
  have hs := Bulk.close_ok hm.raw_ok
  let c' := bottom.advance c (a,b) (Bulk.close (raw (two a b)))
  have he'' : c'.even=w.cost false (d+1) false := he'
  have ho'' : c'.oddCost=w.cost false (d+1) true := ho'
  have h₀' : c'.depth=d+1 := congrArg (·+1) h₀
  have hu' : Models c'.front (w.face f false (d+1)) := by
    rw [w.face_step f _ _ hw hk hd,hH]
    have hr := horizon.push_ok hm hs false (odd c.depth)
    have ht : odd d=odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c',⟨h₀',he'',ho'',hu'⟩,hchoose⟩

theorem dead {t : Atlas} (hat : Cover) (hchart : WideChart.TopCover t)
    (hcheck : verify t 13 start=true) (w : WideWord) (hH : w.horizon=horizon)
    (hw : 14≤w.span) (f : Bool) (hk : w.CutAway false)
    (hord : Ordered w f false) (hm : w.mass false 7≤quota false) : False := by
  have hrun (d : Nat) (hd : d≤13) : ∃ c, Tracks w f false d c ∧ verify t (13-d) c=true := by
    induction d with
    | zero => exact ⟨start,tracks_start w f false,hcheck⟩
    | succ d ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      rw [show 13-d=(13-(d+1))+1 by omega] at hv
      exact follow hc hv hH hw hk (by omega) hm hat hchart hord
  obtain ⟨_,_,hv⟩ := hrun 13 (by decide)
  have := verify_pos hv
  omega

#print axioms partner_ok
#print axioms dead

end LangtonsAnt.RankPorts.WideFastBottom
