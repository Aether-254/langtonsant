import Crest138Partner
import BulkGuarded

namespace LangtonsAnt.RankPorts.Vault.Short138.Full14
open Packed
open Triad (Rail Branch Branches Mark Whole138)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

def room (c : Triad.Cursor) : Nat :=
  let spent := c.e+c.o
  let d := c.d+1
  let available := limit14 d-spent
  let cash := if odd c.d then 36-c.o else 33-c.e
  let now := min available cash
  if d≤7 then min now (33-spent-(7-d)) else now

def pool (c : Triad.Cursor) (r : Rail) := Triad.choose c.f (odd c.d) (room c) r

def allowed (c : Triad.Cursor) (x y z : Nat) : Bool :=
  let t := c.mark false x y z
  let j := c.charge x y z
  decide (0<j ∧ j≤room c) && (c.d != 0 || decide (x≤y ∧ y≤z)) &&
    decide (t.e≤33 ∧ t.o≤36) &&
    partner14 (36-t.o) (33-t.e) (c.d+1) t.sig

private theorem bucket_mem {x : Lane} {xs : List Lane} (h : x ∈ xs) :
    ∃ b ∈ buckets xs, b.1 = x.length ∧ x ∈ b.2 := by
  have put (y : Lane) (l : List Bucket) (hh : y = x ∨ ∃ b ∈ l, b.1 = x.length ∧ x ∈ b.2) :
      ∃ b ∈ insertLane y.length y l, b.1 = x.length ∧ x ∈ b.2 := by
    induction l with
    | nil =>
      simp at hh
      subst y
      simp [insertLane]
    | cons b bs ih =>
      obtain ⟨m,ys⟩ := b
      rw [insertLane]
      by_cases h₁ : y.length = m
      · simp only [h₁, beq_self_eq_true, ↓reduceIte]
        rcases hh with rfl|⟨b,hb,he,hx⟩
        · exact ⟨_, List.mem_cons_self, h₁.symm, List.mem_cons_self⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, List.mem_cons_of_mem _ hx⟩
          · exact ⟨b, List.mem_cons_of_mem _ hb, he, hx⟩
      · simp only [beq_iff_eq, h₁, ↓reduceIte]
        rcases hh with h|⟨b,hb,he,hx⟩
        · obtain ⟨z,hz,hz'⟩ := ih (.inl h)
          exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, hx⟩
          · obtain ⟨z,hz,hz'⟩ := ih (.inr ⟨b,hb,he,hx⟩)
            exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [buckets]
    apply put
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl rfl
    · exact .inr (ih h)

def options (c : Triad.Cursor) : Branches :=
  let bs := buckets (pool c .blue)
  let cs := buckets (pool c .gold)
  (buckets (pool c .red)).flatMap fun a =>
    bs.flatMap fun b => cs.flatMap fun g =>
      if allowed c a.1 b.1 g.1 then
        a.2.flatMap (fun x => b.2.flatMap (fun y => g.2.map (x,y,·))) else []

private theorem option_mem {c : Triad.Cursor} {x y z : Lane}
    (hx : x∈pool c .red) (hy : y∈pool c .blue) (hz : z∈pool c .gold)
    (ha : allowed c x.length y.length z.length=true) : (x,y,z)∈options c := by
  obtain ⟨a,ha',ae,ax⟩ := bucket_mem hx
  obtain ⟨b,hb',be,by'⟩ := bucket_mem hy
  obtain ⟨g,hg',ge,gz⟩ := bucket_mem hz
  apply List.mem_flatMap.mpr
  refine ⟨a,ha',List.mem_flatMap.mpr ⟨b,hb',List.mem_flatMap.mpr ⟨g,hg',?_⟩⟩⟩
  simp only [ae,be,ge,ha,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨x,ax,List.mem_flatMap.mpr ⟨y,by',List.mem_map_of_mem gz⟩⟩

def advance (c : Triad.Cursor) (z : Branch) (m : Table) : Triad.Cursor :=
  let t := c.mark false z.1.length z.2.1.length z.2.2.length
  ⟨Triad.project138 false (odd c.d) (Triad.pack z) m,c.d+1,t.e,t.o⟩

def jump (c : Triad.Cursor) (z : Branch) : Option Triad.Cursor :=
  (Bulk.guardedClose (Triad.raw (Triad.pack z))).map (advance c z)

def check (next : Triad.Cursor → Bool) (c : Triad.Cursor) (z : Branch) : Bool :=
  match jump c z with
  | none => true
  | some b => next b

def verify : Nat → Triad.Cursor → Bool
  | 0,_ => false
  | n+1,c => (options c).all (check (verify n) c)

structure Fits (w : Whole138) (v : Word) (c : Triad.Cursor) : Prop where
  model : Triad.Models c.f (w.front false c.d)
  even : c.e=v.cost false c.d false
  oddCost : c.o=v.cost false c.d true

private theorem fits_start (w : Whole138) (v : Word) : Fits w v Triad.start := by
  refine ⟨?_,(v.cost_zero false false).symm,(v.cost_zero false true).symm⟩
  change Triad.Models Triad.empty (w.front false 0)
  rw [w.front_zero]
  exact Triad.empty_models

private theorem account_at (v : Word) (hp : v.P=138) {d : Nat} (hd : d≤v.span) :
    v.cost false d false≤33 ∧ v.cost false d true≤36 := by
  have he := v.cost_split false (d:=d) (n:=v.span-d) (by omega) false
  have ho := v.cost_split false (d:=d) (n:=v.span-d) (by omega) true
  simp [Word.money,hp] at he ho
  omega

theorem rejects {w : Whole138} {v : Word} (al : Aligned w v) (hp : v.P=138)
    (hw : w.span=14) (ha : w.CutAway false) (hk : v.Canonical false)
    {c : Triad.Cursor} {n : Nat} (hN : c.d+n=12) (hf : Fits w v c) (hv : verify n c=true) :
    False := by
  have hvs := al.span_eq
  have hlim (d : Nat) (ha : d≤14) := lower_limit14 v hp (by omega) (d:=d) ha
  have hseven := hlim 7 (by decide)
  change v.mass false 7≤33 at hseven
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hN' : c.d<12 := by omega
    have hnext := account_at v hp (d:=c.d+1) (by omega)
    have hcross := w.cross_eq_vault v al.p al.read al.anchor false c.d
    have hcap : w.cross false c.d≤room c := by
      have h1 := hlim (c.d+1) (by omega)
      rw [v.mass_step,Word.mass] at h1
      have h2 : v.cross false c.d ≤ (if odd c.d then 36-v.cost false c.d true else 33-v.cost false c.d false) := by
        have he := v.cost_step false c.d false
        have ho := v.cost_step false c.d true
        cases h : odd c.d <;> simp only [h,Bool.false_eq_true,↓reduceIte] at he ho ⊢ <;> omega
      simp only [room,hf.even,hf.oddCost,hcross]
      have h3 :
          v.cross false c.d ≤ min (limit14 (c.d+1)-(v.cost false c.d false+v.cost false c.d true))
            (if odd c.d then 36-v.cost false c.d true else 33-v.cost false c.d false) :=
        Nat.le_min.mpr ⟨by omega,h2⟩
      by_cases h7 : c.d+1≤7
      · simp only [h7,↓reduceIte]
        have h4 := v.mass_gap false (d:=c.d+1) (n:=7) h7 (by omega)
        rw [v.mass_step,Word.mass] at h4
        exact Nat.le_min.mpr ⟨h3,by omega⟩
      · simpa only [h7,↓reduceIte] using h3
    obtain ⟨x,hx,y,hy,z,hz,ts,hr⟩ := Triad.proposals hf.model
      (w.strip_legal false c.d) (w.strip_small false c.d)
      (cap:=room c) (fun a => by rw [w.far_flow];exact hcap)
    have hxr : x.length=(w.strip false c.d .red).length := (hr.lanesEq .red).size
    have hyr : y.length=(w.strip false c.d .blue).length := (hr.lanesEq .blue).size
    have hzr : z.length=(w.strip false c.d .gold).length := (hr.lanesEq .gold).size
    let j := c.charge x.length y.length z.length
    have hj : j=w.cross false c.d := by
      have he : Triad.flow c.f true = Triad.flow (Triad.ports true (w.strip false c.d)) true := by
        simp only [Triad.flow,hf.model.lengths,Whole138.front]
      unfold j
      rw [Triad.Cursor.charge,he,hxr,hyr,hzr,←Triad.flow_sum _ true,w.far_flow]
      omega
    let t := c.mark false x.length y.length z.length
    have he : t.e=v.cost false (c.d+1) false := by
      simp only [t,Triad.Cursor.mark,v.cost_step,hf.even,←hcross,←hj]
      cases odd c.d <;> rfl
    have ho : t.o=v.cost false (c.d+1) true := by
      simp only [t,Triad.Cursor.mark,v.cost_step,hf.oddCost,←hcross,←hj]
      cases odd c.d <;> rfl
    have hmark : t.sig=Triad.shape (w.front false (c.d+1)) := by
      change Triad.nextShape c.f x.length y.length z.length false (odd c.d) = _
      have hm : Triad.nextShape c.f x.length y.length z.length false (odd c.d) =
          Triad.shape (Triad.send false (odd c.d) (Triad.ports false (w.strip false c.d))) :=
        hr.next_shape hf.model false (odd c.d)
      rw [hm,w.front_step false c.d (by omega) ha (by omega)]
      simp only [Triad.shape,Triad.send,Triad.send138,List.length_map]
    have hord : (c.d != 0 || decide (x.length≤y.length ∧ y.length≤z.length)) = true := by
      apply Bool.or_eq_true_iff.mpr
      by_cases h0 : c.d=0
      · right
        apply decide_eq_true
        have hrow (r : Rail) : (w.strip false 0 r).length = (v.strip false 0 r).length := by
          simp only [Whole138.strip,Word.strip,Whole138.row,Word.row,List.length_map,
            Whole138.ids,Word.ids,Whole138.layerAt,Word.layerAt,al.p,al.read,al.anchor]
        rw [hxr,hyr,hzr,h0,hrow,hrow,hrow]
        exact hk.2
      · exact .inl (by simp [h0])
    have hallowed : allowed c x.length y.length z.length=true := by
      change (decide (0<j ∧ j≤room c) &&
        (c.d != 0 || decide (x.length≤y.length ∧ y.length≤z.length)) &&
        decide (t.e≤33 ∧ t.o≤36) &&
        partner14 (36-t.o) (33-t.e) (c.d+1) t.sig) = true
      rw [he,ho,hmark,hj,hord]
      simp only [Bool.and_eq_true,decide_eq_true_eq,and_true]
      exact ⟨⟨⟨w.cross_pos false (d:=c.d) (by omega),hcap⟩,hnext⟩,partner14_ok al hp hw (d:=c.d+1) (by omega) (by omega)⟩
    have hmem := option_mem hx hy hz hallowed
    rw [verify,List.all_eq_true] at hv
    have hv' := hv (x,y,z) hmem
    have hraw : Model (Triad.times (w.strip false c.d)) (Triad.raw (Triad.pack (x,y,z))) := hr.raw_ok
    have hm : Model (Triad.times (w.strip false c.d)) (Triad.matrix (x,y,z)) := Bulk.close_ok hraw
    have hjump : jump c (x,y,z)=some (advance c (x,y,z) (Triad.matrix (x,y,z))) := by
      unfold jump
      rw [Bulk.guardedClose_eq_on_model hraw]
      rfl
    rw [check,hjump] at hv'
    let b := advance c (x,y,z) (Triad.matrix (x,y,z))
    have hbd : b.d=c.d+1 := rfl
    apply ih (c:=b) (by omega) _ hv'
    refine ⟨?_,he,ho⟩
    change Triad.Models (Triad.project138 false (odd c.d) (Triad.three x y z)
      (Triad.matrix (x,y,z))) (w.front false (c.d+1))
    rw [w.front_step false c.d (by omega) ha (by omega)]
    exact hr.project138_ok hm false (odd c.d)

theorem width14_of_check (hv : verify 12 Triad.start=true) {r : Nat→Bool}
    (h : ConsistentWord 138 r) (hd : wordDrift 138 r=(3,-3)) :
    layerWidth 138 r≠14 := by
  intro he
  obtain ⟨u,hp,hr,hs,_⟩ := Vault.choose h hd false 12 (by omega)
  obtain ⟨a,hk⟩ := u.canonical hs.symm
  obtain ⟨k,hk',hcut⟩ := exists_topLayer_phase (w:=r) h.pos_period
  let v := u.orient a
  let w : Whole138 := ⟨138,r,h,hd,by decide,k,hk',v.anchor⟩
  have ha : w.CutAway false := by
    simpa [Whole138.CutAway,Whole138.cutLayer,Whole138.layerAt,w] using hcut
  have hb : w.span=14 := by simp [w,Whole138.span,he]
  have hA : Aligned w v := ⟨hp.symm,hr.symm,rfl⟩
  exact rejects hA hp hb ha hk rfl (fits_start w v) hv

#print axioms rejects
#print axioms width14_of_check
end LangtonsAnt.RankPorts.Vault.Short138.Full14
