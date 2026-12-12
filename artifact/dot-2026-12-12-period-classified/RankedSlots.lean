import RankedPacked
import RankedStrip

/-!
# Merging the two known ordered lists of one lane

A slot points to a visit of the preceding layer and carries its row
of clock bounds and the fixed crossing offset. The merge consumes an
incoming and/or outgoing slot at a visit exactly when that port is on
the known side. It also admits visits consuming neither slot. Every
partial comparison below is one-sided: only inconsistent merges can
fail, and the final coverage lemma supplies a symbolic word for every
real lane.
-/

namespace LangtonsAnt.RankPorts
open Packed

structure Slot where
  idx : Nat
  line : Nat
  off : Nat

namespace Slot

def eval (ts : List Int) (s : Slot) : Int := pick ts s.idx 0 + s.off - 128

structure Valid (ts : List Int) (s : Slot) : Prop where
  range : s.idx < ts.length
  bound : Holds (pick ts s.idx 0) ts s.line
  small : Small (pick ts s.idx 0)
  shift : s.off ≤ 256

def lower (s t : Slot) : Nat := digit s.line t.idx + t.off - s.off

theorem lower_ok {ts : List Int} {s t : Slot} (hs : Valid ts s) (ht : Valid ts t) :
    (lower s t : Int) ≤ 16384 + eval ts t - eval ts s := by
  have hx := (hs.bound.at_digit ht.range).1
  have ha := hs.small
  have hb := ht.small
  have hc := hs.shift
  have hd := ht.shift
  unfold Small at ha hb
  unfold eval lower
  rw [pick_eq ht.range] at hb ⊢
  omega

end Slot

abbrev Tag := Event (List Slot)
abbrev Lane := List Tag

def Identifies (ts : List Int) (e : Tag) (v : Event Int) : Prop :=
  e.enters = v.enters ∧ e.exits = v.exits ∧
    ∀ x ∈ e.time, Slot.Valid ts x ∧ Slot.eval ts x = v.time

structure Matches (ts : List Int) (xs : Lane) (vs : List (Event Int)) : Prop where
  size : xs.length = vs.length
  tags : ∀ (i : Nat) (_hi : i < xs.length) (_hv : i < vs.length), Identifies ts xs[i] vs[i]

theorem Matches.cons {ts : List Int} {xs : Lane} {vs : List (Event Int)}
    {e : Tag} {v : Event Int} (he : Identifies ts e v) (hr : Matches ts xs vs) :
    Matches ts (e :: xs) (v :: vs) := by
  refine ⟨by simp [hr.size], ?_⟩
  rintro (_|i) hi hv
  · exact he
  · exact hr.tags i (by simpa using hi) (by simpa using hv)

structure Aligns (ts : List Int) (ss : List Slot) (times : List Int) : Prop where
  exacts : ss.map (Slot.eval ts) = times
  valid : ∀ s ∈ ss, Slot.Valid ts s

private theorem Aligns.consume {ts : List Int} {ss : List Slot} {time : Int}
    {times : List Int} (h : Aligns ts ss (time :: times)) :
    ∃ s ss', ss = s :: ss' ∧ Slot.Valid ts s ∧ Slot.eval ts s = time ∧ Aligns ts ss' times := by
  have he := h.exacts
  cases ss with
  | nil => simp at he
  | cons s ss =>
    obtain ⟨ha, hb⟩ := List.cons.inj he
    exact ⟨s, ss, rfl, h.valid s List.mem_cons_self, ha, hb,
      fun t ht => h.valid t (List.mem_cons_of_mem _ ht)⟩

private theorem Aligns.empty {ts : List Int} {ss : List Slot} (h : Aligns ts ss []) :
    ss = [] := by simpa using h.exacts

def before (x : Slot) : List Slot → Bool
  | [] => true
  | y :: _ => decide (y.lower x ≤ 16380)

/-- Return slots assigned to this visit and the two unconsumed suffixes. -/
def grab : Bool → Bool → List Slot → List Slot →
    Option (List Slot × List Slot × List Slot)
  | true, true, x :: xs, y :: ys =>
    if x.lower y ≤ 16384 && y.lower x ≤ 16384 then some ([x,y], xs, ys) else none
  | true, false, x :: xs, ys =>
    if before x ys then some ([x], xs, ys) else none
  | false, true, xs, y :: ys =>
    if before y xs then some ([y], xs, ys) else none
  | false, false, xs, ys => some ([], xs, ys)
  | _, _, _, _ => none

private theorem before_ok {ts : List Int} {x : Slot} {ys : List Slot} {times : List Int}
    (hx : Slot.Valid ts x) (hy : Aligns ts ys times)
    (ht : ∀ t ∈ times, Slot.eval ts x + 4 ≤ t) : before x ys = true := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    have he := hy.exacts
    have ha := ht (Slot.eval ts y) (by rw [← he]; exact List.mem_cons_self)
    have hb := Slot.lower_ok (hy.valid _ List.mem_cons_self) hx
    exact decide_eq_true (by omega : y.lower x ≤ 16380)

private theorem port_cons (v : Event Int) (vs : List (Event Int)) (a : Bool) :
    port true a (v :: vs) =
      if (if a then v.enters else v.exits) then v.time :: port true a vs else port true a vs := by
  simp [port, List.filter_cons]
  cases a <;> simp <;> split <;> rfl

private theorem later (a : Bool) (v : Event Int) (vs : List (Event Int))
    (hg : ∀ u ∈ vs, v.time + 4 ≤ u.time) :
    ∀ t ∈ port true a vs, v.time + 4 ≤ t := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hg u (List.mem_filter.mp hu).1

private theorem grab_ok {ts : List Int} {xs ys : List Slot} {v : Event Int}
    {vs : List (Event Int)}
    (ha : Aligns ts xs (port true true (v::vs)))
    (hb : Aligns ts ys (port true false (v::vs)))
    (hg : ∀ u ∈ vs, v.time + 4 ≤ u.time) :
    ∃ refs ax bys,
      grab v.enters v.exits xs ys = some (refs, ax, bys) ∧
      Identifies ts ⟨refs, v.enters, v.exits⟩ v ∧
      Aligns ts ax (port true true vs) ∧ Aligns ts bys (port true false vs) := by
  rw [port_cons] at ha hb
  cases hi : v.enters <;> cases ho : v.exits <;>
    simp only [hi, ho, Bool.false_eq_true, ↓reduceIte] at ha hb
  · exact ⟨[], xs, ys, rfl, ⟨hi.symm, ho.symm, by simp⟩, ha, hb⟩
  · obtain ⟨y, ys, rfl, hy, ey, ha'⟩ := hb.consume
    have he := before_ok hy ha (by rw [ey]; exact later true v vs hg)
    refine ⟨[y], xs, ys, by simp [grab, he], ⟨hi.symm, ho.symm, ?_⟩, ha, ha'⟩
    intro z hz; have h : z = y := List.mem_singleton.mp hz; subst z; exact ⟨hy, ey⟩
  · obtain ⟨x, xs, rfl, hx, ex, hb'⟩ := ha.consume
    have he := before_ok hx hb (by rw [ex]; exact later false v vs hg)
    refine ⟨[x], xs, ys, by simp [grab, he], ⟨hi.symm, ho.symm, ?_⟩, hb', hb⟩
    intro z hz; have h : z = x := List.mem_singleton.mp hz; subst z; exact ⟨hx, ex⟩
  · obtain ⟨x, xs, rfl, hx, ex, ha'⟩ := ha.consume
    obtain ⟨y, ys, rfl, hy, ey, hb'⟩ := hb.consume
    have hxy := Slot.lower_ok hx hy
    have hyx := Slot.lower_ok hy hx
    refine ⟨[x,y], xs, ys, ?_, ⟨hi.symm, ho.symm, ?_⟩, ha', hb'⟩
    · simp [grab, show x.lower y ≤ 16384 by omega, show y.lower x ≤ 16384 by omega]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl
      · exact ⟨hx, ex⟩
      · exact ⟨hy, ey⟩

abbrev History := List (List Slot)

def Earlier (ts : List Int) (t : Int) : History → Prop
  | [] => True
  | head :: rest =>
    (∀ y ∈ head, Slot.Valid ts y ∧ Slot.eval ts y + 4 ≤ t) ∧ Earlier ts (t-4) rest

private theorem Earlier.mono {ts : List Int} {t u : Int} {hist : History}
    (h : Earlier ts t hist) (hle : t ≤ u) : Earlier ts u hist := by
  induction hist generalizing t u with
  | nil => trivial
  | cons refs rest ih =>
    rw [Earlier] at h ⊢
    exact ⟨fun y hy => ⟨(h.1 y hy).1, Int.le_trans (h.1 y hy).2 hle⟩, ih h.2 (by omega)⟩

def enough (x : Slot) (gap : Nat) : History → Bool
  | [] => true
  | [] :: hist => enough x (gap+4) hist
  | (y :: _) :: hist => x.lower y + gap ≤ 16384 && enough x (gap+4) hist

def ready (hist : History) : List Slot → Bool
  | [] => true
  | x :: _ => enough x 4 hist

private theorem ready_ok {ts : List Int} {t : Int} {hist : History} {refs : List Slot}
    (he : Earlier ts t hist) (hr : ∀ x ∈ refs, Slot.Valid ts x ∧ Slot.eval ts x = t) :
    ready hist refs = true := by
  cases refs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hx, ex⟩ := hr x List.mem_cons_self
    suffices ∀ (g : Nat) (u : Int), u + g = t + 4 → Earlier ts u hist →
        enough x g hist = true from this 4 t rfl he
    clear he
    induction hist with
    | nil => intros; rfl
    | cons head hist ih =>
      intro g u hu h
      rw [Earlier] at h
      have ht := ih (g+4) (u-4) (by omega) h.2
      cases head with
      | nil => exact ht
      | cons y ys =>
        obtain ⟨hy, ey⟩ := h.1 y List.mem_cons_self
        have hb := Slot.lower_ok hx hy
        rw [enough, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, ht⟩

def stop : List Slot → List Slot → List Lane
  | [], [] => [[]]
  | _, _ => []

abbrev Generator := Bool → List Slot → List Slot → History → List Lane

def branch (next : Generator) (p : Bool) (xs ys : List Slot) (hist : History)
    (bit : Bool) : List Lane :=
  let out := bit ^^ p
  match grab bit out xs ys with
  | none => []
  | some (refs, ax, bys) =>
    if ready hist refs then
      (next (!p) ax bys (refs::hist)).map (⟨refs, bit, out⟩ :: ·)
    else []

def merge : Nat → Generator
  | 0 => fun _ xs ys _ => stop xs ys
  | n+1 => fun p xs ys hist => stop xs ys ++
      (branch (merge n) p xs ys hist true ++ branch (merge n) p xs ys hist false)

private theorem merge_covers {ts : List Int} {vs : List (Event Int)}
    {xs ys : List Slot} {hist : History} {fuel : Nat} {p : Bool}
    (hx : Aligns ts xs (port true true vs)) (hy : Aligns ts ys (port true false vs))
    (hp : Alternating p vs) (hg : Gapped vs)
    (he : ∀ v ∈ vs, Earlier ts v.time hist) (hf : vs.length ≤ fuel) :
    ∃ tags ∈ merge fuel p xs ys hist, Matches ts tags vs := by
  induction vs generalizing xs ys hist fuel p with
  | nil =>
    rw [hx.empty, hy.empty]
    refine ⟨[], ?_, ⟨rfl, by simp⟩⟩
    cases fuel <;> simp [merge, stop]
  | cons v vs ih =>
    rw [Alternating] at hp
    rw [Gapped, List.pairwise_cons] at hg
    cases fuel with
    | zero => simp at hf
    | succ n =>
      obtain ⟨refs, ax, bys, hb, hk, hax, hby⟩ := grab_ok hx hy hg.1
      have hv := he v List.mem_cons_self
      have hr := ready_ok hv hk.2.2
      have he' : ∀ u ∈ vs, Earlier ts u.time (refs::hist) := by
        intro u hu
        have hgap := hg.1 u hu
        rw [Earlier]
        refine ⟨?_, hv.mono (by omega)⟩
        intro z hz
        obtain ⟨ha, heq⟩ := hk.2.2 z hz
        exact ⟨ha, by omega⟩
      obtain ⟨tail, ht, hm⟩ := ih hax hby hp.2 hg.2 he' (by simpa using hf : vs.length ≤ n)
      refine ⟨⟨refs, v.enters, v.exits⟩ :: tail, ?_, hm.cons hk⟩
      rw [merge]
      apply List.mem_append_right
      have hbranch : (⟨refs, v.enters, v.exits⟩ : Tag) :: tail ∈
          branch (merge n) p xs ys hist v.enters := by
        unfold branch
        dsimp only
        rw [← hp.1, hb]
        simp only [hr, ↓reduceIte]
        exact List.mem_map_of_mem ht
      cases hi : v.enters
      · rw [hi] at hbranch
        exact List.mem_append_right _ hbranch
      · rw [hi] at hbranch
        exact List.mem_append_left _ hbranch

def lanes (p : Bool) (xs ys : List Slot) (cap : Nat) :=
  merge (min xs.length ys.length + cap) p xs ys []

theorem lanes_cover {ts : List Int} {vs : List (Event Int)} {xs ys : List Slot}
    {p : Bool} {cap : Nat}
    (hx : Aligns ts xs (port true true vs)) (hy : Aligns ts ys (port true false vs))
    (hp : Alternating p vs) (hg : Gapped vs)
    (ha : (port false true vs).length ≤ cap) (hb : (port false false vs).length ≤ cap) :
    ∃ tags ∈ lanes p xs ys cap, Matches ts tags vs := by
  unfold lanes
  apply merge_covers (hist := []) hx hy hp hg (fun _ _ => trivial)
  have hx' := congrArg List.length hx.exacts
  have hy' := congrArg List.length hy.exacts
  rw [List.length_map] at hx' hy'
  have he := port_sum vs true
  have hf := port_sum vs false
  omega

end LangtonsAnt.RankPorts
