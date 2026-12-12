import DelayTable

/-! # A three-layer queue of vertical ports -/
namespace LangtonsAnt.RankPorts.Delay
open Packed

def empty : Buffer α := ⟨[],[],[],[]⟩

structure MatchBuf (ts : List Int) (u : Buffer Slot) (v : Buffer Int) : Prop where
  short : Aligns ts u.short v.short
  long : Aligns ts u.long v.long
  one : Aligns ts u.one v.one
  two : Aligns ts u.two v.two

def Models (u : Buffer Slot) (v : Buffer Int) := ∃ ts, MatchBuf ts u v

theorem empty_models : Models empty empty := by
  have h : Aligns [] [] [] := ⟨rfl, by simp⟩
  exact ⟨[], h, h, h, h⟩

private theorem matches_cons {ts : List Int} {xs : List Slot} {ys : List Int}
    {b : Bool} {a : Lane} {c : List (Event Int)}
    (h : Aligns ts xs ys) (hc : Matches ts a c) :
    Matches ts ((xs.map (fun x => (⟨[x],b,false⟩ : Tag))) ++ a)
      ((ys.map (fun t => (⟨t,b,false⟩ : Event Int))) ++ c) := by
  rw [← h.exacts]
  have hv := h.valid
  clear h
  induction xs with
  | nil => exact hc
  | cons x xs ih =>
    apply Matches.cons _ (ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)))
    refine ⟨rfl,rfl,?_⟩
    intro y hy
    have he : y = x := List.mem_singleton.mp hy
    subst y
    exact ⟨hv x List.mem_cons_self,rfl⟩

theorem MatchBuf.passive_matches {ts : List Int} {u : Buffer Slot} {v : Buffer Int}
    (h : MatchBuf ts u v) : Matches ts (passive (singleton u)) (passive v) := by
  have he : Matches ts [] [] := ⟨rfl, by simp⟩
  have h' := matches_cons (b := true) h.one (matches_cons (b := false) h.two he)
  simpa only [passive, singleton, List.map_map, Function.comp_def, List.append_nil] using h'

theorem proposals {u : Buffer Slot} {v : Buffer Int} {xs : List (Event Int)}
    {p h : Bool} {cap : Nat} (hm : Models u v)
    (hi : v.incoming h = port true true xs) (ho : v.outgoing h = port true false xs)
    (hp : Alternating p xs) (hg : Gapped xs)
    (hs : ∀ e ∈ xs, Small e.time)
    (h₁ : ∀ t ∈ v.one, Small t) (h₂ : ∀ t ∈ v.two, Small t)
    (ha : (port false true xs).length ≤ cap) (hb : (port false false xs).length ≤ cap) :
    ∃ a ∈ lanes p (u.incoming h) (u.outgoing h) cap,
      ∃ ts, Placed ts (pair a (singleton u)) (pair xs v) := by
  obtain ⟨ts,hm⟩ := hm
  have he : Aligns ts (u.incoming h) (port true true xs) := by
    rw [← hi]
    cases h
    · exact hm.short
    · exact hm.long
  have hf : Aligns ts (u.outgoing h) (port true false xs) := by
    rw [← ho]
    cases h
    · exact hm.long
    · exact hm.short
  obtain ⟨a,ha,hh⟩ := lanes_cover he hf hp hg ha hb
  refine ⟨a,ha,ts,⟨?_,hg,?_⟩⟩
  · intro b
    cases b
    · exact hh
    · exact hm.passive_matches
  · intro b e he
    cases b
    · exact hs e he
    · change e ∈ passive v at he
      rcases List.mem_append.mp he with h|h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact h₁ t ht
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact h₂ t ht

def shortLag (s h : Bool) : Int :=
  (if h then 1 else -1) + (if s then 4 else -4)
def longLag (P : Nat) (s h : Bool) : Int :=
  (if h then -1 else 1) + (if s then 12 - (P : Int) else (P : Int) - 12)

def advance (P : Nat) (s h : Bool) (r : Proposal) (m : Table) : Buffer Slot :=
  ⟨port false (!h) (stamp r m false (shortLag s h)),
   port true true (stamp r m true 0),
   port false true (stamp r m true 0),
   port false h (stamp r m false (longLag P s h))⟩

def transfer (P : Nat) (s h : Bool) (xs : List (Event Int)) (u : Buffer Int) : Buffer Int :=
  ⟨(port false (!h) xs).map (· + shortLag s h), u.one, u.two,
   (port false h xs).map (· + longLag P s h)⟩

theorem passive_ports (v : Buffer Int) :
    port true true (passive v) = v.one ∧ port false true (passive v) = v.two := by
  have htrue (xs : List Int) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr fun _ _ => rfl
  have hfalse (xs : List Int) : xs.filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => by decide
  simp [passive, port, List.filter_append, List.filter_map, Function.comp_def, htrue, hfalse]

theorem Placed.models {ts : List Int} {r : Proposal} {xs : List (Event Int)} {u : Buffer Int}
    (ha : Placed ts r (pair xs u)) {m : Table} (hm : Model (times (pair xs u)) m)
    {P : Nat} (hp : P ≤ 138) (s h : Bool) :
    Models (advance P s h r m) (transfer P s h xs u) := by
  have h₁ : -128 ≤ shortLag s h ∧ shortLag s h ≤ 128 := by cases h <;> cases s <;> decide
  have h₂ : -128 ≤ longLag P s h ∧ longLag P s h ≤ 128 := by
    cases h <;> cases s <;> simp [longLag] <;> omega
  refine ⟨_, ha.align_stamp hm false (!h) false h₁.1 h₁.2, ?_, ?_,
    ha.align_stamp hm false h false h₂.1 h₂.2⟩
  · have h := ha.align_stamp hm true true true (d := 0) (by decide) (by decide)
    change Aligns _ _ ((port true true (passive u)).map (· + (0 : Int))) at h
    simpa only [advance, transfer, (passive_ports u).1, Int.add_zero, List.map_id_fun', id_eq] using h
  · have h := ha.align_stamp hm false true true (d := 0) (by decide) (by decide)
    change Aligns _ _ ((port false true (passive u)).map (· + (0 : Int))) at h
    simpa only [advance, transfer, (passive_ports u).2, Int.add_zero, List.map_id_fun', id_eq] using h

end LangtonsAnt.RankPorts.Delay
