import SearchPrune

/-! A depth-first decision procedure, not a materialized list of
2^L suffixes. Both branches are explored only on an unknown cell.
A leaf is checked only at a viable closing north pose. -/
namespace LangtonsAnt.DiagonalStrip.Fresh.Search

def canClose (a : Node) : Bool :=
  decide (a.dir = .north ∧ a.pos.1 = -a.pos.2 ∧ 2 ≤ a.pos.2 ∧
    8*a.pos.2 ≤ (a.size:Int)) && (known a.pos a.seen == some true)

def hit (W : Nat) (a : Node) : Option (List Bool) :=
  if canClose a then
    let b := a.rev.reverse
    if accept W b && !quickMatch b then some b else none
  else none

def scan (W : Nat) : Nat → Node → Option (List Bool)
  | 0, a => hit W a
  | k+1, a =>
    if possible W a (k+1) then
      match hit W a with
      | some b => some b
      | none =>
        match known a.pos a.seen with
        | some x => scan W k (advance a x)
        | none =>
          match scan W k (advance a false) with
          | some b => some b
          | none => scan W k (advance a true)
    else none

variable {W p k i : Nat} {s : State} {w : Nat → Bool} {a : Node}

theorem known_right (q : Point) (l : List (Point × Bool)) (h : q.1 < q.2) :
    ∃ b, known q l = some b := by
  induction l with
  | nil => exact ⟨false,by simp [known,h]⟩
  | cons x l ih =>
    rw [known]
    split
    · exact ⟨_,rfl⟩
    · exact ih

theorem Seed.starts_black (h : Seed W p w s) : w 0 = true := by
  have h' := h.start
  change [w 0,w 1,w 2,w 3,w 4,w 5] = [true,false,false,false,false,true] at h'
  exact (List.cons.inj h').1

theorem Follows.close (h : Seed W p w s) (ha : Follows s w p a) :
    canClose a = true := by
  have hu := h.root.nonunit
  have hl := h.root.low
  have hx : a.pos.1 < a.pos.2 := by
    rw [ha.pos,h.end_pose.1]; omega
  obtain ⟨b,hb⟩ := known_right _ a.seen hx
  have he : b = true := by
    rw [ha.forced h.reads hb,← Nat.zero_add p,h.root.least.2.1,h.starts_black]
  unfold canClose
  rw [hb,he,ha.pos,ha.dir,ha.size,h.end_pose.1,h.end_pose.2]
  simp only [beq_self_eq_true,Bool.and_true,decide_eq_true_eq]
  exact ⟨True.intro,True.intro,by omega,by omega⟩

theorem Follows.accepts (h : Seed W p w s) (ha : Follows s w p a) :
    accept W a.rev.reverse = true := by
  rw [ha.bits,accept_iff,prefix_length,prefix_cyclic h.root.least.1 h.root.least.2.1]
  exact h.root

theorem scan_none_hit (h : scan W k a = none) (hp : possible W a k = true) :
    hit W a = none := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [scan,ite_eq_left hp] at h
    cases he : hit W a
    · rfl
    · rw [he] at h; contradiction

theorem scan_none_step {b : Bool} (h : scan W (k+1) a = none)
    (hp : possible W a (k+1) = true)
    (hb : ∀ c, known a.pos a.seen = some c → c = b) :
    scan W k (advance a b) = none := by
  have hn := scan_none_hit h hp
  rw [scan,ite_eq_left hp,hn] at h
  cases he : known a.pos a.seen with
  | some c =>
    rw [he] at h
    rw [← hb c he]; exact h
  | none =>
    rw [he] at h
    cases hf : scan W k (advance a false)
    · rw [hf] at h
      cases b
      · exact hf
      · exact h
    · rw [hf] at h; contradiction

theorem Follows.good (h : Seed W p w s) (ha : Follows s w p a)
    (hn : hit W a = none) : quickMatch (prefixBits p w) = true := by
  rw [hit,ite_eq_left (ha.close h)] at hn
  dsimp only at hn
  rw [ha.accepts h,ha.bits] at hn
  cases he : quickMatch (prefixBits p w)
  · rw [he] at hn; contradiction
  · rfl

/-- Every productive seed survives prefix pruning. -/
theorem scan_complete (h : Seed W p w s) (ha : Follows s w i a)
    (hi : i ≤ p) (hk : p ≤ i+k) (hs : scan W k a = none) :
    quickMatch (prefixBits p w) = true := by
  induction k generalizing i a with
  | zero =>
    have hi' : i = p := by omega
    subst i
    have hn := scan_none_hit hs (ha.possible h hi hk)
    exact ha.good h hn
  | succ k ih =>
    by_cases he : i = p
    · subst i
      have hn := scan_none_hit hs (ha.possible h hi hk)
      exact ha.good h hn
    · exact ih (ha.step h.reads) (by omega) (by omega)
        (scan_none_step hs (ha.possible h hi hk) (fun _ hh => ha.forced h.reads hh))

#print axioms scan_complete
end LangtonsAnt.DiagonalStrip.Fresh.Search
