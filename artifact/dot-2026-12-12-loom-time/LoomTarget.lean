import LoomData

/-!
# Forced secondary cuts of an extremal trace

The test below uses a general terminal predicate. For each admissible
input word it checks every tile, every legal reentry and all exit
words until the last return. The fuel bound cannot certify a truncated
branch. Reject a forbidden output, or require one of a small family
of upper prefixes.
-/
namespace LangtonsAnt.Loom

def probe (ok : Bits → Bool) : Nat → Tile → Bool → Bits → Bits → Bool
  | 0,_,_,_,_ => false
  | n+1,r,s,x,v =>
    if !s && x.isEmpty then ok v else
    both fun i => matchLow s i x fun xs =>
      match fire r s i with
      | none => true
      | some z => matchLow z.up z.port xs fun us =>
        probe ok n z.next z.up us (v ++ high s i (high z.up z.port []))

theorem probe_sound {ok : Bits → Bool} {n : Nat} {r : Tile} {s : Bool} {xs ys v : Bits}
    (h : Lift r s xs ys) (ht : probe ok n r s xs v = true) : ok (v ++ ys) = true := by
  induction h generalizing n v with
  | stop r =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.append_nil]
      exact ht
  | @hit r s i z xs ys hf _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have hn : (!s && (low s i (low z.up z.port xs)).isEmpty) = false := by
        cases s <;> rfl
      rw [probe,hn] at ht
      simp only [Bool.false_eq_true,ite_false] at ht
      have hh := both_ok ht i
      simp only [match_low,hf] at hh
      have hw := ih hh
      cases s <;> cases hu : z.up <;> simp [high,hu] at hw ⊢ <;> exact hw

def verify (ok : Bits → Bool) (fuel : Nat) (u : Bits) :=
  both fun a => both fun b => both fun c => both fun d =>
    probe ok fuel ⟨a,b,c,d⟩ false u []

theorem verify_sound {ok : Bits → Bool} {fuel : Nat} {r : Tile} {xs ys : Bits}
    (h : Lift r false xs ys) (hc : verify ok fuel xs = true) : ok ys = true :=
  probe_sound h (v:=[]) (both_ok (both_ok (both_ok (both_ok hc r.a) r.b) r.c) r.d)

def Seen (A : List Bits) (v : Bits) : Prop := ∃ u ∈ A, u <+: v

theorem Seen.mono {A : List Bits} {v w : Bits} (h : Seen A v) (he : v <+: w) :
    Seen A w := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨u,hu,hp.trans he⟩

def accept (B : List Bits) (v : Bits) := marked banned v || starts B v

def directs (A B : List Bits) :=
  A.all fun u => u.length%2 == 0 && verify (accept B) 24 u

theorem lead {A B : List Bits} {u : Bits} (h : directs A B = true) (hu : u ∈ A) :
    u.length % 2 = 0 ∧ ∀ {r v}, Lift r false u v → ¬ Bad banned v → Seen B v := by
  have hc := List.all_eq_true.mp h u hu
  have ha := (Bool.and_eq_true _ _).mp hc
  refine ⟨by simpa using ha.1,?_⟩
  intro r v hl hv
  have ht := verify_sound hl ha.2
  rcases Bool.or_eq_true_iff.mp ht with h₀|h₀
  · exact (hv (marked_sound h₀)).elim
  · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h₀
    exact ⟨w,hw,List.isPrefixOf_iff_prefix.mp he⟩

def p0 : List Bits :=
  [[false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true],
   [true,false,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false]]

def p1 : List Bits :=
  [[true,false,true,true,false,true,true,false],
   [false,true,true,false,true,true,false,true]]

def p2 : List Bits :=
  [[false,true,false,false,false,true,false,false,true,false,false,false,true,false,false,true],
   [false,true,false,false,false,true,false,false,true,false],
   [true,false,false,true,false,false,false,true,false,false,true,false,false,false,true,false],
   [false,true,false,false,true,false,false,false,true,false]]

def p3 : List Bits :=
  [[true,false,true,true,false,true]]

def p4 : List Bits :=
  [[false,true,false,false,true,false],
   [false,true,false,false,false,true],
   [false,true,false,false,false,false]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem links : directs p0 p1 = true ∧ directs p1 p2 = true ∧
    directs p2 p3 = true ∧ directs p3 p4 = true := by decide +kernel

def lengths (A : List Bits) (k : Nat) := A.all fun v => decide (k ≤ v.length)

theorem Seen.bound {A : List Bits} {v : Bits} {k : Nat} (h : Seen A v)
    (ha : lengths A k = true) : k ≤ v.length := by
  obtain ⟨u,hu,hp⟩ := h
  exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ha u hu)) hp.length_le

theorem prices : lengths p1 8 = true ∧ lengths p2 10 = true ∧
    lengths p3 6 = true ∧ lengths p4 6 = true := by decide +kernel

end LangtonsAnt.Loom
