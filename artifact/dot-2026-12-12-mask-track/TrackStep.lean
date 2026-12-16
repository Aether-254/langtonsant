import TrackCheck

/-!
# Every true rail follows the raw successor at all sampled launches
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

open Span Corner.Tip

variable {s t : State} {p a : Nat}

theorem code_panel (s : State) (p a : Nat) :
    code p a s=pack id (panel s (window p a)) :=
  (Punch.Bright.pack_map _ _).symm

theorem code_bits (s : State) (p a : Nat) :
    Code.bits (window p a) (code p a s)=tape (window p a) s := by
  rw [code_panel,Punch.tape_panel]
  have hh := Punch.bits_pack (panel s (window p a))
  rwa [panel_size] at hh

theorem same_code (he : ∀ n, readColor s n=readColor t n) (p a : Nat) :
    code p a s=code p a t := by
  rw [code,code,funext he]

theorem project (h : Rail s p a) : Copy s (node p a (code p a s)) := by
  have hc (n : Nat) (hn : window p a≤n) : s.board (run s n).pos=false :=
    (h.posts 0).fresh 0 (Nat.le_refl _) _ (h.guard hn)
  have hd : (translate (origin s) s).dir=.east := (h.posts 0).face 0 (Nat.le_refl _)
  have he : tape (window p a) (translate (origin s) s)=tape (window p a) s := by
    rw [Punch.tape_panel,Punch.tape_panel,panel,panel]
    exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)
  have hf : seed p a (code p a s)=trim (translate (origin s) s) (window p a) := by
    unfold seed trim
    rw [code_bits,he,hd,centered]
  rw [node,hf]
  exact trim_copy hc

theorem valid (h : Rail s p a) : canonical p a (code p a s) :=
  (same_code (project h).color p a).symm

theorem rail_hop (h : Rail s p a) :
    hop p a (code p a s)=some (code p a (run s (2*p))) := by
  have hs : Rail (run s (2*p)) p a := by
    have := h.after 1
    rwa [show tick p 1=2*p from Nat.mul_one _] at this
  refine hop_iff.mpr ⟨valid h,of_rail (keep_rail (project h) h),?_,valid hs⟩
  apply same_code
  intro n
  rw [read_at,read_at,(project h).color]

def Path (next : Nat → Option Nat) (x : Nat → Nat) :=
  ∀ i, next (x i)=some (x (i+1))

def codes (p a : Nat) (s : State) (i : Nat) := code p a (run s (tick p i))

theorem follows (h : Rail s p a) : Path (hop p a) (codes p a s) := by
  intro i
  rw [codes,codes,tick_succ,run_add,rail_hop (h.after i)]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.code_panel
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.code_bits
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.same_code
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.project
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.valid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.rail_hop
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.follows
