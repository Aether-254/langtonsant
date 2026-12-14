import FoldOnset

/-!
# Extracting a primitive forecast in bounded passes

Only the current pair of lists, clocks and preparation scratch are
needed. The scans are tail-recursive; no table of historical vertices
or precomputed signature catalogue is consulted. An inconclusive or
failed race produces no forecast, distinguished by `chase`.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def trace (B : Nat) : Nat → ColumnCursor → ColumnCursor
  | 0,s => s
  | n+1,s =>
    let a := observe B s.mark
    trace B n ⟨a.mark,s.height+a.height,s.time+a.time,s.valid && a.valid⟩

def travel (B : Nat) (l : List Int) (n : Nat) := trace B n ⟨l,0,0,true⟩

structure Plan where
  entry : Nat
  mark : List Int
  altitude : Int
  offset : Nat
  drift : Point
  period : Nat
  deriving DecidableEq, Repr

def decode (B : Nat) (l : List Int) (k : Nat) : Plan :=
  let i := lead B l k
  let a := travel B l i
  let p := lap B a.mark k
  let b := travel B a.mark p
  ⟨i,a.mark,a.height,a.time,(p,b.height),b.time⟩

def forecast (B : Nat) (l : List Int) (cap : Nat) : Option Plan :=
  match chase B l cap with
  | .met k => some (decode B l k)
  | _ => none

structure Verified (B : Nat) (l : List Int) (cap : Nat) (z : Plan) : Prop where
  works : Productive B l
  first : ∀ j, z.entry≤j ↔ ∃ v P, test v P (climb B l j)=true
  entryBound : z.entry≤cap
  mark : z.mark=climb B l z.entry
  altitude : z.altitude=winding B l z.entry
  offset : z.offset=elapsed B l z.entry
  periodBound : z.drift.1.toNat≤cap
  accepted : test z.drift z.period z.mark=true
  least : NoShorter (seed z.period z.mark) z.period
  cutoff : horizon z.drift z.period z.mark≤B

variable {B c k : Nat} {l : List Int} {z : Plan}

theorem trace_eq (B : Nat) (l : List Int) (i n : Nat) :
    trace B n (track B l i)=track B l (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [trace,observe_eq,show i+(n+1)=i+1+n by omega]
    exact ih (i+1)

theorem travel_eq (B : Nat) (l : List Int) (n : Nat) :
    travel B l n=track B l n := by
  have hh := trace_eq B l 0 n
  rw [Nat.zero_add] at hh
  exact hh

theorem decode_verified (h : chase B l c=.met k) :
    Verified B l c (decode B l k) := by
  let i := lead B l k
  let m := climb B l i
  let p := lap B m k
  have hi := (lead_spec (chase_met h).2.2.2.1).1
  have hk := (chase_met h).2.2.1
  obtain ⟨_,hp,hg⟩ := lap_exact h
  obtain ⟨ht,hm,hb,_⟩ := lookup_sound hg
  have he : decode B l k=
      ⟨i,m,winding B l i,elapsed B l i,(p,winding B m p),elapsed B m p⟩ := by
    rw [decode,travel_eq]
    obtain ⟨ha,hy,hu,_⟩ := track_spec B l i
    change (track B l (lead B l k)).mark=m at ha
    rw [ha,travel_eq]
    obtain ⟨_,hd,he,_⟩ := track_spec B m p
    rw [hy,hu,hd,he]
  rw [he]
  refine ⟨(chase_met h).1,lead_exact h,Nat.le_trans hi hk,rfl,rfl,rfl,?_,ht,hm,hb⟩
  simp only [Int.toNat_natCast]
  exact Nat.le_trans hp hk

theorem forecast_sound (h : forecast B l c=some z) : Verified B l c z := by
  rw [forecast] at h
  cases he : chase B l c <;> rw [he] at h
  · contradiction
  · contradiction
  cases h
  exact decode_verified he

theorem forecast_iff (hc : deadline B≤c) :
    (∃ z, forecast B l c=some z) ↔ Productive B l := by
  refine ⟨fun ⟨_,h⟩ => (forecast_sound h).works,?_⟩
  intro h
  obtain ⟨k,hk⟩ := (chase_met_iff hc).mpr h
  exact ⟨_,by rw [forecast,hk]⟩

#print axioms trace_eq
#print axioms decode_verified
#print axioms forecast_sound
#print axioms forecast_iff

end LangtonsAnt.FreshPieces.Fold.Code
