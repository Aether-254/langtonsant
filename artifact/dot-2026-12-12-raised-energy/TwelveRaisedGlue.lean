import TwelveRaisedCheck

/-!
# Reusing an existing energy table without rechecking its rows

Pack a small prefix in front of the base table. A base hint is shifted by
the same row offset without changing its four-bit projection code. Only
the prefix is checked by the new kernel scans.
-/
namespace LangtonsAnt.Twelve.Energy.Raised

def appendRows (m : Nat) (front base : Nat → Item) (i : Nat) : Item :=
  if i < m then front i else base (i-m)

def appendHints (m : Nat) (front base : Hints) (i : Nat) (e : Int) : Nat :=
  if i < m then front i e else base (i-m) e + 16*m

def unpack (w d : Nat) (table : Nat → Block) (dict : Nat → Slot) (i : Nat) : Item :=
  let b := table (i/w)
  let j := i%w
  let rd := fun a : Nat => (dict (a/d)).get (a%d)
  ⟨b.z.get j,b.q.get j,rd (b.low.get j),rd (b.mid.get j),rd (b.top.get j),
    ⟨rd (b.w.get j),rd (b.e2.get j),rd (b.e4.get j),rd (b.e6.get j),
    rd (b.e8.get j),rd (b.e10.get j),rd (b.e12.get j)⟩⟩

theorem extend {m n k extras : Nat} {front base : Nat → Item} {ft bt : Hints}
    (hm : extras ≤ m) (hb : Rated n k base bt)
    (hf : Span (newCheck k (m+n) extras (appendRows m front base) (appendHints m ft bt)) 0 m) :
    Padded (m+n) k extras (appendRows m front base) (appendHints m ft bt) := by
  constructor
  · intro i hlo hi
    by_cases hp : i<m
    · exact (Bool.and_eq_true_iff.mp (hf i hlo hp)).1
    obtain ⟨⟨ha,hl⟩,hr⟩ := hb.row (i:=i-m) (by omega)
    simp only [rowCheck,appendRows,appendHints,ite_eq_right hp,Bool.and_eq_true,
      decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨ha,hl⟩,?_⟩
    intro e he
    obtain ⟨hs,hc⟩ := hr e he
    have he' : (bt (i-m) e +16*m)/16=bt (i-m) e/16+m := by omega
    have he'' : (bt (i-m) e +16*m)%16=bt (i-m) e%16 := by omega
    rw [he',he'',ite_eq_right (by omega : ¬bt (i-m) e /16 + m < m),Nat.add_sub_cancel]
    exact ⟨by omega,hc⟩
  · intro i hi e he hz
    have h := (Bool.and_eq_true_iff.mp (hf i (Nat.zero_le _) (by omega))).2
    rw [ite_eq_left hi] at h
    have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
    simpa [hz] using ht
  · intro i hi a c ha hbit hg ht
    have h := (Bool.and_eq_true_iff.mp (hf i (Nat.zero_le _) (by omega))).2
    rw [ite_eq_left hi] at h
    exact top_sound (Bool.and_eq_true_iff.mp h).1 ha hbit hg ht

#print axioms extend
end LangtonsAnt.Twelve.Energy.Raised
