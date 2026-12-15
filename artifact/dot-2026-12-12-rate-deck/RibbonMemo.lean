import RibbonSplice

/-!
# Generic scaffolding for the finite roster certificate

The hash index is only a witness oracle. Its answer is used solely
via Deck.accepts, hence equality of the addressed colors is rechecked
by the kernel. Any three mixing coefficients and any two tables would
be sound, including ones obtained by an untrusted search.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def pick (bits mask : Nat) (source : Nat → Nat) (i : Nat) : Nat :=
  Nat.land mask (Nat.shiftRight (source (Nat.div i 1024)) (Nat.mul bits (Nat.mod i 1024)))

def table (a b c buckets slots : Nat) (salt slot : Nat → Nat) (e x y : Nat) : Nat :=
  let h := Nat.mod (Nat.add (Nat.mul a x) (Nat.add (Nat.mul b y) (Nat.mul c e))) 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45
  let d := pick 16 65535 salt (Nat.mod h buckets)
  pick 32 4294967295 slot (Nat.mod (Nat.add (Nat.div h buckets) d) slots)

structure Leg where
  d : Deck
  z : Bool
  pos : Bool
  W : Nat
  H : Nat
  sink : Sink

namespace Leg

def group (t : Leg) (g : Nat) := t.d.batch t.z t.pos g

def finish (t : Leg) (g : Nat) : Finish :=
  produce (t.group g) t.W t.H t.d.fuel t.sink

def pass (t : Leg) (g : Nat) : Prop :=
  plate (t.group g) (t.finish g) (t.d.get g).D (t.d.get g).active=true

def Region (t : Leg) (a b : Nat) : Prop :=
  ∀ g, a≤g → g<b → t.pass g

variable {t : Leg} {a b c : Nat}

theorem single (h : t.pass a) : t.Region a (a+1) := by
  intro g hg hu;rw [show g=a by omega];exact h

theorem join (l : t.Region a b) (r : t.Region b c) : t.Region a c := by
  intro g hg hu
  by_cases he : g<b
  · exact l g hg he
  exact r g (by omega) hu

theorem close (h : t.Region 0 t.d.count)
    (hw : 2≤t.d.W ∧ t.d.W%2=0 ∧ t.d.H%2=0 ∧ t.W≤t.d.H+2 ∧ t.H≤t.d.W) :
    t.d.Cleared t.z t.pos t.W t.H t.sink :=
  ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2.1,hw.2.2.2.2,fun g hg => h g (Nat.zero_le _) hg⟩

theorem resume {js : List Job} (h : Saved (t.group a) (t.finish a) (rest (t.group a)) js)
    (h₀ : kickoff (t.group a) (t.finish a) js (t.d.get a).D (t.d.get a).active false=true)
    (h₁ : (!(t.group a).a ||
      kickoff (t.group a) (t.finish a) js (t.d.get a).D (t.d.get a).active true)=true) :
    t.pass a :=
  begin h h₀ h₁

end Leg
end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Leg.join
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Leg.close
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Leg.resume
