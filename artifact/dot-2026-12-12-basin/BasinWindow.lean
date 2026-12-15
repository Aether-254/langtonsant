import BasinTable

/-!
# The two exact entrance residue tables

The lower endpoint Y of the five-height interval is arbitrary. The
residue in the table is (global axis parity − X − Y − 1) mod 2.
A successful check proves closure, not reachability of every listed mask.
-/
namespace LangtonsAnt.Basin

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def bank0 : List Nat := [
  0x0,
  0x1008000000,
  0x40200000000000,
  0x403008000000,
  0x40201008000000,
  0x40603008000000,
  0x40000008000000,
  0x40402008000000,
  0x1016080200c0000,
  0x1016090280c0000,
  0x101609020080000,
  0x1014080280c0000,
  0x101408020080000,
  0x1416080280c0000,
  0x101409028080000,
  0x141608020080000,
  0x141609028080000,
  0x141408028080000,
  0x1812120882605140e0240c,
  0x1812120882404140e0240c,
  0x1812120802205140e0240c,
  0x1812120882405148e0240c,
  0x18121208c2604140e0240c,
  0x1812120802004140e0240c,
  0x1812120842406148e0240c,
  0x18121208c2605148e0240c,
  0x1812120802005148e0240c,
  0x1812120842204140e0240c,
  0x18121208c2404148e0240c,
  0x1812120802407148e0240c,
  0x1812120842205148e0240c,
  0x1812120842607148e0240c,
  0x1812120842004148e0240c,
  0x1812120903609148ec240c,
  0x1812120903609140e8240c,
  0x1812120903408148ec240c,
  0x1812120903408140e8240c,
  0x1812120943608148ec240c,
  0x1812120903409148e8240c,
  0x1812120943608140e8240c,
  0x1812120943609148e8240c,
  0x1812120943408148e8240c]
theorem checked0 : Valid bank0 0 = true := by decide +kernel

def bank1 : List Nat := [
  0x0,
  0x8040000,
  0x201000000000,
  0x2018040000,
  0x201008040000,
  0x80601000000000,
  0x80a04010040000,
  0x203018040000,
  0x200000040000,
  0x80601008040000,
  0x202010040000,
  0x80603018040000,
  0x80600000040000,
  0x80602010040000]
theorem checked1 : Valid bank1 1 = true := by decide +kernel


theorem escapes_five {s : State} {N : Nat} {X Y : Int} (hs : s.pos.1<X)
    (hc : Clear s X) (he : X+9≤(run s N).pos.1) : ¬Inside s N X Y := by
  intro hi
  rcases show (axisParity s-X-Y-1)%2=0 ∨ (axisParity s-X-Y-1)%2=1 by omega with h|h
  · exact narrow (bank:=bank0) hs hc he hi (by rw [h]; exact checked0)
  · exact narrow (bank:=bank1) hs hc he hi (by rw [h]; exact checked1)

end LangtonsAnt.Basin
