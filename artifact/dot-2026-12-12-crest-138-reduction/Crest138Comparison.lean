import Crest138Strip
import Crest138Limits

/-! The full and compressed clocks induce the same ranked port lengths.
The upper-wall certificate only uses those lengths and two charges. -/
namespace LangtonsAnt.RankPorts.Triad.Whole138

theorem port_len_eq (w : Whole138) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (near arrival s : Bool) (d : Nat) (r : Rail) :
    (ports near (w.strip s d) arrival r).length =
      (ports near (v.strip s d) arrival r).length := by
  simp only [ports,port,Whole138.strip,Vault.Word.strip,Whole138.row,Vault.Word.row,
    List.length_map,List.filter_map,
    Whole138.ids,Vault.Word.ids,Whole138.layerAt,Vault.Word.layerAt,hp,hw,ha]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  change ((if arrival then alpha w.read i == s else beta w.read i == s) == near) =
    ((if arrival then alpha v.read i == s else beta v.read i == s) == near)
  rw [hw]

theorem front_shape_eq (w : Whole138) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (s : Bool) (d : Nat) : shape (w.front s d)=shape (v.front s d) := by
  simp only [shape,Whole138.front,Vault.Word.front,w.port_len_eq v hp hw ha]

theorem cross_eq_vault (w : Whole138) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (s : Bool) (d : Nat) : w.cross s d=v.cross s d := by
  simp only [Whole138.cross,Vault.Word.cross,flow,w.port_len_eq v hp hw ha]

#print axioms front_shape_eq
#print axioms cross_eq_vault
end LangtonsAnt.RankPorts.Triad.Whole138

namespace LangtonsAnt.RankPorts.Vault.Short138

def topFloor (n : Nat) : Nat := if n≤7 then Triad.lower n else upperFloor n

theorem all_top_mass (w : Word) {n : Nat} (hw : n≤w.span) :
    topFloor n≤w.mass true n := by
  by_cases hn : n≤7
  · simp only [topFloor,hn,↓reduceIte]
    cases n
    · exact Nat.zero_le _
    case succ n =>
      have hW : ((n+1 : Nat) : Int)≤layerWidth w.P w.read := by
        have hs := w.span_cast
        unfold layerWidth
        omega
      have h := top_charge w.ok w.drift (n:=n+1) (by omega) (by omega) hW
      rwa [← w.mass_charge] at h
  · simp only [topFloor,hn,↓reduceIte]
    exact upper_mass w (by omega) hw

def limit14 (d : Nat) : Nat := 69 - topFloor (14-d)

theorem lower_limit14 (w : Word) (hp : w.P=138) (hw : w.span=14)
    {d : Nat} (hd : d≤14) : w.mass false d≤limit14 d := by
  have hm := w.split_mass false (d:=d) (n:=14-d) (by omega)
  simp only [Bool.not_false,hp] at hm
  have hU := all_top_mass w (n:=14-d) (by omega)
  unfold limit14
  omega

#print axioms all_top_mass
#print axioms lower_limit14
end LangtonsAnt.RankPorts.Vault.Short138
