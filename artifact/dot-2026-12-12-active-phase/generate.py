"""Reproduce only the 49 source overlays used by the Phase49Blank closure."""
from pathlib import Path
import re,sys
if sys.flags.optimize: raise RuntimeError('run without Python -O')
src=Path(sys.argv[1])
dst=Path(sys.argv[2])
shift=(Path(__file__).parent/'ShiftProof.inc').read_text().strip()
# Recovery overlays replace only the resource-heavy Boolean proof bodies.
# All theorem statements, definitions and downstream mathematical arguments stay unchanged.
def recovery_text(module):
 raw=(src/(module+'.lean')).read_text()
 text='import RecoveryPackedProof\n'+raw
 if module=='HardPhaseRecovery':
  text=text.replace('theorem checkShiftedRecovery_sound',shift+'\n\ntheorem checkShiftedRecovery_sound')
 deps=[]
 def repl(m):
  header=m.group(1); statement=m.group(2); name=m.group(3); kind=m.group(4); pars=m.group(5)
  if kind=='checkRotatedRecovery':
   tup=re.fullmatch(r'(\([^()]+\)|\d+)\s+(\d+) \.(east|west) (\([^()]+\))',pars)
   assert tup,(name,pars)
   f,d,r,o=tup.groups()
   # Each expensive branch is separately compiled once; the original theorem
   # keeps its exact type and assembles the two bounds and the finite tail.
   for part,args in (('front',f'{f} {d}'),('side',f'{f} {d} .{r} {o}')):
    piece='RecoveryPiece'+''.join(w.title() for w in name.split('_'))+part.title()
    decl=(f'theorem {name}_{part} : RecoveryMask.{part} {args} = true := by\n'
          f'  decide +kernel\n')
    put(piece,'import RecoveryPackedProof\n\nnamespace LangtonsAnt.RecoveryChecks\n\n'+
        header+decl+'\nend LangtonsAnt.RecoveryChecks\n')
    deps.append(piece)
   return (header+statement+f'\n  apply RecoveryMask.splitRot RecoveryChecks.{name}_front'
           f' RecoveryChecks.{name}_side\n  decide +kernel')
  lemma='compactShift_sound' if kind=='checkShiftedRecovery' else 'compact_sound'
  if module=='FreshPhaseRecovery':
   piece='RecoveryPiece'+''.join(w.title() for w in name.split('_'))
   decl=f'theorem {name} : RecoveryMask.compact {pars} = true := by\n  decide +kernel\n'
   put(piece,'import RecoveryPackedProof\n\nnamespace LangtonsAnt.RecoveryChecks\n\n'+
       header+decl+'\nend LangtonsAnt.RecoveryChecks\n')
   deps.append(piece)
   return header+statement+'\n  exact RecoveryMask.compact_sound RecoveryChecks.'+name
  return header+statement+'\n  apply RecoveryMask.'+lemma+'\n  decide +kernel'
 rg=r'(set_option maxRecDepth \d+ in\nset_option maxHeartbeats \d+ in\n)(theorem (\w+_check) :\s+(check(?:Rotated|Shifted)?Recovery) (.+?) = true := by)\n  decide \+kernel'
 text,count=re.subn(rg,repl,text)
 assert count==dict(MaturePhaseRecovery=4,FreshPhaseRecovery=14,HardPhaseRecovery=2)[module],(module,count)
 for stmt in re.finditer(r'theorem \w+_check :\s+check(?:Rotated|Shifted)?Recovery .+? = true := by',raw):
  assert text.count(stmt.group(0))==1,stmt.group(0)
 return ''.join('import '+n+'\n' for n in deps)+text

def put(mod,body):
 path=dst/(mod.replace('.','/')+'.lean')
 path.parent.mkdir(exist_ok=True,parents=True)
 path.write_text(body.rstrip()+'\n')

assert not dst.resolve().is_relative_to(src.resolve()), 'Use a private build directory, not the release tree'
put('RecoveryPackedProof',(Path(__file__).parent/'RecoveryPackedProof.inc').read_text())
for module in ('MaturePhaseRecovery','FreshPhaseRecovery','HardPhaseRecovery'):
 put(module,recovery_text(module))
# Guarded replay of the phase-49 prefix. Each state literal comes from the
# release's own Phase49K2 segment, and every link is kernel checked again.
def install_trail():
 base=Path(__file__).parent
 put('TrailPrefixAudit',(base/'TrailPrefixAudit.inc').read_text())
 prior='TrailPrefixAudit'
 for i in range(1,14):
  text=(src/f'Phase49K2_{i}.lean').read_text()
  lit=re.search(r'^def k2State\d+ : PackedState := .+$',text,re.M).group()
  lit=lit.replace('def k2State','def point')
  prev='initial' if i==1 else f'point{i-1}'
  part=(f'import {prior}\n\nnamespace LangtonsAnt.RecoveryMask.Trail\n\n{lit}\n\n'
        f'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n'
        f'theorem part{i} : check permit (fun p => same p point{i}) 4000 {prev} = true := by\n'
        '  decide +kernel\n\nend LangtonsAnt.RecoveryMask.Trail\n')
  prior=f'TrailPiece{i}'
  put(prior,part)
 proof='remain'
 for i in range(13,0,-1):
  proof=f'joinAt {52421-4000*(i-1)} part{i} ({proof}) (by decide)'
 put('TrailPieceFull',f'''import {prior}

namespace LangtonsAnt.RecoveryMask.Trail

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem remain : check permit target 421 point13 = true := by
  decide +kernel

theorem whole : check permit target 52421 initial = true :=
  {proof}

end LangtonsAnt.RecoveryMask.Trail
''')
 text='import TrailPieceFull\n'+(src/'TrailRetrace.lean').read_text()
 marker='set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem trail_input_inBox_check'
 assert text.count(marker)==1
 text=text.replace(marker,(base/'TrailLink.inc').read_text().strip()+'\n\n'+marker)
 for target,repl in (('trail_input_inBox_check','  exact RecoveryMask.Trail.input_replay.1'),
                     ('trail_prefix_check','  '+(base/'TrailPrefix.inc').read_text().strip())):
  i=text.index('theorem '+target+' :')
  j=text.index('  decide +kernel',i)
  text=text[:j]+repl+text[j+len('  decide +kernel'):]
 put('TrailRetrace',text)
 for mod,edit in [('Phase49K2_1','  rw [RecoveryMask.Trail.input_replay.2]\n  decide +kernel'),
                  ('Phase49K2','  apply RecoveryMask.Trail.to_prefix\n  decide +kernel')]:
  text=(src/(mod+'.lean')).read_text()
  assert '  decide +kernel' in text
  put(mod,text.replace('  decide +kernel',edit,1))

install_trail()

print('Constructed',len(list(dst.rglob('*.lean'))),'resource-bounded replay sources')
