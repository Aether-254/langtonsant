// Backward search for concave corners that repeat after m = 1 or 2 laps (exact states, no hash merging).
// Frame as in ../families/cfold.rs: wall before the corner runs in direction -x (outside +y), wall after it in direction +y
// (outside +x). After m laps the board is the same board shifted by sigma = (2m, 2m):  A0(z) = A_m(z + sigma), white outside.
// f = y - x is unchanged by sigma. A diagonal f is finished for lap l once that lap's furthest diagonal is more than B_l ahead.
// Lap 2 follows lap 1 through finished diagonals only. Unknown squares are guessed when first read; the equation is checked
// as soon as a diagonal is finished for the last lap.
// Windows: backtrack B1, B2 of the two laps; H1 = extent of lap 1 on any diagonal; U = extent of all laps together.
// With W1 (and W2) set to the lap words of a known corner, the program first checks that corner, then looks for all words that
// leave it once and reach it or a clean wall again. cap = 0: only the check.
// Compile: rustc --edition 2021 -O -C target-cpu=native cfold2.rs   (peak memory about 11 bytes per state, scratch file 40-100 bytes per state)
// Usage: [STORE=scratchfile] cfold2 m B1 B2 H1 U cap [words shown [free reads up to which all words are listed and counted]]
use std::{collections::{HashMap,VecDeque},env,fs::{File,OpenOptions},io::{BufReader,BufWriter,Read,Write},os::unix::fs::FileExt};
const VS:&[u8]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0]; const N:usize=64;
#[derive(Clone,Copy,Default,Debug)] struct Col{base:i32,kn:u16,a0:u16,cur:u16}
#[derive(Clone,Copy,Default,Debug)] struct Ant{x:i32,y:i32,h:u8,fm:i32}
#[derive(Clone)] struct St{c:[Col;N],a:[Ant;2]}
#[derive(Clone,Copy)] struct P{m:usize,b:[i32;2],h1:i32,u:i32,chk:i32}
#[derive(PartialEq,Debug)] enum Ev{Ok(u8,usize),Need(usize),DieB,DieH,DieC}
fn ix(f:i32)->usize{(f as usize)&(N-1)}
fn fin(c:&Col,d:u32)->bool{ let mut w=[0u16;4]; let mut i=16; while i>0{i-=1; let k=(i as u32%d) as usize; if c.kn>>i&1==1{ if c.a0>>i&1!=w[k]{return false} w[k]=c.cur>>i&1 }} true }
// after lap 1: a black square with no visited square further out on its sigma-line needs a later visit further out, inside U
fn half(c:&Col,u:i32)->bool{ let lo=c.kn.trailing_zeros() as i32; let mut done=0u8; let mut i=16i32; while i>0{i-=1; if c.kn>>i&1==1&&done>>(i%4)&1==0{ done|=1<<(i%4); if c.a0>>i&1==1&&i+4-lo>=u{return false} }} true }
impl St{
 fn next(&self,p:&P)->usize{ if p.m==2{let a=&self.a[1]; if a.y-a.x<self.a[0].fm-p.b[0]{return 1}} 0 }
 fn step(&mut self,p:&P,g:Option<bool>)->Ev{ let l=self.next(p); let last=p.m-1; let Ant{x,y,h,fm}=self.a[l]; let f=y-x; if f<fm-p.b[l]{return Ev::DieB}
  if f>fm{ let o=fm-p.b[l]; if o>p.chk{ if l==last{if !fin(&self.c[ix(o)],2*p.m as u32){return Ev::DieC}} else if !half(&self.c[ix(o)],p.u){return Ev::DieC} }
   // a new diagonal is unread; the frontier moves only together with the guess, so that next() gives the same ant again
   if l==0&&g.is_none(){return Ev::Need(0)}
   self.a[l].fm=f; if l==0{self.c[ix(f)]=Col{base:y,kn:0,a0:0,cur:0}} }
  let c=&mut self.c[ix(f)]; if c.kn==0{c.base=y} let lim=if l==0{p.h1}else{p.u};
  let mut i=y-c.base; if i<0{ let top=15-c.kn.leading_zeros() as i32; if top-i>=lim{return Ev::DieH} let s=(-i) as u32; c.kn<<=s;c.a0<<=s;c.cur<<=s;c.base=y;i=0 } else if i>=lim{return Ev::DieH}
  let r=1u16<<i; if c.kn&r==0{ match g{None=>return Ev::Need(l),Some(w)=>{c.kn|=r;if w{c.a0|=r;c.cur|=r}}} }
  let v=c.cur&r!=0; c.cur^=r; let h=(h+if v{3}else{1})&3; let a=&mut self.a[l]; a.h=h; a.x+=DX[h as usize]; a.y+=DY[h as usize]; Ev::Ok(v as u8,l) }
 // complete description of a state up to translation; only called when the next read is undetermined
 fn pack(&self,p:&P,v:&mut Vec<u8>){ v.clear(); let last=p.m-1; let lo=self.a[last].fm-p.b[last]; let hi=self.a[0].fm; let(x0,y0)=(self.a[0].x,self.a[0].y); let q=|z:i32|{assert!(z>=-128&&z<128);z as i8 as u8};
  v.push(q(hi-lo)); v.push(q(hi-(y0-x0))); v.push(self.a[0].h|self.a[last].h<<2);
  if p.m==2{let a=self.a[1]; v.push(q(a.x-x0));v.push(q(a.y-y0));v.push(q(hi-a.fm))}
  for f in lo..=hi{let c=&self.c[ix(f)]; v.push(if c.kn==0{0}else{q(c.base-y0)}); for z in [c.kn,c.a0,c.cur]{if p.u<=8{v.push(z as u8)}else{v.extend(z.to_le_bytes())}}} }
 fn unpack(p:&P,v:&[u8])->St{ let g=|i:usize|v[i] as i8 as i32; let hi=5000; let(x0,y0)=(g(1)-hi,0); let mut s=St{c:[Col::default();N],a:[Ant{x:x0,y:y0,h:v[2]&3,fm:hi};2]}; let mut i=3;
  if p.m==2{s.a[1]=Ant{x:x0+g(3),y:y0+g(4),h:v[2]>>2,fm:hi-g(5)};i=6}
  for f in hi-g(0)..=hi{let e=if p.u<=8{1}else{2}; let w=|k:usize|{let j=i+1+k*e; if e==1{v[j] as u16}else{u16::from_le_bytes([v[j],v[j+1]])}}; s.c[ix(f)]=Col{base:y0+g(i),kn:w(0),a0:w(1),cur:w(2)};i+=1+3*e} s} }
// Visited states: full records of fixed length in a scratch file, found through (32-bit tag, index) entries in memory.
// A tag match is always confirmed by comparing the full record, so states are never merged by hash.
struct Store{f:File,rl:usize,n:usize,buf:Vec<u8>,done:usize,tab:Vec<(u32,u32)>,tmp:Vec<u8>}
impl Store{ fn new(path:&str,rl:usize,cap:usize)->Store{Store{f:OpenOptions::new().read(true).write(true).create(true).truncate(true).open(path).unwrap(),rl,n:0,buf:vec![],done:0,tab:vec![(0,u32::MAX);cap+cap/3],tmp:vec![0;rl]}}
 fn get(&self,i:usize,out:&mut [u8]){ if i>=self.done{let k=(i-self.done)*self.rl; out.copy_from_slice(&self.buf[k..k+self.rl])}else{self.f.read_exact_at(out,(i*self.rl) as u64).unwrap()} }
 fn add(&mut self,k:&mut Vec<u8>)->(u32,bool){ assert!(k.len()<=self.rl); k.resize(self.rl,0); let mut h:u64=0x9E3779B97F4A7C15; for b in k.chunks(8){let mut z=[0u8;8];z[..b.len()].copy_from_slice(b); h=(h^u64::from_le_bytes(z)).wrapping_mul(0xff51afd7ed558ccd);h^=h>>32;h=h.wrapping_mul(0xc4ceb9fe1a85ec53);h^=h>>29;}
  let m=self.tab.len(); let mut i=((h as u128*m as u128)>>64) as usize; let tag=h as u32; let mut tmp=std::mem::take(&mut self.tmp);
  let r=loop{ let t=self.tab[i]; if t.1==u32::MAX{let n=self.n as u32; self.tab[i]=(tag,n); self.buf.extend_from_slice(k); self.n+=1; if self.buf.len()>=1<<24{self.f.write_all_at(&self.buf,(self.done*self.rl) as u64).unwrap(); self.done=self.n; self.buf.clear()} break(n,true)} if t.0==tag{self.get(t.1 as usize,&mut tmp); if tmp==*k{break(t.1,false)}} i=if i+1==m{0}else{i+1} }; self.tmp=tmp; r } }
fn strip(w:&str)->String{let v=std::str::from_utf8(VS).unwrap(); let mut s=w; while s.starts_with(v){s=&s[32..]} while s.ends_with(v){s=&s[..s.len()-32]} s.to_string()}
fn family(w:&str)->bool{ let (q,c)=("LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR","LLLLRRRRLRLLLLRLRRRRLLLLRLR"); let f=|mut s:&str|{while let Some(t)=s.strip_prefix(q){s=t} s==c}; f(w)||w.strip_prefix(std::str::from_utf8(&VS[..22]).unwrap()).map_or(false,f) }
fn main(){ let a:Vec<i64>=env::args().skip(1).map(|x|x.parse().unwrap()).collect(); let m=a[0] as usize; let cap=a[5] as usize; assert!(m==1||m==2); assert!(a[4]<=16&&a[3]<=a[4]&&a[1]+a[2]<40);
 let base=1000; let p=P{m,b:[a[1] as i32,a[2] as i32],h1:a[3] as i32,u:a[4] as i32,chk:base+150}; let vv=|i:usize|VS[i%32]==b'L';
 let mut goal:HashMap<Vec<u8>,(u8,[usize;2])>=HashMap::new(); let mut roots:Vec<(St,[usize;2],usize)>=vec![]; let mut key=vec![];
 for o in 0..2u8{ let k=12; let mut s=St{c:[Col::default();N],a:[Ant::default();2]};
  for l in 0..2{let l4=4*k*l as i32; let l2=2*l as i32; let(x,y)=if o==0{(-base+l2-l4,l2)}else{(-base+l2,l2+l4)}; s.a[l]=Ant{x,y,h:o,fm:y-x-1}}
  let mut ph=[0usize;2]; let mut t=0; let s0=32*m*60; while t<s0+32*m{ let l=s.next(&p);
   if l==1&&ph[1]<64{let q=s.a[1]; let c=&mut s.c[ix(q.y-q.x)]; let i=q.y-c.base; if i>=0&&i<p.u{let r=1u16<<i; c.kn|=r; if vv(ph[1]){c.cur|=r}else{c.cur&=!r}}} // start edge only
   let mut e=s.step(&p,None); if let Ev::Need(l)=e{ if t>=s0{ s.pack(&p,&mut key); goal.insert(key.clone(),(o,[ph[0]%32,ph[1]%32])); if o==0{roots.push((s.clone(),[ph[0]%32,ph[1]%32],l))} } e=s.step(&p,Some(vv(ph[l]))) }
   match e{Ev::Ok(r,l)=>{assert!(r==vv(ph[l]) as u8,"V mismatch o={} t={} l={} ph={:?}",o,t,l,ph); ph[l]+=1},e=>{println!("V does not fit: o={} {:?} t={} ph={:?}",o,e,t,ph);return}} t+=1 } }
 println!("m={} B1={} B2={} H1={} U={}: clean walls ok, free reads per period {}",m,p.b[0],p.b[1],p.h1,p.u,roots.len());
 // optional known corner (env W1, W2 = words of the two laps): follow it, then search only for words that leave it
 let mut full=[String::new(),String::new()]; let mut path:Vec<(Vec<u8>,(u8,[usize;2]))>=vec![];
 if let Ok(w1)=env::var("W1"){ let w2=env::var("W2").unwrap_or(w1.clone()); let vs=std::str::from_utf8(VS).unwrap(); let k=12usize; full=[vs.repeat(60)+&w1+&vs.repeat(60),vs.repeat(60-k)+&w2+&vs.repeat(60)]; let fb=[full[0].as_bytes(),full[1].as_bytes()];
  let mut s=St{c:[Col::default();N],a:[Ant::default();2]}; for l in 0..2{let(x,y)=(-base+2*l as i32-4*k as i32*l as i32,2*l as i32); s.a[l]=Ant{x,y,h:0,fm:y-x-1}} let mut ph=[0usize;2]; let mut on=false; let mut rts=vec![];
  loop{ let l=s.next(&p); if l==1&&ph[1]<64{let q=s.a[1]; let c=&mut s.c[ix(q.y-q.x)]; let i=q.y-c.base; if i>=0&&i<p.u{let r=1u16<<i; c.kn|=r; if fb[1][ph[1]]==b'L'{c.cur|=r}else{c.cur&=!r}}}
   let mut e=s.step(&p,None); if let Ev::Need(l)=e{ s.pack(&p,&mut key); let wall=goal.get(&key).cloned(); if let Some((1,_))=wall{break} if wall.is_none()&&ph[m-1]>=32*30{on=true; path.push((key.clone(),(2,ph))); rts.push((s.clone(),ph,l))} else if on{panic!("back on the wall before")}
     e=s.step(&p,Some(fb[l][ph[l]]==b'L')) }
   match e{Ev::Ok(r,l)=>{assert!(r==(fb[l][ph[l]]==b'L') as u8,"known corner: equation of the board fails in lap {} at {}",l+1,ph[l]);ph[l]+=1},e=>{println!("  known corner does not fit this window: {:?} at {:?}",e,ph);return}} }
  println!("  known corner {}+{} fits this window, satisfies the equation and ends on the clean wall; {} free reads on it",w1.len(),w2.len(),path.len()); roots=rts; if a[5]==0{return} }
 let known=path.len()>0; for (k,v) in &path{goal.insert(k.clone(),*v);}
 const DEAD:u32=u32::MAX; const G:u32=1<<31; let goals:Vec<(Vec<u8>,(u8,[usize;2]))>=goal.iter().map(|(k,v)|(k.clone(),*v)).collect(); let gid:HashMap<Vec<u8>,u32>=goals.iter().enumerate().map(|(i,g)|(g.0.clone(),i as u32)).collect();
 let rl=6+if p.u<=8{4}else{7}*(p.b[0]+if m==2{p.b[1]+2}else{1}) as usize; let file=env::var("STORE").unwrap_or("cfold2.tmp".into()); let mut st=Store::new(&file,rl,cap); let mut rec=vec![0u8;rl]; let chf=file.clone()+".ch"; let mut cw=BufWriter::with_capacity(1<<20,File::create(&chf).unwrap()); let mut die=[0u64;3];
 let mut forced=0u64; let mut go=|s:&mut St,g:bool,out:&mut Option<&mut [String;2]>,die:&mut [u64;3]|->bool{let mut g=Some(g);let mut n=0u64;loop{n+=1;forced=forced.max(n);assert!(n<100_000_000,"endless forced run");match s.step(&p,g){Ev::Ok(r,l)=>{g=None;if let Some(o)=out{o[l].push(if r==1{'L'}else{'R'})}},Ev::Need(_)=>return true,Ev::DieB=>{die[0]+=1;return false},Ev::DieH=>{die[1]+=1;return false},Ev::DieC=>{die[2]+=1;return false}}}};
 macro_rules! add{($u:expr)=>{{$u.pack(&p,&mut key); if let Some(&i)=gid.get(&key){G+i}else{st.add(&mut key).0}}}}
 let mut rc=vec![]; for (s,ph,l) in &roots{let mut u=s.clone(); let c0=if known{full[*l].as_bytes()[ph[*l]]==b'L'}else{vv(ph[*l])}; rc.push(if go(&mut u,!c0,&mut None,&mut die){add!(u)}else{DEAD})}
 let mut n=0; let mut done=true; let(mut lev,mut depth)=(st.n,0); while n<st.n{ if n==lev{lev=st.n;depth+=1} st.get(n,&mut rec); let t=St::unpack(&p,&rec); let mut o=[DEAD;2]; for g in 0..2{let mut u=t.clone(); if go(&mut u,g==1,&mut None,&mut die){o[g]=add!(u)}} for z in o{cw.write_all(&z.to_le_bytes()).unwrap()} n+=1; if st.n>cap-2{done=false;break} }
 println!("  states={} expanded={} {} cut: backtrack={} extent={} equation={}",st.n,n,if done{"EXHAUSTED (no limit on word length)".to_string()}else{format!("CAP HIT, complete only up to {} free reads after the first deviation",depth-1)},die[0],die[1],die[2]); let tot=st.n; drop(st); std::fs::remove_file(&file).unwrap(); cw.flush().unwrap(); drop(cw);
 let mut ch=vec![[DEAD;2];tot]; { let mut r=BufReader::with_capacity(1<<20,File::open(&chf).unwrap()); let mut b=[0u8;8]; for c in ch.iter_mut().take(n){r.read_exact(&mut b).unwrap(); *c=[u32::from_le_bytes(b[..4].try_into().unwrap()),u32::from_le_bytes(b[4..].try_into().unwrap())]} } std::fs::remove_file(&chf).unwrap();
 let mut d=vec![false;tot]; loop{let mut c=false; for i in (0..tot).rev(){if !d[i]&&ch[i].iter().any(|&k|k!=DEAD&&(k>=G||d[k as usize])){d[i]=true;c=true}} if !c{break}}
 let live=d.iter().filter(|x|**x).count(); let is=|k:u32|k!=DEAD&&(k>=G||d[k as usize]);
 let branch=(0..tot).filter(|&i|d[i]&&is(ch[i][0])&&is(ch[i][1])).count(); let ends:Vec<u32>=(0..tot).flat_map(|i|ch[i]).chain(rc.iter().cloned()).filter(|&k|k>=G&&k!=DEAD).collect();
 println!("  live states={} (branching {}) live roots={} edges into a clean wall: before-type={} after-type={}",live,branch,rc.iter().filter(|&&k|is(k)).count(),ends.iter().filter(|&&k|goals[(k-G) as usize].1.0==0).count(),ends.iter().filter(|&&k|goals[(k-G) as usize].1.0==1).count());
 // words, shortest first; states on listed words are marked, so unmarked live states show what the list misses
 let show=a.get(6).map_or(12,|x|*x as usize); let maxd=a.get(7).map_or(300,|x|*x as usize); let mut mark=vec![0u8;tot]; let mut trunc=false; let mut it=0usize; let mut n=[0usize;4]; // words, in the family, two different laps, before-type
 let mut fr:VecDeque<(usize,u32,Vec<u32>,Vec<bool>)>=rc.iter().enumerate().filter(|x|is(*x.1)).map(|(i,&c)|(i,c,vec![],vec![])).collect();
 while let Some((r,c,path,gs))=fr.pop_front(){ it+=1; if it>3_000_000{trunc=true;break}
  if c>=G{ let(o,f)=goals[(c-G) as usize].1; let (s0,ph,l)=&roots[r]; let mut s=s0.clone(); let mut w=[String::new(),String::new()]; let mut dd=[0;3]; let c0=if known{full[*l].as_bytes()[ph[*l]]==b'L'}else{vv(ph[*l])};
   assert!(go(&mut s,!c0,&mut Some(&mut w),&mut dd)); for g in &gs{assert!(go(&mut s,*g,&mut Some(&mut w),&mut dd))}
   let vs=std::str::from_utf8(VS).unwrap(); let core:Vec<String>=(0..m).map(|l|strip(&format!("{}{}{}",if known{&full[l][..ph[l]]}else{&vs[..ph[l]]},w[l],if o==2{&full[l][f[l]..]}else{&vs[f[l]..]}))).collect();
   let same=m==2&&core[0]==core[1]; for i in &path{mark[*i as usize]=1}
   n[0]+=1; let fam=o>=1&&core.iter().all(|c|c==&core[0])&&family(&core[0]); if fam{n[1]+=1} if m==2&&!same{n[2]+=1} if o==0{n[3]+=1}
   if n[0]<=show||!fam&&n[0]-n[1]<=show{ println!("  WORD {} {} {}",["back-to-wall-before","corner","corner(rejoins)"][o as usize],if m==1{"one lap"}else if same{"same in both laps"}else{"TWO DIFFERENT LAPS"},core.iter().map(|c|format!("{}:{}",c.len(),c)).collect::<Vec<_>>().join(" ")) } continue }
  if gs.len()>=maxd{continue} for g in 0..2{let k=ch[c as usize][g]; if is(k){let mut z=gs.clone();z.push(g==1);let mut q=path.clone();q.push(c);fr.push_back((r,k,q,z))}} }
  println!("  all words with at most {} free reads{}: {}; of the form [V[0:22]] Q^j C in every lap: {}; two different laps: {}; leading back to the wall before: {}; live states on no such word: {}",maxd,if trunc{" (LIST CUT OFF)"}else{""},n[0],n[1],n[2],n[3],(0..tot).filter(|&i|d[i]&&mark[i]==0).count());
}
