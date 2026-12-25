// Random flips near the corners of whole finite spirals; what do the later laps look like?
// The turns are cut into runs of V and the words between them ("pieces"). A lap is one full turn of the ant to the left.
// usage: emit BOARDS seconds seed [maxflips] [LOG]     BOARDS: lines "id x y heading x,y x,y ..." (as ../seeds.txt)
//        emit BOARDS show ID laps                      print the pieces of every lap of one board
// LOST=turns without V V after which a run is given up (2500); ANY=1: flips near every piece, not mostly near corners;
// NOISE=k: every k-th trial changes a random block of up to 8 x 8 squares; FAR=k: half of the trials move
// the changed squares by up to k squares, so that a corner may meet them many laps later; MAXM=longest period that counts as regular (16).
// maxflips=0: every single square and every pair of squares that the ant visits near each corner in the next two laps, once.
// New corners join the pool and are mutated again.
use std::{collections::{HashMap,BTreeMap},env,fs,io::Write,time::Instant};
const S:usize=2048; const C:i32=1024; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; // L = 1 = black
fn at(x:i32,y:i32)->usize{((y+C) as usize)*S+(x+C) as usize}
#[derive(Clone,Copy,PartialEq,Debug)] struct Ant{x:i32,y:i32,h:u8}
#[derive(Clone,PartialEq,Debug)] struct Piece{hash:u64,len:u32,net:i8,run:u32,at:u32,head:u8} // run = number of V before it, head = heading of that V run
#[derive(PartialEq,Clone,Copy,Debug)] enum Out{Laps,Lost,Edge}
struct Sim{g:Vec<u8>,log:Vec<u32>,t:Vec<u8>,laps:Vec<Vec<Piece>>,ant:Ant}
struct Rng(u64); impl Rng{fn n(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0.wrapping_mul(0x2545F4914F6CDD1D)>>16} fn b(&mut self,k:usize)->usize{(self.n()%k as u64) as usize}}
impl Sim{
 // `lost` = give up after this many turns without V V. stop(laps) may end the run early after a lap.
 fn run(&mut self,a:Ant,maxlaps:usize,lost:usize,stop:&dyn Fn(&[Vec<Piece>])->bool)->Out{
  let v=VS.bytes().fold(0u32,|r,c|r<<1|(c==b'L') as u32); self.t.clear(); self.laps.clear(); self.laps.push(vec![]);
  let mut i=at(a.x,a.y); let mut h=a.h as usize; let di=[S as isize,1,-(S as isize),-1]; let mut reg=!v; let(mut lastv,mut run,mut rs)=(0usize,0u32,0usize); let mut end=0usize; let mut hrun=0u8; let mut hc=0u8; let mut prun=0u32; let mut w=0i32; let mut lap=0i32; let mut first=true;
  let mut out=Out::Lost;
  loop{ let g=self.g[i]; if g>1{out=Out::Edge;break} self.g[i]=g^1; self.log.push(i as u32); self.t.push(g); h=(h+1+2*g as usize)&3; i=(i as isize+di[h]) as usize; reg=reg<<1|g as u32; let n=self.t.len();
   if reg==v&&n>=32{ let d=n-lastv; if run>0&&d==32{ run+=1; lastv=n; if run==2{ // a new wall section begins: close the piece before it
       if !first{ let ws=&self.t[end..rs]; if ws.len()>0{ let mut hs=0xcbf29ce484222325u64; for &b in ws{hs=(hs^(b as u64+1)).wrapping_mul(0x100000001b3)} let l=ws.iter().filter(|&&b|b==1).count() as i32; let k=((ws.len() as i32-2*l).rem_euclid(4)) as i8; let net=if k==3{-1}else{k};
          self.laps.last_mut().unwrap().push(Piece{hash:hs,len:ws.len() as u32,net,run:prun,at:end as u32,head:hrun}); w+=net as i32; if -w>=4*(lap+1){ lap+=1; let k=self.laps.len(); if k>=maxlaps||stop(&self.laps){out=Out::Laps;break} self.laps.push(vec![]);} } }
       first=false; hrun=hc; }
      if run>=2{end=n;prun=run} }
     else if d>32||run<2{run=1;lastv=n;rs=n-32;hc=h as u8;} }
   if n-lastv>lost{break} }
  // V run counts are fixed when the piece closes: prun was the length of the run before it
  self.ant=Ant{x:(i%S) as i32-C,y:(i/S) as i32-C,h:h as u8}; out }
 fn undo(&mut self){while let Some(i)=self.log.pop(){self.g[i as usize]^=1}}
 fn load(&mut self,b:&[(i32,i32)]){ for v in self.g.iter_mut(){*v=0} for k in 0..S{for q in 0..3{self.g[k+q*S]=2;self.g[k+(S-1-q)*S]=2;self.g[k*S+q]=2;self.g[k*S+S-1-q]=2}} for &(x,y) in b{self.g[at(x,y)]=1} self.log.clear(); }
 fn cells(&self)->Vec<(i32,i32)>{let mut r=vec![];for i in 0..S*S{if self.g[i]==1{r.push(((i%S) as i32-C,(i/S) as i32-C))}}r}
 fn word(&self,p:&Piece)->String{self.t[p.at as usize..(p.at+p.len) as usize].iter().map(|b|if *b==1{'L'}else{'R'}).collect()}
}
fn maxm()->usize{static M:std::sync::OnceLock<usize>=std::sync::OnceLock::new(); *M.get_or_init(||env::var("MAXM").map_or(16,|z|z.parse().unwrap()))}
fn hashes(l:&[Piece])->Vec<u64>{l.iter().map(|p|p.hash).collect()}
// regular with period m: the last 3m+1 laps have the same pieces m laps apart and the V runs grow linearly (a shrinking run means that two pieces will meet: not regular yet)
fn regular(l:&[Vec<Piece>])->Option<usize>{ let n=l.len(); (1..=maxm()).find(|&m|n>=3*m+2&&(n-m-1..n).all(|i|{let(a,b,c)=(&l[i],&l[i-m],&l[i-2*m]);a.len()==b.len()&&b.len()==c.len()&&a.len()>0&&(0..a.len()).all(|k|a[k].hash==b[k].hash&&b[k].hash==c[k].hash&&a[k].run as i64-b[k].run as i64==b[k].run as i64-c[k].run as i64&&a[k].run>=b[k].run)})) }
fn shrinks(l:&[Vec<Piece>])->bool{let n=l.len(); n>=12&&(1..=4).any(|m|(n-m..n).all(|i|{let(a,b,c)=(&l[i],&l[i-m],&l[i-2*m]);a.len()==b.len()&&b.len()==c.len()&&(0..a.len()).all(|k|a[k].hash==b[k].hash&&b[k].hash==c[k].hash)})&&(0..l[n-1].len()).any(|k|l[n-1][k].run<l[n-1-m][k].run))}
fn show(l:&[Piece])->String{l.iter().map(|p|format!("V{} {}{}",p.run,p.len,match p.net{0=>"",1=>"r",-1=>"l",_=>"u"})).collect::<Vec<_>>().join(" ")}
struct Base{name:String,cells:Vec<(i32,i32)>,ant:Ant,sigs:Vec<Vec<u64>>,near:Vec<Vec<(i32,i32)>>,corners:Vec<usize>}
fn fmt(c:&[(i32,i32)])->String{c.iter().map(|z|format!("{},{}",z.0,z.1)).collect::<Vec<_>>().join(" ")}
// a base: pieces of its laps, and for every piece that is not a joint the squares visited there
fn base(s:&mut Sim,name:String,cells:Vec<(i32,i32)>,ant:Ant)->Option<Base>{ s.load(&cells); let o=s.run(ant,40,20000,&|_|false); if o!=Out::Laps||regular(&s.laps).is_none(){s.undo();return None}
 let sigs=s.laps[1..18].iter().map(|l|hashes(l)).collect(); let mut near=vec![]; let corners:Vec<usize>=s.laps[0].iter().chain(s.laps[1].iter()).enumerate().filter(|z|z.1.net!=0).map(|z|z.0).collect(); for p in s.laps[0].iter().chain(s.laps[1].iter()){ let(a,b)=(p.at.saturating_sub(40) as usize,(p.at+p.len+40) as usize); let mut v:Vec<_>=s.log[a..b].iter().map(|&i|((i as usize%S) as i32-C,(i as usize/S) as i32-C)).collect(); v.sort();v.dedup();near.push(v)}
 s.undo(); Some(Base{name,cells,ant,sigs,near,corners}) }
fn main(){ let a:Vec<String>=env::args().collect(); let mut s=Sim{g:vec![0;S*S],log:vec![],t:vec![],laps:vec![],ant:Ant{x:0,y:0,h:0}};
 let boards:Vec<(String,Ant,Vec<(i32,i32)>)>=fs::read_to_string(&a[1]).unwrap().lines().filter(|l|!l.trim().is_empty()&&!l.starts_with('#')).map(|l|{let f:Vec<&str>=l.split_whitespace().collect();let p=|i:usize|f[i].parse::<i32>().unwrap();(f[0].to_string(),Ant{x:p(1),y:p(2),h:p(3) as u8},f[4..].iter().map(|z|{let q=z.split_once(',').unwrap();(q.0.parse().unwrap(),q.1.parse().unwrap())}).collect())}).collect();
 if a[2]=="show"{ let b=boards.iter().find(|b|b.0==a[3]).unwrap(); s.load(&b.2); let o=s.run(b.1,a[4].parse().unwrap(),3000000,&|_|false); for(i,l) in s.laps.iter().enumerate(){println!("{i}: {}",show(l))} println!("{o:?} regular={:?} steps={}",regular(&s.laps),s.t.len()); if a.len()>5{if let Some(m)=regular(&s.laps){let n=s.laps.len();for i in n-m..n{for p in &s.laps[i]{println!("{i} {} {}",p.len,s.word(p))}}}} return }
 let secs:f64=a[2].parse().unwrap(); let mut rng=Rng(a[3].parse::<u64>().unwrap().wrapping_mul(0x9E3779B97F4A7C15)|1); let mf:usize=a.get(4).map_or(3,|z|z.parse().unwrap()); let lost:usize=env::var("LOST").map_or(2500,|z|z.parse().unwrap()); let any=env::var("ANY").is_ok(); let far:i32=env::var("FAR").map_or(0,|z|z.parse().unwrap()); let noise:usize=env::var("NOISE").map_or(0,|z|z.parse().unwrap());
 let mut out:Box<dyn Write>=match a.get(5){Some(p)=>Box::new(fs::File::create(p).unwrap()),None=>Box::new(std::io::stdout())};
 let mut pool:Vec<Base>=vec![]; for(n,ant,c) in &boards{ // start each board where its laps have become regular
  s.load(c); let mut k=4; let mut ok=false; while k<60{ let o=s.run(*ant,k,200000,&|_|false); let an=s.ant; if o!=Out::Laps{s.undo();break} let ce=s.cells(); if let Some(b)=base(&mut s,n.clone(),ce,an){writeln!(out,"BASE {} after {} laps, {} black, pieces {:?}",n,k,b.cells.len(),b.sigs[0].len()).unwrap();writeln!(out,"POOL {} {} {} {} {}",n,b.ant.x,b.ant.y,b.ant.h,fmt(&b.cells)).unwrap();pool.push(b);ok=true;break} s.load(c); k+=4; } if !ok{writeln!(out,"BASE {n} not usable").unwrap()} }
 let nb=pool.len(); let mut parity=vec![0u64;4]; let t0=Instant::now(); let mut cnt:BTreeMap<&str,u64>=BTreeMap::new(); let mut dict:HashMap<Vec<u64>,(u64,i8,Vec<String>,usize)>=HashMap::new(); let mut order=vec![]; let mut maxp=0; let mut trans=[0u64;8]; let mut late=[0u64;8]; let bin=|n:usize|(n/8).min(7);
 for b in 0..nb{ s.load(&pool[b].cells); let an=pool[b].ant; s.run(an,40,20000,&|_|false); let l=s.laps.clone(); add(&mut dict,&mut order,&s,&l,b); s.undo(); }
 for o in &order{let e:&(u64,i8,Vec<String>,usize)=&dict[o]; writeln!(out,"KNOWN net={} lens={:?}",e.1,e.2.iter().map(|w|w.len()).collect::<Vec<_>>()).unwrap();}
 let mut tr=0u64; let mut steps=0u64;
 let mut ex=(0usize,0usize,0usize,0usize); // exhaustive mode: base, corner, first and second square
 while t0.elapsed().as_secs_f64()<secs&&(mf>0||ex.0<nb){ let b=if mf==0{ex.0}else if rng.b(3)==0{rng.b(nb)}else{rng.b(pool.len())}; let cells=pool[b].cells.clone(); s.load(&cells);
  for _ in 0..if mf==0{usize::MAX}else{3000}{ if mf==0&&ex.0!=b{break} tr+=1; let bb=&pool[b]; let c=if any||rng.b(8)==0{rng.b(bb.near.len())}else{bb.corners[rng.b(bb.corners.len())]}; let block=noise>0&&rng.b(noise)==0; let nf=if block{0}else if mf==0{0}else{1+rng.b(mf)}; let tight=rng.b(2)==0; let mut f:Vec<(i32,i32)>=vec![]; for q in 0..nf{ let v=&bb.near[c]; let mut p=if f.is_empty()||!tight{v[rng.b(v.len())]}else{(f[0].0+rng.b(9) as i32-4,f[0].1+rng.b(9) as i32-4)}; if rng.b(6)==0{p.0+=rng.b(7) as i32-3;p.1+=rng.b(7) as i32-3} if !f.contains(&p)&&p!=(bb.ant.x,bb.ant.y){f.push(p)} }
   if mf==0{ let v=&bb.near[bb.corners[ex.1]]; f.push(v[ex.2]); if ex.3>ex.2{f.push(v[ex.3])} ex.3=ex.3.max(ex.2)+1; if ex.3>=v.len(){ex.2+=1;ex.3=0;if ex.2>=v.len(){writeln!(out,"DONE base={} corner {} of {}: {} squares",bb.name,ex.1+1,bb.corners.len(),v.len()).unwrap();ex.2=0;ex.1+=1;if ex.1>=bb.corners.len(){ex.1=0;ex.0+=1}}} f.retain(|z|*z!=(bb.ant.x,bb.ant.y)); }
   if block{ let v=&bb.near[c]; let p=v[rng.b(v.len())]; let(w,h,den)=(2+rng.b(7) as i32,2+rng.b(7) as i32,[10,25,50][rng.b(3)]); for x in 0..w{for y in 0..h{let q=(p.0+x-w/2,p.1+y-h/2); if rng.b(100)<den&&q!=(bb.ant.x,bb.ant.y){f.push(q)}}} }
   let shift=far>0&&rng.b(2)==0; if shift{ let k=2*far as usize+1; let(p,q)=(rng.b(k) as i32-far,rng.b(k) as i32-far); for z in f.iter_mut(){z.0+=p;z.1+=q} f.retain(|z|*z!=(bb.ant.x,bb.ant.y)); }
   for &(x,y) in &f{let i=at(x,y);s.g[i]^=1;s.log.push(i as u32)}
   let an=bb.ant; let least=if shift{5+far as usize/2}else{5}; let sg=&bb.sigs; let same=|l:&[Vec<Piece>]|{let n=l.len(); n>=least&&(n-2..n).all(|i|{let h=hashes(&l[i]);sg.contains(&h)})};
   let mut o=s.run(an,24,lost,&same); steps+=s.t.len() as u64; parity[if block{0}else{f.len().min(3)}]+=1;
   let k=if o==Out::Lost{ if tr%64==0||mf==0{ *cnt.entry("lost:followed").or_default()+=1; let n0=s.t.len(); let _=n0; // follow to the edge of the board
        let an2=s.ant; let mut i=at(an2.x,an2.y); let mut h=an2.h as usize; let mut tt:Vec<u8>=vec![]; while s.g[i]<2&&tt.len()<3000000{let g=s.g[i];s.g[i]^=1;s.log.push(i as u32);tt.push(g);h=(h+1+2*g as usize)&3;i=(i as isize+[S as isize,1,-(S as isize),-1][h]) as usize;}
        let n=tt.len(); if s.g[i]==2&&n>1200&&(n-1040..n).all(|q|tt[q]==tt[q-104]){"lost:followed:highway"}else{ writeln!(out,"FOLLOW-UNRESOLVED base={} flips={}",bb.name,fmt(&f)).unwrap(); "lost:followed:UNRESOLVED"} }else{late[bin(s.laps.len()-1)]+=1;"lost"} }
    else if same(&s.laps){"same"} else { // unusual: longer runs
      let mut nl=24; let mut reg=regular(&s.laps); let meet=o==Out::Laps&&reg.is_none()&&shrinks(&s.laps); if meet{*cnt.entry("laps with a shrinking gap").or_default()+=1} while reg.is_none()&&o==Out::Laps&&nl<200{ nl=[48,100,200][if nl==24{0}else if nl==48{1}else{2}]; s.undo(); for &(x,y) in &f{let i=at(x,y);s.g[i]^=1;s.log.push(i as u32)} o=s.run(an,nl,lost*2,&|l|l.len()>24&&l.len()%8==0&&regular(l).is_some()); steps+=s.t.len() as u64; reg=regular(&s.laps); }
      if meet&&reg.is_some(){*cnt.entry("shrinking gap, regular afterwards").or_default()+=1; writeln!(out,"MET base={} flips={} laps={} last={}",bb.name,fmt(&f),s.laps.len(),show(&s.laps[s.laps.len()-1])).unwrap()}
      maxp=maxp.max(s.laps.iter().map(|l|l.len()).max().unwrap());
      if let Some(m)=reg{ let l=s.laps.clone(); let n=l.len(); {let q=((3*m+2)..=n).find(|&q|regular(&l[..q])==Some(m)).unwrap_or(n); trans[bin(q-2*m-1)]+=1;} if (n-m..n).any(|i|l[i].len()!=l[n-1].len()){*cnt.entry("regular:piece count alternates").or_default()+=1} let new=add(&mut dict,&mut order,&s,&l,b); let extra=l[n-1].len() as i64-bb.sigs[0].len() as i64; if extra!=0{*cnt.entry("regular:other number of pieces").or_default()+=1}
        if !new.is_empty(){ let nm=format!("p{}",pool.len()); for z in &new{let e=&dict[z]; writeln!(out,"NEW {} net={} lens={:?} base={} flips={} in {} lap {} regular m={}\n  {}",if e.1==0{"joint"}else{"corner"},e.1,e.2.iter().map(|w|w.len()).collect::<Vec<_>>(),bb.name,fmt(&f),nm,n,m,e.2.join("|")).unwrap();}
          if pool.len()<600&&new.iter().any(|z|{let e=&dict[z];e.1!=0||!e.2.iter().any(|w|w.contains(VS))}){ // the new base starts as soon as the laps are regular
          let mut st=n; for q in (3*m+2)..=n{if regular(&l[..q])==Some(m){st=q;break}} let st=(st-2*m).max(2); s.undo(); for &(x,y) in &f{let i=at(x,y);s.g[i]^=1;s.log.push(i as u32)} s.run(an,st,lost*2,&|_|false); let ce=s.cells(); let an=s.ant; if let Some(nb)=base(&mut s,nm.clone(),ce,an){ writeln!(out,"POOL {} {} {} {} {}",nm,nb.ant.x,nb.ant.y,nb.ant.h,fmt(&nb.cells)).unwrap(); pool.push(nb)} s.load(&cells); } }
        if extra>0{"regular:more pieces"}else if extra<0{"regular:fewer pieces"}else{"regular:other words"} }
      else if o==Out::Laps{ let c:Vec<usize>=s.laps.iter().map(|l|l.len()).collect(); writeln!(out,"UNUSUAL base={} ant={},{},{} flips={} piececounts={:?} last={}\n  board {}",bb.name,an.x,an.y,an.h,fmt(&f),c,show(&s.laps[c.len()-1]),fmt(&cells)).unwrap(); "UNUSUAL:200 laps, not regular"}
      else if o==Out::Edge{"edge"} else {"lost late"} };
   *cnt.entry(k).or_default()+=1; s.undo(); } }
 writeln!(out,"SUMMARY trials={tr} blocks/1/2/3+ flips={:?} steps={steps} pool={} most pieces in a lap={maxp} laps before regular (bins of 8)={trans:?} laps before lost={late:?} {:?}",&parity,pool.len(),cnt).unwrap();
 for o in &order{let e=&dict[o]; writeln!(out,"DICT {} net={} lens={:?} seen={}",if e.1==0{"joint"}else{"corner"},e.1,e.2.iter().map(|w|w.len()).collect::<Vec<_>>(),e.0).unwrap();}
}
// piece words with their cycle over the period; returns the new ones. Pieces that stay at most 3 V apart count as one.
fn add(d:&mut HashMap<Vec<u64>,(u64,i8,Vec<String>,usize)>,order:&mut Vec<Vec<u64>>,s:&Sim,l:&[Vec<Piece>],b:usize)->Vec<Vec<u64>>{ let m=match regular(l){Some(m)=>m,None=>return vec![]}; let n=l.len(); let mut r=vec![];
 let ms:Vec<Vec<Piece>>=(n-m..n).map(|i|{let mut v:Vec<Piece>=vec![]; for k in 0..l[i].len(){ let p=&l[i][k]; if k>0&&p.run<=3&&p.run==l[i-m][k].run{ let q=v.last_mut().unwrap(); q.len=p.at+p.len-q.at; q.net=match (q.net+p.net).rem_euclid(4){3=>-1,z=>z}; q.hash=s.t[q.at as usize..(q.at+q.len) as usize].iter().fold(0xcbf29ce484222325u64,|h,&b|(h^(b as u64+1)).wrapping_mul(0x100000001b3)) } else {v.push(p.clone())} } v}).collect();
 if ms.iter().any(|v|v.len()!=ms[0].len()){ return vec![] }
 for k in 0..ms[0].len(){ let c:Vec<&Piece>=ms.iter().map(|v|&v[k]).collect(); let p=(1..=m).find(|p|m%p==0&&(0..m).all(|i|c[i].hash==c[i%p].hash)).unwrap(); let h:Vec<u64>=c[..p].iter().map(|z|z.hash).collect(); let j=(0..p).min_by_key(|&j|{let mut z=h[j..].to_vec();z.extend(&h[..j]);z}).unwrap(); let key:Vec<u64>=(0..p).map(|i|h[(i+j)%p]).collect();
  let e=d.entry(key.clone()).or_insert_with(||{order.push(key.clone());r.push(key.clone());(0,c[0].net,(0..p).map(|i|s.word(c[(i+j)%p])).collect(),b)}); e.0+=1; } r }
